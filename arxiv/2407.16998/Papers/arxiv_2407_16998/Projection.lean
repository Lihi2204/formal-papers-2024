module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard Heaton, "Proximal Projection Method
   for Stable Linearly Constrained Optimization", arXiv:2407.16998,
   https://arxiv.org/abs/2407.16998. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stable Linearly Constrained Optimization and Constraint Projection Formula

Formalization of Section 1 (Problem (P) and proximal/projection operators), Section 2
(Conditions (C1)--(C5), Lemma A.1, Proposition 1, and Remarks 1--3), and the Appendix A errata
counterexamples from Howard Heaton, *Proximal Projection Method for Stable Linearly Constrained
Optimization* (`arXiv:2407.16998v2`), under standard Lean axioms.

## Main declarations

- **Problem (P) and proximal/projection operators**: `constraintSet`, `IsProblemMinimizer`,
  `proxOp`, `eq_proxOp_iff_isMin`, `projConstraint`, `proxOp_charIndicator_eq_projConstraint`,
  `projConstraint_mem_constraintSet`, `eq_projConstraint_iff_isMinOn`,
  `eq_projConstraint_iff_inner_nonpos`.
- **Standing conditions**: `CondC1`, `CondC2`, `surjective_toEuclideanLin_iff_rank_eq`, `CondC3`,
  `nonempty_constraintSet_of_condC3`, `CondC4`, `CondC5`, `CondC5.condC3`.
- **Damped Gram matrix, SVD inverse, and scaling parameter**: `gramShiftMat`,
  `posDef_gramShiftMat`, `isUnit_gramShiftMat`, `transpose_mul_inv_gramShiftMat_eq_svd`,
  `existsUnique_tau_spec`, `tauParam`, `tauParam_pos`, `tauParam_mul_norm_eq_one`,
  `tauParam_le_opNorm_sq_div`, `tauParam_unique`.
- **Closed-form projection formula**: `projConstraint_eq_of_le`, `projConstraint_eq_of_lt`,
  `projConstraint_eq`.
- **Appendix A errata counterexamples and non-vacuity witness**:
  `exists_counterexample_lemma_tau_missing_sub_b`,
  `exists_counterexample_lemma_tau_step4_ineq`, `exists_nontrivial_projection_witness`.

## Source correspondence

- `main-v2.tex`:
  - Section 1 (`\label{eq: problem}`, eqs. (2)--(3)): `constraintSet`, `IsProblemMinimizer`,
    `proxOp`, `projConstraint`.
  - Section 2:
    - Conditions `(C1)`--`(C5)` (`\label{c: CCP}`--`\label{c: proper-feasible}`):
      `CondC1`--`CondC5`.
    - Eq. (4): `proxOp_charIndicator_eq_projConstraint`.
    - Proposition 1: `projConstraint_eq_of_le`,
      `projConstraint_eq_of_lt`, `projConstraint_eq`.
    - Remark 1 & Lemma A.1: `existsUnique_tau_spec`, `tauParam`,
      `tauParam_pos`, `tauParam_mul_norm_eq_one`, `tauParam_le_opNorm_sq_div`, `tauParam_unique`.
    - Remark 3: `transpose_mul_inv_gramShiftMat_eq_svd`.
  - Appendix A: `exists_counterexample_lemma_tau_missing_sub_b`,
    `exists_counterexample_lemma_tau_step4_ineq`.

## Formalization Notes

- Appendix A, Lemma A.1: omits `- b` inside the norm in the
  displayed equation; see `exists_counterexample_lemma_tau_missing_sub_b`.
- Appendix A, Step 4 of Lemma A.1 proof: reverses the lower-bound inequality in the derivative
  estimate; see `exists_counterexample_lemma_tau_step4_ineq`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2407_16998

/-! ### Section 1: Problem (P), Proximal Operators, and Constraint Projections -/

section ProblemAndProx

/-- The feasible constraint set
$\mathcal{C} = \{x \in \mathbb{R}^n \mid \|Ax - b\| \le \varepsilon\}$ for Problem (P). -/
def constraintSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ε : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖A.toEuclideanLin x - b‖ ≤ ε}

/-- Definitional unfolding of `constraintSet`. -/
theorem constraintSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    constraintSet A b ε = {x | ‖A.toEuclideanLin x - b‖ ≤ ε} := rfl

/-- Membership characterization for `constraintSet`. -/
@[simp, grind =]
theorem mem_constraintSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ constraintSet A b ε ↔ ‖A.toEuclideanLin x - b‖ ≤ ε := Iff.rfl

/-- The constraint set `constraintSet A b ε` is closed in $\mathbb{R}^n$. -/
theorem isClosed_constraintSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) : IsClosed (constraintSet A b ε) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x - b :=
    (LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).sub continuous_const
  exact isClosed_le hcont.norm continuous_const

/-- The constraint set `constraintSet A b ε` is convex in $\mathbb{R}^n$. -/
theorem convex_constraintSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) : Convex ℝ (constraintSet A b ε) := by
  intro x hx y hy a b₀ ha hb₀ hab
  rw [mem_constraintSet_iff] at hx hy ⊢
  have hlin : A.toEuclideanLin (a • x + b₀ • y) - b =
      a • (A.toEuclideanLin x - b) + b₀ • (A.toEuclideanLin y - b) := by
    rw [map_add, map_smul, map_smul]
    calc a • A.toEuclideanLin x + b₀ • A.toEuclideanLin y - b
        = a • A.toEuclideanLin x + b₀ • A.toEuclideanLin y - (a + b₀) • b := by
          rw [hab, one_smul]
      _ = a • (A.toEuclideanLin x - b) + b₀ • (A.toEuclideanLin y - b) := by module
  rw [hlin]
  calc ‖a • (A.toEuclideanLin x - b) + b₀ • (A.toEuclideanLin y - b)‖
      ≤ ‖a • (A.toEuclideanLin x - b)‖ + ‖b₀ • (A.toEuclideanLin y - b)‖ := norm_add_le _ _
    _ = a * ‖A.toEuclideanLin x - b‖ + b₀ * ‖A.toEuclideanLin y - b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb₀]
    _ ≤ a * ε + b₀ * ε := by gcongr
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- Predicate asserting that `x` is an optimal solution to Problem (P): `x ∈ constraintSet A b ε`
and `f x ≤ f z` for all `z ∈ constraintSet A b ε`. -/
def IsProblemMinimizer {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ constraintSet A b ε ∧ IsMinOn f (constraintSet A b ε) x

/-- Definitional unfolding of `IsProblemMinimizer`. -/
theorem isProblemMinimizer_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsProblemMinimizer f A b ε x =
      (x ∈ constraintSet A b ε ∧ IsMinOn f (constraintSet A b ε) x) := rfl

/-- Logical equivalence characterizing `IsProblemMinimizer`. -/
@[simp, grind =]
theorem isProblemMinimizer_iff {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsProblemMinimizer f A b ε x ↔
      x ∈ constraintSet A b ε ∧ IsMinOn f (constraintSet A b ε) x := Iff.rfl

/-- The proximal operator $\mathrm{prox}_{\alpha f}(x)$ for $\alpha > 0$. -/
noncomputable def proxOp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (α : ℝ)
    (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  VariationalAnalysis.proximalOp f ⟨α, hα.le⟩ x

/-- Definitional unfolding of `proxOp`. -/
theorem proxOp_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (α : ℝ)
    (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) :
    proxOp f α hα x = VariationalAnalysis.proximalOp f ⟨α, hα.le⟩ x := rfl

private lemma ereal_coe_mul_le_mul_iff {α : ℝ} (hα : 0 < α) (a b : EReal) :
    (α : EReal) * a ≤ (α : EReal) * b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 hα.le)⟩
  have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (inv_nonneg.2 hα.le))
  have hcancel (z : EReal) : ((α⁻¹ : ℝ) : EReal) * ((α : EReal) * z) = z := by
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hα.ne', EReal.coe_one, one_mul]
  rwa [hcancel a, hcancel b] at h'

/-- Variational characterization of `proxOp`: for closed, convex, proper `f` and `0 < α`,
`u = proxOp f α hα x` if and only if `u` globally minimizes
`z ↦ (α : EReal) * f z + ((1 / 2 * ‖z - x‖ ^ 2 : ℝ) : EReal)`. -/
theorem eq_proxOp_iff_isMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hprop : VariationalAnalysis.IsProperPotential f)
    {α : ℝ} (hα : 0 < α) {x u : EuclideanSpace ℝ (Fin n)} :
    u = proxOp f α hα x ↔
      IsMinOn (fun z ↦ (α : EReal) * f z + ((1 / 2 * ‖z - x‖ ^ 2 : ℝ) : EReal)) Set.univ u := by
  let τ : ℝ≥0 := ⟨α, hα.le⟩
  have hτ : 0 < τ := hα
  rw [proxOp_def,
    VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent hprop hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x u,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x z, ← ereal_coe_mul_le_mul_iff hα]
  have hrew (w : EuclideanSpace ℝ (Fin n)) :
      (α : EReal) * (f w + ((dist x w ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) =
        (α : EReal) * f w + ((1 / 2 * ‖w - x‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hα.le) (EReal.coe_ne_top _),
      ← EReal.coe_mul, dist_eq_norm, norm_sub_rev x w]
    congr 2
    change α * (‖w - x‖ ^ 2 / (2 * α)) = 1 / 2 * ‖w - x‖ ^ 2
    field_simp [hα.ne']
  rw [hrew u, hrew z]

/-- Euclidean projection onto the constraint set `constraintSet A b ε`, defined via the proximal
operator of the characteristic indicator at step size `1`. -/
noncomputable def projConstraint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator (constraintSet A b ε)) 1 x

/-- Definitional unfolding of `projConstraint`. -/
theorem projConstraint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    projConstraint A b ε x =
      VariationalAnalysis.proximalOp
        (VariationalAnalysis.charIndicator (constraintSet A b ε)) 1 x := rfl

private lemma isProperPotential_charIndicator {E : Type*} {C : Set E} (hne : C.Nonempty) :
    VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator C) :=
  ⟨VariationalAnalysis.charIndicator_ne_bot C,
    let ⟨z₀, hz₀⟩ := hne
    ⟨z₀, by simp [hz₀]⟩⟩

private lemma eq_proxOp_charIndicator_iff_isMinOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (hne : (constraintSet A b ε).Nonempty)
    {α : ℝ} (hα : 0 < α) (x u : EuclideanSpace ℝ (Fin n)) :
    u = proxOp (VariationalAnalysis.charIndicator (constraintSet A b ε)) α hα x ↔
      u ∈ constraintSet A b ε ∧
        IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - x‖ ^ 2) (constraintSet A b ε) u := by
  let C := constraintSet A b ε
  rw [eq_proxOp_iff_isMin
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 (isClosed_constraintSet A b ε))
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_constraintSet A b ε))
    (isProperPotential_charIndicator hne) hα, isMinOn_univ_iff, isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨huC, hmin⟩ z ↦ ?_⟩
  · have huC : u ∈ C := by
      by_contra huC
      obtain ⟨z₀, hz₀⟩ := hne
      have hle := hmin z₀
      rw [VariationalAnalysis.charIndicator_of_notMem huC,
        VariationalAnalysis.charIndicator_of_mem hz₀,
        EReal.coe_mul_top_of_pos hα, mul_zero,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), zero_add, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    refine ⟨huC, fun z hzC ↦ ?_⟩
    have hle := hmin z
    rw [VariationalAnalysis.charIndicator_of_mem huC, VariationalAnalysis.charIndicator_of_mem hzC,
      mul_zero, zero_add, zero_add, EReal.coe_le_coe_iff] at hle
    exact hle
  · by_cases hzC : z ∈ C
    · have hle := hmin z hzC
      rw [VariationalAnalysis.charIndicator_of_mem huC,
        VariationalAnalysis.charIndicator_of_mem hzC,
        mul_zero, zero_add, zero_add, EReal.coe_le_coe_iff]
      exact hle
    · rw [VariationalAnalysis.charIndicator_of_notMem hzC, EReal.coe_mul_top_of_pos hα,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Variational minimization characterization of `projConstraint A b ε x`: for nonempty
`constraintSet A b ε`, `u = projConstraint A b ε x` iff `u ∈ constraintSet A b ε` and `u`
minimizes `z ↦ (1 / 2 : ℝ) * ‖z - x‖ ^ 2` on `constraintSet A b ε`. -/
theorem eq_projConstraint_iff_isMinOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (hne : (constraintSet A b ε).Nonempty)
    (x u : EuclideanSpace ℝ (Fin n)) :
    u = projConstraint A b ε x ↔
      u ∈ constraintSet A b ε ∧
        IsMinOn (fun z ↦ (1 / 2 : ℝ) * ‖z - x‖ ^ 2) (constraintSet A b ε) u := by
  have h1 : projConstraint A b ε x =
      proxOp (VariationalAnalysis.charIndicator (constraintSet A b ε)) 1 zero_lt_one x := rfl
  rw [h1]
  exact eq_proxOp_charIndicator_iff_isMinOn A b ε hne zero_lt_one x u

/-- For any `α > 0` and nonempty `constraintSet A b ε`, the proximal operator of the indicator
equals `projConstraint A b ε x`. -/
theorem proxOp_charIndicator_eq_projConstraint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (hne : (constraintSet A b ε).Nonempty)
    (α : ℝ) (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) :
    proxOp (VariationalAnalysis.charIndicator (constraintSet A b ε)) α hα x =
      projConstraint A b ε x := by
  rw [eq_projConstraint_iff_isMinOn A b ε hne]
  exact (eq_proxOp_charIndicator_iff_isMinOn A b ε hne hα x _).1 rfl

/-- When `constraintSet A b ε` is nonempty, `projConstraint A b ε x` belongs to
`constraintSet A b ε`. -/
theorem projConstraint_mem_constraintSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (hne : (constraintSet A b ε).Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) :
    projConstraint A b ε x ∈ constraintSet A b ε :=
  ((eq_projConstraint_iff_isMinOn A b ε hne x (projConstraint A b ε x)).1 rfl).1

/-- Inner-product variational inequality characterization of `projConstraint A b ε x`: for
nonempty `constraintSet A b ε`, `u = projConstraint A b ε x` iff `u ∈ constraintSet A b ε` and
`⟪z - u, x - u⟫_ℝ ≤ 0` for all `z ∈ constraintSet A b ε`. -/
theorem eq_projConstraint_iff_inner_nonpos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (hne : (constraintSet A b ε).Nonempty)
    (x u : EuclideanSpace ℝ (Fin n)) :
    u = projConstraint A b ε x ↔
      u ∈ constraintSet A b ε ∧
        ∀ z ∈ constraintSet A b ε, ⟪z - u, x - u⟫_ℝ ≤ 0 := by
  let C := constraintSet A b ε
  have hprop := isProperPotential_charIndicator hne
  have hlsc := VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2
    (isClosed_constraintSet A b ε)
  have hconv := VariationalAnalysis.convex_epigraph_charIndicator_iff.2
    (convex_constraintSet A b ε)
  rw [projConstraint_def,
    VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential hprop hconv hlsc zero_lt_one,
    NNReal.coe_one, inv_one, one_smul,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  simp only [innerₗ_apply_apply]

end ProblemAndProx

/-! ### Section 2: Conditions (C1)--(C5), Damped Gram Matrix, and SVD Inverse -/

section ConditionsAndGram

/-- Condition (C1): `f : EuclideanSpace ℝ (Fin n) → EReal` is closed (lower semicontinuous),
has convex epigraph, and is proper. -/
def CondC1 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  LowerSemicontinuous f ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
    VariationalAnalysis.IsProperPotential f

/-- Definitional unfolding of `CondC1`. -/
theorem condC1_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) :
    CondC1 f =
      (LowerSemicontinuous f ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
        VariationalAnalysis.IsProperPotential f) := rfl

/-- Logical equivalence characterizing `CondC1`. -/
@[simp, grind =]
theorem condC1_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal} :
    CondC1 f ↔
      LowerSemicontinuous f ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
        VariationalAnalysis.IsProperPotential f := Iff.rfl

/-- Condition (C2): either `A` has full row-rank (`A.rank = m`) or `0 < ε`. -/
def CondC2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) : Prop :=
  A.rank = m ∨ 0 < ε

/-- Definitional unfolding of `CondC2`. -/
theorem condC2_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    CondC2 A ε = (A.rank = m ∨ 0 < ε) := rfl

/-- Logical equivalence characterizing `CondC2`. -/
@[simp, grind =]
theorem condC2_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} :
    CondC2 A ε ↔ A.rank = m ∨ 0 < ε := Iff.rfl

/-- The linear map `A.toEuclideanLin` is surjective iff `A` has full row-rank `A.rank = m`. -/
theorem surjective_toEuclideanLin_iff_rank_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Function.Surjective A.toEuclideanLin ↔ A.rank = m := by
  rw [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq, finrank_euclideanSpace_fin,
    Matrix.rank_eq_finrank_range_toEuclideanLin]

/-- Condition (C3): there exists `y` such that `A y = b` when `ε = 0` and `‖A y - b‖ < ε` when
`0 < ε`. -/
def CondC3 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ε : ℝ) : Prop :=
  ∃ y : EuclideanSpace ℝ (Fin n),
    (ε = 0 → A.toEuclideanLin y = b) ∧ (0 < ε → ‖A.toEuclideanLin y - b‖ < ε)

/-- Definitional unfolding of `CondC3`. -/
theorem condC3_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    CondC3 A b ε =
      ∃ y : EuclideanSpace ℝ (Fin n),
        (ε = 0 → A.toEuclideanLin y = b) ∧ (0 < ε → ‖A.toEuclideanLin y - b‖ < ε) := rfl

/-- Logical equivalence characterizing `CondC3`. -/
@[simp, grind =]
theorem condC3_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} :
    CondC3 A b ε ↔
      ∃ y : EuclideanSpace ℝ (Fin n),
        (ε = 0 → A.toEuclideanLin y = b) ∧ (0 < ε → ‖A.toEuclideanLin y - b‖ < ε) := Iff.rfl

/-- Condition (C3) together with `0 ≤ ε` implies `constraintSet A b ε` is nonempty. -/
theorem nonempty_constraintSet_of_condC3 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hε : 0 ≤ ε) (hC3 : CondC3 A b ε) :
    (constraintSet A b ε).Nonempty := by
  obtain ⟨y, hy0, hypos⟩ := hC3
  refine ⟨y, mem_constraintSet_iff.2 ?_⟩
  rcases eq_or_lt_of_le hε with rfl | hpos
  · rw [hy0 rfl, sub_self, norm_zero]
  · exact (hypos hpos).le

/-- Condition (C4): either `f` is coercive or `constraintSet A b ε` is bounded. -/
def CondC4 {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) : Prop :=
  VariationalAnalysis.IsCoercive f ∨ Bornology.IsBounded (constraintSet A b ε)

/-- Definitional unfolding of `CondC4`. -/
theorem condC4_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    CondC4 f A b ε =
      (VariationalAnalysis.IsCoercive f ∨ Bornology.IsBounded (constraintSet A b ε)) := rfl

/-- Logical equivalence characterizing `CondC4`. -/
@[simp, grind =]
theorem condC4_iff {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} :
    CondC4 f A b ε ↔
      VariationalAnalysis.IsCoercive f ∨ Bornology.IsBounded (constraintSet A b ε) := Iff.rfl

/-- Condition (C5): there exists `y` in the relative interior of the effective domain of `f`
satisfying the strict feasibility condition of `(C3)`. -/
def CondC5 {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) : Prop :=
  ∃ y ∈ intrinsicInterior ℝ {z | f z ≠ ⊤},
    (ε = 0 → A.toEuclideanLin y = b) ∧ (0 < ε → ‖A.toEuclideanLin y - b‖ < ε)

/-- Definitional unfolding of `CondC5`. -/
theorem condC5_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    CondC5 f A b ε =
      ∃ y ∈ intrinsicInterior ℝ {z | f z ≠ ⊤},
        (ε = 0 → A.toEuclideanLin y = b) ∧ (0 < ε → ‖A.toEuclideanLin y - b‖ < ε) := rfl

/-- Logical equivalence characterizing `CondC5`. -/
@[simp, grind =]
theorem condC5_iff {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} :
    CondC5 f A b ε ↔
      ∃ y ∈ intrinsicInterior ℝ {z | f z ≠ ⊤},
        (ε = 0 → A.toEuclideanLin y = b) ∧ (0 < ε → ‖A.toEuclideanLin y - b‖ < ε) := Iff.rfl

/-- Condition (C5) implies Condition (C3). -/
theorem CondC5.condC3 {m n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    (h : CondC5 f A b ε) : CondC3 A b ε :=
  let ⟨y, _, hy0, hypos⟩ := h
  ⟨y, hy0, hypos⟩

/-- The shifted Gram matrix $A A^\top + \varepsilon \tau I \in \mathbb{R}^{m \times m}$. -/
def gramShiftMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε τ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  A * Aᵀ + (ε * τ) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- Definitional unfolding of `gramShiftMat`. -/
theorem gramShiftMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ε τ : ℝ) :
    gramShiftMat A ε τ = A * Aᵀ + (ε * τ) • (1 : Matrix (Fin m) (Fin m) ℝ) := rfl

/-- Under `0 ≤ ε`, Condition `(C2)`, and `0 < τ`, the shifted Gram matrix `gramShiftMat A ε τ`
is symmetric positive definite. -/
theorem posDef_gramShiftMat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε τ : ℝ}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hτ : 0 < τ) :
    (gramShiftMat A ε τ).PosDef := by
  rw [gramShiftMat_def, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.mul_apply, mul_comm, Matrix.one_apply, eq_comm], fun v hv ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  have hinner := Aᵀ.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) w
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_one] at hinner
  have hlhs : ⟪Aᵀ.toEuclideanLin w, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
      (Aᵀ.toEuclideanLin w)⟫_ℝ = ‖Aᵀ.toEuclideanLin w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    congr 1; ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hrhs : ⟪w, (A * Aᵀ).toEuclideanLin w⟫_ℝ = star v ⬝ᵥ (A * Aᵀ) *ᵥ v := by
    simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hquad : star v ⬝ᵥ (A * Aᵀ) *ᵥ v = ‖Aᵀ.toEuclideanLin w‖ ^ 2 := by
    rw [← hrhs, ← hlhs, hinner]
  have hnorm_w : star v ⬝ᵥ (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ v = ‖w‖ ^ 2 := by
    rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [w, dotProduct, sq]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, hquad, hnorm_w,
    smul_eq_mul]
  rcases hC2 with hrank | hε_pos
  · have hadj : Aᵀ.toEuclideanLin w ≠ 0 := by
      intro hzero
      obtain ⟨u, hu⟩ := (surjective_toEuclideanLin_iff_rank_eq A).2 hrank w
      have h0 : ⟪w, w⟫_ℝ = 0 := by
        calc ⟪w, w⟫_ℝ = ⟪A.toEuclideanLin u, w⟫_ℝ := by rw [hu]
          _ = ⟪u, Aᵀ.toEuclideanLin w⟫_ℝ := by
              rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
                Matrix.conjTranspose_eq_transpose_of_trivial]
          _ = 0 := by rw [hzero, inner_zero_right]
      exact hw (inner_self_eq_zero.1 h0)
    linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.2 hadj), show 0 ≤ (ε * τ) * ‖w‖ ^ 2 by positivity]
  · linarith [sq_nonneg ‖Aᵀ.toEuclideanLin w‖,
      mul_pos (mul_pos hε_pos hτ) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hw))]

/-- Under `0 ≤ ε`, Condition `(C2)`, and `0 < τ`, `gramShiftMat A ε τ` is invertible. -/
theorem isUnit_gramShiftMat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ε τ : ℝ}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hτ : 0 < τ) :
    IsUnit (gramShiftMat A ε τ) :=
  (posDef_gramShiftMat hε hC2 hτ).isUnit

private def padSigma {m n : ℕ} (D : Matrix.FullSVD m n) (i : Fin m) : ℝ :=
  if hi : i.1 < min m n then D.s ⟨i.1, hi⟩ else 0

private lemma padSigma_nonneg {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (i : Fin m) :
    0 ≤ padSigma D i := by
  rw [padSigma]
  split_ifs with hi
  · exact hD.2.2.1 ⟨i.1, hi⟩
  · exact le_rfl

private lemma padSigma_pos_of_rank_eq {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hrank : A.rank = m) (i : Fin m) :
    0 < padSigma D i := by
  have hm_le : m ≤ min m n :=
    le_min le_rfl (hrank ▸ by simpa only [Fintype.card_fin] using A.rank_le_card_width)
  have hi : i.1 < min m n := lt_of_lt_of_le i.2 hm_le
  rw [padSigma, dite_eq_left hi]
  have hlt : (⟨i.1, hi⟩ : Fin (min m n)).1 < A.rank := hrank.symm ▸ i.isLt
  exact (hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank ⟨i.1, hi⟩).2 hlt

private lemma sigmaMatrix_mul_transpose {m n : ℕ} (D : Matrix.FullSVD m n) :
    D.sigmaMatrix * D.sigmaMatrixᵀ = Matrix.diagonal (fun i : Fin m ↦ padSigma D i ^ 2) := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    by_cases hi : i₁.1 < min m n
    · have hin : i₁.1 < n := lt_of_lt_of_le hi (min_le_right m n)
      rw [Finset.sum_eq_single ⟨i₁.1, hin⟩]
      · simp [Matrix.FullSVD.sigmaMatrix_apply, padSigma, hi, sq]
      · intro k _ hk
        have hne : i₁.1 ≠ k.1 := fun hki ↦ hk (Fin.ext hki.symm)
        simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
      · intro hk
        exact absurd (Finset.mem_univ _) hk
    · have hnin : ¬ i₁.1 < n := fun hin ↦ hi (Nat.lt_min.2 ⟨i₁.2, hin⟩)
      simp only [padSigma, dite_eq_right hi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : i₁.1 ≠ k.1 := fun hki ↦ hnin (hki ▸ k.2)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hne]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : i₁.1 = k.1
    · have hk2 : i₂.1 ≠ k.1 := fun h2 ↦ h (Fin.ext (hk.trans h2.symm))
      simp [Matrix.FullSVD.sigmaMatrix_apply, hk2]
    · simp [Matrix.FullSVD.sigmaMatrix_apply, hk]

private lemma gramShiftMat_eq_svd {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (ε τ : ℝ) :
    gramShiftMat A ε τ =
      D.U * Matrix.diagonal (fun i : Fin m ↦ padSigma D i ^ 2 + ε * τ) * D.Uᵀ := by
  rcases hD with ⟨hU, hV, -, -, rfl⟩
  have hU1 : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hU
  have hV1 : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hV
  rw [gramShiftMat_def, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hprod :
      D.U * D.sigmaMatrix * D.Vᵀ * (D.V * (D.sigmaMatrixᵀ * D.Uᵀ)) =
        D.U * Matrix.diagonal (fun i : Fin m ↦ padSigma D i ^ 2) * D.Uᵀ := by
    calc
      D.U * D.sigmaMatrix * D.Vᵀ * (D.V * (D.sigmaMatrixᵀ * D.Uᵀ))
          = D.U * (D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ) * D.Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = D.U * Matrix.diagonal (fun i : Fin m ↦ padSigma D i ^ 2) * D.Uᵀ := by
            rw [hV1, Matrix.mul_one, sigmaMatrix_mul_transpose]
  have hshift :
      (ε * τ) • (1 : Matrix (Fin m) (Fin m) ℝ) =
        D.U * ((ε * τ) • (1 : Matrix (Fin m) (Fin m) ℝ)) * D.Uᵀ := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1]
  rw [hprod, hshift, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

private lemma inv_gramShiftMat_eq_svd {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) {ε τ : ℝ}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hτ : 0 < τ) :
    (gramShiftMat A ε τ)⁻¹ =
      D.U * Matrix.diagonal (fun i : Fin m ↦ (padSigma D i ^ 2 + ε * τ)⁻¹) * D.Uᵀ := by
  have hden : ∀ i : Fin m, padSigma D i ^ 2 + ε * τ ≠ 0 := fun i ↦ by
    rcases hC2 with hrank | hε_pos
    · have hpos := padSigma_pos_of_rank_eq hD hrank i
      positivity
    · positivity
  have hU1 : D.U * D.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hD.1
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hD.1
  refine Matrix.inv_eq_right_inv ?_
  rw [gramShiftMat_eq_svd hD ε τ]
  calc
    (D.U * Matrix.diagonal (fun i : Fin m ↦ padSigma D i ^ 2 + ε * τ) * D.Uᵀ) *
        (D.U * Matrix.diagonal (fun i : Fin m ↦ (padSigma D i ^ 2 + ε * τ)⁻¹) * D.Uᵀ)
        = D.U * (Matrix.diagonal (fun i : Fin m ↦ padSigma D i ^ 2 + ε * τ) * (D.Uᵀ * D.U) *
            Matrix.diagonal (fun i : Fin m ↦ (padSigma D i ^ 2 + ε * τ)⁻¹)) * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun i : Fin m ↦
          (padSigma D i ^ 2 + ε * τ) * (padSigma D i ^ 2 + ε * τ)⁻¹) * D.Uᵀ := by
          rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    _ = D.U * (1 : Matrix (Fin m) (Fin m) ℝ) * D.Uᵀ := by
          have h1 : Matrix.diagonal (fun i : Fin m ↦
              (padSigma D i ^ 2 + ε * τ) * (padSigma D i ^ 2 + ε * τ)⁻¹) = 1 := by
            rw [← Matrix.diagonal_one]
            exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hden i))
          rw [h1]
    _ = 1 := by rw [Matrix.mul_one, hU1]

/-- **SVD inverse formula**: for any full SVD `D` of `A` and `0 < τ` under `0 ≤ ε` and `(C2)`,
`Aᵀ * (gramShiftMat A ε τ)⁻¹` diagonalizes in the singular bases of `D`. -/
theorem transpose_mul_inv_gramShiftMat_eq_svd {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (D : Matrix.FullSVD m n) (hD : D.IsFullSVD A) {ε τ : ℝ}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hτ : 0 < τ) :
    Aᵀ * (gramShiftMat A ε τ)⁻¹ =
      D.V * Matrix.of (fun (j : Fin n) (i : Fin m) ↦
        if h : j.1 = i.1 then
          D.s ⟨j.1, Nat.lt_min.2 ⟨h.symm ▸ i.2, j.2⟩⟩ /
            (D.s ⟨j.1, Nat.lt_min.2 ⟨h.symm ▸ i.2, j.2⟩⟩ ^ 2 + ε * τ)
        else 0) * D.Uᵀ := by
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hD.1
  have hA : A = D.eval := hD.2.2.2.2
  rw [inv_gramShiftMat_eq_svd hD hε hC2 hτ]
  have hmid :
      D.sigmaMatrixᵀ * Matrix.diagonal (fun i : Fin m ↦ (padSigma D i ^ 2 + ε * τ)⁻¹) =
        Matrix.of (fun (j : Fin n) (i : Fin m) ↦
          if h : j.1 = i.1 then
            D.s ⟨j.1, Nat.lt_min.2 ⟨h.symm ▸ i.2, j.2⟩⟩ /
              (D.s ⟨j.1, Nat.lt_min.2 ⟨h.symm ▸ i.2, j.2⟩⟩ ^ 2 + ε * τ)
          else 0) := by
    ext j i
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
      Matrix.of_apply]
    by_cases hji : j.1 = i.1
    · have hij : i.1 = j.1 := hji.symm
      rw [dite_eq_left hij, dite_eq_left hji]
      have hi : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hji ▸ j.2⟩
      have hpad : padSigma D i = D.s ⟨j.1, Nat.lt_min.2 ⟨hji.symm ▸ i.2, j.2⟩⟩ := by
        rw [padSigma, dite_eq_left hi]
        congr 1
        exact Fin.ext hij
      rw [hpad, div_eq_mul_inv]
      congr 2
      exact Fin.ext hij
    · have hij : ¬ i.1 = j.1 := fun h ↦ hji h.symm
      rw [dite_eq_right hij, dite_eq_right hji, zero_mul]
  conv_lhs => rw [hA, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc
    D.V * (D.sigmaMatrixᵀ * D.Uᵀ) *
        (D.U * Matrix.diagonal (fun i : Fin m ↦ (padSigma D i ^ 2 + ε * τ)⁻¹) * D.Uᵀ)
        = D.V * (D.sigmaMatrixᵀ * (D.Uᵀ * D.U) *
            Matrix.diagonal (fun i : Fin m ↦ (padSigma D i ^ 2 + ε * τ)⁻¹)) * D.Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = D.V * (D.sigmaMatrixᵀ *
          Matrix.diagonal (fun i : Fin m ↦ (padSigma D i ^ 2 + ε * τ)⁻¹)) * D.Uᵀ := by
          rw [hUtU, Matrix.mul_one]
    _ = D.V * Matrix.of (fun (j : Fin n) (i : Fin m) ↦
          if h : j.1 = i.1 then
            D.s ⟨j.1, Nat.lt_min.2 ⟨h.symm ▸ i.2, j.2⟩⟩ /
              (D.s ⟨j.1, Nat.lt_min.2 ⟨h.symm ▸ i.2, j.2⟩⟩ ^ 2 + ε * τ)
          else 0) * D.Uᵀ := by
          rw [hmid]

end ConditionsAndGram

/-! ### Lemma A.1: Existence, Uniqueness, and Upper Bound for $\tau_x$ -/

section TauExistence

private lemma norm_orthogonal_toEuclideanLin {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ‖Q.toEuclideanLin v‖ = ‖v‖ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).1 hQ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  have h := Q.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin k) (Fin k) ℝ) v
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hQtQ] at h
  have h1 : ∀ u : EuclideanSpace ℝ (Fin k),
      (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin u = u := fun u ↦ by
    ext i
    simp [Matrix.toEuclideanLin]
  simpa only [h1] using h

private lemma transpose_mem_orthogonalGroup {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).1 hQ

private lemma pos_min_dim_of_condC3_of_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC3 : CondC3 A b ε) (hx : ε < ‖A.toEuclideanLin x - b‖) :
    0 < min m n := by
  by_contra! hle
  have hmn : m = 0 ∨ n = 0 := by omega
  rcases hmn with rfl | rfl
  · have hr : A.toEuclideanLin x - b = 0 := Subsingleton.elim _ _
    rw [hr, norm_zero] at hx
    linarith
  · obtain ⟨y, hy0, hypos⟩ := hC3
    have hxy : x = y := Subsingleton.elim x y
    rw [hxy] at hx
    rcases eq_or_lt_of_le hε with rfl | hpos
    · rw [hy0 rfl, sub_self, norm_zero] at hx
      exact lt_irrefl 0 hx
    · exact lt_asymm hx (hypos hpos)

private lemma opNorm_pos_of_condC3_of_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC3 : CondC3 A b ε) (hx : ε < ‖A.toEuclideanLin x - b‖) :
    0 < ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  obtain ⟨y, hy0, hypos⟩ := hC3
  have hy_le : ‖A.toEuclideanLin y - b‖ ≤ ε := by
    rcases eq_or_lt_of_le hε with rfl | hpos
    · rw [hy0 rfl, sub_self, norm_zero]
    · exact (hypos hpos).le
  have hsub : A.toEuclideanLin (x - y) = (A.toEuclideanLin x - b) - (A.toEuclideanLin y - b) := by
    rw [map_sub]
    abel
  have hnorm_sub : ‖A.toEuclideanLin x - b‖ - ‖A.toEuclideanLin y - b‖ ≤
      ‖A.toEuclideanLin (x - y)‖ := by
    rw [hsub]
    exact norm_sub_norm_le _ _
  have hop : ‖A.toEuclideanLin (x - y)‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x - y‖ :=
    A.toEuclideanLin.toContinuousLinearMap.le_opNorm (x - y)
  have hpos_diff : 0 < ‖A.toEuclideanLin x - b‖ - ‖A.toEuclideanLin y - b‖ := by linarith
  by_contra! hle
  have hzero : ‖A.toEuclideanLin.toContinuousLinearMap‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  rw [hzero, zero_mul] at hop
  linarith

private lemma transpose_toEuclideanLin_sub_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC3 : CondC3 A b ε) (hx : ε < ‖A.toEuclideanLin x - b‖) :
    Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) ≠ 0 := by
  obtain ⟨y, hy0, hypos⟩ := hC3
  set r := A.toEuclideanLin x - b
  set s := A.toEuclideanLin y - b
  have hs_le : ‖s‖ ≤ ε := by
    rcases eq_or_lt_of_le hε with rfl | hpos
    · dsimp [s]
      rw [hy0 rfl, sub_self, norm_zero]
    · exact (hypos hpos).le
  intro hzero
  have hinner0 : ⟪Aᵀ.toEuclideanLin r, x - y⟫_ℝ = 0 := by
    rw [hzero, inner_zero_left]
  have hinner_eq : ⟪Aᵀ.toEuclideanLin r, x - y⟫_ℝ = ⟪r, r - s⟫_ℝ := by
    have hrs : r - s = A.toEuclideanLin (x - y) := by
      dsimp [r, s]
      rw [map_sub]
      abel
    rw [hrs, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [hinner_eq, inner_sub_right, real_inner_self_eq_norm_sq] at hinner0
  have hcs : ⟪r, s⟫_ℝ ≤ ‖r‖ * ‖s‖ := real_inner_le_norm r s
  have hpos_r : 0 < ‖r‖ := lt_of_le_of_lt hε hx
  nlinarith

private noncomputable def tauPhi {m n : ℕ} (D : Matrix.FullSVD m n) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (τ : ℝ) : ℝ :=
  ∑ i : Fin m, (τ / (padSigma D i ^ 2 + ε * τ)) ^ 2 * w i ^ 2

private lemma tauPhi_eq_norm_sq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (D : Matrix.FullSVD m n) (hD : D.IsFullSVD A) {ε τ : ℝ}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hτ : 0 < τ) (r : EuclideanSpace ℝ (Fin m)) :
    ‖τ • (gramShiftMat A ε τ)⁻¹.toEuclideanLin r‖ ^ 2 =
      tauPhi D ε (D.Uᵀ.toEuclideanLin r) τ := by
  set w := D.Uᵀ.toEuclideanLin r
  let d : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun i : Fin m ↦ (τ / (padSigma D i ^ 2 + ε * τ)) * w i)
  have hvec : τ • (gramShiftMat A ε τ)⁻¹.toEuclideanLin r = D.U.toEuclideanLin d := by
    rw [inv_gramShiftMat_eq_svd hD hε hC2 hτ]
    have h1 : (D.U * Matrix.diagonal (fun i : Fin m ↦ (padSigma D i ^ 2 + ε * τ)⁻¹) *
        D.Uᵀ).toEuclideanLin r =
        D.U.toEuclideanLin (WithLp.toLp 2 (fun i : Fin m ↦
          (padSigma D i ^ 2 + ε * τ)⁻¹ * w i)) := by
      ext i
      simp only [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec,
        WithLp.ofLp_toLp]
      congr 1
      ext j
      rw [Matrix.mulVec_diagonal]
    rw [h1, ← map_smul]
    congr 1
    ext i
    simp [d, div_eq_mul_inv]
    ring
  rw [hvec, norm_orthogonal_toEuclideanLin hD.1, PiLp.norm_sq_eq_of_L2]
  simp only [d, Real.norm_eq_abs, sq_abs, mul_pow, tauPhi]

private lemma mul_norm_inv_gramShiftMat_eq_one_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (D : Matrix.FullSVD m n) (hD : D.IsFullSVD A) {ε τ : ℝ}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hτ : 0 < τ) (r : EuclideanSpace ℝ (Fin m)) :
    τ * ‖(gramShiftMat A ε τ)⁻¹.toEuclideanLin r‖ = 1 ↔
      tauPhi D ε (D.Uᵀ.toEuclideanLin r) τ = 1 := by
  have hnorm : τ * ‖(gramShiftMat A ε τ)⁻¹.toEuclideanLin r‖ =
      ‖τ • (gramShiftMat A ε τ)⁻¹.toEuclideanLin r‖ := by
    rw [norm_smul, Real.norm_of_nonneg hτ.le]
  rw [hnorm, ← tauPhi_eq_norm_sq D hD hε hC2 hτ r]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg (τ • (gramShiftMat A ε τ)⁻¹.toEuclideanLin r)]

private lemma tauPhi_strictMonoOn {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (D : Matrix.FullSVD m n) (hD : D.IsFullSVD A) {b : EuclideanSpace ℝ (Fin m)}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε) (hC2 : CondC2 A ε)
    (hC3 : CondC3 A b ε) (hx : ε < ‖A.toEuclideanLin x - b‖) :
    StrictMonoOn (tauPhi D ε (D.Uᵀ.toEuclideanLin (A.toEuclideanLin x - b))) (Set.Ioi 0) := by
  set r := A.toEuclideanLin x - b
  set w := D.Uᵀ.toEuclideanLin r
  have hex_i0 : ∃ i₀ : Fin m, 0 < padSigma D i₀ ∧ w i₀ ≠ 0 := by
    by_contra! hall
    have hadj_zero : Aᵀ.toEuclideanLin r = 0 := by
      have hAt : Aᵀ = D.V * D.sigmaMatrixᵀ * D.Uᵀ := by
        rw [hD.2.2.2.2, Matrix.FullSVD.eval_def, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc]
      have hmid0 : D.sigmaMatrixᵀ.toEuclideanLin w = 0 := by
        ext j
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, PiLp.zero_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hij
        · have hi : i.1 < min m n := Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩
          have hpad : padSigma D i = D.s ⟨i.1, hi⟩ := by rw [padSigma, dite_eq_left hi]
          rcases eq_or_lt_of_le (padSigma_nonneg hD i) with hp0 | hppos
          · have hs0 : D.s ⟨i.1, hi⟩ = 0 := hpad ▸ hp0.symm
            rw [hs0, zero_mul]
          · rw [hall i hppos, mul_zero]
        · rw [zero_mul]
      have hcomp : (D.V * D.sigmaMatrixᵀ * D.Uᵀ).toEuclideanLin r =
          D.V.toEuclideanLin (D.sigmaMatrixᵀ.toEuclideanLin w) := by
        ext j
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_assoc,
          Matrix.mulVec_mulVec, w]
      rw [hAt, hcomp, hmid0, map_zero]
    exact transpose_toEuclideanLin_sub_ne_zero hε hC3 hx hadj_zero
  obtain ⟨i₀, hi₀_pos, hi₀_w⟩ := hex_i0
  intro τ₁ (hτ₁ : 0 < τ₁) τ₂ (hτ₂ : 0 < τ₂) hlt
  have hden_pos : ∀ i : Fin m, ∀ τ : ℝ, 0 < τ → 0 < padSigma D i ^ 2 + ε * τ := fun i τ hτ ↦ by
    rcases hC2 with hrank | hε_pos
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (padSigma_pos_of_rank_eq hD hrank i))
        (mul_nonneg hε hτ.le)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hε_pos hτ)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hd1 := hden_pos i τ₁ hτ₁
    have hd2 := hden_pos i τ₂ hτ₂
    have hfrac : τ₁ / (padSigma D i ^ 2 + ε * τ₁) ≤ τ₂ / (padSigma D i ^ 2 + ε * τ₂) := by
      rw [div_le_div_iff₀ hd1 hd2]; nlinarith [sq_nonneg (padSigma D i)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hτ₁.le hd1.le) hfrac 2) (sq_nonneg _)
  · have hd1 := hden_pos i₀ τ₁ hτ₁
    have hd2 := hden_pos i₀ τ₂ hτ₂
    have hfrac : τ₁ / (padSigma D i₀ ^ 2 + ε * τ₁) < τ₂ / (padSigma D i₀ ^ 2 + ε * τ₂) := by
      rw [div_lt_div_iff₀ hd1 hd2]; nlinarith [sq_pos_of_pos hi₀_pos]
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hfrac (div_nonneg hτ₁.le hd1.le) two_ne_zero) (sq_pos_of_ne_zero hi₀_w)

private lemma padSigma_le_opNorm {m n : ℕ} {D : Matrix.FullSVD m n}
    {A : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD A) (hmin : 0 < min m n) (i : Fin m) :
    padSigma D i ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [padSigma]
  split_ifs with hi
  · exact (hD.2.2.2.1 (Nat.zero_le _)).trans_eq
      (hD.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm hmin)
  · exact norm_nonneg _

private lemma tau_le_opNorm_sq_div_of_tauPhi_eq_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (D : Matrix.FullSVD m n) (hD : D.IsFullSVD A) {b : EuclideanSpace ℝ (Fin m)}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε) (hC2 : CondC2 A ε)
    (hC3 : CondC3 A b ε) (hx : ε < ‖A.toEuclideanLin x - b‖) {τ : ℝ} (hτ : 0 < τ)
    (hphi : tauPhi D ε (D.Uᵀ.toEuclideanLin (A.toEuclideanLin x - b)) τ = 1) :
    τ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / (‖A.toEuclideanLin x - b‖ - ε) := by
  set r := A.toEuclideanLin x - b
  set w := D.Uᵀ.toEuclideanLin r
  set σmax := ‖A.toEuclideanLin.toContinuousLinearMap‖
  have hmin : 0 < min m n := pos_min_dim_of_condC3_of_lt hε hC3 hx
  have hσmax_pos : 0 < σmax := opNorm_pos_of_condC3_of_lt hε hC3 hx
  have hden_pos : 0 < σmax ^ 2 + ε * τ := by positivity
  have hsum_le : (τ / (σmax ^ 2 + ε * τ)) ^ 2 * ‖w‖ ^ 2 ≤ tauPhi D ε w τ := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hps : padSigma D i ^ 2 ≤ σmax ^ 2 :=
      pow_le_pow_left₀ (padSigma_nonneg hD i) (padSigma_le_opNorm hD hmin i) 2
    have hdi_pos : 0 < padSigma D i ^ 2 + ε * τ := by
      rcases hC2 with hrank | hε_pos
      · have hp := padSigma_pos_of_rank_eq hD hrank i
        positivity
      · positivity
    have hfrac : τ / (σmax ^ 2 + ε * τ) ≤ τ / (padSigma D i ^ 2 + ε * τ) :=
      div_le_div_of_nonneg_left hτ.le hdi_pos (by linarith)
    have hsq : (τ / (σmax ^ 2 + ε * τ)) ^ 2 ≤ (τ / (padSigma D i ^ 2 + ε * τ)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hτ.le hden_pos.le) hfrac 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hw_norm : ‖w‖ = ‖r‖ := norm_orthogonal_toEuclideanLin (transpose_mem_orthogonalGroup hD.1) r
  rw [hphi, hw_norm] at hsum_le
  have hr_pos : 0 < ‖r‖ := lt_of_le_of_lt hε hx
  have hmul_le : (τ / (σmax ^ 2 + ε * τ)) * ‖r‖ ≤ 1 := by
    have hsq' : ((τ / (σmax ^ 2 + ε * τ)) * ‖r‖) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, one_pow]
      exact hsum_le
    nlinarith [mul_nonneg (div_nonneg hτ.le hden_pos.le) hr_pos.le]
  have hmul_le' : τ * ‖r‖ ≤ σmax ^ 2 + ε * τ := by
    rw [div_mul_eq_mul_div, div_le_one hden_pos] at hmul_le
    exact hmul_le
  have hsub_pos : 0 < ‖r‖ - ε := sub_pos.2 hx
  rw [le_div_iff₀ hsub_pos]
  linarith

private lemma exists_tauPhi_eq_one_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (D : Matrix.FullSVD m n) (hD : D.IsFullSVD A) {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hrank : A.rank = m) (hC3 : CondC3 A b 0)
    (hx : 0 < ‖A.toEuclideanLin x - b‖) :
    ∃ τ : ℝ, 0 < τ ∧ tauPhi D 0 (D.Uᵀ.toEuclideanLin (A.toEuclideanLin x - b)) τ = 1 := by
  set r := A.toEuclideanLin x - b
  set w := D.Uᵀ.toEuclideanLin r
  have hw_norm : ‖w‖ = ‖r‖ := norm_orthogonal_toEuclideanLin (transpose_mem_orthogonalGroup hD.1) r
  let c : ℝ := ∑ i : Fin m, (padSigma D i ^ 2)⁻¹ ^ 2 * w i ^ 2
  have hc_pos : 0 < c := by
    have hσmax_pos : 0 < ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
      opNorm_pos_of_condC3_of_lt le_rfl hC3 hx
    have hmin_dim := pos_min_dim_of_condC3_of_lt le_rfl hC3 hx
    have hsum_ge : (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2)⁻¹ ^ 2 * ‖w‖ ^ 2 ≤ c := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      have hpi : 0 < padSigma D i := padSigma_pos_of_rank_eq hD hrank i
      have hsq_le : padSigma D i ^ 2 ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
        pow_le_pow_left₀ hpi.le (padSigma_le_opNorm hD hmin_dim i) 2
      have hinv_le : (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2)⁻¹ ≤ (padSigma D i ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hpi) hsq_le
      have hinv_sq : (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2)⁻¹ ^ 2 ≤
          (padSigma D i ^ 2)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv_le 2
      exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)
    have hw_pos : 0 < ‖w‖ := hw_norm ▸ hx
    have hpos1 : 0 < (‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2)⁻¹ ^ 2 * ‖w‖ ^ 2 := by
      positivity
    linarith
  refine ⟨(Real.sqrt c)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hc_pos), ?_⟩
  simp only [tauPhi, zero_mul, add_zero]
  have hsum : (∑ i : Fin m, ((Real.sqrt c)⁻¹ / padSigma D i ^ 2) ^ 2 * w i ^ 2) =
      (Real.sqrt c)⁻¹ ^ 2 * c := by
    simp only [div_eq_mul_inv, mul_pow, mul_assoc, ← Finset.mul_sum]
    rfl
  rw [hsum, inv_pow, Real.sq_sqrt hc_pos.le, inv_mul_cancel₀ hc_pos.ne']

private lemma exists_tauPhi_eq_one_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (D : Matrix.FullSVD m n) (hD : D.IsFullSVD A) {b : EuclideanSpace ℝ (Fin m)}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hε_pos : 0 < ε) (hC3 : CondC3 A b ε)
    (hx : ε < ‖A.toEuclideanLin x - b‖) :
    ∃ τ : ℝ, 0 < τ ∧ tauPhi D ε (D.Uᵀ.toEuclideanLin (A.toEuclideanLin x - b)) τ = 1 := by
  set r := A.toEuclideanLin x - b
  set w := D.Uᵀ.toEuclideanLin r
  have hw_norm : ‖w‖ = ‖r‖ := norm_orthogonal_toEuclideanLin (transpose_mem_orthogonalGroup hD.1) r
  have hr_pos : 0 < ‖r‖ := lt_trans hε_pos hx
  set σmax := ‖A.toEuclideanLin.toContinuousLinearMap‖
  have hmin : 0 < min m n := pos_min_dim_of_condC3_of_lt hε_pos.le hC3 hx
  have hσmax_pos : 0 < σmax := opNorm_pos_of_condC3_of_lt hε_pos.le hC3 hx
  set tauHi : ℝ := σmax ^ 2 / (‖r‖ - ε)
  have hsub_pos : 0 < ‖r‖ - ε := sub_pos.2 hx
  have htauHi_pos : 0 < tauHi := div_pos (sq_pos_of_pos hσmax_pos) hsub_pos
  have hphi_top : 1 ≤ tauPhi D ε w tauHi := by
    have hstep : (1 / ‖r‖) ^ 2 * ‖w‖ ^ 2 ≤ tauPhi D ε w tauHi := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs]
      have hps : padSigma D i ^ 2 ≤ σmax ^ 2 :=
        pow_le_pow_left₀ (padSigma_nonneg hD i) (padSigma_le_opNorm hD hmin i) 2
      have hdi_pos : 0 < padSigma D i ^ 2 + ε * tauHi := by positivity
      have h1r : 1 / ‖r‖ = tauHi / (σmax ^ 2 + ε * tauHi) := by
        dsimp [tauHi]
        field_simp [hsub_pos.ne', hσmax_pos.ne']
        ring
      have hfrac : 1 / ‖r‖ ≤ tauHi / (padSigma D i ^ 2 + ε * tauHi) := by
        rw [h1r]
        exact div_le_div_of_nonneg_left htauHi_pos.le hdi_pos (by linarith)
      have hsq : (1 / ‖r‖) ^ 2 ≤ (tauHi / (padSigma D i ^ 2 + ε * tauHi)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hfrac 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    rw [hw_norm, one_div, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hr_pos).ne'] at hstep
    exact hstep
  obtain ⟨y, _, hypos⟩ := hC3
  have hy_lt : ‖A.toEuclideanLin y - b‖ < ε := hypos hε_pos
  set v : EuclideanSpace ℝ (Fin n) := D.Vᵀ.toEuclideanLin (x - y)
  set u : EuclideanSpace ℝ (Fin m) := D.Uᵀ.toEuclideanLin (A.toEuclideanLin y - b)
  have hv_norm : ‖v‖ = ‖x - y‖ :=
    norm_orthogonal_toEuclideanLin (transpose_mem_orthogonalGroup hD.2.1) (x - y)
  have hu_norm : ‖u‖ = ‖A.toEuclideanLin y - b‖ :=
    norm_orthogonal_toEuclideanLin (transpose_mem_orthogonalGroup hD.1) (A.toEuclideanLin y - b)
  have hw_split : w = D.sigmaMatrix.toEuclideanLin v + u := by
    have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hD.1
    have hA : A = D.eval := hD.2.2.2.2
    have hAx : D.Uᵀ.toEuclideanLin (A.toEuclideanLin (x - y)) = D.sigmaMatrix.toEuclideanLin v := by
      rw [hA, Matrix.FullSVD.eval_def]
      ext i
      simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_assoc D.Uᵀ, ← Matrix.mul_assoc D.Uᵀ, hUtU, Matrix.one_mul]
    have hr_eq : r = A.toEuclideanLin (x - y) + (A.toEuclideanLin y - b) := by
      dsimp [r]
      rw [map_sub]
      abel
    dsimp [w, u]
    rw [hr_eq, map_add, hAx]
  let Minv : ℝ := ∑ k : Fin (min m n), if D.s k = 0 then 0 else (D.s k)⁻¹
  have hMinv_nonneg : 0 ≤ Minv := Finset.sum_nonneg fun k _ ↦ by
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (hD.2.2.1 k)
  set δ : ℝ := (ε - ‖A.toEuclideanLin y - b‖) / (2 * ε)
  have hδ_pos : 0 < δ := div_pos (sub_pos.2 hy_lt) (by positivity)
  set tauLo : ℝ := min tauHi (δ / (Minv * ‖x - y‖ + 1))
  have htauLo_pos : 0 < tauLo := lt_min htauHi_pos (div_pos hδ_pos (by positivity))
  have htauLo_le : tauLo ≤ tauHi := min_le_left _ _
  have hphi_bot : tauPhi D ε w tauLo < 1 := by
    let d : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i : Fin m ↦ (tauLo / (padSigma D i ^ 2 + ε * tauLo)) * w i)
    let d₁ : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i : Fin m ↦
        (tauLo / (padSigma D i ^ 2 + ε * tauLo)) * (D.sigmaMatrix.toEuclideanLin v) i)
    let d₂ : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 (fun i : Fin m ↦ (tauLo / (padSigma D i ^ 2 + ε * tauLo)) * u i)
    have hd_eq : d = d₁ + d₂ := by
      ext i
      simp only [d, d₁, d₂, PiLp.add_apply]
      rw [hw_split, PiLp.add_apply, mul_add]
    have hd_norm : tauPhi D ε w tauLo = ‖d‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [d, div_pow, mul_pow]
    have hu_sq : ‖u‖ ^ 2 = ∑ i : Fin m, u i ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin n, v j ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]
    have hd₂_norm : ‖d₂‖ ≤ ‖A.toEuclideanLin y - b‖ / ε := by
      have hsq : ‖d₂‖ ^ 2 ≤ (‖A.toEuclideanLin y - b‖ / ε) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, ← hu_norm, div_pow, hu_sq, div_eq_mul_inv, mul_comm,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [d₂, Real.norm_eq_abs, sq_abs]
        have hdi_pos : 0 < padSigma D i ^ 2 + ε * tauLo := by positivity
        have hfrac : tauLo / (padSigma D i ^ 2 + ε * tauLo) ≤ 1 / ε := by
          rw [div_le_div_iff₀ hdi_pos hε_pos]
          have hs2 : 0 ≤ padSigma D i ^ 2 := sq_nonneg _
          nlinarith
        have hsq' : (tauLo / (padSigma D i ^ 2 + ε * tauLo)) ^ 2 ≤ (1 / ε) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg htauLo_pos.le hdi_pos.le) hfrac 2
        rw [one_div, inv_pow] at hsq'
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)
      nlinarith [norm_nonneg d₂, div_nonneg (norm_nonneg (A.toEuclideanLin y - b)) hε_pos.le]
    have hd₁_norm : ‖d₁‖ ≤ tauLo * Minv * ‖x - y‖ := by
      let fv : Fin m → ℝ := fun i ↦
        if hi : i.1 < min m n then v ⟨i.1, lt_of_lt_of_le hi (min_le_right m n)⟩ ^ 2 else 0
      have hsum_fv : (∑ i : Fin m, fv i) ≤ ‖v‖ ^ 2 := by
        rw [hv_sq]
        have hle_sum : ∀ i : Fin m, fv i ≤ ∑ j : Fin n, if i.1 = j.1 then v j ^ 2 else 0 := by
          intro i
          dsimp [fv]
          split_ifs with hi
          · exact (Finset.single_le_sum (fun j _ ↦ by split_ifs <;> positivity)
              (Finset.mem_univ ⟨i.1, lt_of_lt_of_le hi (min_le_right m n)⟩)).trans_eq'
              (by simp)
          · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> positivity
        refine (Finset.sum_le_sum fun i _ ↦ hle_sum i).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : j.1 < m
        · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
          · simp
          · intro i _ hi
            simp [Fin.ext_iff.not.1 hi]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · have hzero : (∑ i : Fin m, if i.1 = j.1 then v j ^ 2 else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ absurd (h ▸ i.2) hj
          rw [hzero]
          exact sq_nonneg _
      have hterm_d1 : ∀ i : Fin m, ‖d₁ i‖ ^ 2 ≤ (tauLo * Minv) ^ 2 * fv i := by
        intro i
        by_cases hi : i.1 < min m n
        · set k : Fin (min m n) := ⟨i.1, hi⟩
          set j : Fin n := ⟨i.1, lt_of_lt_of_le hi (min_le_right m n)⟩
          have hsig : (D.sigmaMatrix.toEuclideanLin v) i = D.s k * v j := by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single j]
            · simp [k, j, Matrix.FullSVD.sigmaMatrix_apply]
            · intro j' _ hj'
              simp [Matrix.FullSVD.sigmaMatrix_apply,
                show i.1 ≠ j'.1 from fun hij ↦ hj' (Fin.ext hij.symm)]
            · intro hj
              exact absurd (Finset.mem_univ _) hj
          have hpad : padSigma D i = D.s k := by rw [padSigma, dite_eq_left hi]
          have hden_k : 0 < D.s k ^ 2 + ε * tauLo := by positivity
          have hcoeff : tauLo * D.s k / (D.s k ^ 2 + ε * tauLo) ≤ tauLo * Minv := by
            by_cases hsk : D.s k = 0
            · simp [hsk, mul_nonneg htauLo_pos.le hMinv_nonneg]
            · have h1 : tauLo * D.s k / (D.s k ^ 2 + ε * tauLo) ≤ tauLo * (D.s k)⁻¹ := by
                rw [div_le_iff₀ hden_k]
                have hmul_inv : tauLo * (D.s k)⁻¹ * (D.s k ^ 2 + ε * tauLo) =
                    tauLo * D.s k + tauLo ^ 2 * ε * (D.s k)⁻¹ := by field_simp [hsk]
                have hextra : 0 ≤ tauLo ^ 2 * ε * (D.s k)⁻¹ :=
                  mul_nonneg (mul_nonneg (sq_nonneg _) hε_pos.le) (inv_nonneg.2 (hD.2.2.1 k))
                linarith
              have h2 : (D.s k)⁻¹ ≤ Minv := by
                refine (Finset.single_le_sum (fun k' _ ↦ ?_) (Finset.mem_univ k)).trans_eq'
                  (by simp [hsk])
                split_ifs
                · exact le_rfl
                · exact inv_nonneg.2 (hD.2.2.1 k')
              exact h1.trans (mul_le_mul_of_nonneg_left h2 htauLo_pos.le)
          simp only [d₁, Real.norm_eq_abs, sq_abs, hsig, hpad, fv, dite_eq_left hi]
          rw [show (tauLo / (D.s k ^ 2 + ε * tauLo)) * (D.s k * v j) =
            (tauLo * D.s k / (D.s k ^ 2 + ε * tauLo)) * v j by ring, mul_pow]
          have hsq_coeff : (tauLo * D.s k / (D.s k ^ 2 + ε * tauLo)) ^ 2 ≤ (tauLo * Minv) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (mul_nonneg htauLo_pos.le (hD.2.2.1 k)) hden_k.le)
              hcoeff 2
          exact mul_le_mul_of_nonneg_right hsq_coeff (sq_nonneg _)
        · have hnin : ¬ i.1 < n := fun hin ↦ hi (Nat.lt_min.2 ⟨i.2, hin⟩)
          have hsig0 : (D.sigmaMatrix.toEuclideanLin v) i = 0 := by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              Matrix.FullSVD.sigmaMatrix_apply]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [dite_eq_right (fun hij : i.1 = j.1 ↦ hnin (hij ▸ j.2)), zero_mul]
          have hfv0 : fv i = 0 := dite_eq_right hi
          simp [d₁, hsig0, hfv0]
      have hsq : ‖d₁‖ ^ 2 ≤ (tauLo * Minv * ‖x - y‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, ← hv_norm]
        calc ∑ i : Fin m, ‖d₁ i‖ ^ 2
            ≤ ∑ i : Fin m, (tauLo * Minv) ^ 2 * fv i := Finset.sum_le_sum fun i _ ↦ hterm_d1 i
          _ = (tauLo * Minv) ^ 2 * ∑ i : Fin m, fv i := (Finset.mul_sum _ _ _).symm
          _ ≤ (tauLo * Minv) ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hsum_fv (sq_nonneg _)
          _ = (tauLo * Minv * ‖v‖) ^ 2 := by ring
      nlinarith [norm_nonneg d₁, mul_nonneg (mul_nonneg htauLo_pos.le hMinv_nonneg)
        (norm_nonneg (x - y))]
    have hd₁_lt_δ : tauLo * Minv * ‖x - y‖ ≤ δ := by
      have h1 : tauLo ≤ δ / (Minv * ‖x - y‖ + 1) := min_le_right _ _
      have h2 : tauLo * (Minv * ‖x - y‖ + 1) ≤ δ := (le_div_iff₀ (by positivity)).1 h1
      nlinarith [htauLo_pos]
    have hd_lt : ‖d‖ < 1 := by
      calc ‖d‖ = ‖d₁ + d₂‖ := by rw [hd_eq]
        _ ≤ ‖d₁‖ + ‖d₂‖ := norm_add_le d₁ d₂
        _ ≤ δ + ‖A.toEuclideanLin y - b‖ / ε := add_le_add (hd₁_norm.trans hd₁_lt_δ) hd₂_norm
        _ = (ε + ‖A.toEuclideanLin y - b‖) / (2 * ε) := by
            dsimp [δ]
            field_simp [hε_pos.ne']
            ring
        _ < 1 := by
            rw [div_lt_one (by positivity)]
            linarith
    rw [hd_norm]
    nlinarith [norm_nonneg d]
  have hcont : ContinuousOn (tauPhi D ε w) (Set.Icc tauLo tauHi) := by
    have h0 : ContinuousOn (0 : ℝ → ℝ) (Set.Icc tauLo tauHi) := continuousOn_const
    have hsum : ContinuousOn
        (∑ i : Fin m, fun τ : ℝ ↦ (τ / (padSigma D i ^ 2 + ε * τ)) ^ 2 * w i ^ 2)
        (Set.Icc tauLo tauHi) := by
      refine Finset.sum_induction _ (fun g ↦ ContinuousOn g (Set.Icc tauLo tauHi))
        (fun _ _ ha hb ↦ ha.add hb) h0 fun i _ ↦ ?_
      refine ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.div continuousOn_id ?_ ?_) 2)
        continuousOn_const
      · exact continuousOn_const.add (continuousOn_const.mul continuousOn_id)
      · intro τ hτ
        have hτ_pos : 0 < τ := lt_of_lt_of_le htauLo_pos hτ.1
        positivity
    convert hsum using 1
    ext τ
    simp [tauPhi]
  obtain ⟨τ, hτ_mem, hτ_eq⟩ :=
    intermediate_value_Icc htauLo_le hcont ⟨hphi_bot.le, hphi_top⟩
  exact ⟨τ, lt_of_lt_of_le htauLo_pos hτ_mem.1, hτ_eq⟩

/-- **Lemma A.1** (`lemma: tau-exists`): for `0 ≤ ε`, under Conditions `(C2)` and `(C3)`,
whenever `ε < ‖A x - b‖`, there exists a unique `τ > 0` satisfying
`τ * ‖(A Aᵀ + ε τ I)⁻¹ (A x - b)‖ = 1`. -/
theorem existsUnique_tau_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hx : ε < ‖A.toEuclideanLin x - b‖) :
    ∃! τ : ℝ, 0 < τ ∧
      τ * ‖(gramShiftMat A ε τ)⁻¹.toEuclideanLin (A.toEuclideanLin x - b)‖ = 1 := by
  let D := Matrix.canonicalFullSVD A
  have hD : D.IsFullSVD A := Matrix.isFullSVD_canonicalFullSVD A
  set r := A.toEuclideanLin x - b
  set w := D.Uᵀ.toEuclideanLin r
  have hex : ∃ τ : ℝ, 0 < τ ∧ tauPhi D ε w τ = 1 := by
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · exact exists_tauPhi_eq_one_zero D hD (hC2.resolve_right (lt_irrefl 0)) hC3 hx
    · exact exists_tauPhi_eq_one_pos D hD hε_pos hC3 hx
  obtain ⟨τ₀, hτ₀_pos, hτ₀_eq⟩ := hex
  refine ⟨τ₀, ⟨hτ₀_pos, (mul_norm_inv_gramShiftMat_eq_one_iff D hD hε hC2 hτ₀_pos r).2 hτ₀_eq⟩,
    fun τ ⟨hτ_pos, hτ_eq⟩ ↦ ?_⟩
  have hphi_eq : tauPhi D ε w τ = 1 :=
    (mul_norm_inv_gramShiftMat_eq_one_iff D hD hε hC2 hτ_pos r).1 hτ_eq
  exact (tauPhi_strictMonoOn D hD hε hC2 hC3 hx).injOn hτ_pos hτ₀_pos (hphi_eq.trans hτ₀_eq.symm)

/-- The unique positive scaling parameter $\tau_x$ solving
$1 = \tau \|(AA^\top + \varepsilon \tau I)^{-1}(Ax - b)\|$ when $\|Ax - b\| > \varepsilon$. -/
noncomputable def tauParam {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if h : ∃! τ : ℝ, 0 < τ ∧
      τ * ‖(gramShiftMat A ε τ)⁻¹.toEuclideanLin (A.toEuclideanLin x - b)‖ = 1 then
    h.exists.choose
  else 1

/-- Definitional unfolding of `tauParam`. -/
theorem tauParam_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tauParam A b ε x = by
      classical
      exact if h : ∃! τ : ℝ, 0 < τ ∧
          τ * ‖(gramShiftMat A ε τ)⁻¹.toEuclideanLin (A.toEuclideanLin x - b)‖ = 1 then
        h.exists.choose
      else 1 := rfl

private lemma tauParam_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hx : ε < ‖A.toEuclideanLin x - b‖) :
    0 < tauParam A b ε x ∧ tauParam A b ε x *
      ‖(gramShiftMat A ε (tauParam A b ε x))⁻¹.toEuclideanLin (A.toEuclideanLin x - b)‖ = 1 := by
  rw [tauParam_def]
  split_ifs with h
  · exact h.exists.choose_spec
  · exact absurd (existsUnique_tau_spec hε hC2 hC3 hx) h

/-- Positivity of `tauParam A b ε x` when `ε < ‖A x - b‖` under `0 ≤ ε`, `(C2)`, and `(C3)`. -/
theorem tauParam_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hx : ε < ‖A.toEuclideanLin x - b‖) :
    0 < tauParam A b ε x :=
  (tauParam_spec hε hC2 hC3 hx).1

/-- Defining normalization equation `τ * ‖(A Aᵀ + ε τ I)⁻¹ (A x - b)‖ = 1` for
`τ = tauParam A b ε x`. -/
theorem tauParam_mul_norm_eq_one {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hx : ε < ‖A.toEuclideanLin x - b‖) :
    tauParam A b ε x *
      ‖(gramShiftMat A ε (tauParam A b ε x))⁻¹.toEuclideanLin
        (A.toEuclideanLin x - b)‖ = 1 :=
  (tauParam_spec hε hC2 hC3 hx).2

/-- Upper bound `tauParam A b ε x ≤ ‖A‖^2 / (‖A x - b‖ - ε)` from Lemma A.1. -/
theorem tauParam_le_opNorm_sq_div {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hx : ε < ‖A.toEuclideanLin x - b‖) :
    tauParam A b ε x ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ ^ 2 / (‖A.toEuclideanLin x - b‖ - ε) := by
  let D := Matrix.canonicalFullSVD A
  have hD : D.IsFullSVD A := Matrix.isFullSVD_canonicalFullSVD A
  exact tau_le_opNorm_sq_div_of_tauPhi_eq_one D hD hε hC2 hC3 hx
    (tauParam_pos hε hC2 hC3 hx)
    ((mul_norm_inv_gramShiftMat_eq_one_iff D hD hε hC2 (tauParam_pos hε hC2 hC3 hx) _).1
      (tauParam_mul_norm_eq_one hε hC2 hC3 hx))

/-- Identification of the Euclidean operator norm of `A` with the leading singular value of
`Matrix.canonicalThinSVD A`. -/
theorem norm_toEuclideanLin_eq_canonicalThinSVD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hmin : 0 < min m n) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ = (Matrix.canonicalThinSVD A).s ⟨0, hmin⟩ :=
  ((Matrix.isOrderedThinSVD_canonicalThinSVD A).singularValues_zero_eq_l2_opNorm hmin).symm

/-- Upper bound `tauParam A b ε x ≤ σ_max(A)^2 / (‖A x - b‖ - ε)` expressed in terms of
`Matrix.canonicalThinSVD A`. -/
theorem tauParam_le_canonicalThinSVD_sq_div {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hx : ε < ‖A.toEuclideanLin x - b‖) (hmin : 0 < min m n) :
    tauParam A b ε x ≤
      (Matrix.canonicalThinSVD A).s ⟨0, hmin⟩ ^ 2 / (‖A.toEuclideanLin x - b‖ - ε) := by
  rw [← norm_toEuclideanLin_eq_canonicalThinSVD A hmin]
  exact tauParam_le_opNorm_sq_div hε hC2 hC3 hx

/-- Uniqueness characterization of `tauParam A b ε x`. -/
theorem tauParam_unique {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hx : ε < ‖A.toEuclideanLin x - b‖) {τ : ℝ} (hτ : 0 < τ)
    (heq : τ * ‖(gramShiftMat A ε τ)⁻¹.toEuclideanLin (A.toEuclideanLin x - b)‖ = 1) :
    τ = tauParam A b ε x :=
  (existsUnique_tau_spec hε hC2 hC3 hx).unique ⟨hτ, heq⟩
    ⟨tauParam_pos hε hC2 hC3 hx, tauParam_mul_norm_eq_one hε hC2 hC3 hx⟩

end TauExistence

/-! ### Proposition 1: Closed-Form Projection onto the Constraint Set -/

section ProjectionFormula

/-- When `x` is already feasible (`‖A x - b‖ ≤ ε`), `projConstraint A b ε x = x`. -/
theorem projConstraint_eq_of_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hx : ‖A.toEuclideanLin x - b‖ ≤ ε) :
    projConstraint A b ε x = x := by
  have hxC : x ∈ constraintSet A b ε := mem_constraintSet_iff.2 hx
  symm
  rw [eq_projConstraint_iff_inner_nonpos A b ε ⟨x, hxC⟩ x x]
  refine ⟨hxC, fun z _ ↦ ?_⟩
  rw [sub_self, inner_zero_right]

/-- When `x` is infeasible (`ε < ‖A x - b‖`) under `0 ≤ ε`, `(C2)`, and `(C3)`,
`projConstraint A b ε x = x - Aᵀ (A Aᵀ + ε τ_x I)⁻¹ (A x - b)`. -/
theorem projConstraint_eq_of_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε)
    (hx : ε < ‖A.toEuclideanLin x - b‖) :
    projConstraint A b ε x =
      x - Aᵀ.toEuclideanLin
        ((gramShiftMat A ε (tauParam A b ε x))⁻¹.toEuclideanLin
          (A.toEuclideanLin x - b)) := by
  set τ := tauParam A b ε x
  have hτ : 0 < τ := tauParam_pos hε hC2 hC3 hx
  have hτ_norm : τ * ‖(gramShiftMat A ε τ)⁻¹.toEuclideanLin (A.toEuclideanLin x - b)‖ = 1 :=
    tauParam_mul_norm_eq_one hε hC2 hC3 hx
  set y := (gramShiftMat A ε τ)⁻¹.toEuclideanLin (A.toEuclideanLin x - b)
  set u := x - Aᵀ.toEuclideanLin y
  have hunit : IsUnit (gramShiftMat A ε τ) := isUnit_gramShiftMat hε hC2 hτ
  have hdet : IsUnit (gramShiftMat A ε τ).det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hgram_y : (gramShiftMat A ε τ).toEuclideanLin y = A.toEuclideanLin x - b := by
    dsimp [y]
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hres_u : A.toEuclideanLin u - b = (ε * τ) • y := by
    have hsplit : (gramShiftMat A ε τ).toEuclideanLin y =
        A.toEuclideanLin (Aᵀ.toEuclideanLin y) + (ε * τ) • y := by
      rw [gramShiftMat_def]
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hAu : A.toEuclideanLin u =
        A.toEuclideanLin x - A.toEuclideanLin (Aᵀ.toEuclideanLin y) := map_sub _ _ _
    rw [hAu]
    calc A.toEuclideanLin x - A.toEuclideanLin (Aᵀ.toEuclideanLin y) - b
        = (A.toEuclideanLin x - b) - A.toEuclideanLin (Aᵀ.toEuclideanLin y) := by abel
      _ = (ε * τ) • y := by rw [← hgram_y, hsplit]; abel
  have huC : u ∈ constraintSet A b ε := by
    rw [mem_constraintSet_iff, hres_u, norm_smul, Real.norm_of_nonneg (mul_nonneg hε hτ.le),
      mul_assoc, hτ_norm, mul_one]
  symm
  rw [eq_projConstraint_iff_inner_nonpos A b ε (nonempty_constraintSet_of_condC3 hε hC3) x u]
  refine ⟨huC, fun z hzC ↦ ?_⟩
  rw [mem_constraintSet_iff] at hzC
  have hxu : x - u = Aᵀ.toEuclideanLin y := sub_sub_cancel x _
  have hAzu : A.toEuclideanLin (z - u) = (A.toEuclideanLin z - b) - (ε * τ) • y := by
    rw [map_sub, show A.toEuclideanLin z - A.toEuclideanLin u =
      (A.toEuclideanLin z - b) - (A.toEuclideanLin u - b) by abel, hres_u]
  have hinner : ⟪z - u, x - u⟫_ℝ = ⟪A.toEuclideanLin z - b, y⟫_ℝ - ε * ‖y‖ := by
    rw [hxu, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hAzu,
      inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, sq,
      show ε * τ * (‖y‖ * ‖y‖) = ε * (τ * ‖y‖) * ‖y‖ by ring, hτ_norm, mul_one]
  rw [hinner]
  have hcs : ⟪A.toEuclideanLin z - b, y⟫_ℝ ≤ ‖A.toEuclideanLin z - b‖ * ‖y‖ :=
    real_inner_le_norm _ _
  have hle : ‖A.toEuclideanLin z - b‖ * ‖y‖ ≤ ε * ‖y‖ :=
    mul_le_mul_of_nonneg_right hzC (norm_nonneg y)
  linarith

/-- **Proposition 1** (`prop: projection`): closed-form formula for the projection onto
`constraintSet A b ε` under `0 ≤ ε`, `(C2)`, and `(C3)`. -/
theorem projConstraint_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hε : 0 ≤ ε) (hC2 : CondC2 A ε) (hC3 : CondC3 A b ε) :
    projConstraint A b ε x =
      if ‖A.toEuclideanLin x - b‖ ≤ ε then x
      else x - Aᵀ.toEuclideanLin
        ((gramShiftMat A ε (tauParam A b ε x))⁻¹.toEuclideanLin
          (A.toEuclideanLin x - b)) := by
  split_ifs with hx
  · exact projConstraint_eq_of_le A b ε x hx
  · exact projConstraint_eq_of_lt hε hC2 hC3 (lt_of_not_ge hx)

end ProjectionFormula

/-! ### Appendix A Errata Counterexamples and Intended-Domain Non-Vacuity Witness -/

section ErrataAndWitnesses

/-- Counterexample showing that omitting `- b` inside the norm in the Appendix A statement of
Lemma A.1 leaves `τ * ‖(A Aᵀ + ε τ I)⁻¹ (A x)‖ = 1` with no solution `τ : ℝ` even when
`(C2)`, `(C3)`, and `ε < ‖A x - b‖` hold. -/
theorem exists_counterexample_lemma_tau_missing_sub_b :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1)) (ε : ℝ)
      (x : EuclideanSpace ℝ (Fin 1)),
      0 ≤ ε ∧ CondC2 A ε ∧ CondC3 A b ε ∧ ε < ‖A.toEuclideanLin x - b‖ ∧
        ¬ ∃ τ : ℝ, τ * ‖(gramShiftMat A ε τ)⁻¹.toEuclideanLin (A.toEuclideanLin x)‖ = 1 := by
  refine ⟨1, EuclideanSpace.single 0 (2 : ℝ), 0, 0, le_rfl, Or.inl (by simp),
    ⟨EuclideanSpace.single 0 (2 : ℝ), fun _ ↦ by ext i; simp [Matrix.toEuclideanLin],
      fun h ↦ absurd h (lt_irrefl 0)⟩, ?_, fun ⟨τ, hτ⟩ ↦ by simp at hτ⟩
  rw [map_zero, zero_sub, norm_neg, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]
  norm_num

/-- Explicit numerical witness confirming that the inequality in Step 4 of the Appendix A proof
of Lemma A.1 is reversed (`2 σ^2 τ / (σ^2 + ε τ)^3 < 2 σ^2 / (ε^3 τ^2)` at `σ = ε = τ = 1`). -/
theorem exists_counterexample_lemma_tau_step4_ineq :
    ∃ σ ε τ : ℝ, 0 < σ ∧ 0 < ε ∧ 0 < τ ∧
      2 * σ ^ 2 * τ / (σ ^ 2 + ε * τ) ^ 3 < 2 * σ ^ 2 / (ε ^ 3 * τ ^ 2) :=
  ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num⟩

/-- Concrete non-degenerate `Fin 2 × Fin 3` underdetermined linear system (`m = 2, n = 3`) with
`0 < ε` and infeasible `x` (`ε < ‖A x - b‖`), verifying joint satisfiability of `(C1)`--`(C5)`
and explicitly computing `projConstraint A b ε x`. -/
theorem exists_nontrivial_projection_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → EReal) (A : Matrix (Fin 2) (Fin 3) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      A.rank = 2 ∧ 0 < ε ∧ ε < ‖A.toEuclideanLin x - b‖ ∧
        CondC1 f ∧ CondC2 A ε ∧ CondC3 A b ε ∧ CondC4 f A b ε ∧ CondC5 f A b ε ∧
        projConstraint A b ε x = WithLp.toLp 2 ![2, 0, 2] := by
  let f : EuclideanSpace ℝ (Fin 3) → EReal := VariationalAnalysis.halfNormSq
  let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ε : ℝ := 1
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 0, 2]
  have hAx_sub : A.toEuclideanLin x - b = WithLp.toLp 2 ![3, 0] := by
    ext i; fin_cases i <;> simp [A, x, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; norm_num
  have hnorm_Ax : ‖A.toEuclideanLin x - b‖ = 3 := by
    have hsq : ‖A.toEuclideanLin x - b‖ ^ 2 = 3 ^ 2 := by
      rw [hAx_sub, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (A.toEuclideanLin x - b)]
  have hrank : A.rank = 2 := by
    rw [← surjective_toEuclideanLin_iff_rank_eq]
    intro w
    exact ⟨WithLp.toLp 2 ![w 0, w 1, 0], by
      ext i; fin_cases i <;> simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩
  have hC1 : CondC1 f := by
    refine ⟨Continuous.lowerSemicontinuous <|
      continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2)),
      convex_iff_forall_pos.2 ?_, ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩⟩
    rintro ⟨u, ru⟩ hu ⟨v, rv⟩ hv a b₀ ha hb₀ hab
    simp only [Set.mem_ofPred_eq, f, VariationalAnalysis.halfNormSq_apply] at hu hv ⊢
    norm_cast at hu hv ⊢
    change 2⁻¹ * ‖a • u + b₀ • v‖ ^ 2 ≤ a * ru + b₀ * rv
    have htri : ‖a • u + b₀ • v‖ ≤ a * ‖u‖ + b₀ * ‖v‖ := (norm_add_le _ _).trans_eq <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb₀.le]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hdiff : a * ‖u‖ ^ 2 + b₀ * ‖v‖ ^ 2 - (a * ‖u‖ + b₀ * ‖v‖) ^ 2 =
        a * b₀ * (‖u‖ - ‖v‖) ^ 2 := by
      linear_combination (a * ‖u‖ ^ 2 + b₀ * ‖v‖ ^ 2) * hab.symm
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), mul_nonneg ha.le hb₀.le]
  have hy_eq : A.toEuclideanLin (WithLp.toLp 2 ![1, 0, 0]) - b = 0 := by
    ext i; fin_cases i <;> simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hC3 : CondC3 A b ε := ⟨WithLp.toLp 2 ![1, 0, 0], fun h ↦ absurd h one_ne_zero,
    fun _ ↦ by rw [hy_eq, norm_zero]; exact zero_lt_one⟩
  have hC5 : CondC5 f A b ε := by
    have hdom : {z : EuclideanSpace ℝ (Fin 3) | f z ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
    refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_, fun h ↦ absurd h one_ne_zero,
      fun _ ↦ by rw [hy_eq, norm_zero]; exact zero_lt_one⟩
    rw [hdom, TauCeti.intrinsicInterior_univ]; exact Set.mem_univ _
  have hproj : projConstraint A b ε x = WithLp.toLp 2 ![2, 0, 2] := by
    set u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 2]
    have huC : u ∈ constraintSet A b ε := by
      have hAu_sub : A.toEuclideanLin u - b = WithLp.toLp 2 ![1, 0] := by
        ext i; fin_cases i <;> simp [A, u, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply]; norm_num
      have hsq : ‖A.toEuclideanLin u - b‖ ^ 2 = 1 ^ 2 := by
        rw [hAu_sub, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
      exact mem_constraintSet_iff.2 (by nlinarith [norm_nonneg (A.toEuclideanLin u - b)])
    symm
    rw [eq_projConstraint_iff_inner_nonpos A b ε ⟨u, huC⟩ x u]
    refine ⟨huC, fun z hzC ↦ ?_⟩
    have hAz_sq : ‖A.toEuclideanLin z - b‖ ^ 2 ≤ 1 := by
      simpa [ε] using pow_le_pow_left₀ (norm_nonneg _) (mem_constraintSet_iff.1 hzC) 2
    have hz0_sq : (z 0 - 1) ^ 2 + z 1 ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hAz_sq
      have h0 : (A.toEuclideanLin z - b) 0 = z 0 - 1 := by
        simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
      have h1 : (A.toEuclideanLin z - b) 1 = z 1 := by
        simp [A, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
      simpa [h0, h1, Real.norm_eq_abs, sq_abs] using hAz_sq
    have hz0_le : z 0 ≤ 2 := by nlinarith [sq_nonneg (z 1)]
    have hinner : ⟪z - u, x - u⟫_ℝ = 2 * (z 0 - 2) := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply, x, u,
        RCLike.inner_apply, conj_trivial]; norm_num
    linarith
  exact ⟨f, A, b, ε, x, hrank, zero_lt_one, by rw [hnorm_Ax]; norm_num,
    hC1, Or.inr zero_lt_one, hC3, Or.inl VariationalAnalysis.isCoercive_halfNormSq, hC5, hproj⟩

end ErrataAndWitnesses

end Papers.arxiv_2407_16998
