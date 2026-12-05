module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Giovanni Bruccola,
   Jean-Christophe Pesquet, Krzysztof Rutkowski, "Outer Approximation Scheme for Weakly Convex
   Constrained Optimization Problems", arXiv:2409.14895, https://arxiv.org/abs/2409.14895v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14895.HiddenConvexity
public import PaperLib.Optimization.Conic.SymmFrobenius
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Topology.Order.IntermediateValue

/-!
# Hidden Convexity: Lagrangian Dual, Shor SDP, and Sphere-Polyhedron Feasibility

Formalization of the Lagrangian dual and repaired dual SDP block matrix equivalence, the Shor
SDP relaxation, strong duality under Slater's condition, hidden convexity under the dimension
condition, and the sphere-polyhedron feasibility reformulation (Parts 3–4 of Section 7).

## Main declarations

* `Papers.arxiv_2409_14895.sqcqpLagrangian`, `Papers.arxiv_2409_14895.lagrangianDualFeasible`,
  `Papers.arxiv_2409_14895.lagrangianDualVal`, `Papers.arxiv_2409_14895.dualSdpMatrix`,
  `Papers.arxiv_2409_14895.dualSdpMatrix_posSemidef_iff`,
  `Papers.arxiv_2409_14895.counterexample_lagrangian_dual_eq_factor_half`: Lagrangian dual,
  repaired dual SDP block matrix equivalence, and counterexample to the unhalved off-diagonal.
* `Papers.arxiv_2409_14895.shorSdpObj`, `Papers.arxiv_2409_14895.shorSdpFeasible`,
  `Papers.arxiv_2409_14895.shorSdpOptVal`, `Papers.arxiv_2409_14895.shorSdpSolutionSet`,
  `Papers.arxiv_2409_14895.lagrangianDualVal_eq_shorSdpOptVal_of_slater`,
  `Papers.arxiv_2409_14895.hidden_convexity_of_dimCond`,
  `Papers.arxiv_2409_14895.witness_hidden_convexity_nondegenerate`: Shor SDP relaxation, strong
  duality, hidden convexity under the dimension condition, and a non-degenerate witness.
* `Papers.arxiv_2409_14895.sphereAt`, `Papers.arxiv_2409_14895.IsRedundantAtLevel`,
  `Papers.arxiv_2409_14895.polyhedronAt`,
  `Papers.arxiv_2409_14895.mem_sqcqpSolutionSet_zero_iff_mem_sphere_inter_polyhedron`,
  `Papers.arxiv_2409_14895.counterexample_lem_from_out_to_feas_sign`,
  `Papers.arxiv_2409_14895.ne_sqcqpOptVal_of_sphere_inter_polyhedron_eq_empty`,
  `Papers.arxiv_2409_14895.exists_mem_sphere_inter_convex_of_le_of_ge`,
  `Papers.arxiv_2409_14895.witness_isRedundantAtLevel_nondegenerate`: repaired
  sphere-polyhedron feasibility equivalence, sign counterexample, contrapositive criterion,
  convex segment intersection with a sphere, and a non-degenerate redundancy witness.

## Source correspondence

Formalizes the second half of Section 7 of `CopyWeakConv.tex`
(`arXiv:2409.14895v1`):
* Equations , , ,
  , , .
* Lemma  (`CopyWeakConv.tex:1673-1707`).
* Remark  and segment intersection (`CopyWeakConv.tex:1709-1725`).

## Formalization notes

See `Papers/arxiv_2409_14895/README.md` (`## Formalization Notes`) for two source discrepancies
formalized with counterexamples and repairs in this module:
1. Equation  omits the factor `1/2` on `b_i` in the off-diagonal
   blocks (`counterexample_lagrangian_dual_eq_factor_half`).
2. Lemma  writes `+ c_{i,k}` instead of `- c_{i,k}` in the
   polyhedron definition (`counterexample_lem_from_out_to_feas_sign`).
-/

public section

noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_14895

/-! ### Part 3: Lagrangian Dual, Dual SDP Matrix, Shor SDP & Hidden Convexity -/

section LagrangianDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- Classical Lagrangian `L(x, γ) = ‖x - z‖^2 + ∑ i, γ i * q_i(x)`. -/
def sqcqpLagrangian [Fintype ι] (z : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ)
    (x : E) (γ : ι → ℝ) : ℝ :=
  ‖x - z‖ ^ 2 + ∑ i, γ i * sqcqpConstr a b c i x

/-- Definitional formula for `sqcqpLagrangian`. -/
theorem sqcqpLagrangian_def [Fintype ι] (z : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) :
    sqcqpLagrangian z a b c = fun x γ ↦ ‖x - z‖ ^ 2 + ∑ i, γ i * sqcqpConstr a b c i x := by rfl

/-- Evaluation of `sqcqpLagrangian`. -/
@[simp]
theorem sqcqpLagrangian_apply [Fintype ι] (z : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ)
    (x : E) (γ : ι → ℝ) :
    sqcqpLagrangian z a b c x γ = ‖x - z‖ ^ 2 + ∑ i, γ i * sqcqpConstr a b c i x := by rfl

/-- Epigraph feasible set `{(t, γ) | γ ≥ 0 ∧ ∀ x, t ≤ L(x, γ)}` of the Lagrangian dual. -/
def lagrangianDualFeasible [Fintype ι] (z : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) :
    Set (ℝ × (ι → ℝ)) :=
  {p | (∀ i, 0 ≤ p.2 i) ∧ ∀ x, p.1 ≤ sqcqpLagrangian z a b c x p.2}

/-- Definitional formula for `lagrangianDualFeasible`. -/
theorem lagrangianDualFeasible_def [Fintype ι] (z : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) :
    lagrangianDualFeasible z a b c =
      {p | (∀ i, 0 ≤ p.2 i) ∧ ∀ x, p.1 ≤ sqcqpLagrangian z a b c x p.2} := by rfl

/-- Membership characterization for `lagrangianDualFeasible`. -/
@[simp]
theorem mem_lagrangianDualFeasible_iff [Fintype ι] {z : E} {a : ι → ℝ} {b : ι → E} {c : ι → ℝ}
    {p : ℝ × (ι → ℝ)} :
    p ∈ lagrangianDualFeasible z a b c ↔
      (∀ i, 0 ≤ p.2 i) ∧ ∀ x, p.1 ≤ sqcqpLagrangian z a b c x p.2 := Iff.rfl

/-- `(0, 0)` is always dual feasible since `‖x - z‖^2 ≥ 0`. -/
theorem zero_mem_lagrangianDualFeasible [Fintype ι] (z : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) :
    ((0 : ℝ), (0 : ι → ℝ)) ∈ lagrangianDualFeasible z a b c := by
  refine ⟨fun _ ↦ le_rfl, fun x ↦ ?_⟩
  simp [sqcqpLagrangian_apply]

/-- Optimal value `Opt(LD)` of the Lagrangian dual. -/
def lagrangianDualVal [Fintype ι] (z : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) : ℝ :=
  sSup (Prod.fst '' lagrangianDualFeasible z a b c)

/-- Definitional formula for `lagrangianDualVal`. -/
theorem lagrangianDualVal_def [Fintype ι] (z : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) :
    lagrangianDualVal z a b c = sSup (Prod.fst '' lagrangianDualFeasible z a b c) := by rfl

end LagrangianDual

section DualSDPAndShor

variable {n : ℕ} {ι : Type*}

/-- Repaired dual SDP block matrix with the factor `1 / 2` on the
off-diagonal linear terms `b i`. -/
def dualSdpMatrix [Fintype ι] (z : EuclideanSpace ℝ (Fin n)) (a : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) (t : ℝ) (γ : ι → ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    ((1 - ∑ i, γ i * a i) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (Matrix.of fun j _ ↦ -z.ofLp j + ∑ i, γ i * ((1 / 2 : ℝ) * (b i).ofLp j))
    (Matrix.of fun _ j ↦ -z.ofLp j + ∑ i, γ i * ((1 / 2 : ℝ) * (b i).ofLp j))
    (Matrix.of fun _ _ ↦ ‖z‖ ^ 2 - t + ∑ i, γ i * c i)

/-- Definitional formula for `dualSdpMatrix`. -/
theorem dualSdpMatrix_def [Fintype ι] (z : EuclideanSpace ℝ (Fin n)) (a : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) (t : ℝ) (γ : ι → ℝ) :
    dualSdpMatrix z a b c t γ =
      Matrix.fromBlocks
        ((1 - ∑ i, γ i * a i) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (Matrix.of fun j _ ↦ -z.ofLp j + ∑ i, γ i * ((1 / 2 : ℝ) * (b i).ofLp j))
        (Matrix.of fun _ j ↦ -z.ofLp j + ∑ i, γ i * ((1 / 2 : ℝ) * (b i).ofLp j))
        (Matrix.of fun _ _ ↦ ‖z‖ ^ 2 - t + ∑ i, γ i * c i) := by rfl

private lemma dualSdpMatrix_isHermitian [Fintype ι] (z : EuclideanSpace ℝ (Fin n)) (a : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) (t : ℝ) (γ : ι → ℝ) :
    (dualSdpMatrix z a b c t γ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, dualSdpMatrix_def]
  ext p q
  cases p <;> cases q <;> simp [Matrix.one_apply, eq_comm]

private lemma euclidean_inner_eq_sum (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = ∑ j : Fin n, u.ofLp j * v.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  congr 1; ext j; ring

private lemma sumElim_dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ v₁ : α → ℝ) (u₂ v₂ : β → ℝ) :
    dotProduct (Sum.elim u₁ u₂) (Sum.elim v₁ v₂) = dotProduct u₁ v₁ + dotProduct u₂ v₂ := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private lemma dualSdpMatrix_quad_form [Fintype ι] (z : EuclideanSpace ℝ (Fin n)) (a : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) (t : ℝ) (γ : ι → ℝ)
    (v : Fin n ⊕ Unit → ℝ) :
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ v (.inl j))
    let s : ℝ := v (.inr ())
    dotProduct v (Matrix.mulVec (dualSdpMatrix z a b c t γ) v) =
      (1 - ∑ i, γ i * a i) * ‖x‖ ^ 2 +
      s * (-2 * ⟪z, x⟫ + ∑ i, γ i * ⟪b i, x⟫) +
      s ^ 2 * (‖z‖ ^ 2 - t + ∑ i, γ i * c i) := by
  intro x s
  have hv : v = Sum.elim x.ofLp (fun _ : Unit ↦ s) := by
    ext p
    cases p with
    | inl j => rfl
    | inr u => cases u; rfl
  rw [hv, dualSdpMatrix_def, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_unique]
  have hnorm : ∑ j : Fin n, x.ofLp j * x.ofLp j = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; ext j; rw [Real.norm_eq_abs, sq_abs, sq]
  have hoff : ∑ j : Fin n,
      x.ofLp j * ((-z.ofLp j + ∑ i, γ i * ((1 / 2 : ℝ) * (b i).ofLp j)) * s) =
      s * (-⟪z, x⟫ + (1 / 2 : ℝ) * ∑ i, γ i * ⟪b i, x⟫) := by
    rw [euclidean_inner_eq_sum z x]
    simp_rw [euclidean_inner_eq_sum _ x]
    have hswap : ∑ j : Fin n, x.ofLp j * ∑ i, γ i * ((1 / 2 : ℝ) * (b i).ofLp j) =
        (1 / 2 : ℝ) * ∑ i, γ i * ∑ j : Fin n, (b i).ofLp j * x.ofLp j := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1; ext i; congr 1; ext j; ring
    have hexp : ∑ j : Fin n,
        x.ofLp j * ((-z.ofLp j + ∑ i, γ i * ((1 / 2 : ℝ) * (b i).ofLp j)) * s) =
        s * (-(∑ j : Fin n, z.ofLp j * x.ofLp j) +
          ∑ j : Fin n, x.ofLp j * ∑ i, γ i * ((1 / 2 : ℝ) * (b i).ofLp j)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp, hswap]
  have hoff2 : s * ∑ j : Fin n,
      (-z.ofLp j + ∑ i, γ i * ((1 / 2 : ℝ) * (b i).ofLp j)) * x.ofLp j =
      s * (-⟪z, x⟫ + (1 / 2 : ℝ) * ∑ i, γ i * ⟪b i, x⟫) := by
    rw [← hoff, Finset.mul_sum]
    congr 1; ext j; ring
  rw [hnorm, hoff, hoff2]; ring

private lemma quad_bdd_below_imp_leading_nonneg {A B C : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r ^ 2 * A + r * B + C) : 0 ≤ A := by
  by_contra hlt; push Not at hlt
  let r : ℝ := (|B| + |C| + 1) / (-A) + 1
  have hr_gt_one : 1 < r := by
    have : 0 < (|B| + |C| + 1) / (-A) := div_pos (by positivity) (by linarith)
    dsimp only [r]; linarith
  have hr_pos : 0 < r := by linarith
  have h1 : |B| + |C| + 1 < (-A) * r := by
    have := (div_lt_iff₀ (by linarith : 0 < -A)).mp (by dsimp only [r]; linarith :
      (|B| + |C| + 1) / (-A) < r)
    linarith
  have h2 : |B| * r + |C| * r + r < -(r ^ 2 * A) := by
    have := mul_lt_mul_of_pos_right h1 hr_pos; nlinarith
  have hB : r * B ≤ |B| * r := by nlinarith [le_abs_self B]
  have hC : C ≤ |C| * r := by
    linarith [le_abs_self C, le_mul_of_one_le_right (abs_nonneg C) hr_gt_one.le]
  linarith [h r]

private lemma sum_mul_inner_smul [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ : ι → ℝ) (b : ι → E) (r : ℝ) (x : E) :
    ∑ i, γ i * ⟪b i, r • x⟫ = r * ∑ i, γ i * ⟪b i, x⟫ := by
  simp_rw [real_inner_smul_right, Finset.mul_sum]; congr 1; ext i; ring

private lemma sum_mul_quad_split [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (γ a c : ι → ℝ) (b : ι → E) (t : ℝ) (x : E) :
    ∑ i, γ i * (-a i * t + ⟪b i, x⟫ + c i) =
      -(∑ i, γ i * a i) * t + (∑ i, γ i * ⟪b i, x⟫) + ∑ i, γ i * c i := by
  simp_rw [mul_add, Finset.sum_add_distrib]; congr 2
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sqcqpLagrangian_expand [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : E) (a : ι → ℝ) (b : ι → E) (c : ι → ℝ)
    (x : E) (γ : ι → ℝ) :
    sqcqpLagrangian z a b c x γ =
      (1 - ∑ i, γ i * a i) * ‖x‖ ^ 2 + (-2 * ⟪z, x⟫ + ∑ i, γ i * ⟪b i, x⟫) +
      (‖z‖ ^ 2 + ∑ i, γ i * c i) := by
  rw [sqcqpLagrangian_apply, norm_sub_sq_real, real_inner_comm x z]
  simp only [sqcqpConstr_apply]
  rw [sum_mul_quad_split]; ring

/-- Repaired SDP equivalence: the repaired dual block matrix
`dualSdpMatrix z a b c t γ` is positive semidefinite if and only if `t ≤ L(x, γ)` for all `x`. -/
theorem dualSdpMatrix_posSemidef_iff [Fintype ι] (z : EuclideanSpace ℝ (Fin n)) (a : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) (t : ℝ) (γ : ι → ℝ) :
    (dualSdpMatrix z a b c t γ).PosSemidef ↔
      ∀ x : EuclideanSpace ℝ (Fin n), t ≤ sqcqpLagrangian z a b c x γ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpsd⟩ x
    have hv := hpsd (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)))
    have hq := dualSdpMatrix_quad_form z a b c t γ (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ)))
    dsimp only at hq
    have hx_eq : WithLp.toLp 2 (fun j ↦ (Sum.elim x.ofLp (fun _ : Unit ↦ (1 : ℝ))) (.inl j)) = x :=
      rfl
    rw [hx_eq] at hq
    simp only [star_trivial, Sum.elim_inr, one_mul, one_pow] at hv hq
    rw [hq] at hv; rw [sqcqpLagrangian_expand]; linarith
  · intro hlag
    refine ⟨dualSdpMatrix_isHermitian z a b c t γ, fun v ↦ ?_⟩
    simp only [star_trivial]; rw [dualSdpMatrix_quad_form]
    set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ v (.inl j))
    set s : ℝ := v (.inr ())
    by_cases hs : s = 0
    · rw [hs]
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      refine quad_bdd_below_imp_leading_nonneg (B := -2 * ⟪z, x⟫ + ∑ i, γ i * ⟪b i, x⟫)
        (C := ‖z‖ ^ 2 - t + ∑ i, γ i * c i) fun r ↦ ?_
      have hr := hlag (r • x)
      rw [sqcqpLagrangian_expand, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, sum_mul_inner_smul] at hr
      linarith
    · have hy := hlag (s⁻¹ • x)
      rw [sqcqpLagrangian_expand, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, sum_mul_inner_smul] at hy
      have hmul : 0 ≤ s ^ 2 * ((1 - ∑ i, γ i * a i) * ((s⁻¹) ^ 2 * ‖x‖ ^ 2) +
          (-2 * (s⁻¹ * ⟪z, x⟫) + s⁻¹ * ∑ i, γ i * ⟪b i, x⟫) +
          (‖z‖ ^ 2 + ∑ i, γ i * c i) - t) :=
        mul_nonneg (sq_nonneg s) (by linarith)
      have hcalc : s ^ 2 * ((1 - ∑ i, γ i * a i) * ((s⁻¹) ^ 2 * ‖x‖ ^ 2) +
          (-2 * (s⁻¹ * ⟪z, x⟫) + s⁻¹ * ∑ i, γ i * ⟪b i, x⟫) +
          (‖z‖ ^ 2 + ∑ i, γ i * c i) - t) =
          (1 - ∑ i, γ i * a i) * ‖x‖ ^ 2 + s * (-2 * ⟪z, x⟫ + ∑ i, γ i * ⟪b i, x⟫) +
          s ^ 2 * (‖z‖ ^ 2 - t + ∑ i, γ i * c i) := by
        field_simp [hs]; ring
      linarith

/-- Counterexample to the unhalved off-diagonal block in : in
dimension `n = 1` with `z = 0`, `a = ![0]`, `b = ![2]`, `c = ![1]`, `γ = ![1]`, `t = 0`, we have
`L(x, γ) = (x + 1)^2 ≥ 0` and the repaired `dualSdpMatrix` is positive semidefinite, whereas the
unhalved matrix `[1, 2; 2, 1]` fails to be positive semidefinite. -/
theorem counterexample_lagrangian_dual_eq_factor_half :
    let z : EuclideanSpace ℝ (Fin 1) := 0
    let a : Fin 1 → ℝ := ![0]
    let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![2]]
    let c : Fin 1 → ℝ := ![1]
    let γ : Fin 1 → ℝ := ![1]
    let t : ℝ := 0
    let unhalvedMatrix : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℝ :=
      Matrix.fromBlocks
        ((1 - ∑ i, γ i * a i) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (Matrix.of fun j _ ↦ -z.ofLp j + ∑ i, γ i * (b i).ofLp j)
        (Matrix.of fun _ j ↦ -z.ofLp j + ∑ i, γ i * (b i).ofLp j)
        (Matrix.of fun _ _ ↦ ‖z‖ ^ 2 - t + ∑ i, γ i * c i)
    (∀ x : EuclideanSpace ℝ (Fin 1), t ≤ sqcqpLagrangian z a b c x γ) ∧
    (dualSdpMatrix z a b c t γ).PosSemidef ∧
    ¬ unhalvedMatrix.PosSemidef := by
  dsimp only
  have hlag : ∀ x : EuclideanSpace ℝ (Fin 1),
      (0 : ℝ) ≤ sqcqpLagrangian 0 ![0] ![WithLp.toLp 2 ![2]] ![1] x ![1] := by
    intro x
    rw [sqcqpLagrangian_expand]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero, sub_zero, one_mul,
      inner_zero_left, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      euclidean_inner_eq_sum, WithLp.ofLp_toLp, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0 + 1)]
  refine ⟨hlag, (dualSdpMatrix_posSemidef_iff _ _ _ _ _ _).mpr hlag, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  rintro ⟨_, hpsd⟩
  let v : Fin 1 ⊕ Unit → ℝ := Sum.elim ![1] (fun _ ↦ -1)
  have hv := hpsd v
  simp only [v, star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul,
    PiLp.zero_apply, norm_zero] at hv
  norm_num at hv

/-- Objective `tr(X) - 2 ⟪z, x⟫ + ‖z‖^2` of the Shor SDP relaxation. -/
def shorSdpObj (z : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  X.toMatrix.trace - 2 * ⟪z, x⟫ + ‖z‖ ^ 2

/-- Definitional formula for `shorSdpObj`. -/
theorem shorSdpObj_def (z : EuclideanSpace ℝ (Fin n)) :
    shorSdpObj z = fun X x ↦ X.toMatrix.trace - 2 * ⟪z, x⟫ + ‖z‖ ^ 2 := by rfl

/-- Evaluation of `shorSdpObj`. -/
@[simp]
theorem shorSdpObj_apply (z : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    shorSdpObj z X x = X.toMatrix.trace - 2 * ⟪z, x⟫ + ‖z‖ ^ 2 := by rfl

/-- Feasible set of the Shor SDP relaxation. -/
def shorSdpFeasible (a : ι → ℝ) (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) :
    Set (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | (∀ i, -a i * p.1.toMatrix.trace + ⟪b i, p.2⟫ + c i ≤ 0) ∧
    p.1 - Matrix.SymmFrobenius.outerSelf p.2 ∈ ProperCone.psdCone (Fin n)}

/-- Definitional formula for `shorSdpFeasible`. -/
theorem shorSdpFeasible_def (a : ι → ℝ) (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) :
    shorSdpFeasible a b c =
      {p | (∀ i, -a i * p.1.toMatrix.trace + ⟪b i, p.2⟫ + c i ≤ 0) ∧
        p.1 - Matrix.SymmFrobenius.outerSelf p.2 ∈ ProperCone.psdCone (Fin n)} := by rfl

/-- Membership characterization for `shorSdpFeasible`. -/
@[simp]
theorem mem_shorSdpFeasible_iff {a : ι → ℝ} {b : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ}
    {p : Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ shorSdpFeasible a b c ↔
      (∀ i, -a i * p.1.toMatrix.trace + ⟪b i, p.2⟫ + c i ≤ 0) ∧
        p.1 - Matrix.SymmFrobenius.outerSelf p.2 ∈ ProperCone.psdCone (Fin n) := Iff.rfl

/-- Optimal value `Opt(SDP)` of the Shor SDP relaxation. -/
def shorSdpOptVal (z : EuclideanSpace ℝ (Fin n)) (a : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) : ℝ :=
  sInf (Function.uncurry (shorSdpObj z) '' shorSdpFeasible a b c)

/-- Definitional formula for `shorSdpOptVal`. -/
theorem shorSdpOptVal_def (z : EuclideanSpace ℝ (Fin n)) (a : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) :
    shorSdpOptVal z a b c =
      sInf (Function.uncurry (shorSdpObj z) '' shorSdpFeasible a b c) := by rfl

/-- Global solution set of the Shor SDP relaxation. -/
def shorSdpSolutionSet (z : EuclideanSpace ℝ (Fin n)) (a : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) :
    Set (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p ∈ shorSdpFeasible a b c | IsMinOn (Function.uncurry (shorSdpObj z)) (shorSdpFeasible a b c) p}

/-- Definitional formula for `shorSdpSolutionSet`. -/
theorem shorSdpSolutionSet_def (z : EuclideanSpace ℝ (Fin n)) (a : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) :
    shorSdpSolutionSet z a b c =
      {p ∈ shorSdpFeasible a b c |
        IsMinOn (Function.uncurry (shorSdpObj z)) (shorSdpFeasible a b c) p} := by rfl

/-- Membership characterization for `shorSdpSolutionSet`. -/
@[simp]
theorem mem_shorSdpSolutionSet_iff {z : EuclideanSpace ℝ (Fin n)} {a : ι → ℝ}
    {b : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ}
    {p : Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)} :
    p ∈ shorSdpSolutionSet z a b c ↔
      p ∈ shorSdpFeasible a b c ∧
        IsMinOn (Function.uncurry (shorSdpObj z)) (shorSdpFeasible a b c) p := Iff.rfl

private lemma trace_toMatrix_outerSelf (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.SymmFrobenius.outerSelf x).toMatrix.trace = ‖x‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.norm_sq_eq]
  congr 1; ext j
  rw [Matrix.diag_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Real.norm_eq_abs, sq_abs,
    sq]

private lemma norm_sq_le_trace_of_sub_outerSelf_mem_psdCone
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (h : X - Matrix.SymmFrobenius.outerSelf x ∈ ProperCone.psdCone (Fin n)) :
    ‖x‖ ^ 2 ≤ X.toMatrix.trace := by
  have htr_nn : 0 ≤ (X - Matrix.SymmFrobenius.outerSelf x).toMatrix.trace := by
    rw [Matrix.trace]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hj := ProperCone.inner_nonneg_of_mem_psdCone
      (ProperCone.symmSingle_self_mem_psdCone j) h
    rwa [Matrix.SymmFrobenius.inner_symmSingle_self_left] at hj
  rw [map_sub, Matrix.trace_sub, trace_toMatrix_outerSelf] at htr_nn
  linarith

private lemma shorSdpObj_nonneg_of_sub_mem_psdCone (z : EuclideanSpace ℝ (Fin n))
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (h : X - Matrix.SymmFrobenius.outerSelf x ∈ ProperCone.psdCone (Fin n)) :
    0 ≤ shorSdpObj z X x := by
  have htr := norm_sq_le_trace_of_sub_outerSelf_mem_psdCone h
  have hsq : 0 ≤ ‖x - z‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm z x] at hsq
  rw [shorSdpObj_apply]
  linarith

private lemma bddBelow_shorSdpObj_image (z : EuclideanSpace ℝ (Fin n))
    (a : ι → ℝ) (b : ι → EuclideanSpace ℝ (Fin n)) (c : ι → ℝ) :
    BddBelow (Function.uncurry (shorSdpObj z) '' shorSdpFeasible a b c) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨⟨X, x⟩, hx, rfl⟩
  exact shorSdpObj_nonneg_of_sub_mem_psdCone z hx.2

/-- Lifting a feasible point `x` of the S-QCQP to `(x xᵀ, x)` produces a feasible point of the
Shor SDP relaxation. -/
theorem outerSelf_pair_mem_shorSdpFeasible {a : ι → ℝ} {b : ι → EuclideanSpace ℝ (Fin n)}
    {c : ι → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sqcqpFeasible a b c) :
    (Matrix.SymmFrobenius.outerSelf x, x) ∈ shorSdpFeasible a b c := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [trace_toMatrix_outerSelf]
    simpa only [sqcqpConstr_apply] using (mem_sqcqpFeasible_iff.mp hx) i
  · rw [sub_self]
    exact (ProperCone.psdCone (Fin n)).zero_mem

/-- The Shor SDP objective evaluated at `(x xᵀ, x)` equals `‖x - z‖^2`. -/
theorem shorSdpObj_outerSelf (z x : EuclideanSpace ℝ (Fin n)) :
    shorSdpObj z (Matrix.SymmFrobenius.outerSelf x) x = ‖x - z‖ ^ 2 := by
  rw [shorSdpObj_apply, trace_toMatrix_outerSelf, norm_sub_sq_real, real_inner_comm z x]

private lemma lagrangian_le_shorSdpObj [Fintype ι] {z : EuclideanSpace ℝ (Fin n)}
    {a : ι → ℝ} {b : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ}
    {t : ℝ} {γ : ι → ℝ} {p : Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hd : (t, γ) ∈ lagrangianDualFeasible z a b c) (hp : p ∈ shorSdpFeasible a b c) :
    t ≤ shorSdpObj z p.1 p.2 := by
  have hslack_nonneg : 0 ≤ (1 - ∑ i, γ i * a i) * (p.1.toMatrix.trace - ‖p.2‖ ^ 2) := by
    cases n with
    | zero =>
      have htr : p.1.toMatrix.trace = 0 := by simp [Matrix.trace]
      have hnorm : ‖p.2‖ ^ 2 = 0 := by simp [EuclideanSpace.norm_sq_eq]
      rw [htr, hnorm, sub_self, mul_zero]
    | succ m =>
      let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hlead : 0 ≤ 1 - ∑ i, γ i * a i := by
        refine quad_bdd_below_imp_leading_nonneg (B := -2 * ⟪z, e₀⟫ + ∑ i, γ i * ⟪b i, e₀⟫)
          (C := ‖z‖ ^ 2 - t + ∑ i, γ i * c i) fun r ↦ ?_
        have hr := hd.2 (r • e₀)
        rw [sqcqpLagrangian_expand, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right, sum_mul_inner_smul] at hr
        linarith
      exact mul_nonneg hlead (sub_nonneg.mpr (norm_sq_le_trace_of_sub_outerSelf_mem_psdCone hp.2))
  have hlag_p := hd.2 p.2
  have hconstr_nonpos : ∑ i, γ i * (-a i * p.1.toMatrix.trace + ⟪b i, p.2⟫ + c i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hd.1 i) (hp.1 i)
  have hident : shorSdpObj z p.1 p.2 +
      ∑ i, γ i * (-a i * p.1.toMatrix.trace + ⟪b i, p.2⟫ + c i) =
      (1 - ∑ i, γ i * a i) * (p.1.toMatrix.trace - ‖p.2‖ ^ 2) +
        sqcqpLagrangian z a b c p.2 γ := by
    rw [shorSdpObj_apply, sqcqpLagrangian_expand, sum_mul_quad_split]; ring
  linarith

/-- Weak duality between the Lagrangian dual and the Shor SDP relaxation:
`Opt(LD) ≤ Opt(SDP)`. -/
theorem lagrangianDualVal_le_shorSdpOptVal [Fintype ι] (z : EuclideanSpace ℝ (Fin n))
    {a : ι → ℝ} {b : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ}
    (hne : (shorSdpFeasible a b c).Nonempty) :
    lagrangianDualVal z a b c ≤ shorSdpOptVal z a b c := by
  rw [lagrangianDualVal_def, shorSdpOptVal_def]
  refine csSup_le ⟨0, (0, 0), zero_mem_lagrangianDualFeasible z a b c, rfl⟩ ?_
  rintro _ ⟨⟨t, γ⟩, hd, rfl⟩
  refine le_csInf (hne.image _) fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ lagrangian_le_shorSdpObj hd hp

/-- Weak relaxation inequality between the Shor SDP relaxation and the S-QCQP:
`Opt(SDP) ≤ Opt(OP_k)`. -/
theorem shorSdpOptVal_le_sqcqpOptVal (z : EuclideanSpace ℝ (Fin n))
    {a : ι → ℝ} {b : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ}
    (hne : (sqcqpFeasible a b c).Nonempty) :
    shorSdpOptVal z a b c ≤ sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c := by
  rw [sqcqpOptVal_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← norm_sub_sq_eq_sqcqpObj, ← shorSdpObj_outerSelf z x]
  exact csInf_le (bddBelow_shorSdpObj_image z a b c)
    ⟨(Matrix.SymmFrobenius.outerSelf x, x), outerSelf_pair_mem_shorSdpFeasible hx, rfl⟩

private lemma shor_cone_convex {X₁ X₂ : Matrix.SymmFrobenius (Fin n)}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {p q : ℝ}
    (h₁ : X₁ - Matrix.SymmFrobenius.outerSelf x₁ ∈ ProperCone.psdCone (Fin n))
    (h₂ : X₂ - Matrix.SymmFrobenius.outerSelf x₂ ∈ ProperCone.psdCone (Fin n))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    (p • X₁ + q • X₂) - Matrix.SymmFrobenius.outerSelf (p • x₁ + q • x₂) ∈
      ProperCone.psdCone (Fin n) := by
  have hident : (p • X₁ + q • X₂) - Matrix.SymmFrobenius.outerSelf (p • x₁ + q • x₂) =
      p • (X₁ - Matrix.SymmFrobenius.outerSelf x₁) +
      q • (X₂ - Matrix.SymmFrobenius.outerSelf x₂) +
      (p * q) • Matrix.SymmFrobenius.outerSelf (x₁ - x₂) := by
    apply Matrix.SymmFrobenius.ext; intro j k
    simp only [map_add, map_sub, map_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    have hp1 : p = 1 - q := by linarith
    rw [hp1]; ring
  rw [hident]
  let K := ProperCone.psdCone (Fin n)
  exact K.add_mem (K.add_mem (K.smul_mem h₁ hp) (K.smul_mem h₂ hq))
    (K.smul_mem (ProperCone.outerSelf_mem_psdCone (x₁ - x₂)) (mul_nonneg hp hq))

/-- Strong duality for the Shor SDP relaxation under Slater's condition:
if there exists `(X₀, x₀)` with `X₀ - x₀ x₀ᵀ ⪰ 0` strictly satisfying all affine constraints, then
`Opt(LD) = Opt(SDP)`. -/
theorem lagrangianDualVal_eq_shorSdpOptVal_of_slater [Fintype ι]
    (z : EuclideanSpace ℝ (Fin n)) {a : ι → ℝ} {b : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ}
    (hslater : ∃ p₀ : Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n),
      p₀.1 - Matrix.SymmFrobenius.outerSelf p₀.2 ∈ ProperCone.psdCone (Fin n) ∧
      ∀ i, -a i * p₀.1.toMatrix.trace + ⟪b i, p₀.2⟫ + c i < 0) :
    lagrangianDualVal z a b c = shorSdpOptVal z a b c := by
  classical
  obtain ⟨p₀, hp₀_psd, hp₀_lt⟩ := hslater
  have hp₀_feas : p₀ ∈ shorSdpFeasible a b c := ⟨fun i ↦ (hp₀_lt i).le, hp₀_psd⟩
  apply le_antisymm (lagrangianDualVal_le_shorSdpOptVal z ⟨p₀, hp₀_feas⟩)
  set vStar : ℝ := shorSdpOptVal z a b c
  let W : Set (WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :=
    {w | ∃ (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)),
      X - Matrix.SymmFrobenius.outerSelf x ∈ ProperCone.psdCone (Fin n) ∧
      shorSdpObj z X x - vStar < (WithLp.ofLp w).fst ∧
      ∀ i, -a i * X.toMatrix.trace + ⟪b i, x⟫ + c i ≤ (WithLp.ofLp w).snd.ofLp i}
  have hW_conv : Convex ℝ W := by
    rintro w₁ ⟨X₁, x₁, hpsd₁, hf₁, hc₁⟩ w₂ ⟨X₂, x₂, hpsd₂, hf₂, hc₂⟩ p q hp hq hpq
    refine ⟨p • X₁ + q • X₂, p • x₁ + q • x₂, shor_cone_convex hpsd₁ hpsd₂ hp hq hpq, ?_, ?_⟩
    · have hlhs : shorSdpObj z (p • X₁ + q • X₂) (p • x₁ + q • x₂) - vStar =
          p * (shorSdpObj z X₁ x₁ - vStar) + q * (shorSdpObj z X₂ x₂ - vStar) := by
        simp only [shorSdpObj_apply, map_add, map_smul, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, inner_add_right, real_inner_smul_right]
        have : ‖z‖ ^ 2 - vStar = p * (‖z‖ ^ 2 - vStar) + q * (‖z‖ ^ 2 - vStar) := by
          rw [← add_mul, hpq, one_mul]
        linarith
      rw [hlhs]
      change p * (shorSdpObj z X₁ x₁ - vStar) + q * (shorSdpObj z X₂ x₂ - vStar) <
        p * (WithLp.ofLp w₁).fst + q * (WithLp.ofLp w₂).fst
      rcases eq_or_lt_of_le hp with rfl | hp_pos
      · have hq1 : q = 1 := by linarith
        subst hq1; simpa using hf₂
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hf₁ hp_pos)
          (mul_le_mul_of_nonneg_left hf₂.le hq)
    · intro i
      have hlhs : -a i * (p • X₁ + q • X₂).toMatrix.trace + ⟪b i, p • x₁ + q • x₂⟫ + c i =
          p * (-a i * X₁.toMatrix.trace + ⟪b i, x₁⟫ + c i) +
            q * (-a i * X₂.toMatrix.trace + ⟪b i, x₂⟫ + c i) := by
        simp only [map_add, map_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
          inner_add_right, real_inner_smul_right]
        have : c i = p * c i + q * c i := by rw [← add_mul, hpq, one_mul]
        linarith
      rw [hlhs]
      exact add_le_add (mul_le_mul_of_nonneg_left (hc₁ i) hp)
        (mul_le_mul_of_nonneg_left (hc₂ i) hq)
  have hW_ne : W.Nonempty :=
    ⟨WithLp.toLp 2 (shorSdpObj z p₀.1 p₀.2 - vStar + 1, 0),
      p₀.1, p₀.2, hp₀_psd, by simp, fun i ↦ by simpa using (hp₀_lt i).le⟩
  have h0_not_mem : (0 : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) ∉ W := by
    rintro ⟨X, x, hpsd, hlt, hc⟩
    have hle : vStar ≤ shorSdpObj z X x :=
      csInf_le (bddBelow_shorSdpObj_image z a b c)
        ⟨(X, x), ⟨fun i ↦ by simpa using hc i, hpsd⟩, rfl⟩
    change shorSdpObj z X x - vStar < 0 at hlt; linarith
  have hslater_W : ∃ w ∈ W, ∀ i, (WithLp.ofLp w).snd.ofLp i < 0 :=
    ⟨WithLp.toLp 2 (shorSdpObj z p₀.1 p₀.2 - vStar + 1,
      WithLp.toLp 2 (fun i ↦ -a i * p₀.1.toMatrix.trace + ⟪b i, p₀.2⟫ + c i)),
      ⟨p₀.1, p₀.2, hp₀_psd, by simp, fun i ↦ by simp⟩,
      fun i ↦ by simpa using hp₀_lt i⟩
  obtain ⟨γ, hγ_nn, hsep⟩ := separating_cone_multipliers hW_conv hW_ne h0_not_mem
    (fun w ⟨X, x, hpsd, hlt, hc⟩ r hr ↦
      ⟨X, x, hpsd, by simpa using lt_add_of_lt_of_pos hlt hr, hc⟩)
    (fun w ⟨X, x, hpsd, hlt, hc⟩ j r hr ↦ by
      refine ⟨WithLp.toLp 2 ((WithLp.ofLp w).fst,
        WithLp.toLp 2 (fun i ↦ if i = j then (WithLp.ofLp w).snd.ofLp i + r
          else (WithLp.ofLp w).snd.ofLp i)),
        ⟨X, x, hpsd, hlt, fun i ↦ ?_⟩, rfl, by simp, fun i hi ↦ by simp [hi]⟩
      by_cases h : i = j
      · simp only [h, ↓reduceIte]; linarith [hc j]
      · simp only [h, ↓reduceIte]; exact hc i)
    hslater_W
  have hdual_feas : (vStar, γ) ∈ lagrangianDualFeasible z a b c := by
    refine ⟨hγ_nn, fun x ↦ ?_⟩
    by_contra hlt; push Not at hlt
    let ε : ℝ := (vStar - sqcqpLagrangian z a b c x γ) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    let w : WithLp 2 (ℝ × EuclideanSpace ℝ ι) :=
      WithLp.toLp 2 (‖x - z‖ ^ 2 - vStar + ε,
        WithLp.toLp 2 (fun i ↦ sqcqpConstr a b c i x))
    have hw : w ∈ W := by
      refine ⟨Matrix.SymmFrobenius.outerSelf x, x, ?_, ?_, fun i ↦ ?_⟩
      · rw [sub_self]; exact (ProperCone.psdCone (Fin n)).zero_mem
      · simp only [w, shorSdpObj_outerSelf]; linarith
      · simp only [w, trace_toMatrix_outerSelf, sqcqpConstr_apply, le_refl]
    have hnn := hsep w hw
    simp only [w] at hnn
    rw [sqcqpLagrangian_apply] at hlt
    dsimp only [ε] at hnn; rw [sqcqpLagrangian_apply] at hnn; linarith
  have hbdd : BddAbove (Prod.fst '' lagrangianDualFeasible z a b c) :=
    ⟨shorSdpObj z p₀.1 p₀.2, fun _ ⟨⟨_, _⟩, hd, heq⟩ ↦ heq ▸ lagrangian_le_shorSdpObj hd hp₀_feas⟩
  exact le_csSup hbdd ⟨(vStar, γ), hdual_feas, rfl⟩

/-- Strong duality `Opt(LD) = Opt(SDP)` holds automatically whenever `n ≥ 1` and all curvatures
`a i` are strictly positive. -/
theorem lagrangianDualVal_eq_shorSdpOptVal_of_pos_curvatures [Fintype ι] [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) {a : ι → ℝ} {b : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ}
    (ha : ∀ i, 0 < a i) :
    lagrangianDualVal z a b c = shorSdpOptVal z a b c := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1, 0, by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦
        v.ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) h
      simp at h0⟩⟩
  obtain ⟨xTilde, hxTilde⟩ := exists_slater_of_pos_curvatures (b := b) (c := c) ha
  refine lagrangianDualVal_eq_shorSdpOptVal_of_slater z
    ⟨(Matrix.SymmFrobenius.outerSelf xTilde, xTilde), ?_, fun i ↦ ?_⟩
  · rw [sub_self]
    exact (ProperCone.psdCone (Fin n)).zero_mem
  · rw [trace_toMatrix_outerSelf]
    simpa only [sqcqpConstr_apply] using hxTilde i

/-- Hidden convexity under the dimension condition: under
`SatisfiesDimCond ((-2) • z) b` and Slater's condition, the optimal values of the Shor SDP,
Lagrangian dual, and S-QCQP all coincide, and every S-QCQP global minimizer `xStar` lifts to a
Shor SDP optimal solution `(xStar xStarᵀ, xStar)`. -/
theorem hidden_convexity_of_dimCond [Fintype ι]
    (z : EuclideanSpace ℝ (Fin n)) {a : ι → ℝ} {b : ι → EuclideanSpace ℝ (Fin n)} {c : ι → ℝ}
    (hdim : SatisfiesDimCond ((-2 : ℝ) • z) b)
    (hslater : ∃ xTilde : EuclideanSpace ℝ (Fin n), ∀ i, sqcqpConstr a b c i xTilde < 0) :
    shorSdpOptVal z a b c = lagrangianDualVal z a b c ∧
    lagrangianDualVal z a b c = sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c ∧
    ∀ xStar ∈ sqcqpSolutionSet 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c,
      (Matrix.SymmFrobenius.outerSelf xStar, xStar) ∈ shorSdpSolutionSet z a b c := by
  obtain ⟨xTilde, hxTilde⟩ := hslater
  have hxTilde_feas : xTilde ∈ sqcqpFeasible a b c :=
    mem_sqcqpFeasible_iff.mpr fun i ↦ (hxTilde i).le
  have hfeas_ne : (sqcqpFeasible a b c).Nonempty := ⟨xTilde, hxTilde_feas⟩
  let pTilde : Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (Matrix.SymmFrobenius.outerSelf xTilde, xTilde)
  have hpTilde_feas : pTilde ∈ shorSdpFeasible a b c :=
    outerSelf_pair_mem_shorSdpFeasible hxTilde_feas
  have hsdp_slater : ∃ p₀ : Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n),
      p₀.1 - Matrix.SymmFrobenius.outerSelf p₀.2 ∈ ProperCone.psdCone (Fin n) ∧
      ∀ i, -a i * p₀.1.toMatrix.trace + ⟪b i, p₀.2⟫ + c i < 0 := by
    refine ⟨pTilde, ?_, fun i ↦ ?_⟩
    · rw [sub_self]
      exact (ProperCone.psdCone (Fin n)).zero_mem
    · change -a i * (Matrix.SymmFrobenius.outerSelf xTilde).toMatrix.trace + ⟪b i, xTilde⟫ +
        c i < 0
      rw [trace_toMatrix_outerSelf]
      simpa only [sqcqpConstr_apply] using hxTilde i
  have hld_eq_sdp : lagrangianDualVal z a b c = shorSdpOptVal z a b c :=
    lagrangianDualVal_eq_shorSdpOptVal_of_slater z hsdp_slater
  have hsdp_le_sqcqp : shorSdpOptVal z a b c ≤ sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c :=
    shorSdpOptVal_le_sqcqpOptVal z hfeas_ne
  obtain ⟨x₀, hx₀⟩ := exists_mem_sqcqpSolutionSet_of_nonempty z hfeas_ne
  have hbdd_obj : BddBelow (sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) '' sqcqpFeasible a b c) :=
    bddBelow_sqcqpObj_image_of_pos zero_lt_one _ _ _
  have hx₀_val : sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) x₀ =
      sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c :=
    ((mem_sqcqpSolutionSet_iff_optVal hbdd_obj).mp hx₀).2
  obtain ⟨γ, hkkt⟩ := sqcqp_kkt_necessary hdim ⟨xTilde, hxTilde⟩ hx₀
  have hdual_mem : (sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c, γ) ∈
      lagrangianDualFeasible z a b c := by
    refine ⟨(satisfiesSQCQPKKT_iff.mp hkkt).1, fun x ↦ ?_⟩
    rw [← hx₀_val, sqcqpLagrangian_apply, norm_sub_sq_eq_sqcqpObj]
    exact sqcqpObj_le_lagrangian_of_satisfiesSQCQPKKT hkkt x
  have hbdd_dual : BddAbove (Prod.fst '' lagrangianDualFeasible z a b c) := by
    refine ⟨shorSdpObj z pTilde.1 pTilde.2, ?_⟩
    rintro _ ⟨⟨t, γ'⟩, hd, rfl⟩
    exact lagrangian_le_shorSdpObj hd hpTilde_feas
  have hsqcqp_le_ld : sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c ≤
      lagrangianDualVal z a b c :=
    le_csSup hbdd_dual ⟨(sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c, γ), hdual_mem, rfl⟩
  have hld_eq_sqcqp : lagrangianDualVal z a b c =
      sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c :=
    le_antisymm (hld_eq_sdp.trans_le hsdp_le_sqcqp) hsqcqp_le_ld
  refine ⟨hld_eq_sdp.symm, hld_eq_sqcqp, fun xStar hxStar ↦ ?_⟩
  refine ⟨outerSelf_pair_mem_shorSdpFeasible (mem_sqcqpSolutionSet_iff.mp hxStar).1, fun p hp ↦ ?_⟩
  have hval : sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) xStar =
      sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c :=
    ((mem_sqcqpSolutionSet_iff_optVal hbdd_obj).mp hxStar).2
  change shorSdpObj z (Matrix.SymmFrobenius.outerSelf xStar) xStar ≤ shorSdpObj z p.1 p.2
  rw [shorSdpObj_outerSelf, norm_sub_sq_eq_sqcqpObj, hval, ← hld_eq_sqcqp, hld_eq_sdp]
  exact csInf_le (bddBelow_shorSdpObj_image z a b c) ⟨p, hp, rfl⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `hidden_convexity_of_dimCond`: on
`ℝ^3` with `z = (2, 0, 0)`, `a = ![1, 1]`, `b = ![(2, 0, 0), (0, 1, 0)]`, `c = ![3, 1]`, and
`x* = (3, 0, 0) ≠ 0`, the dimension condition (`0 < finrank < 3`) and Slater's condition hold,
primal-dual strong duality and Shor SDP exactness hold simultaneously with common optimal value
`1`, and `(x* x*ᵀ, x*)` lies in `shorSdpSolutionSet z a b c`. -/
theorem witness_hidden_convexity_nondegenerate :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let z : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • e₀
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![(2 : ℝ) • e₀, e₁]
    let c : Fin 2 → ℝ := ![3, 1]
    let xStar : EuclideanSpace ℝ (Fin 3) := (3 : ℝ) • e₀
    z ≠ 0 ∧
    (∀ i, 0 < a i) ∧
    (∀ i, b i ≠ 0) ∧
    0 < Module.finrank ℝ (Submodule.span ℝ (insert ((-2 : ℝ) • z) (Set.range b))) ∧
    SatisfiesDimCond ((-2 : ℝ) • z) b ∧
    (∃ xHat : EuclideanSpace ℝ (Fin 3), ∀ i, sqcqpConstr a b c i xHat < 0) ∧
    xStar ≠ 0 ∧
    xStar ∈ sqcqpSolutionSet 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c ∧
    shorSdpOptVal z a b c = lagrangianDualVal z a b c ∧
    lagrangianDualVal z a b c = sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c ∧
    sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c = 1 ∧
    (Matrix.SymmFrobenius.outerSelf xStar, xStar) ∈ shorSdpSolutionSet z a b c := by
  dsimp only
  obtain ⟨hz_ne, ha_pos, hb_ne, hV_pos, hdim, hslater, hfeas, hxStar_ne, _, _, _, hmin⟩ :=
    witness_sqcqp_kkt_nondegenerate
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  set z : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • e₀
  set a : Fin 2 → ℝ := ![1, 1]
  set b : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![(2 : ℝ) • e₀, e₁]
  set c : Fin 2 → ℝ := ![3, 1]
  set xStar : EuclideanSpace ℝ (Fin 3) := (3 : ℝ) • e₀
  have hsol : xStar ∈ sqcqpSolutionSet 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c :=
    mem_sqcqpSolutionSet_iff.mpr ⟨hfeas, hmin⟩
  obtain ⟨hsdp_eq_ld, hld_eq_sqcqp, hlift⟩ := hidden_convexity_of_dimCond z hdim hslater
  have hbdd : BddBelow (sqcqpObj 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) '' sqcqpFeasible a b c) :=
    bddBelow_sqcqpObj_image_of_pos zero_lt_one _ _ _
  have hopt_val : sqcqpOptVal 1 ((-2 : ℝ) • z) (‖z‖ ^ 2) a b c = 1 := by
    have hval := ((mem_sqcqpSolutionSet_iff_optVal hbdd).mp hsol).2
    rw [← hval, ← norm_sub_sq_eq_sqcqpObj]
    have hdiff : xStar - z = e₀ := by
      dsimp only [xStar, z]
      module
    rw [hdiff]
    simp [e₀]
  exact ⟨hz_ne, ha_pos, hb_ne, hV_pos, hdim, hslater, hxStar_ne, hsol, hsdp_eq_ld, hld_eq_sqcqp,
    hopt_val, hlift xStar hsol⟩

end DualSDPAndShor

/-! ### Part 4: Sphere-Polyhedron Feasibility -/

section SpherePolyhedron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- Sphere `S_α = {x | ‖x‖^2 = α}` of squared radius `α`. -/
def sphereAt (α : ℝ) : Set E :=
  {x : E | ‖x‖ ^ 2 = α}

omit [InnerProductSpace ℝ E] in
/-- Definitional formula for `sphereAt`. -/
theorem sphereAt_def (α : ℝ) : sphereAt (E := E) α = {x : E | ‖x‖ ^ 2 = α} := by rfl

omit [InnerProductSpace ℝ E] in
/-- Membership characterization for `sphereAt`. -/
@[simp]
theorem mem_sphereAt_iff {α : ℝ} {x : E} : x ∈ sphereAt α ↔ ‖x‖ ^ 2 = α := Iff.rfl

/-- Redundancy of a quadratic constraint at squared-radius level `α`. -/
def IsRedundantAtLevel (a : ℝ) (b : E) (c α : ℝ) : Prop :=
  sphereAt α ∩ {x : E | -a * ‖x‖ ^ 2 + ⟪b, x⟫ + c ≤ 0} = sphereAt α

/-- Definitional formula for `IsRedundantAtLevel`. -/
theorem isRedundantAtLevel_def (a : ℝ) (b : E) (c α : ℝ) :
    IsRedundantAtLevel a b c α =
      (sphereAt α ∩ {x : E | -a * ‖x‖ ^ 2 + ⟪b, x⟫ + c ≤ 0} = sphereAt α) := by rfl

/-- Characterization of `IsRedundantAtLevel` as implication on `sphereAt α`. -/
theorem isRedundantAtLevel_iff {a : ℝ} {b : E} {c α : ℝ} :
    IsRedundantAtLevel a b c α ↔ ∀ x : E, ‖x‖ ^ 2 = α → -a * ‖x‖ ^ 2 + ⟪b, x⟫ + c ≤ 0 := by
  rw [isRedundantAtLevel_def, Set.inter_eq_left]
  rfl

/-- Repaired linearized polyhedron `{x | ∀ i, ⟪b i, x⟫ ≤ a i * α - c i}` at squared-radius
level `α` (correcting the sign `+ c_{i,k}` to `- c_{i,k}` in
Lemma ). -/
def polyhedronAt (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (α : ℝ) : Set E :=
  {x : E | ∀ i, ⟪b i, x⟫ ≤ a i * α - c i}

/-- Definitional formula for `polyhedronAt`. -/
theorem polyhedronAt_def (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (α : ℝ) :
    polyhedronAt a b c α = {x : E | ∀ i, ⟪b i, x⟫ ≤ a i * α - c i} := by rfl

/-- Membership characterization for `polyhedronAt`. -/
@[simp]
theorem mem_polyhedronAt_iff {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {α : ℝ} {x : E} :
    x ∈ polyhedronAt a b c α ↔ ∀ i, ⟪b i, x⟫ ≤ a i * α - c i := Iff.rfl

/-- The polyhedron `polyhedronAt a b c α` is convex. -/
theorem convex_polyhedronAt (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (α : ℝ) :
    Convex ℝ (polyhedronAt a b c α) := by
  intro x hx y hy p q hp hq hpq i
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 : p * ⟪b i, x⟫ ≤ p * (a i * α - c i) := mul_le_mul_of_nonneg_left (hx i) hp
  have h2 : q * ⟪b i, y⟫ ≤ q * (a i * α - c i) := mul_le_mul_of_nonneg_left (hy i) hq
  calc p * ⟪b i, x⟫ + q * ⟪b i, y⟫
      ≤ p * (a i * α - c i) + q * (a i * α - c i) := add_le_add h1 h2
    _ = (p + q) * (a i * α - c i) := (add_mul p q _).symm
    _ = a i * α - c i := by rw [hpq, one_mul]

/-- The polyhedron `polyhedronAt a b c α` is closed. -/
theorem isClosed_polyhedronAt (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (α : ℝ) :
    IsClosed (polyhedronAt a b c α) := by
  have heq : polyhedronAt a b c α = ⋂ i : ι, {x : E | ⟪b i, x⟫ ≤ a i * α - c i} := by
    ext x; simp [polyhedronAt_def]
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_const.inner continuous_id') continuous_const

/-- On the sphere `sphereAt α`, the quadratic feasible set agrees with `polyhedronAt a b c α`. -/
theorem sphereAt_inter_sqcqpFeasible_eq (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (α : ℝ) :
    sphereAt α ∩ sqcqpFeasible a b c = sphereAt α ∩ polyhedronAt a b c α := by
  ext x
  simp only [Set.mem_inter_iff, mem_sphereAt_iff, mem_sqcqpFeasible_iff, mem_polyhedronAt_iff,
    sqcqpConstr_apply]
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun i ↦ ?_⟩ <;> specialize h i <;>
    rw [hx] at * <;> linarith

/-- Dropping constraints redundant at level `α` leaves `sphereAt α ∩ sqcqpFeasible a b c`
unchanged. -/
theorem sphereAt_inter_sqcqpFeasible_eq_sub (a : ι → ℝ) (b : ι → E) (c : ι → ℝ) (α : ℝ)
    (I : Set ι) (hred : ∀ i, i ∉ I → IsRedundantAtLevel (a i) (b i) (c i) α) :
    sphereAt α ∩ sqcqpFeasible a b c =
      sphereAt α ∩ {x : E | ∀ i ∈ I, ⟪b i, x⟫ ≤ a i * α - c i} := by
  ext x
  simp only [Set.mem_inter_iff, mem_sphereAt_iff, mem_sqcqpFeasible_iff, sqcqpConstr_apply,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i _ ↦ ?_⟩
    have hi := h i
    rw [hx] at hi
    linarith
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i ↦ ?_⟩
    by_cases hi : i ∈ I
    · have hle := h i hi
      rw [hx]
      linarith
    · exact (isRedundantAtLevel_iff.mp (hred i hi)) x hx

/-- Repaired Lemma : when `α` equals the optimal value of
`min_{x ∈ O_k} ‖x‖^2`, a point `x` is globally optimal if and only if `x` lies in
`sphereAt α ∩ polyhedronAt a b c α`. -/
theorem mem_sqcqpSolutionSet_zero_iff_mem_sphere_inter_polyhedron
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {α : ℝ}
    (hα : α = sqcqpOptVal 1 (0 : E) 0 a b c) (x : E) :
    x ∈ sqcqpSolutionSet 1 (0 : E) 0 a b c ↔ x ∈ sphereAt α ∩ polyhedronAt a b c α := by
  have hbdd : BddBelow (sqcqpObj 1 (0 : E) 0 '' sqcqpFeasible a b c) :=
    bddBelow_sqcqpObj_image_of_pos zero_lt_one _ _ _
  rw [mem_sqcqpSolutionSet_iff_optVal hbdd, sqcqpObj_one_zero_zero, ← hα,
    ← sphereAt_inter_sqcqpFeasible_eq]
  simp [and_comm]

/-- Counterexample to the `+ c_{i,k}` sign in Lemma : on `ℝ` with
`q(x) = -x^2 + x + 2 ≤ 0` (`a = 1, b = 1, c = 2`), the optimal value is `α = 1` attained at
`x = -1`, yet `x = 1` lies on `sphereAt 1` and satisfies the source's `+ c` inequality
`1 * 1 ≤ 1 * 1 + 2` while failing feasibility (`q(1) = 2 > 0`). -/
theorem counterexample_lem_from_out_to_feas_sign :
    let a : Unit → ℝ := fun _ ↦ 1
    let b : Unit → ℝ := fun _ ↦ 1
    let c : Unit → ℝ := fun _ ↦ 2
    sqcqpOptVal 1 (0 : ℝ) 0 a b c = 1 ∧
    (-1 : ℝ) ∈ sqcqpSolutionSet 1 (0 : ℝ) 0 a b c ∧
    (1 : ℝ) ∈ sphereAt 1 ∧
    (∀ i, ⟪b i, (1 : ℝ)⟫ ≤ a i * 1 + c i) ∧
    (1 : ℝ) ∉ sqcqpFeasible a b c := by
  dsimp only
  have hmin : (-1 : ℝ) ∈ sqcqpSolutionSet 1 (0 : ℝ) 0
      (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) := by
    rw [mem_sqcqpSolutionSet_iff]
    refine ⟨mem_sqcqpFeasible_iff.mpr fun _ ↦ ?_, fun y hy ↦ ?_⟩
    · simp only [sqcqpConstr_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
      norm_num
    · change sqcqpObj 1 (0 : ℝ) 0 (-1) ≤ sqcqpObj 1 (0 : ℝ) 0 y
      have hy0 := (mem_sqcqpFeasible_iff.mp hy) ()
      simp only [sqcqpConstr_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
        at hy0
      simp only [sqcqpObj_apply, Real.norm_eq_abs, sq_abs, inner_zero_left, add_zero, one_mul]
      have hfac : (y - 2) * (y + 1) ≥ 0 := by nlinarith
      rcases mul_nonneg_iff.mp hfac with ⟨h1, _⟩ | ⟨_, h2⟩ <;> nlinarith
  have hbdd : BddBelow (sqcqpObj 1 (0 : ℝ) 0 ''
      sqcqpFeasible (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2)) :=
    bddBelow_sqcqpObj_image_of_pos zero_lt_one _ _ _
  have hopt : sqcqpOptVal 1 (0 : ℝ) 0
      (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 2) = 1 := by
    have h := ((mem_sqcqpSolutionSet_iff_optVal hbdd).mp hmin).2
    simp only [sqcqpObj_one_zero_zero, Real.norm_eq_abs, sq_abs] at h
    linarith
  refine ⟨hopt, hmin, ?_, fun _ ↦ ?_, ?_⟩
  · simp [mem_sphereAt_iff]
  · simp only [RCLike.inner_apply, conj_trivial]; norm_num
  · intro hfeas
    have h1 := (mem_sqcqpFeasible_iff.mp hfeas) ()
    simp only [sqcqpConstr_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial] at h1
    norm_num at h1

/-- Remark : in a finite-dimensional real inner product space, if the
feasible set is nonempty and `sphereAt α ∩ polyhedronAt a b c α = ∅`, then `α` cannot equal
`sqcqpOptVal 1 0 0 a b c`. -/
theorem ne_sqcqpOptVal_of_sphere_inter_polyhedron_eq_empty [FiniteDimensional ℝ E]
    {a : ι → ℝ} {b : ι → E} {c : ι → ℝ} {α : ℝ}
    (hne : (sqcqpFeasible a b c).Nonempty)
    (hempty : sphereAt α ∩ polyhedronAt a b c α = ∅) :
    α ≠ sqcqpOptVal 1 (0 : E) 0 a b c := by
  intro hα
  have hsol : (sqcqpSolutionSet 1 (0 : E) 0 a b c).Nonempty := by
    simpa [smul_zero, norm_zero] using exists_mem_sqcqpSolutionSet_of_nonempty (0 : E) hne
  obtain ⟨xStar, hxStar⟩ := hsol
  have hmem := (mem_sqcqpSolutionSet_zero_iff_mem_sphere_inter_polyhedron hα xStar).mp hxStar
  rw [hempty] at hmem
  exact hmem

/-- Segment intersection with a sphere: if `x₁, x₂` lie in a convex set `C` with
`‖x₁‖^2 ≤ α ≤ ‖x₂‖^2`, then some convex combination `(1 - t) • x₁ + t • x₂` (`t ∈ [0, 1]`) lies in
`C` and has squared norm `α`. -/
theorem exists_segment_mem_sphere_of_le_of_ge {C : Set E} {x₁ x₂ : E} {α : ℝ}
    (hC : Convex ℝ C) (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (h1 : ‖x₁‖ ^ 2 ≤ α) (h2 : α ≤ ‖x₂‖ ^ 2) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x₁ + t • x₂ ∈ C ∧
      ‖(1 - t) • x₁ + t • x₂‖ ^ 2 = α := by
  let φ : ℝ → ℝ := fun t ↦ ‖(1 - t) • x₁ + t • x₂‖ ^ 2
  have hcont : Continuous φ := by
    dsimp only [φ]
    exact ((((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).norm).pow 2
  have hφ0 : φ 0 = ‖x₁‖ ^ 2 := by simp [φ]
  have hφ1 : φ 1 = ‖x₂‖ ^ 2 := by simp [φ]
  have hmem : α ∈ φ '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hφt⟩ := hmem
  refine ⟨t, ht, ?_, hφt⟩
  exact hC hx₁ hx₂ (by linarith [ht.2]) ht.1 (by ring)

/-- Convex set intersection with a sphere: if `x₁, x₂ ∈ C` for a convex set `C` satisfy
`‖x₁‖^2 ≤ α ≤ ‖x₂‖^2`, then there exists `x₃ ∈ C` with `‖x₃‖^2 = α`. -/
theorem exists_mem_sphere_inter_convex_of_le_of_ge {C : Set E} {x₁ x₂ : E} {α : ℝ}
    (hC : Convex ℝ C) (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (h1 : ‖x₁‖ ^ 2 ≤ α) (h2 : α ≤ ‖x₂‖ ^ 2) :
    ∃ x₃ ∈ C, ‖x₃‖ ^ 2 = α := by
  obtain ⟨t, _, hmem, hnorm⟩ := exists_segment_mem_sphere_of_le_of_ge hC hx₁ hx₂ h1 h2
  exact ⟨(1 - t) • x₁ + t • x₂, hmem, hnorm⟩

/-- Unconditional non-degenerate witness for `IsRedundantAtLevel` and
`sphereAt_inter_sqcqpFeasible_eq_sub`: on `ℝ^2` at squared-radius level `α = 4 > 0` with
`a = ![1, 1]`, `b = ![e₀, e₁]`, and `c = ![4, 1]`, the second constraint is redundant at level
`α`, the first constraint is non-redundant at level `α`, `sphereAt α ∩ sqcqpFeasible a b c` is
nonempty, and dropping the redundant constraint `{1}` preserves the sphere-feasible intersection
(both in linearized and quadratic form). -/
theorem witness_isRedundantAtLevel_nondegenerate :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
    let c : Fin 2 → ℝ := ![4, 1]
    let α : ℝ := 4
    0 < α ∧
    (∀ i, 0 < a i) ∧
    (∀ i, b i ≠ 0) ∧
    IsRedundantAtLevel (a 1) (b 1) (c 1) α ∧
    ¬ IsRedundantAtLevel (a 0) (b 0) (c 0) α ∧
    (sphereAt α ∩ sqcqpFeasible a b c).Nonempty ∧
    sphereAt α ∩ sqcqpFeasible a b c =
      sphereAt α ∩ {x : EuclideanSpace ℝ (Fin 2) |
        ∀ i ∈ ({0} : Set (Fin 2)), ⟪b i, x⟫ ≤ a i * α - c i} ∧
    sphereAt α ∩ sqcqpFeasible a b c =
      sphereAt α ∩ {x : EuclideanSpace ℝ (Fin 2) |
        ∀ i ∈ ({0} : Set (Fin 2)), sqcqpConstr a b c i x ≤ 0} := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set a : Fin 2 → ℝ := ![1, 1]
  set b : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁]
  set c : Fin 2 → ℝ := ![4, 1]
  set α : ℝ := 4
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [he₀_norm] at this
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have := congrArg norm h
    simp [he₁_norm] at this
  have hinner00 : ⟪e₀, e₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm]
    norm_num
  have hinner10 : ⟪e₁, e₀⟫ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have ha0 : a 0 = 1 := rfl
  have ha1 : a 1 = 1 := rfl
  have hb0 : b 0 = e₀ := rfl
  have hb1 : b 1 = e₁ := rfl
  have hc0 : c 0 = 4 := rfl
  have hc1 : c 1 = 1 := rfl
  have hα_pos : 0 < α := by norm_num [α]
  have ha_pos : ∀ i, 0 < a i := by
    intro i; fin_cases i <;> simp [a]
  have hb_ne : ∀ i, b i ≠ 0 := by
    intro i; fin_cases i
    · exact he₀_ne
    · exact he₁_ne
  have hred1 : IsRedundantAtLevel (a 1) (b 1) (c 1) α := by
    rw [isRedundantAtLevel_iff, ha1, hb1, hc1]
    intro x hx
    have hnorm : ‖x‖ = 2 := by nlinarith [norm_nonneg x]
    have hcs : ⟪e₁, x⟫ ≤ 2 := by
      have h := real_inner_le_norm e₁ x
      rw [he₁_norm, hnorm] at h
      linarith
    linarith
  have hnotred0 : ¬ IsRedundantAtLevel (a 0) (b 0) (c 0) α := by
    rw [isRedundantAtLevel_iff, ha0, hb0, hc0]
    intro h
    have h2 : ‖(2 : ℝ) • e₀‖ ^ 2 = α := by
      simp only [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, α]
      norm_num
    have hle := h ((2 : ℝ) • e₀) h2
    simp only [h2, real_inner_smul_right, hinner00, α] at hle
    norm_num at hle
  have hne : (sphereAt α ∩ sqcqpFeasible a b c).Nonempty := by
    refine ⟨(-2 : ℝ) • e₀, ?_, ?_⟩
    · rw [mem_sphereAt_iff]
      simp only [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, α]
      norm_num
    · rw [mem_sqcqpFeasible_iff]
      intro i; fin_cases i
      · change sqcqpConstr a b c 0 ((-2 : ℝ) • e₀) ≤ 0
        simp only [sqcqpConstr_apply, ha0, hb0, hc0, norm_smul, he₀_norm, mul_one,
          Real.norm_eq_abs, real_inner_smul_right, hinner00]
        norm_num
      · change sqcqpConstr a b c 1 ((-2 : ℝ) • e₀) ≤ 0
        simp only [sqcqpConstr_apply, ha1, hb1, hc1, norm_smul, he₀_norm, mul_one,
          Real.norm_eq_abs, real_inner_smul_right, hinner10]
        norm_num
  have hsub_lin : sphereAt α ∩ sqcqpFeasible a b c =
      sphereAt α ∩ {x : EuclideanSpace ℝ (Fin 2) |
        ∀ i ∈ ({0} : Set (Fin 2)), ⟪b i, x⟫ ≤ a i * α - c i} := by
    refine sphereAt_inter_sqcqpFeasible_eq_sub a b c α {0} fun i hi ↦ ?_
    fin_cases i
    · exact absurd (Set.mem_singleton (0 : Fin 2)) hi
    · exact hred1
  have hsub_quad : sphereAt α ∩ sqcqpFeasible a b c =
      sphereAt α ∩ {x : EuclideanSpace ℝ (Fin 2) |
        ∀ i ∈ ({0} : Set (Fin 2)), sqcqpConstr a b c i x ≤ 0} := by
    rw [hsub_lin]
    ext x
    simp only [Set.mem_inter_iff, mem_sphereAt_iff, sqcqpConstr_apply, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, fun i hi ↦ ?_⟩ <;> specialize h i hi <;>
      rw [hx] at * <;> linarith
  exact ⟨hα_pos, ha_pos, hb_ne, hred1, hnotred0, hne, hsub_lin, hsub_quad⟩

end SpherePolyhedron

end Papers.arxiv_2409_14895
