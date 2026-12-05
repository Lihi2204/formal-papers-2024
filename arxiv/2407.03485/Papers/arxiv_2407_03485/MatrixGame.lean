module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, J. E. Navarro Caballero,
   M. Geremia, R. T. Marcavillaca, "A strongly convergent inertial inexact proximal-point
   algorithm for monotone inclusions with applications to variational inequalities",
   arXiv:2407.03485, https://arxiv.org/abs/2407.03485. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2407_03485.ForwardBackward
public import Papers.arxiv_2407_03485.Korpelevich

import Mathlib.Analysis.PSeries

/-!
# Bilinear Matrix-Game Monotone Inclusion and Joint Domain Witnesses (`arXiv:2407.03485`, §6)

This module formalizes the mathematical reduction in Section 6 (`sec:ne`, eqs. `(58)`–`(59)`) of
Marques Alves, Navarro Caballero, Geremia, and Marcavillaca (`arXiv:2407.03485`) and provides
joint non-vacuous intended-domain instantiations for Algorithms 1–4:

- Euclidean unit simplex `simplexSet n` in `EuclideanSpace ℝ (Fin n)` and product feasible set
  `matrixGameSet n m` in `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`,
  proving nonemptiness, closedness, convexity, and the resolvent identity
  $(\lambda N_{\Delta_n \times \Delta_m} + I)^{-1} = P_{\Delta_n \times \Delta_m}$;
- Skew-symmetric saddle operator `matrixGameOp A (x, y) = (A y, -Aᵀ x)`, proving monotonicity,
  $L$-Lipschitz continuity with $L = \|A\|_2$ (`Matrix.Norms.L2Operator`), and maximal monotonicity
  of `matrixGameOp A + N_{\Delta_n \times \Delta_m}`;
- Exact equivalence between zeros of `matrixGameOp A + N_{\Delta_n \times \Delta_m}`, Stampacchia
  variational inequality solutions, and von Neumann mixed-strategy saddle points of
  $\min_{x \in \Delta_n} \max_{y \in \Delta_m} \langle x, A y \rangle$
  (`nonempty_zeroSet_matrixGame`, `th_tseng_matrixGame`);
- Non-degenerate joint witnesses verifying all hypotheses simultaneously for Algorithm 1
  (`exists_nontrivial_inertialPPA_witness` with $\beta_k = 1/(k+2) > 0$), Algorithms 2 and 3
  (`exists_nontrivial_tseng_and_korp_matrixGame_witness`), and Algorithm 4
  (`exists_nontrivial_fb_witness`).

## Main declarations

- `Papers.arxiv_2407_03485.simplexSet`, `Papers.arxiv_2407_03485.matrixGameSet`
- `Papers.arxiv_2407_03485.matrixGameOp`,
  `Papers.arxiv_2407_03485.isMonotoneOperatorOn_matrixGameOp`,
  `Papers.arxiv_2407_03485.norm_matrixGameOp_sub_le`
- `Papers.arxiv_2407_03485.mem_zeroSet_matrixGame_iff_exists_saddlePoint`,
  `Papers.arxiv_2407_03485.nonempty_zeroSet_matrixGame`,
  `Papers.arxiv_2407_03485.th_tseng_matrixGame`
- `Papers.arxiv_2407_03485.exists_nontrivial_inertialPPA_witness`,
  `Papers.arxiv_2407_03485.exists_nontrivial_tseng_and_korp_matrixGame_witness`,
  `Papers.arxiv_2407_03485.exists_nontrivial_fb_witness`
-/

public section

namespace Papers.arxiv_2407_03485

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Standard Simplex and Product Feasible Set in Euclidean Space -/

section SimplexGeometry

/-- Standard probability simplex $\Delta_n = \{x \in \mathbb{R}^n \mid x_i \ge 0,\;
\sum_{i=1}^n x_i = 1\}$ embedded in `EuclideanSpace ℝ (Fin n)`. -/
def simplexSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Definitional unfolding of `simplexSet`. -/
theorem simplexSet_def (n : ℕ) :
    simplexSet n = {x : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by
  rw [simplexSet]

/-- Membership characterization for `simplexSet`. -/
@[simp, grind =]
theorem mem_simplexSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ simplexSet n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by
  rw [simplexSet]; exact Iff.rfl

/-- `simplexSet n` is nonempty whenever $n \ge 1$. -/
theorem nonempty_simplexSet (n : ℕ) [NeZero n] : (simplexSet n).Nonempty := by
  refine ⟨WithLp.toLp 2
      (fun i : Fin n ↦ if i = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ then 1 else 0),
    ?_, ?_⟩
  · intro i
    dsimp only [PiLp.toLp_apply]
    split_ifs <;> norm_num
  · dsimp only [PiLp.toLp_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · simp

/-- `simplexSet n` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_simplexSet (n : ℕ) : IsClosed (simplexSet n) := by
  have heq : simplexSet n =
      (⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i}) ∩
        {x : EuclideanSpace ℝ (Fin n) | ∑ i, x i = 1} := by
    ext x
    simp [mem_simplexSet_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const ?_)
    (isClosed_eq ?_ continuous_const)
  · exact PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
  · have hcoord : ∀ i : Fin n, Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
      fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
    fun_prop

/-- `simplexSet n` is convex. -/
theorem convex_simplexSet (n : ℕ) : Convex ℝ (simplexSet n) := by
  rintro x ⟨hx₀, hx₁⟩ y ⟨hy₀, hy₁⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx₀ i)) (mul_nonneg hb (hy₀ i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx₁, hy₁, mul_one]
    exact hab

/-- Product simplex $\Delta_n \times \Delta_m$ in the $L^2$-product Hilbert space
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
def matrixGameSet (n m : ℕ) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  {z | z.fst ∈ simplexSet n ∧ z.snd ∈ simplexSet m}

/-- Definitional unfolding of `matrixGameSet`. -/
theorem matrixGameSet_def (n m : ℕ) :
    matrixGameSet n m =
      {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) |
        z.fst ∈ simplexSet n ∧ z.snd ∈ simplexSet m} := by
  rw [matrixGameSet]

/-- Membership characterization for `matrixGameSet`. -/
@[simp, grind =]
theorem mem_matrixGameSet_iff {n m : ℕ}
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} :
    z ∈ matrixGameSet n m ↔ z.fst ∈ simplexSet n ∧ z.snd ∈ simplexSet m := by
  rw [matrixGameSet]; exact Iff.rfl

/-- `matrixGameSet n m` is nonempty whenever $n, m \ge 1$. -/
theorem nonempty_matrixGameSet (n m : ℕ) [NeZero n] [NeZero m] :
    (matrixGameSet n m).Nonempty := by
  obtain ⟨x, hx⟩ := nonempty_simplexSet n
  obtain ⟨y, hy⟩ := nonempty_simplexSet m
  exact ⟨WithLp.toLp 2 (x, y), hx, hy⟩

/-- `matrixGameSet n m` is closed. -/
theorem isClosed_matrixGameSet (n m : ℕ) : IsClosed (matrixGameSet n m) := by
  have heq : matrixGameSet n m =
      (WithLp.fst ⁻¹' simplexSet n) ∩ (WithLp.snd ⁻¹' simplexSet m) := by
    ext z; rfl
  have hofLp :
      Continuous
        (WithLp.ofLp :
          WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.prod_continuous_ofLp 2 (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  rw [heq]
  exact ((isClosed_simplexSet n).preimage (continuous_fst.comp hofLp)).inter
    ((isClosed_simplexSet m).preimage (continuous_snd.comp hofLp))

/-- `matrixGameSet n m` is convex. -/
theorem convex_matrixGameSet (n m : ℕ) : Convex ℝ (matrixGameSet n m) := by
  rintro z₁ ⟨hx₁, hy₁⟩ z₂ ⟨hx₂, hy₂⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · rw [WithLp.add_fst, WithLp.smul_fst]
    exact convex_simplexSet n hx₁ hx₂ ha hb hab
  · rw [WithLp.add_snd, WithLp.smul_snd]
    exact convex_simplexSet m hy₁ hy₂ ha hb hab

/-- Resolvent identity $(\lambda N_{\Delta_n \times \Delta_m} + I)^{-1} =
P_{\Delta_n \times \Delta_m}$ from `ACM24.tex` §6. -/
theorem resolvent_normalCone_matrixGameSet_eq_nearestPointProj (n m : ℕ) [NeZero n] [NeZero m]
    {lam : ℝ} (hlam : 0 < lam)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (matrixGameSet n m)) lam z =
      Metric.nearestPointProj (matrixGameSet n m) z :=
  MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
    (nonempty_matrixGameSet n m) (isClosed_matrixGameSet n m) (convex_matrixGameSet n m) hlam z

end SimplexGeometry

/-! ### Skew-Symmetric Matrix-Game Operator and Lipschitz Bound (`eq:def.fbnum`) -/

section MatrixGameOperator

/-- Skew-symmetric saddle operator $F(x, y) = (A y, -A^\top x)$ from eq. `(59)` on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
noncomputable def matrixGameOp {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (A *ᵥ z.snd.ofLp), WithLp.toLp 2 (-(Aᵀ *ᵥ z.fst.ofLp)))

/-- Definitional unfolding of `matrixGameOp`. -/
theorem matrixGameOp_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    matrixGameOp A z =
      WithLp.toLp 2 (WithLp.toLp 2 (A *ᵥ z.snd.ofLp), WithLp.toLp 2 (-(Aᵀ *ᵥ z.fst.ofLp))) := by
  rw [matrixGameOp]

@[simp]
theorem matrixGameOp_fst {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (matrixGameOp A z).fst = WithLp.toLp 2 (A *ᵥ z.snd.ofLp) := by
  rw [matrixGameOp_def, WithLp.toLp_fst]

@[simp]
theorem matrixGameOp_snd {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (matrixGameOp A z).snd = WithLp.toLp 2 (-(Aᵀ *ᵥ z.fst.ofLp)) := by
  rw [matrixGameOp_def, WithLp.toLp_snd]

/-- `matrixGameOp A` is linear, hence
`matrixGameOp A z₁ - matrixGameOp A z₂ = matrixGameOp A (z₁ - z₂)`. -/
theorem matrixGameOp_sub {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (z₁ z₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    matrixGameOp A z₁ - matrixGameOp A z₂ = matrixGameOp A (z₁ - z₂) := by
  refine congr_arg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> ext i <;>
    simp [Matrix.mulVec_sub, Pi.sub_apply]
  ring

/-- Skew-symmetry of `matrixGameOp A`: $\langle F(z), z \rangle = 0$ for all
$z \in \mathbb{R}^n \times \mathbb{R}^m$. -/
theorem inner_matrixGameOp_self {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    ⟪matrixGameOp A z, z⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, matrixGameOp_fst, matrixGameOp_snd,
    PiLp.inner_apply, Pi.neg_apply, RCLike.inner_apply, conj_trivial]
  have h1 : ∑ i : Fin n, z.fst i * (A *ᵥ z.snd.ofLp) i =
      ∑ i : Fin n, ∑ j : Fin m, z.fst i * A i j * z.snd j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have h2 : ∑ j : Fin m, z.snd j * -(Aᵀ *ᵥ z.fst.ofLp) j =
      -(∑ i : Fin n, ∑ j : Fin m, z.fst i * A i j * z.snd j) := by
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- `matrixGameOp A` is monotone on any subset $D$. -/
theorem isMonotoneOperatorOn_matrixGameOp {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (D : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))) :
    GameTheory.IsMonotoneOperatorOn D (matrixGameOp A) := by
  rw [GameTheory.isMonotoneOperatorOn_iff]
  intro z₁ _ z₂ _
  rw [matrixGameOp_sub, inner_matrixGameOp_self]

/-- `matrixGameOp A` is $L$-Lipschitz continuous with $L = \|A\|_2$ (`ACM24.tex` §6). -/
theorem norm_matrixGameOp_sub_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (z₁ z₂ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    ‖matrixGameOp A z₁ - matrixGameOp A z₂‖ ≤ ‖A‖ * ‖z₁ - z₂‖ := by
  rw [matrixGameOp_sub]
  set d := z₁ - z₂
  have h1 : ‖(matrixGameOp A d).fst‖ ≤ ‖A‖ * ‖d.snd‖ := by
    rw [matrixGameOp_fst]
    simpa using Matrix.l2_opNorm_mulVec A d.snd
  have h2 : ‖(matrixGameOp A d).snd‖ ≤ ‖A‖ * ‖d.fst‖ := by
    rw [matrixGameOp_snd]
    have hneg : ‖(WithLp.toLp 2 (-(Aᵀ *ᵥ d.fst.ofLp)) : EuclideanSpace ℝ (Fin m))‖ =
        ‖(WithLp.toLp 2 (Aᵀ *ᵥ d.fst.ofLp) : EuclideanSpace ℝ (Fin m))‖ := by
      have : (WithLp.toLp 2 (-(Aᵀ *ᵥ d.fst.ofLp)) : EuclideanSpace ℝ (Fin m)) =
          -(WithLp.toLp 2 (Aᵀ *ᵥ d.fst.ofLp) : EuclideanSpace ℝ (Fin m)) := by
        ext j; simp
      rw [this, norm_neg]
    rw [hneg]
    have hT : ‖Aᵀ‖ = ‖A‖ := by
      simpa using Matrix.l2_opNorm_conjTranspose A
    calc ‖(WithLp.toLp 2 (Aᵀ *ᵥ d.fst.ofLp) : EuclideanSpace ℝ (Fin m))‖
        ≤ ‖Aᵀ‖ * ‖d.fst‖ := by simpa using Matrix.l2_opNorm_mulVec Aᵀ d.fst
      _ = ‖A‖ * ‖d.fst‖ := by rw [hT]
  have hsq : ‖matrixGameOp A d‖ ^ 2 ≤ (‖A‖ * ‖d‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have h1sq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2sq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow] at h1sq h2sq
    linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Maximal monotonicity of $F + N_{\Delta_n \times \Delta_m}$ on
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))`. -/
theorem isMaximalMonotone_matrixGame (n m : ℕ) [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) ℝ) :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun (matrixGameOp A))
        (VariationalAnalysis.convexNormalCone (matrixGameSet n m))) := by
  have hlip : LipschitzOnWith (Real.toNNReal ‖A‖) (matrixGameOp A) Set.univ := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.coe_toNNReal ‖A‖ (norm_nonneg _), dist_eq_norm, dist_eq_norm]
    exact norm_matrixGameOp_sub_le A x y
  have h := isMaximalMonotone_add_ofFunOn
    (MonotoneOperator.isMaximalMonotone_convexNormalCone (nonempty_matrixGameSet n m)
      (isClosed_matrixGameSet n m) (convex_matrixGameSet n m))
    (isClosed_matrixGameSet n m) (Set.subset_univ _)
    (fun x ⟨_, hv⟩ ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hv).1)
    (isMonotoneOperatorOn_matrixGameOp A Set.univ) hlip.continuousOn
  simpa only [MonotoneOperator.ofFunOn_univ] using h

end MatrixGameOperator

/-! ### Saddle-Point Equivalence, Solution Nonemptiness, and Convergence on Matrix Games -/

section MatrixGameEquivalence

/-- Equivalence between zeros of $F + N_{\Delta_n \times \Delta_m}$ and mixed-strategy saddle points
of $\min_{x \in \Delta_n} \max_{y \in \Delta_m} \langle x, A y \rangle$ (`ACM24.tex`, eqs.
`(58)`–`(59)`). -/
theorem mem_zeroSet_matrixGame_iff_exists_saddlePoint {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    z ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun (matrixGameOp A))
          (VariationalAnalysis.convexNormalCone (matrixGameSet n m))) ↔
      ∃ (p : Convexity.StdSimplex ℝ (Fin n)) (q : Convexity.StdSimplex ℝ (Fin m)),
        (∀ i, z.fst i = p.weights i) ∧ (∀ j, z.snd j = q.weights j) ∧
        IsSaddlePointOn Set.univ Set.univ
          (GameTheory.matrixBilinearPayoff fun i j ↦ A i j) p q := by
  have hvi_iff :
      z ∈ MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (MonotoneOperator.ofFun (matrixGameOp A))
            (VariationalAnalysis.convexNormalCone (matrixGameSet n m))) ↔
        GameTheory.IsVariationalInequalitySol (matrixGameSet n m) (matrixGameOp A) z := by
    have h := mem_zeroSet_vipOp_iff_isVariationalInequalitySol
      (D := Set.univ) (C := matrixGameSet n m) (F := matrixGameOp A) (Set.subset_univ _) (x := z)
    simpa only [MonotoneOperator.ofFunOn_univ] using h
  rw [hvi_iff, GameTheory.isVariationalInequalitySol_iff]
  have hinner_id : ∀ w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      ⟪matrixGameOp A z, w - z⟫_ℝ =
        (∑ i : Fin n, ∑ j : Fin m, w.fst i * A i j * z.snd j) -
          (∑ i : Fin n, ∑ j : Fin m, z.fst i * A i j * w.snd j) := by
    intro w
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd,
      matrixGameOp_fst, matrixGameOp_snd, PiLp.inner_apply, Pi.neg_apply,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have h1 : ∑ i : Fin n, (w.fst i - z.fst i) * (A *ᵥ z.snd.ofLp) i =
        (∑ i : Fin n, ∑ j : Fin m, w.fst i * A i j * z.snd j) -
          (∑ i : Fin n, ∑ j : Fin m, z.fst i * A i j * z.snd j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, sub_mul, mul_assoc,
        Finset.sum_sub_distrib]
    have h2 : ∑ j : Fin m, (w.snd j - z.snd j) * -(Aᵀ *ᵥ z.fst.ofLp) j =
        (∑ i : Fin n, ∑ j : Fin m, z.fst i * A i j * z.snd j) -
          (∑ i : Fin n, ∑ j : Fin m, z.fst i * A i j * w.snd j) := by
      have h2a : ∑ j : Fin m, (w.snd j - z.snd j) * -(Aᵀ *ᵥ z.fst.ofLp) j =
          ∑ i : Fin n, ∑ j : Fin m,
            (z.fst i * A i j * z.snd j - z.fst i * A i j * w.snd j) := by
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
        have hswap :
            ∑ j : Fin m, (w.snd.ofLp j - z.snd.ofLp j) * -∑ i : Fin n, A i j * z.fst.ofLp i =
              ∑ i : Fin n, ∑ j : Fin m,
                (w.snd.ofLp j - z.snd.ofLp j) * -(A i j * z.fst.ofLp i) := by
          simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have h2b : (∑ i : Fin n, ∑ j : Fin m, z.fst i * A i j * z.snd j) -
          (∑ i : Fin n, ∑ j : Fin m, z.fst i * A i j * w.snd j) =
          ∑ i : Fin n, ∑ j : Fin m,
            (z.fst i * A i j * z.snd j - z.fst i * A i j * w.snd j) := by
        simp only [← Finset.sum_sub_distrib]
      rw [h2a, h2b]
    linarith
  constructor
  · rintro ⟨⟨hz₁, hz₂⟩, hvi⟩
    have hp_mem :
        z.fst.ofLp ∈ Set.range (fun p : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑p.weights) := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      exact ⟨Set.mem_iInter.mpr hz₁.1, hz₁.2⟩
    have hq_mem :
        z.snd.ofLp ∈ Set.range (fun q : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑q.weights) := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      exact ⟨Set.mem_iInter.mpr hz₂.1, hz₂.2⟩
    obtain ⟨p, hp⟩ := hp_mem
    obtain ⟨q, hq⟩ := hq_mem
    refine ⟨p, q, fun i ↦ congr_fun hp.symm i, fun j ↦ congr_fun hq.symm j, ?_⟩
    intro p' _ q' _
    have hleft : GameTheory.matrixBilinearPayoff (fun i j ↦ A i j) p q ≤
        GameTheory.matrixBilinearPayoff (fun i j ↦ A i j) p' q := by
      let w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
        WithLp.toLp 2 (WithLp.toLp 2 (⇑p'.weights), z.snd)
      have hw : w ∈ matrixGameSet n m := by
        refine ⟨⟨fun i ↦ p'.weights_nonneg i, p'.total_of_fintype⟩, hz₂⟩
      have h0 := hvi w hw
      rw [hinner_id] at h0
      simp only [GameTheory.matrixBilinearPayoff_apply, ← hp, ← hq, w, WithLp.toLp_fst,
        WithLp.toLp_snd, PiLp.toLp_apply] at h0 ⊢
      linarith
    have hright : GameTheory.matrixBilinearPayoff (fun i j ↦ A i j) p q' ≤
        GameTheory.matrixBilinearPayoff (fun i j ↦ A i j) p q := by
      let w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
        WithLp.toLp 2 (z.fst, WithLp.toLp 2 (⇑q'.weights))
      have hw : w ∈ matrixGameSet n m := by
        refine ⟨hz₁, ⟨fun j ↦ q'.weights_nonneg j, q'.total_of_fintype⟩⟩
      have h0 := hvi w hw
      rw [hinner_id] at h0
      simp only [GameTheory.matrixBilinearPayoff_apply, ← hp, ← hq, w, WithLp.toLp_fst,
        WithLp.toLp_snd, PiLp.toLp_apply] at h0 ⊢
      linarith
    exact hright.trans hleft
  · rintro ⟨p, q, hp, hq, hsaddle⟩
    have hz₁ : z.fst ∈ simplexSet n :=
      ⟨fun i ↦ by rw [hp]; exact p.weights_nonneg i,
       by simp only [hp, p.total_of_fintype]⟩
    have hz₂ : z.snd ∈ simplexSet m :=
      ⟨fun j ↦ by rw [hq]; exact q.weights_nonneg j,
       by simp only [hq, q.total_of_fintype]⟩
    refine ⟨⟨hz₁, hz₂⟩, fun w ⟨hw₁, hw₂⟩ ↦ ?_⟩
    rw [hinner_id]
    have hp'_mem :
        w.fst.ofLp ∈ Set.range (fun r : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑r.weights) := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      exact ⟨Set.mem_iInter.mpr hw₁.1, hw₁.2⟩
    have hq'_mem :
        w.snd.ofLp ∈ Set.range (fun r : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑r.weights) := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      exact ⟨Set.mem_iInter.mpr hw₂.1, hw₂.2⟩
    obtain ⟨p', hp'⟩ := hp'_mem
    obtain ⟨q', hq'⟩ := hq'_mem
    have h1 : GameTheory.matrixBilinearPayoff (fun i j ↦ A i j) p q ≤
        GameTheory.matrixBilinearPayoff (fun i j ↦ A i j) p' q := hsaddle p' trivial q trivial
    have h2 : GameTheory.matrixBilinearPayoff (fun i j ↦ A i j) p q' ≤
        GameTheory.matrixBilinearPayoff (fun i j ↦ A i j) p q := hsaddle p trivial q' trivial
    simp only [GameTheory.matrixBilinearPayoff_apply] at h1 h2
    have hsum1 : ∑ i : Fin n, ∑ j : Fin m, w.fst i * A i j * z.snd j =
        ∑ i : Fin n, ∑ j : Fin m, p'.weights i * A i j * q.weights j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← congr_fun hp' i, hq j]
    have hsum2 : ∑ i : Fin n, ∑ j : Fin m, z.fst i * A i j * w.snd j =
        ∑ i : Fin n, ∑ j : Fin m, p.weights i * A i j * q'.weights j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hp i, ← congr_fun hq' j]
    rw [hsum1, hsum2]
    linarith

/-- Nonemptiness of the solution set $\mathcal{S} = (F + N_{\Delta_n \times \Delta_m})^{-1}(0)$ for
every finite $n \times m$ matrix game ($n, m \ge 1$), deduced from von Neumann's minimax theorem
(`GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff`). -/
theorem nonempty_zeroSet_matrixGame (n m : ℕ) [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) ℝ) :
    (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun (matrixGameOp A))
        (VariationalAnalysis.convexNormalCone (matrixGameSet n m)))).Nonempty := by
  obtain ⟨p, q, hsaddle⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff (fun i j ↦ A i j)
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (⇑p.weights), WithLp.toLp 2 (⇑q.weights)), ?_⟩
  rw [mem_zeroSet_matrixGame_iff_exists_saddlePoint]
  exact ⟨p, q, fun _ ↦ rfl, fun _ ↦ rfl, hsaddle⟩

/-- Application of Algorithm 3 (`th_tseng`) to the bilinear matrix game `(prob:mg)`–`(eq:def.fbnum)`
with $F(x, y) = (Ay, -A^\top x)$, $B = N_{\Delta_n \times \Delta_m}$, $C = D = \mathcal{H}$, and
$L = \|A\|_2 > 0$. -/
theorem th_tseng_matrixGame (n m : ℕ) [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : 0 < ‖A‖) {σ : ℝ} {α β : ℕ → ℝ}
    {x y v : ℕ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hseq : IsTsengSeq Set.univ (matrixGameOp A)
      (VariationalAnalysis.convexNormalCone (matrixGameSet n m)) σ ‖A‖ α β x y v)
    (hab : IsBoundedAndL2Inertial α β) :
    let S : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
      MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (MonotoneOperator.ofFun (matrixGameOp A))
          (VariationalAnalysis.convexNormalCone (matrixGameSet n m)))
    let d₀ : ℝ := ‖Metric.nearestPointProj S (x 0) - x 0‖
    let Ω : ℝ :=
      (1 + alphaBar α) * ((1 + betaBar β) * (1 + alphaBar α * (1 + betaBar β)) + sBar β)
    (Tendsto x atTop (𝓝 (Metric.nearestPointProj S (x 0))) ∧
      Tendsto y atTop (𝓝 (Metric.nearestPointProj S (x 0)))) ∧
    ∀ k, ∃ j ≤ k,
      v j ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun (matrixGameOp A))
        (VariationalAnalysis.convexNormalCone (matrixGameSet n m)) (y j) ∧
      ‖v j‖ ≤
        (2 * d₀ * ‖A‖ / Real.sqrt ((k : ℝ) + 1)) * (Real.sqrt Ω / ((1 - σ ^ 2) * σ)) := by
  have h := th_tseng
    (MonotoneOperator.isMaximalMonotone_convexNormalCone (nonempty_matrixGameSet n m)
      (isClosed_matrixGameSet n m) (convex_matrixGameSet n m))
    Set.univ_nonempty isClosed_univ convex_univ (Set.subset_univ _) (Set.subset_univ _)
    (isMonotoneOperatorOn_matrixGameOp A Set.univ) hA
    (fun a b _ _ ↦ norm_matrixGameOp_sub_le A a b)
    (by rw [MonotoneOperator.ofFunOn_univ]; exact nonempty_zeroSet_matrixGame n m A)
    hseq hab
  simpa only [MonotoneOperator.ofFunOn_univ] using h

end MatrixGameEquivalence

/-! ### Non-Vacuity Joint Domain Witnesses for Algorithms 1–4 -/

section NonVacuityWitnesses

/-- Joint intended-domain witness for Algorithm 1 (`IsInertialPPASeq`, `th_sconv`, `th_pcom`) with
strictly positive square-summable second inertial weights $\beta_k = 1/(k+2) > 0$, $\alpha_k = 1/4$,
and $\sigma = 1/2$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_inertialPPA_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (σ : ℝ) (α β lam : ℕ → ℝ)
      (x y v : ℕ → EuclideanSpace ℝ (Fin 2)) (ε : ℕ → ℝ),
      MonotoneOperator.IsMaximalMonotone T ∧
      (MonotoneOperator.zeroSet T).Nonempty ∧
      0 < σ ∧ σ < 1 ∧
      (∀ k, 0 < β k) ∧
      IsInertialPPASeq T σ α β lam x y v ε ∧
      IsBoundedAndL2Inertial α β ∧
      Tendsto x atTop (𝓝 (Metric.nearestPointProj (MonotoneOperator.zeroSet T) (x 0))) ∧
      Tendsto y atTop (𝓝 (Metric.nearestPointProj (MonotoneOperator.zeroSet T) (x 0))) := by
  let H := EuclideanSpace ℝ (Fin 2)
  let T : H → Set H := MonotoneOperator.ofFun id
  let α : ℕ → ℝ := fun _ ↦ 1 / 4
  let β : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let lam : ℕ → ℝ := fun _ ↦ 1
  have hT_max : MonotoneOperator.IsMaximalMonotone T :=
    MonotoneOperator.isMaximalMonotone_ofFun_id
  have hS_ne : (MonotoneOperator.zeroSet T).Nonempty := ⟨0, by simp [T]⟩
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ by positivity
  have hab : IsBoundedAndL2Inertial α β := by
    rw [isBoundedAndL2Inertial_iff]
    refine ⟨fun _ ↦ by norm_num, ⟨1 / 4, ?_⟩, fun k ↦ (hβ_pos k).le, ?_⟩
    · rintro _ ⟨_, rfl⟩; exact le_rfl
    · have hsum : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
        have hbase : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
          Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
        simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hsum
      dsimp only [β]
      rw [one_div_pow]
      gcongr
      linarith
  obtain ⟨x, y, v, ε, _, hseq⟩ := cor_2_exists_infinite_seq hT_max
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    α β lam (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0))
    (fun _ ↦ by norm_num) (fun k ↦ (hβ_pos k).le) (fun _ ↦ zero_lt_one)
  obtain ⟨hx_conv, hy_conv⟩ := th_sconv hT_max hS_ne hseq hab zero_lt_one (fun _ ↦ le_rfl)
  exact ⟨T, 1 / 2, α, β, lam, x, y, v, ε, hT_max, hS_ne, by norm_num, by norm_num,
    hβ_pos, hseq, hab, hx_conv, hy_conv⟩

/-- Joint intended-domain witness for Algorithm 2 (`IsKorpSeq`, `th_korp`) and Algorithm 3
(`IsTsengSeq`, `th_tseng`) on the $2 \times 2$ matching pennies matrix game
$A = \begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$ with $L = \|A\|_2 > 0$. -/
theorem exists_nontrivial_tseng_and_korp_matrixGame_witness :
    let H := WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (α β : ℕ → ℝ)
      (xT yT vT xK yK yTildeK qK vK : ℕ → H) (εK : ℕ → ℝ),
      0 < ‖A‖ ∧ 0 < σ ∧ σ < 1 ∧
      IsBoundedAndL2Inertial α β ∧
      IsTsengSeq Set.univ (matrixGameOp A)
        (VariationalAnalysis.convexNormalCone (matrixGameSet 2 2)) σ ‖A‖ α β xT yT vT ∧
      IsKorpSeq (matrixGameSet 2 2) (matrixGameOp A) σ ‖A‖ α β xK yK yTildeK qK vK εK := by
  intro H
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then -1 else 1
  have hA_pos : 0 < ‖A‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖A‖ = 0 := le_antisymm hle (norm_nonneg _)
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    have hmul := Matrix.l2_opNorm_mulVec A e₀
    rw [h0, zero_mul] at hmul
    have hvec0 : (WithLp.toLp 2 (A *ᵥ e₀.ofLp) : EuclideanSpace ℝ (Fin 2)) = 0 :=
      norm_le_zero_iff.mp hmul
    have hcoord := congr_fun (congr_arg WithLp.ofLp hvec0) 0
    simp [A, e₀, Matrix.mulVec, dotProduct] at hcoord
  let α : ℕ → ℝ := fun _ ↦ 1 / 4
  let β : ℕ → ℝ := fun _ ↦ 0
  have hab : IsBoundedAndL2Inertial α β :=
    (rm_ab_zero_beta (fun _ ↦ by norm_num) ⟨1 / 4, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩).1
  obtain ⟨xT, yT, vT, _, hseqT⟩ := exists_tsengSeq Set.univ (matrixGameOp A)
    (VariationalAnalysis.convexNormalCone (matrixGameSet 2 2))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hA_pos α β 0
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
  obtain ⟨xK, yK, yTildeK, qK, vK, εK, _, hseqK⟩ := exists_korpSeq (matrixGameSet 2 2)
    (matrixGameOp A) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hA_pos
    α β 0 (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
  exact ⟨A, 1 / 2, α, β, xT, yT, vT, xK, yK, yTildeK, qK, vK, εK,
    hA_pos, by norm_num, by norm_num, hab, hseqT, hseqK⟩

/-- Joint intended-domain witness for Algorithm 4 (`IsFBSeq`, `th_fb_main`) on
`EuclideanSpace ℝ (Fin 2)` with $F(x) = 2x$ (`IsCocoerciveOn Set.univ 2⁻¹ F`) and
$B = N_{\Delta_2}$. -/
theorem exists_nontrivial_fb_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    ∃ (F : H → H) (B : H → Set H) (σ L : ℝ) (α β : ℕ → ℝ)
      (x y v : ℕ → H) (ε : ℕ → ℝ),
      MonotoneOperator.IsMaximalMonotone B ∧
      0 < L ∧ MonotoneOperator.IsCocoerciveOn Set.univ L⁻¹ F ∧
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd (MonotoneOperator.ofFun F) B)).Nonempty ∧
      IsBoundedAndL2Inertial α β ∧
      IsFBSeq (simplexSet 2) F B σ L α β x y v ε := by
  intro H
  let F : H → H := fun x ↦ (2 : ℝ) • x
  let B : H → Set H := VariationalAnalysis.convexNormalCone (simplexSet 2)
  have hB : MonotoneOperator.IsMaximalMonotone B :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone (nonempty_simplexSet 2)
      (isClosed_simplexSet 2) (convex_simplexSet 2)
  have hF_coco : MonotoneOperator.IsCocoerciveOn Set.univ (2 : ℝ)⁻¹ F :=
    MonotoneOperator.isCocoerciveOn_smul_id Set.univ zero_lt_two
  let xStar : H := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  have hxStar_mem : xStar ∈ simplexSet 2 :=
    ⟨fun _ ↦ by norm_num, by simp [xStar]⟩
  have hS_ne : (MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (MonotoneOperator.ofFun F) B)).Nonempty := by
    refine ⟨xStar, ?_⟩
    rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨F xStar, rfl, -F xStar, ?_, add_neg_cancel _⟩
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨hxStar_mem, fun y hy ↦ ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hd0 : (y - xStar).ofLp 0 = y.ofLp 0 - 1 / 2 := by
      rw [WithLp.ofLp_sub, Pi.sub_apply]
    have hd1 : (y - xStar).ofLp 1 = y.ofLp 1 - 1 / 2 := by
      rw [WithLp.ofLp_sub, Pi.sub_apply]
    have hg0 : (-F xStar).ofLp 0 = -1 := by
      rw [WithLp.ofLp_neg, Pi.neg_apply]; dsimp only [F]; rw [PiLp.smul_apply]
      simp [xStar]
    have hg1 : (-F xStar).ofLp 1 = -1 := by
      rw [WithLp.ofLp_neg, Pi.neg_apply]; dsimp only [F]; rw [PiLp.smul_apply]
      simp [xStar]
    simp only [RCLike.inner_apply, conj_trivial, hd0, hd1, hg0, hg1]
    have hysum : y.ofLp 0 + y.ofLp 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2
    calc (y.ofLp 0 - 1 / 2) * -1 + (y.ofLp 1 - 1 / 2) * -1
        = 1 - (y.ofLp 0 + y.ofLp 1) := by ring
      _ = 0 := by rw [hysum, sub_self]
      _ ≤ 0 := le_rfl
  let α : ℕ → ℝ := fun _ ↦ 1 / 4
  let β : ℕ → ℝ := fun _ ↦ 0
  have hab : IsBoundedAndL2Inertial α β :=
    (rm_ab_zero_beta (fun _ ↦ by norm_num) ⟨1 / 4, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩).1
  obtain ⟨x, y, v, ε, _, hseq⟩ := exists_fbSeq (simplexSet 2) F B
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_two α β 0
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)
  exact ⟨F, B, 1 / 2, 2, α, β, x, y, v, ε, hB, zero_lt_two, hF_coco, hS_ne, hab, hseq⟩

end NonVacuityWitnesses

end Papers.arxiv_2407_03485
