module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.Closeds

/-!
# Euclidean Block Operators, Set Excess, and Contractive Matrix Fixed Points

Formalizes the finite-dimensional Euclidean spaces, block-matrix decomposition and transpose
(adjoint) operations, Minkowski set operations, set excess `excess` (denoted `e(\mathcal{A},
\mathcal{B})` in the paper), and Hausdorff-metric fixed-point contraction on nonempty compact
operator sets for `arXiv:2403.11687v1` (Section 2 and Appendix B).

## Main declarations

- `Papers.arxiv_2403_11687.Euc`, `Papers.arxiv_2403_11687.EucSum`,
  `Papers.arxiv_2403_11687.eucEquiv`, `Papers.arxiv_2403_11687.eucSumEquiv`: canonical
  Euclidean spaces $\mathbb{R}^p$ and $\mathbb{R}^{p_1 + p_2}$ with isometric direct-sum
  equivalence.
- `Papers.arxiv_2403_11687.block₁`, `Papers.arxiv_2403_11687.block₂`,
  `Papers.arxiv_2403_11687.blockJoin`, `Papers.arxiv_2403_11687.blockLift`,
  `Papers.arxiv_2403_11687.norm_block_sq_eq_of_dim_one`: block decomposition, block join, and
  exact Pythagorean norm identity in codimension `1`.
- `Papers.arxiv_2403_11687.linv`, `Papers.arxiv_2403_11687.isUnit_one_sub_of_norm_lt_one`,
  `Papers.arxiv_2403_11687.norm_linv_one_sub_le`, `Papers.arxiv_2403_11687.norm_adjoint`:
  operator inversion via Neumann series and adjoint operator norm equality.
- `Papers.arxiv_2403_11687.setAdd`, `Papers.arxiv_2403_11687.setMul`,
  `Papers.arxiv_2403_11687.setAdjoint`, `Papers.arxiv_2403_11687.setInv`,
  `Papers.arxiv_2403_11687.setSupNorm`, `Papers.arxiv_2403_11687.affineSetMap`,
  `Papers.arxiv_2403_11687.nonempty_setAdd`, `Papers.arxiv_2403_11687.isCompact_setAdd`,
  `Papers.arxiv_2403_11687.nonempty_setAdjoint`, `Papers.arxiv_2403_11687.isCompact_setAdjoint`:
  Minkowski operations, supremum operator norm, and block-affine set action \eqref{eq:matrixaffine}.
- `Papers.arxiv_2403_11687.excess`, `Papers.arxiv_2403_11687.excess_singleton_zero`,
  `Papers.arxiv_2403_11687.exists_dist_eq_infDist_of_isCompact`,
  `Papers.arxiv_2403_11687.excess_setAdjoint`, `Papers.arxiv_2403_11687.excess_triangle`,
  `Papers.arxiv_2403_11687.excess_add_le`, `Papers.arxiv_2403_11687.excess_mul_left_le`,
  `Papers.arxiv_2403_11687.excess_mul_right_le`, `Papers.arxiv_2403_11687.excess_mono_right`,
  `Papers.arxiv_2403_11687.excess_inv_le`, `Papers.arxiv_2403_11687.excess_block₁_le`,
  `Papers.arxiv_2403_11687.excess_block₂_le`,
  `Papers.arxiv_2403_11687.setSupNorm_affineSetMap_le`,
  `Papers.arxiv_2403_11687.excess_affineSetMap_left_le`,
  `Papers.arxiv_2403_11687.excess_affineSetMap_right_le`: excess and all seven items of Lemma
  `lm:gapprop`.
- `Papers.arxiv_2403_11687.affineCompactMap`,
  `Papers.arxiv_2403_11687.contractingWith_affineCompactMap`,
  `Papers.arxiv_2403_11687.existsUnique_fixedPoint_affineCompactMap`: contractive self-map and
  unique fixed point on `TopologicalSpace.NonemptyCompacts` for $\D{w}^{\fix}(\lambda)$.

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Section 2 (`sec:prel`, lines 181–197): Euclidean spaces, block projections, Minkowski set
    operations, sup-norm, and eq \eqref{eq:matrixaffine}.
  - Definition 2.2 (lines 223–228): `Papers.arxiv_2403_11687.excess`.
  - Lemma `lm:gapprop` (lines 822–858): `excess_triangle`, `excess_add_le`, `excess_mul_left_le`,
    `excess_mul_right_le`, `excess_mono_right`, `excess_inv_le`, `excess_block₁_le`,
    `excess_block₂_le`, `setSupNorm_affineSetMap_le`, `excess_affineSetMap_left_le`, and
    `excess_affineSetMap_right_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric TopologicalSpace Topology

/-! ### Euclidean Spaces and Block Operators -/

/-- Canonical `p`-dimensional Euclidean space $\mathbb{R}^p$. -/
abbrev Euc (p : ℕ) : Type := EuclideanSpace ℝ (Fin p)

/-- Canonical `L²` direct sum $\mathbb{R}^{p_1} \times \mathbb{R}^{p_2}$. -/
abbrev EucSum (p₁ p₂ : ℕ) : Type := WithLp 2 (Euc p₁ × Euc p₂)

/-- Continuous linear equivalence between `Euc p` and `Fin p → ℝ`. -/
def eucEquiv (p : ℕ) : Euc p ≃L[ℝ] (Fin p → ℝ) where
  toLinearEquiv := WithLp.linearEquiv 2 ℝ (Fin p → ℝ)
  continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)
  continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)

private lemma eucSum_eq_of_eq {p₁ p₂ : ℕ} {x y : EucSum p₁ p₂}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Canonical linear isometry equivalence `EucSum p₁ p₂ ≃ₗᵢ[ℝ] Euc (p₁ + p₂)`. -/
def eucSumEquiv (p₁ p₂ : ℕ) : EucSum p₁ p₂ ≃ₗᵢ[ℝ] Euc (p₁ + p₂) where
  toFun z := WithLp.toLp 2 (fun i ↦ Fin.addCases z.fst z.snd i)
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ w (Fin.castAdd p₂ i)),
     WithLp.toLp 2 (fun j ↦ w (Fin.natAdd p₁ j)))
  left_inv z := by
    refine eucSum_eq_of_eq ?_ ?_ <;> (ext i; simp)
  right_inv w := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  map_add' x y := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  map_smul' c x := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  norm_map' z := by
    have h1 : ‖(WithLp.toLp 2 (fun i ↦ Fin.addCases z.fst z.snd i) : Euc (p₁ + p₂))‖ ^ 2 =
        ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- First canonical inclusion into `EucSum p₁ p₂`. -/
def inl2 (p₁ p₂ : ℕ) : Euc p₁ →L[ℝ] EucSum p₁ p₂ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p₁) (Euc p₂)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Euc p₁) (Euc p₂))

/-- Second canonical inclusion into `EucSum p₁ p₂`. -/
def inr2 (p₁ p₂ : ℕ) : Euc p₂ →L[ℝ] EucSum p₁ p₂ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p₁) (Euc p₂)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Euc p₁) (Euc p₂))

/-- First canonical projection out of `EucSum p₁ p₂`. -/
def fst2 (p₁ p₂ : ℕ) : EucSum p₁ p₂ →L[ℝ] Euc p₁ :=
  WithLp.fstL 2 ℝ (Euc p₁) (Euc p₂)

/-- Second canonical projection out of `EucSum p₁ p₂`. -/
def snd2 (p₁ p₂ : ℕ) : EucSum p₁ p₂ →L[ℝ] Euc p₂ :=
  WithLp.sndL 2 ℝ (Euc p₁) (Euc p₂)

@[simp] lemma inl2_apply (p₁ p₂ : ℕ) (x : Euc p₁) :
    inl2 p₁ p₂ x = WithLp.toLp 2 (x, 0) := rfl

@[simp] lemma inr2_apply (p₁ p₂ : ℕ) (y : Euc p₂) :
    inr2 p₁ p₂ y = WithLp.toLp 2 (0, y) := rfl

@[simp] lemma fst2_apply (p₁ p₂ : ℕ) (z : EucSum p₁ p₂) : fst2 p₁ p₂ z = z.fst := rfl

@[simp] lemma snd2_apply (p₁ p₂ : ℕ) (z : EucSum p₁ p₂) : snd2 p₁ p₂ z = z.snd := rfl

lemma norm_inl2_eq (p₁ p₂ : ℕ) (x : Euc p₁) : ‖inl2 p₁ p₂ x‖ = ‖x‖ := by
  have h : ‖WithLp.toLp 2 (x, (0 : Euc p₂))‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma norm_inr2_eq (p₁ p₂ : ℕ) (y : Euc p₂) : ‖inr2 p₁ p₂ y‖ = ‖y‖ := by
  have h : ‖WithLp.toLp 2 ((0 : Euc p₁), y)‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

lemma norm_fst2_le (p₁ p₂ : ℕ) (z : EucSum p₁ p₂) : ‖fst2 p₁ p₂ z‖ ≤ ‖z‖ := by
  have h : ‖z.fst‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg ‖z.snd‖)
  exact (sq_le_sq₀ (norm_nonneg z.fst) (norm_nonneg z)).mp h

lemma norm_snd2_le (p₁ p₂ : ℕ) (z : EucSum p₁ p₂) : ‖snd2 p₁ p₂ z‖ ≤ ‖z‖ := by
  have h : ‖z.snd‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg ‖z.fst‖)
  exact (sq_le_sq₀ (norm_nonneg z.snd) (norm_nonneg z)).mp h

/-- First block component $A_1 \in \mathbb{R}^{d \times p_1}$ of $[A_1, A_2]$. -/
def block₁ {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EucSum p₁ p₂ →L[ℝ] F) : Euc p₁ →L[ℝ] F :=
  A.comp (inl2 p₁ p₂)

/-- Second block component $A_2 \in \mathbb{R}^{d \times p_2}$ of $[A_1, A_2]$. -/
def block₂ {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EucSum p₁ p₂ →L[ℝ] F) : Euc p₂ →L[ℝ] F :=
  A.comp (inr2 p₁ p₂)

/-- Horizontal block concatenation $[A_1, A_2]$ acting on `EucSum p₁ p₂`. -/
def blockJoin {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : Euc p₁ →L[ℝ] F) (A₂ : Euc p₂ →L[ℝ] F) : EucSum p₁ p₂ →L[ℝ] F :=
  A₁.comp (fst2 p₁ p₂) + A₂.comp (snd2 p₁ p₂)

@[simp] lemma block₁_apply {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EucSum p₁ p₂ →L[ℝ] F) (x : Euc p₁) :
    block₁ A x = A (inl2 p₁ p₂ x) := rfl

@[simp] lemma block₂_apply {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EucSum p₁ p₂ →L[ℝ] F) (y : Euc p₂) :
    block₂ A y = A (inr2 p₁ p₂ y) := rfl

@[simp] lemma blockJoin_apply {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : Euc p₁ →L[ℝ] F) (A₂ : Euc p₂ →L[ℝ] F) (z : EucSum p₁ p₂) :
    blockJoin A₁ A₂ z = A₁ z.fst + A₂ z.snd := rfl

@[simp] lemma block₁_blockJoin {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : Euc p₁ →L[ℝ] F) (A₂ : Euc p₂ →L[ℝ] F) :
    block₁ (blockJoin A₁ A₂) = A₁ := by
  ext x; simp

@[simp] lemma block₂_blockJoin {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : Euc p₁ →L[ℝ] F) (A₂ : Euc p₂ →L[ℝ] F) :
    block₂ (blockJoin A₁ A₂) = A₂ := by
  ext y; simp

@[simp] lemma blockJoin_block₁_block₂ {p₁ p₂ : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : EucSum p₁ p₂ →L[ℝ] F) :
    blockJoin (block₁ A) (block₂ A) = A := by
  ext z
  simp only [blockJoin_apply, block₁, block₂, ContinuousLinearMap.comp_apply,
    inl2_apply, inr2_apply, ← map_add]
  congr 1
  exact eucSum_eq_of_eq (by simp) (by simp)

lemma continuous_block₁ {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (block₁ (p₁ := p₁) (p₂ := p₂) (F := F)) :=
  (ContinuousLinearMap.compL ℝ (Euc p₁) (EucSum p₁ p₂) F).flip (inl2 p₁ p₂) |>.continuous

lemma continuous_block₂ {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (block₂ (p₁ := p₁) (p₂ := p₂) (F := F)) :=
  (ContinuousLinearMap.compL ℝ (Euc p₂) (EucSum p₁ p₂) F).flip (inr2 p₁ p₂) |>.continuous

lemma continuous_blockJoin {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun p : (Euc p₁ →L[ℝ] F) × (Euc p₂ →L[ℝ] F) ↦ blockJoin p.1 p.2) :=
  ((ContinuousLinearMap.compL ℝ (EucSum p₁ p₂) (Euc p₁) F).flip (fst2 p₁ p₂)).continuous.comp
    continuous_fst |>.add <|
    ((ContinuousLinearMap.compL ℝ (EucSum p₁ p₂) (Euc p₂) F).flip (snd2 p₁ p₂)).continuous.comp
      continuous_snd

lemma norm_block₁_le {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EucSum p₁ p₂ →L[ℝ] F) : ‖block₁ A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
    calc ‖block₁ A x‖ = ‖A (inl2 p₁ p₂ x)‖ := rfl
      _ ≤ ‖A‖ * ‖inl2 p₁ p₂ x‖ := A.le_opNorm _
      _ = ‖A‖ * ‖x‖ := by rw [norm_inl2_eq]

lemma norm_block₂_le {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EucSum p₁ p₂ →L[ℝ] F) : ‖block₂ A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ by
    calc ‖block₂ A y‖ = ‖A (inr2 p₁ p₂ y)‖ := rfl
      _ ≤ ‖A‖ * ‖inr2 p₁ p₂ y‖ := A.le_opNorm _
      _ = ‖A‖ * ‖y‖ := by rw [norm_inr2_eq]

lemma norm_blockJoin_le {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : Euc p₁ →L[ℝ] F) (A₂ : Euc p₂ →L[ℝ] F) :
    ‖blockJoin A₁ A₂‖ ≤ ‖A₁‖ + ‖A₂‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦
    calc ‖A₁ z.fst + A₂ z.snd‖
        ≤ ‖A₁ z.fst‖ + ‖A₂ z.snd‖ := norm_add_le _ _
      _ ≤ ‖A₁‖ * ‖z.fst‖ + ‖A₂‖ * ‖z.snd‖ :=
          add_le_add (A₁.le_opNorm _) (A₂.le_opNorm _)
      _ ≤ ‖A₁‖ * ‖z‖ + ‖A₂‖ * ‖z‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (norm_fst2_le p₁ p₂ z) (norm_nonneg A₁))
            (mul_le_mul_of_nonneg_left (norm_snd2_le p₁ p₂ z) (norm_nonneg A₂))
      _ = (‖A₁‖ + ‖A₂‖) * ‖z‖ := by ring

lemma norm_blockJoin_sq_le {p₁ p₂ : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A₁ : Euc p₁ →L[ℝ] F) (A₂ : Euc p₂ →L[ℝ] F) :
    ‖blockJoin A₁ A₂‖ ^ 2 ≤ ‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 := by
  have hnorm : ‖blockJoin A₁ A₂‖ ≤ √(‖A₁‖ ^ 2 + ‖A₂‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
    have hcs : (‖A₁‖ * ‖z.fst‖ + ‖A₂‖ * ‖z.snd‖) ^ 2 ≤
        (‖A₁‖ ^ 2 + ‖A₂‖ ^ 2) * (‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2) := by
      nlinarith [sq_nonneg (‖A₁‖ * ‖z.snd‖ - ‖A₂‖ * ‖z.fst‖)]
    rw [← WithLp.prod_norm_sq_eq_of_L2] at hcs
    have h1 : ‖A₁ z.fst + A₂ z.snd‖ ≤ ‖A₁‖ * ‖z.fst‖ + ‖A₂‖ * ‖z.snd‖ :=
      (norm_add_le _ _).trans (add_le_add (A₁.le_opNorm _) (A₂.le_opNorm _))
    have h2 : ‖A₁‖ * ‖z.fst‖ + ‖A₂‖ * ‖z.snd‖ ≤ √(‖A₁‖ ^ 2 + ‖A₂‖ ^ 2) * ‖z‖ := by
      rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hcs
    exact h1.trans h2
  calc ‖blockJoin A₁ A₂‖ ^ 2
      ≤ (√(‖A₁‖ ^ 2 + ‖A₂‖ ^ 2)) ^ 2 := by gcongr
    _ = ‖A₁‖ ^ 2 + ‖A₂‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- Exact Pythagorean norm identity `‖A‖^2 = ‖block₁ A‖^2 + ‖block₂ A‖^2` for codimension `1`. -/
theorem norm_block_sq_eq_of_dim_one {p₁ p₂ : ℕ} (A : EucSum p₁ p₂ →L[ℝ] Euc 1) :
    ‖A‖ ^ 2 = ‖block₁ A‖ ^ 2 + ‖block₂ A‖ ^ 2 := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← blockJoin_block₁_block₂ A]
    exact norm_blockJoin_sq_le (block₁ A) (block₂ A)
  · obtain ⟨x₁, hx₁, hx₁_eq⟩ :=
      (isCompact_closedBall (0 : Euc p₁) 1).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩
        (continuous_norm.comp (block₁ A).continuous).continuousOn
    obtain ⟨x₂, hx₂, hx₂_eq⟩ :=
      (isCompact_closedBall (0 : Euc p₂) 1).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩
        (continuous_norm.comp (block₂ A).continuous).continuousOn
    rw [Metric.mem_closedBall, dist_zero_right] at hx₁ hx₂
    have hA1 : ‖block₁ A‖ ≤ ‖block₁ A x₁‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
        rcases eq_or_ne y 0 with rfl | hy
        · simp only [map_zero, norm_zero, mul_zero, le_refl]
        · have hy' : (‖y‖⁻¹ • y) ∈ Metric.closedBall (0 : Euc p₁) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg
              (norm_nonneg y), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
          have hmax := hx₁_eq hy'
          change ‖block₁ A (‖y‖⁻¹ • y)‖ ≤ ‖block₁ A x₁‖ at hmax
          rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg y)] at hmax
          exact ((inv_mul_le_iff₀ (norm_pos_iff.mpr hy)).mp hmax).trans_eq (mul_comm _ _)
    have hA2 : ‖block₂ A‖ ≤ ‖block₂ A x₂‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
        rcases eq_or_ne y 0 with rfl | hy
        · simp only [map_zero, norm_zero, mul_zero, le_refl]
        · have hy' : (‖y‖⁻¹ • y) ∈ Metric.closedBall (0 : Euc p₂) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg
              (norm_nonneg y), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
          have hmax := hx₂_eq hy'
          change ‖block₂ A (‖y‖⁻¹ • y)‖ ≤ ‖block₂ A x₂‖ at hmax
          rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg y)] at hmax
          exact ((inv_mul_le_iff₀ (norm_pos_iff.mpr hy)).mp hmax).trans_eq (mul_comm _ _)
    let s₁ : ℝ := if 0 ≤ (block₁ A x₁) 0 then 1 else -1
    let s₂ : ℝ := if 0 ≤ (block₂ A x₂) 0 then 1 else -1
    let u₁ : Euc p₁ := (s₁ * ‖block₁ A x₁‖) • x₁
    let u₂ : Euc p₂ := (s₂ * ‖block₂ A x₂‖) • x₂
    let z : EucSum p₁ p₂ := WithLp.toLp 2 (u₁, u₂)
    have hnorm1 : ∀ v : Euc 1, ‖v‖ = |v 0| := fun v ↦ by
      rw [EuclideanSpace.norm_eq]
      simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
    have hval1 : (block₁ A u₁) 0 = ‖block₁ A x₁‖ ^ 2 := by
      simp only [u₁, map_smul, PiLp.smul_apply, smul_eq_mul, hnorm1, s₁]
      by_cases hs : 0 ≤ (block₁ A x₁) 0
      · have hs1 : (if 0 ≤ (block₁ A x₁) 0 then (1 : ℝ) else -1) = 1 := ite_eq_left hs
        rw [hs1, abs_of_nonneg hs]; ring
      · have hs1 : (if 0 ≤ (block₁ A x₁) 0 then (1 : ℝ) else -1) = -1 := ite_eq_right hs
        rw [hs1, abs_of_nonpos (le_of_not_ge hs)]; ring
    have hval2 : (block₂ A u₂) 0 = ‖block₂ A x₂‖ ^ 2 := by
      simp only [u₂, map_smul, PiLp.smul_apply, smul_eq_mul, hnorm1, s₂]
      by_cases hs : 0 ≤ (block₂ A x₂) 0
      · have hs2 : (if 0 ≤ (block₂ A x₂) 0 then (1 : ℝ) else -1) = 1 := ite_eq_left hs
        rw [hs2, abs_of_nonneg hs]; ring
      · have hs2 : (if 0 ≤ (block₂ A x₂) 0 then (1 : ℝ) else -1) = -1 := ite_eq_right hs
        rw [hs2, abs_of_nonpos (le_of_not_ge hs)]; ring
    have hAz : ‖A z‖ = ‖block₁ A x₁‖ ^ 2 + ‖block₂ A x₂‖ ^ 2 := by
      have hdecomp : A z = block₁ A u₁ + block₂ A u₂ := by
        simpa [z] using
          ((blockJoin_apply (block₁ A) (block₂ A) z).symm.trans
            (DFunLike.congr_fun (blockJoin_block₁_block₂ A) z)).symm
      rw [hdecomp, hnorm1, PiLp.add_apply, hval1, hval2, abs_of_nonneg (by positivity)]
    have hz_norm : ‖z‖ ^ 2 ≤ ‖block₁ A x₁‖ ^ 2 + ‖block₂ A x₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      have hu₁ : ‖u₁‖ ^ 2 ≤ ‖block₁ A x₁‖ ^ 2 := by
        rw [norm_smul, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
        have hs₁ : ‖s₁‖ = 1 := by
          rw [Real.norm_eq_abs]
          dsimp only [s₁]
          split_ifs <;> simp
        rw [hs₁, one_mul, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [norm_nonneg x₁])
      have hu₂ : ‖u₂‖ ^ 2 ≤ ‖block₂ A x₂‖ ^ 2 := by
        rw [norm_smul, norm_mul, Real.norm_of_nonneg (norm_nonneg _)]
        have hs₂ : ‖s₂‖ = 1 := by
          rw [Real.norm_eq_abs]
          dsimp only [s₂]
          split_ifs <;> simp
        rw [hs₂, one_mul, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [norm_nonneg x₂])
      exact add_le_add hu₁ hu₂
    set S : ℝ := ‖block₁ A x₁‖ ^ 2 + ‖block₂ A x₂‖ ^ 2
    have hle_S : ‖block₁ A‖ ^ 2 + ‖block₂ A‖ ^ 2 ≤ S :=
      add_le_add
        (sq_le_sq' (by linarith [norm_nonneg (block₁ A)]) hA1)
        (sq_le_sq' (by linarith [norm_nonneg (block₂ A)]) hA2)
    rcases eq_or_lt_of_le (show 0 ≤ S by positivity) with hS0 | hSpos
    · have hzero : ‖block₁ A‖ ^ 2 + ‖block₂ A‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖block₁ A‖, sq_nonneg ‖block₂ A‖]
      rw [hzero]
      exact sq_nonneg _
    · have hAz_le : S ≤ ‖A‖ * √S := by
        calc S = ‖A z‖ := hAz.symm
          _ ≤ ‖A‖ * ‖z‖ := A.le_opNorm z
          _ ≤ ‖A‖ * √S := by
              gcongr
              rw [← Real.sqrt_sq (norm_nonneg z)]
              exact Real.sqrt_le_sqrt hz_norm
      have hS_sq : S ^ 2 ≤ ‖A‖ ^ 2 * S := by
        calc S ^ 2 ≤ (‖A‖ * √S) ^ 2 := by gcongr
          _ = ‖A‖ ^ 2 * (√S) ^ 2 := by ring
          _ = ‖A‖ ^ 2 * S := by rw [Real.sq_sqrt hSpos.le]
      rw [sq, sq] at hS_sq
      have hS_le_A : S ≤ ‖A‖ ^ 2 := by
        rw [sq]
        exact le_of_mul_le_mul_right hS_sq hSpos
      exact hle_S.trans hS_le_A

/-- Vertical block extension `[C ; [0, I_m]]` for the composite chain rule \eqref{eq:dphi}. -/
def blockLift {d m : ℕ} (C : EucSum d m →L[ℝ] Euc d) : EucSum d m →L[ℝ] EucSum d m :=
  (inl2 d m).comp C + (inr2 d m).comp (snd2 d m)

@[simp] lemma block₁_comp_blockLift {d m p : ℕ} (B : EucSum d m →L[ℝ] Euc p)
    (C : EucSum d m →L[ℝ] Euc d) :
    block₁ (B.comp (blockLift C)) = (block₁ B).comp (block₁ C) := by
  ext x
  have h1 : blockLift C (inl2 d m x) = inl2 d m (block₁ C x) :=
    eucSum_eq_of_eq (by simp [blockLift, block₁]) (by simp [blockLift])
  simp only [block₁, ContinuousLinearMap.comp_apply]
  rw [h1]
  rfl

@[simp] lemma block₂_comp_blockLift {d m p : ℕ} (B : EucSum d m →L[ℝ] Euc p)
    (C : EucSum d m →L[ℝ] Euc d) :
    block₂ (B.comp (blockLift C)) = (block₁ B).comp (block₂ C) + block₂ B := by
  ext y
  have h1 : blockLift C (inr2 d m y) = inl2 d m (block₂ C y) + inr2 d m y :=
    eucSum_eq_of_eq (by simp [blockLift, block₂]) (by simp [blockLift])
  simp only [block₂, block₁, ContinuousLinearMap.comp_apply]
  rw [h1, map_add]
  rfl

/-! ### Operator Inversion and Neumann Series Bounds -/

/-- Ring inverse `(A)⁻¹` on continuous linear endomorphisms `E →L[ℝ] E`. -/
noncomputable def linv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : E →L[ℝ] E :=
  Ring.inverse A

lemma linv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E) :
    linv A = Ring.inverse A := rfl

lemma isUnit_one_sub_of_norm_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (hA : ‖A‖ < 1) : IsUnit (1 - A) :=
  (Units.oneSub A hA).isUnit

lemma norm_linv_one_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {q : ℝ} (hq : ‖A‖ ≤ q) (hq1 : q < 1) :
    ‖linv (1 - A)‖ ≤ (1 - q)⁻¹ := by
  have hA1 : ‖A‖ < 1 := hq.trans_lt hq1
  have hq0 : 0 ≤ q := (norm_nonneg A).trans hq
  rw [linv_def, NormedRing.inverse_one_sub A hA1]
  have hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ q ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ A).trans
        (mul_le_mul ih hq (norm_nonneg A) (pow_nonneg hq0 n))
  have hsum_q : Summable (fun n : ℕ ↦ q ^ n) := summable_geometric_of_lt_one hq0 hq1
  have hsum_A : Summable (fun n : ℕ ↦ ‖A ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hsum_q
  calc ‖(↑(Units.oneSub A hA1)⁻¹ : E →L[ℝ] E)‖
      = ‖∑' n : ℕ, A ^ n‖ := rfl
    _ ≤ ∑' n : ℕ, ‖A ^ n‖ := norm_tsum_le_tsum_norm hsum_A
    _ ≤ ∑' n : ℕ, q ^ n := hsum_A.tsum_le_tsum hpow hsum_q
    _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1

lemma linv_sub_linv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →L[ℝ] E} (hA : IsUnit A) (hB : IsUnit B) :
    linv A - linv B = linv A * (B - A) * linv B := by
  simp only [linv_def]
  calc Ring.inverse A - Ring.inverse B
      = Ring.inverse A * 1 - 1 * Ring.inverse B := by simp
    _ = Ring.inverse A * (B * Ring.inverse B) - (Ring.inverse A * A) * Ring.inverse B := by
        rw [Ring.mul_inverse_cancel B hB, Ring.inverse_mul_cancel A hA]
    _ = Ring.inverse A * (B - A) * Ring.inverse B := by noncomm_ring

lemma adjoint_linv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    (linv A).adjoint = linv A.adjoint := by
  by_cases hA : IsUnit A
  · obtain ⟨u, rfl⟩ := hA
    let v : (E →L[ℝ] E)ˣ := ⟨(↑u : E →L[ℝ] E).adjoint, (↑u⁻¹ : E →L[ℝ] E).adjoint,
      by rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
           ← ContinuousLinearMap.mul_def, u.inv_mul]
         exact ContinuousLinearMap.adjoint_id (E := E),
      by rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
           ← ContinuousLinearMap.mul_def, u.mul_inv]
         exact ContinuousLinearMap.adjoint_id (E := E)⟩
    have huv : (↑u : E →L[ℝ] E).adjoint = ↑v := rfl
    have huinv : (↑u⁻¹ : E →L[ℝ] E).adjoint = ↑v⁻¹ := rfl
    rw [linv_def, Ring.inverse_unit, huinv, linv_def, huv, Ring.inverse_unit]
  · have hA_adj : ¬ IsUnit A.adjoint := by
      rintro ⟨v, hv⟩
      apply hA
      refine ⟨⟨A, (↑v⁻¹ : E →L[ℝ] E).adjoint, ?_, ?_⟩, rfl⟩
      · have h1 : A = (↑v : E →L[ℝ] E).adjoint := by
          simpa [ContinuousLinearMap.adjoint_adjoint] using
            (congrArg ContinuousLinearMap.adjoint hv).symm
        conv_lhs => rw [h1]
        rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
          ← ContinuousLinearMap.mul_def, v.inv_mul]
        exact ContinuousLinearMap.adjoint_id (E := E)
      · have h1 : A = (↑v : E →L[ℝ] E).adjoint := by
          simpa [ContinuousLinearMap.adjoint_adjoint] using
            (congrArg ContinuousLinearMap.adjoint hv).symm
        conv_lhs => rw [h1]
        rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
          ← ContinuousLinearMap.mul_def, v.mul_inv]
        exact ContinuousLinearMap.adjoint_id (E := E)
    simp [linv_def, Ring.inverse_non_unit _ hA, Ring.inverse_non_unit _ hA_adj]

lemma norm_adjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : E →L[ℝ] F) :
    ‖A.adjoint‖ = ‖A‖ :=
  ContinuousLinearMap.adjoint.norm_map A

/-! ### Minkowski Set Operations and Block-Affine Map -/

/-- Minkowski sum $\mathcal{A} + \mathcal{B}$ of two sets. -/
def setAdd {α : Type*} [Add α] (A B : Set α) : Set α :=
  Set.image2 (· + ·) A B

/-- Minkowski operator composition $\mathcal{C} \mathcal{A}$ of two sets of continuous linear
maps. -/
def setMul {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (C : Set (F →L[ℝ] G)) (A : Set (E →L[ℝ] F)) : Set (E →L[ℝ] G) :=
  Set.image2 ContinuousLinearMap.comp C A

/-- Pointwise adjoint $\mathcal{A}^\top$ of a set of continuous linear maps. -/
noncomputable def setAdjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A : Set (E →L[ℝ] F)) : Set (F →L[ℝ] E) :=
  ContinuousLinearMap.adjoint '' A

/-- Pointwise inverse $\mathcal{A}^{-1}$ of a set of continuous linear endomorphisms. -/
noncomputable def setInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Set (E →L[ℝ] E)) : Set (E →L[ℝ] E) :=
  linv '' A

/-- Supremum norm
$\lVert \mathcal{A} \rVert_{\sup} = \sup \{\lVert A \rVert \mid A \in \mathcal{A}\}$. -/
noncomputable def setSupNorm {α : Type*} [Norm α] (A : Set α) : ℝ :=
  sSup (norm '' A)

/-- Block-affine set map
$\mathcal{A}(\mathcal{X}) = \{A_1 X + A_2 \mid [A_1, A_2] \in \mathcal{A}, X \in \mathcal{X}\}$
of eq \eqref{eq:matrixaffine}. -/
def affineSetMap {p₁ p₂ d : ℕ} (A : Set (EucSum p₁ p₂ →L[ℝ] Euc d))
    (X : Set (Euc p₂ →L[ℝ] Euc p₁)) : Set (Euc p₂ →L[ℝ] Euc d) :=
  {Y | ∃ M ∈ A, ∃ x ∈ X, Y = (block₁ M).comp x + block₂ M}

lemma setSupNorm_nonneg {α : Type*} [SeminormedAddCommGroup α] (A : Set α) :
    0 ≤ setSupNorm A :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

lemma norm_le_setSupNorm {α : Type*} [SeminormedAddCommGroup α] {A : Set α}
    (hB : Bornology.IsBounded A) {a : α} (ha : a ∈ A) : ‖a‖ ≤ setSupNorm A :=
  le_csSup (lipschitzWith_one_norm.isBounded_image hB).bddAbove (mem_image_of_mem norm ha)

lemma setSupNorm_le {α : Type*} [SeminormedAddCommGroup α] {A : Set α} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ A, ‖a‖ ≤ c) : setSupNorm A ≤ c :=
  Real.sSup_le (fun _ ⟨a, ha, r⟩ ↦ r ▸ h a ha) hc

@[simp] lemma setSupNorm_singleton {α : Type*} [SeminormedAddCommGroup α] (a : α) :
    setSupNorm {a} = ‖a‖ := by
  simp [setSupNorm]

lemma setSupNorm_zero {α : Type*} [SeminormedAddCommGroup α] :
    setSupNorm ({0} : Set α) = 0 := by
  simp

lemma nonempty_setAdd {α : Type*} [Add α] {A B : Set α}
    (hA : A.Nonempty) (hB : B.Nonempty) : (setAdd A B).Nonempty :=
  hA.image2 hB

@[simp] lemma mem_setAdd_iff {α : Type*} [Add α] {A B : Set α} {x : α} :
    x ∈ setAdd A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x :=
  Set.mem_image2

lemma isCompact_setAdd {α : Type*} [TopologicalSpace α] [Add α] [ContinuousAdd α]
    {A B : Set α} (hA : IsCompact A) (hB : IsCompact B) : IsCompact (setAdd A B) := by
  simpa only [setAdd, ← Set.image_prod] using (hA.prod hB).image continuous_add

lemma nonempty_setAdjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {A : Set (E →L[ℝ] F)} (hA : A.Nonempty) :
    (setAdjoint A).Nonempty :=
  hA.image _

lemma isCompact_setAdjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {A : Set (E →L[ℝ] F)} (hA : IsCompact A) :
    IsCompact (setAdjoint A) :=
  hA.image ContinuousLinearMap.adjoint.continuous

lemma mem_affineSetMap_iff {p₁ p₂ d : ℕ} {A : Set (EucSum p₁ p₂ →L[ℝ] Euc d)}
    {X : Set (Euc p₂ →L[ℝ] Euc p₁)} {Y : Euc p₂ →L[ℝ] Euc d} :
    Y ∈ affineSetMap A X ↔ ∃ M ∈ A, ∃ x ∈ X, Y = (block₁ M).comp x + block₂ M := Iff.rfl

lemma nonempty_affineSetMap {p₁ p₂ d : ℕ} {A : Set (EucSum p₁ p₂ →L[ℝ] Euc d)}
    {X : Set (Euc p₂ →L[ℝ] Euc p₁)} (hA : A.Nonempty) (hX : X.Nonempty) :
    (affineSetMap A X).Nonempty := by
  obtain ⟨M, hM⟩ := hA
  obtain ⟨x, hx⟩ := hX
  exact ⟨(block₁ M).comp x + block₂ M, M, hM, x, hx, rfl⟩

lemma isCompact_affineSetMap {p₁ p₂ d : ℕ} {A : Set (EucSum p₁ p₂ →L[ℝ] Euc d)}
    {X : Set (Euc p₂ →L[ℝ] Euc p₁)} (hA : IsCompact A) (hX : IsCompact X) :
    IsCompact (affineSetMap A X) := by
  have hcont : Continuous (fun p : (EucSum p₁ p₂ →L[ℝ] Euc d) × (Euc p₂ →L[ℝ] Euc p₁) ↦
      (block₁ p.1).comp p.2 + block₂ p.1) := by
    refine Continuous.add ?_ (continuous_block₂.comp continuous_fst)
    exact (ContinuousLinearMap.compL ℝ (Euc p₂) (Euc p₁) (Euc d)).continuous₂.comp
      ((continuous_block₁.comp continuous_fst).prodMk continuous_snd)
  have himg : affineSetMap A X =
      (fun p : (EucSum p₁ p₂ →L[ℝ] Euc d) × (Euc p₂ →L[ℝ] Euc p₁) ↦
        (block₁ p.1).comp p.2 + block₂ p.1) '' (A ×ˢ X) := by
    ext Y
    simp only [affineSetMap, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
    constructor
    · rintro ⟨M, hM, x, hx, rfl⟩
      exact ⟨M, x, ⟨hM, hx⟩, rfl⟩
    · rintro ⟨M, x, ⟨hM, hx⟩, rfl⟩
      exact ⟨M, hM, x, hx, rfl⟩
  rw [himg]
  exact (hA.prod hX).image hcont

lemma isBounded_affineSetMap {p₁ p₂ d : ℕ} {A : Set (EucSum p₁ p₂ →L[ℝ] Euc d)}
    {X : Set (Euc p₂ →L[ℝ] Euc p₁)} (hAb : Bornology.IsBounded A)
    (hXb : Bornology.IsBounded X) :
    Bornology.IsBounded (affineSetMap A X) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Euc p₂ →L[ℝ] Euc d)]
  obtain ⟨RA, hRA⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EucSum p₁ p₂ →L[ℝ] Euc d)).mp hAb
  obtain ⟨RX, hRX⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : Euc p₂ →L[ℝ] Euc p₁)).mp hXb
  refine ⟨max RA 0 * max RX 0 + max RA 0, ?_⟩
  rintro _ ⟨M, hM, x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hM' : ‖M‖ ≤ max RA 0 := by
    have h1 := hRA hM
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  have hx' : ‖x‖ ≤ max RX 0 := by
    have h1 := hRX hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  calc ‖(block₁ M).comp x + block₂ M‖
      ≤ ‖(block₁ M).comp x‖ + ‖block₂ M‖ := norm_add_le _ _
    _ ≤ ‖block₁ M‖ * ‖x‖ + ‖block₂ M‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
    _ ≤ ‖M‖ * ‖x‖ + ‖M‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (norm_block₁_le M) (norm_nonneg x))
          (norm_block₂_le M)
    _ ≤ max RA 0 * max RX 0 + max RA 0 :=
        add_le_add (mul_le_mul hM' hx' (norm_nonneg x) (le_max_right _ _)) hM'

private lemma isBounded_image_block₁ {p₁ p₂ d : ℕ} {A : Set (EucSum p₁ p₂ →L[ℝ] Euc d)}
    (hAb : Bornology.IsBounded A) : Bornology.IsBounded (block₁ '' A) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Euc p₁ →L[ℝ] Euc d)]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EucSum p₁ p₂ →L[ℝ] Euc d)).mp hAb
  refine ⟨R, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hM' : M ∈ Metric.closedBall (0 : EucSum p₁ p₂ →L[ℝ] Euc d) R := hR hM
  rw [Metric.mem_closedBall, dist_zero_right] at hM'
  exact (norm_block₁_le M).trans hM'

private lemma isBounded_image_block₂ {p₁ p₂ d : ℕ} {A : Set (EucSum p₁ p₂ →L[ℝ] Euc d)}
    (hAb : Bornology.IsBounded A) : Bornology.IsBounded (block₂ '' A) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Euc p₂ →L[ℝ] Euc d)]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EucSum p₁ p₂ →L[ℝ] Euc d)).mp hAb
  refine ⟨R, ?_⟩
  rintro _ ⟨M, hM, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hM' : M ∈ Metric.closedBall (0 : EucSum p₁ p₂ →L[ℝ] Euc d) R := hR hM
  rw [Metric.mem_closedBall, dist_zero_right] at hM'
  exact (norm_block₂_le M).trans hM'

/-! ### Excess and Properties (Definition 2.2 and Lemma `lm:gapprop`) -/

/-- Excess $e(\mathcal{A}, \mathcal{B}) := \sup_{A \in \mathcal{A}} \inf_{B \in \mathcal{B}}
\lVert A - B \rVert$ of $\mathcal{A}$ over $\mathcal{B}$ (Definition 2.2). -/
noncomputable def excess {α : Type*} [PseudoMetricSpace α] (A B : Set α) : ℝ :=
  sSup ((fun a ↦ Metric.infDist a B) '' A)

lemma excess_def {α : Type*} [PseudoMetricSpace α] (A B : Set α) :
    excess A B = sSup ((fun a ↦ Metric.infDist a B) '' A) := rfl

lemma excess_nonneg {α : Type*} [PseudoMetricSpace α] (A B : Set α) :
    0 ≤ excess A B :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Metric.infDist_nonneg

lemma bddAbove_infDist_image {α : Type*} [PseudoMetricSpace α] {A B : Set α}
    (hA : Bornology.IsBounded A) :
    BddAbove ((fun a ↦ Metric.infDist a B) '' A) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, h⟩
    simp [← h]
  · obtain ⟨R, hR⟩ := hA.subset_closedBall b
    refine ⟨R, ?_⟩
    rintro _ ⟨a, ha, h⟩
    rw [← h]
    exact (Metric.infDist_le_dist_of_mem hb).trans (Metric.mem_closedBall.mp (hR ha))

lemma infDist_le_excess {α : Type*} [PseudoMetricSpace α] {A B : Set α}
    (hA : Bornology.IsBounded A) {a : α} (ha : a ∈ A) :
    Metric.infDist a B ≤ excess A B :=
  le_csSup (bddAbove_infDist_image hA) (mem_image_of_mem _ ha)

lemma excess_le_of_forall_infDist {α : Type*} [PseudoMetricSpace α] {A B : Set α} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a ∈ A, Metric.infDist a B ≤ c) :
    excess A B ≤ c :=
  Real.sSup_le (fun _ ⟨a, ha, r⟩ ↦ r ▸ h a ha) hc

lemma excess_le_of_forall_exists {α : Type*} [PseudoMetricSpace α] {A B : Set α} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a ∈ A, ∃ b ∈ B, dist a b ≤ c) :
    excess A B ≤ c :=
  excess_le_of_forall_infDist hc fun a ha ↦ by
    obtain ⟨b, hb, hab⟩ := h a ha
    exact (Metric.infDist_le_dist_of_mem hb).trans hab

@[simp] lemma excess_self {α : Type*} [PseudoMetricSpace α] (A : Set α) :
    excess A A = 0 :=
  le_antisymm
    (excess_le_of_forall_infDist le_rfl fun _ ha ↦ (Metric.infDist_zero_of_mem ha).le)
    (excess_nonneg A A)

@[simp] lemma excess_empty_left {α : Type*} [PseudoMetricSpace α] (B : Set α) :
    excess ∅ B = 0 := by
  simp [excess]

@[simp] lemma excess_singleton_left {α : Type*} [PseudoMetricSpace α] (a : α) (B : Set α) :
    excess {a} B = Metric.infDist a B := by
  simp [excess]

lemma excess_singleton_singleton {α : Type*} [PseudoMetricSpace α] (a b : α) :
    excess {a} {b} = dist a b := by
  simp

lemma excess_singleton_zero {α : Type*} [SeminormedAddCommGroup α] (A : Set α) :
    excess A {(0 : α)} = setSupNorm A := by
  simp [excess, setSupNorm, dist_zero_right]

lemma exists_dist_eq_infDist_of_isCompact {α : Type*} [PseudoMetricSpace α]
    {B : Set α} (hBne : B.Nonempty) (hBc : IsCompact B) (a : α) :
    ∃ b ∈ B, dist a b = Metric.infDist a B := by
  obtain ⟨b, hb, hmin⟩ := hBc.exists_isMinOn hBne (continuous_const.dist continuous_id).continuousOn
  refine ⟨b, hb, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hb)⟩
  exact (Metric.le_infDist hBne).mpr fun b' hb' ↦ hmin hb'

lemma excess_setAdjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (A B : Set (E →L[ℝ] F)) :
    excess (setAdjoint A) (setAdjoint B) = excess A B := by
  simp only [excess, setAdjoint]
  congr 1
  ext r
  simp only [mem_image, exists_exists_and_eq_and]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  suffices Metric.infDist a.adjoint (ContinuousLinearMap.adjoint '' B) = Metric.infDist a B by
    rw [this]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  · refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hBne).mpr fun b hb ↦ ?_
      have hle : Metric.infDist a.adjoint (ContinuousLinearMap.adjoint '' B) ≤
          dist a.adjoint b.adjoint :=
        Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hb)
      have hdist : dist a.adjoint b.adjoint = dist a b := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_adjoint]
      exact hle.trans_eq hdist
    · refine (Metric.le_infDist (hBne.image _)).mpr ?_
      rintro _ ⟨b, hb, rfl⟩
      have hle : Metric.infDist a B ≤ dist a b := Metric.infDist_le_dist_of_mem hb
      have hdist : dist a.adjoint b.adjoint = dist a b := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_adjoint]
      exact hle.trans_eq hdist.symm

/-- If `A` is bounded and `B` is closed, `excess A B = 0` implies `A ⊆ B`. -/
theorem subset_of_excess_eq_zero {α : Type*} [PseudoMetricSpace α] {A B : Set α}
    (hAb : Bornology.IsBounded A) (hBne : B.Nonempty) (hBc : IsClosed B)
    (h0 : excess A B = 0) : A ⊆ B := by
  intro a ha
  rw [hBc.mem_iff_infDist_zero hBne]
  exact le_antisymm (h0 ▸ infDist_le_excess hAb ha) Metric.infDist_nonneg

/-- For nonempty compact sets `A` and `B`, `hausdorffDist A B = max (excess A B) (excess B A)`. -/
theorem hausdorffDist_eq_max_excess {α : Type*} [PseudoMetricSpace α] {A B : Set α}
    (hAne : A.Nonempty) (hAc : IsCompact A) (hBne : B.Nonempty) (hBc : IsCompact B) :
    Metric.hausdorffDist A B = max (excess A B) (excess B A) := by
  have hfin : Metric.hausdorffEDist A B ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAne hBne hAc.isBounded hBc.isBounded
  have hfin' : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hBne hAne hBc.isBounded hAc.isBounded
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine Metric.hausdorffDist_le_of_infDist (le_max_of_le_left (excess_nonneg A B))
      (fun a ha ↦ (infDist_le_excess hAc.isBounded ha).trans (le_max_left _ _))
      (fun b hb ↦ (infDist_le_excess hBc.isBounded hb).trans (le_max_right _ _))
  · exact excess_le_of_forall_infDist Metric.hausdorffDist_nonneg
      fun a ha ↦ Metric.infDist_le_hausdorffDist_of_mem ha hfin
  · rw [Metric.hausdorffDist_comm]
    exact excess_le_of_forall_infDist Metric.hausdorffDist_nonneg
      fun b hb ↦ Metric.infDist_le_hausdorffDist_of_mem hb hfin'

/-- **Lemma `lm:gapprop` (i)**: Triangle inequality for excess. -/
theorem excess_triangle {α : Type*} [PseudoMetricSpace α] {A B C : Set α}
    (hAb : Bornology.IsBounded A) (hBne : B.Nonempty) (hBb : Bornology.IsBounded B) :
    excess A C ≤ excess A B + excess B C := by
  refine excess_le_of_forall_infDist (add_nonneg (excess_nonneg A B) (excess_nonneg B C))
    fun a ha ↦ ?_
  have h1 : Metric.infDist a C - excess B C ≤ Metric.infDist a B := by
    refine (Metric.le_infDist hBne).mpr fun b hb ↦ ?_
    have htr : Metric.infDist a C ≤ Metric.infDist b C + dist a b :=
      Metric.infDist_le_infDist_add_dist
    have hbc : Metric.infDist b C ≤ excess B C := infDist_le_excess (B := C) hBb hb
    linarith
  linarith [infDist_le_excess (B := B) hAb ha]

/-- **Lemma `lm:gapprop` (ii)**: Subadditivity of excess under Minkowski addition. -/
theorem excess_add_le {α : Type*} [SeminormedAddCommGroup α]
    {A A' B B' : Set α} (hAb : Bornology.IsBounded A) (hA'b : Bornology.IsBounded A')
    (hBne : B.Nonempty) (hB'ne : B'.Nonempty) :
    excess (setAdd A A') (setAdd B B') ≤ excess A B + excess A' B' := by
  refine excess_le_of_forall_infDist (add_nonneg (excess_nonneg A B) (excess_nonneg A' B')) ?_
  rintro x ⟨a, ha, a', ha', hx⟩
  subst hx
  have h1 : Metric.infDist (a + a') (setAdd B B') - excess A B ≤ Metric.infDist a' B' := by
    refine (Metric.le_infDist hB'ne).mpr fun b' hb' ↦ ?_
    have h2 : Metric.infDist (a + a') (setAdd B B') - dist a' b' ≤ Metric.infDist a B := by
      refine (Metric.le_infDist hBne).mpr fun b hb ↦ ?_
      have hmem : b + b' ∈ setAdd B B' := Set.mem_image2_of_mem hb hb'
      have hle : Metric.infDist (a + a') (setAdd B B') ≤ dist (a + a') (b + b') :=
        Metric.infDist_le_dist_of_mem hmem
      have hdist : dist (a + a') (b + b') ≤ dist a b + dist a' b' := dist_add_add_le a a' b b'
      linarith
    linarith [infDist_le_excess (B := B) hAb ha]
  linarith [infDist_le_excess (B := B') hA'b ha']

/-- **Lemma `lm:gapprop` (iii), left**: Left-multiplication excess bound. -/
theorem excess_mul_left_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {C : Set (F →L[ℝ] G)} {A B : Set (E →L[ℝ] F)}
    (hCb : Bornology.IsBounded C) (hAb : Bornology.IsBounded A) (hBne : B.Nonempty) :
    excess (setMul C A) (setMul C B) ≤ setSupNorm C * excess A B := by
  refine excess_le_of_forall_infDist (mul_nonneg (setSupNorm_nonneg C) (excess_nonneg A B)) ?_
  rintro x ⟨c, hc, a, ha, hx⟩
  subst hx
  rcases eq_or_lt_of_le (norm_nonneg c) with hc0 | hcpos
  · obtain ⟨b₀, hb₀⟩ := hBne
    have hc_zero : c = 0 := norm_eq_zero.mp hc0.symm
    have hmem : c.comp b₀ ∈ setMul C B := Set.mem_image2_of_mem hc hb₀
    have hle : Metric.infDist (c.comp a) (setMul C B) ≤ dist (c.comp a) (c.comp b₀) :=
      Metric.infDist_le_dist_of_mem hmem
    have h0 : Metric.infDist (c.comp a) (setMul C B) ≤ 0 := by
      simpa [hc_zero] using hle
    exact h0.trans (mul_nonneg (setSupNorm_nonneg C) (excess_nonneg A B))
  · have h1 : ‖c‖⁻¹ * Metric.infDist (c.comp a) (setMul C B) ≤ Metric.infDist a B := by
      refine (Metric.le_infDist hBne).mpr fun b hb ↦ ?_
      have hmem : c.comp b ∈ setMul C B := Set.mem_image2_of_mem hc hb
      have hle : Metric.infDist (c.comp a) (setMul C B) ≤ ‖c.comp a - c.comp b‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hmem
      have hmul : ‖c.comp a - c.comp b‖ ≤ ‖c‖ * dist a b := by
        rw [← ContinuousLinearMap.comp_sub, dist_eq_norm]
        exact ContinuousLinearMap.opNorm_comp_le c (a - b)
      exact (inv_mul_le_iff₀ hcpos).mpr (hle.trans hmul)
    have h2 : Metric.infDist (c.comp a) (setMul C B) ≤ ‖c‖ * Metric.infDist a B :=
      (inv_mul_le_iff₀ hcpos).mp h1
    calc Metric.infDist (c.comp a) (setMul C B)
        ≤ ‖c‖ * Metric.infDist a B := h2
      _ ≤ setSupNorm C * excess A B :=
          mul_le_mul (norm_le_setSupNorm hCb hc) (infDist_le_excess (B := B) hAb ha)
            Metric.infDist_nonneg (setSupNorm_nonneg C)

/-- **Lemma `lm:gapprop` (iii), right**: Right-multiplication excess bound. -/
theorem excess_mul_right_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A B : Set (F →L[ℝ] G)} {D : Set (E →L[ℝ] F)}
    (hAb : Bornology.IsBounded A) (hBne : B.Nonempty) (hDb : Bornology.IsBounded D) :
    excess (setMul A D) (setMul B D) ≤ setSupNorm D * excess A B := by
  refine excess_le_of_forall_infDist (mul_nonneg (setSupNorm_nonneg D) (excess_nonneg A B)) ?_
  rintro x ⟨a, ha, d, hd, hx⟩
  subst hx
  rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hdpos
  · obtain ⟨b₀, hb₀⟩ := hBne
    have hd_zero : d = 0 := norm_eq_zero.mp hd0.symm
    have hmem : b₀.comp d ∈ setMul B D := Set.mem_image2_of_mem hb₀ hd
    have hle : Metric.infDist (a.comp d) (setMul B D) ≤ dist (a.comp d) (b₀.comp d) :=
      Metric.infDist_le_dist_of_mem hmem
    have h0 : Metric.infDist (a.comp d) (setMul B D) ≤ 0 := by
      simpa [hd_zero] using hle
    exact h0.trans (mul_nonneg (setSupNorm_nonneg D) (excess_nonneg A B))
  · have h1 : ‖d‖⁻¹ * Metric.infDist (a.comp d) (setMul B D) ≤ Metric.infDist a B := by
      refine (Metric.le_infDist hBne).mpr fun b hb ↦ ?_
      have hmem : b.comp d ∈ setMul B D := Set.mem_image2_of_mem hb hd
      have hle : Metric.infDist (a.comp d) (setMul B D) ≤ ‖a.comp d - b.comp d‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hmem
      have hmul : ‖a.comp d - b.comp d‖ ≤ ‖d‖ * dist a b := by
        rw [← ContinuousLinearMap.sub_comp, dist_eq_norm, mul_comm]
        exact ContinuousLinearMap.opNorm_comp_le (a - b) d
      exact (inv_mul_le_iff₀ hdpos).mpr (hle.trans hmul)
    have h2 : Metric.infDist (a.comp d) (setMul B D) ≤ ‖d‖ * Metric.infDist a B :=
      (inv_mul_le_iff₀ hdpos).mp h1
    calc Metric.infDist (a.comp d) (setMul B D)
        ≤ ‖d‖ * Metric.infDist a B := h2
      _ ≤ setSupNorm D * excess A B :=
          mul_le_mul (norm_le_setSupNorm hDb hd) (infDist_le_excess (B := B) hAb ha)
            Metric.infDist_nonneg (setSupNorm_nonneg D)

/-- **Lemma `lm:gapprop` (iv)**: Antitonicity of excess in the second argument. -/
theorem excess_mono_right {α : Type*} [PseudoMetricSpace α] {A B B' : Set α}
    (hBB' : B ⊆ B') (hBne : B.Nonempty) (hAb : Bornology.IsBounded A) :
    excess A B' ≤ excess A B :=
  excess_le_of_forall_infDist (excess_nonneg A B) fun _ ha ↦
    (Metric.infDist_le_infDist_of_subset hBB' hBne).trans (infDist_le_excess (B := B) hAb ha)

lemma excess_le_setSupNorm {α : Type*} [SeminormedAddCommGroup α] {A B : Set α}
    (hAb : Bornology.IsBounded A) (h0 : (0 : α) ∈ B) :
    excess A B ≤ setSupNorm A :=
  (excess_mono_right (Set.singleton_subset_iff.mpr h0) (Set.singleton_nonempty 0) hAb).trans
    (le_of_eq (excess_singleton_zero A))

/-- **Lemma `lm:gapprop` (v)**: Operator-inverse excess bound. -/
theorem excess_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set (E →L[ℝ] E)} (hAb : Bornology.IsBounded A) (hBne : B.Nonempty)
    (hAu : ∀ a ∈ A, IsUnit a) (hBu : ∀ b ∈ B, IsUnit b)
    (hinvAb : Bornology.IsBounded (setInv A)) (hinvBb : Bornology.IsBounded (setInv B)) :
    excess (setInv A) (setInv B) ≤ setSupNorm (setInv A) * setSupNorm (setInv B) * excess A B := by
  set M : ℝ := setSupNorm (setInv A) * setSupNorm (setInv B)
  have hM0 : 0 ≤ M := mul_nonneg (setSupNorm_nonneg _) (setSupNorm_nonneg _)
  refine excess_le_of_forall_infDist (mul_nonneg hM0 (excess_nonneg A B)) ?_
  rintro x ⟨a, ha, hx⟩
  subst hx
  have hlinv_le : ∀ b ∈ B, ‖linv a - linv b‖ ≤ M * dist a b := fun b hb ↦ by
    rw [linv_sub_linv (hAu a ha) (hBu b hb), dist_eq_norm]
    have ha' : ‖linv a‖ ≤ setSupNorm (setInv A) :=
      norm_le_setSupNorm hinvAb (mem_image_of_mem linv ha)
    have hb' : ‖linv b‖ ≤ setSupNorm (setInv B) :=
      norm_le_setSupNorm hinvBb (mem_image_of_mem linv hb)
    calc ‖linv a * (b - a) * linv b‖
        ≤ ‖linv a * (b - a)‖ * ‖linv b‖ := norm_mul_le _ _
      _ ≤ (‖linv a‖ * ‖b - a‖) * ‖linv b‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖linv a‖ * ‖linv b‖ * ‖a - b‖ := by rw [norm_sub_rev b a]; ring
      _ ≤ M * ‖a - b‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul ha' hb' (norm_nonneg _) (setSupNorm_nonneg _)) (norm_nonneg _)
  rcases eq_or_lt_of_le hM0 with hM_zero | hM_pos
  · obtain ⟨b₀, hb₀⟩ := hBne
    have hmem : linv b₀ ∈ setInv B := mem_image_of_mem linv hb₀
    have hle : Metric.infDist (linv a) (setInv B) ≤ ‖linv a - linv b₀‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hmem
    have h0 : ‖linv a - linv b₀‖ ≤ 0 := by simpa [← hM_zero] using hlinv_le b₀ hb₀
    exact (hle.trans h0).trans (mul_nonneg hM0 (excess_nonneg A B))
  · have h1 : M⁻¹ * Metric.infDist (linv a) (setInv B) ≤ Metric.infDist a B := by
      refine (Metric.le_infDist hBne).mpr fun b hb ↦ ?_
      have hmem : linv b ∈ setInv B := mem_image_of_mem linv hb
      have hle : Metric.infDist (linv a) (setInv B) ≤ ‖linv a - linv b‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hmem
      exact (inv_mul_le_iff₀ hM_pos).mpr (hle.trans (hlinv_le b hb))
    exact ((inv_mul_le_iff₀ hM_pos).mp h1).trans
      (mul_le_mul_of_nonneg_left (infDist_le_excess (B := B) hAb ha) hM0)

/-- **Lemma `lm:gapprop` (vi), first block**: Block-projection excess bound for `block₁`. -/
theorem excess_block₁_le {p₁ p₂ d : ℕ} {A B : Set (EucSum p₁ p₂ →L[ℝ] Euc d)}
    (hAb : Bornology.IsBounded A) (hBne : B.Nonempty) :
    excess (block₁ '' A) (block₁ '' B) ≤ excess A B := by
  refine excess_le_of_forall_infDist (excess_nonneg A B) ?_
  rintro x ⟨a, ha, hx⟩
  subst hx
  have h1 : Metric.infDist (block₁ a) (block₁ '' B) ≤ Metric.infDist a B := by
    refine (Metric.le_infDist hBne).mpr fun b hb ↦ ?_
    have hmem : block₁ b ∈ block₁ '' B := mem_image_of_mem block₁ hb
    have hle : Metric.infDist (block₁ a) (block₁ '' B) ≤ ‖block₁ a - block₁ b‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hmem
    have hsub : block₁ a - block₁ b = block₁ (a - b) := by
      ext v; simp [block₁]
    rw [hsub] at hle
    exact hle.trans ((norm_block₁_le (a - b)).trans_eq (dist_eq_norm a b).symm)
  exact h1.trans (infDist_le_excess (B := B) hAb ha)

/-- **Lemma `lm:gapprop` (vi), second block**: Block-projection excess bound for `block₂`. -/
theorem excess_block₂_le {p₁ p₂ d : ℕ} {A B : Set (EucSum p₁ p₂ →L[ℝ] Euc d)}
    (hAb : Bornology.IsBounded A) (hBne : B.Nonempty) :
    excess (block₂ '' A) (block₂ '' B) ≤ excess A B := by
  refine excess_le_of_forall_infDist (excess_nonneg A B) ?_
  rintro x ⟨a, ha, hx⟩
  subst hx
  have h1 : Metric.infDist (block₂ a) (block₂ '' B) ≤ Metric.infDist a B := by
    refine (Metric.le_infDist hBne).mpr fun b hb ↦ ?_
    have hmem : block₂ b ∈ block₂ '' B := mem_image_of_mem block₂ hb
    have hle : Metric.infDist (block₂ a) (block₂ '' B) ≤ ‖block₂ a - block₂ b‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hmem
    have hsub : block₂ a - block₂ b = block₂ (a - b) := by
      ext v; simp [block₂]
    rw [hsub] at hle
    exact hle.trans ((norm_block₂_le (a - b)).trans_eq (dist_eq_norm a b).symm)
  exact h1.trans (infDist_le_excess (B := B) hAb ha)

/-- **Lemma `lm:gapprop` (vii), first bound**: Sup-norm bound on `affineSetMap A X`. -/
theorem setSupNorm_affineSetMap_le {p₁ p₂ d : ℕ}
    {A : Set (EucSum p₁ p₂ →L[ℝ] Euc d)} {X : Set (Euc p₂ →L[ℝ] Euc p₁)}
    (hAb : Bornology.IsBounded A) (hXb : Bornology.IsBounded X) :
    setSupNorm (affineSetMap A X) ≤
      setSupNorm (block₁ '' A) * setSupNorm X + setSupNorm (block₂ '' A) := by
  have hAb1 : Bornology.IsBounded (block₁ '' A) := isBounded_image_block₁ hAb
  have hAb2 : Bornology.IsBounded (block₂ '' A) := isBounded_image_block₂ hAb
  refine setSupNorm_le
    (add_nonneg (mul_nonneg (setSupNorm_nonneg _) (setSupNorm_nonneg _)) (setSupNorm_nonneg _)) ?_
  rintro Y ⟨M, hM, x, hx, hY⟩
  subst hY
  calc ‖(block₁ M).comp x + block₂ M‖
      ≤ ‖(block₁ M).comp x‖ + ‖block₂ M‖ := norm_add_le _ _
    _ ≤ ‖block₁ M‖ * ‖x‖ + ‖block₂ M‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
    _ ≤ setSupNorm (block₁ '' A) * setSupNorm X + setSupNorm (block₂ '' A) :=
        add_le_add
          (mul_le_mul (norm_le_setSupNorm hAb1 (mem_image_of_mem block₁ hM))
            (norm_le_setSupNorm hXb hx) (norm_nonneg x) (setSupNorm_nonneg _))
          (norm_le_setSupNorm hAb2 (mem_image_of_mem block₂ hM))

/-- **Lemma `lm:gapprop` (vii), second bound**: Excess bound in the set argument `X`. -/
theorem excess_affineSetMap_left_le {p₁ p₂ d : ℕ}
    {A : Set (EucSum p₁ p₂ →L[ℝ] Euc d)} {X Y : Set (Euc p₂ →L[ℝ] Euc p₁)}
    (hAb : Bornology.IsBounded A) (hXb : Bornology.IsBounded X) (hYne : Y.Nonempty) :
    excess (affineSetMap A X) (affineSetMap A Y) ≤
      setSupNorm (block₁ '' A) * excess X Y := by
  have hAb1 : Bornology.IsBounded (block₁ '' A) := isBounded_image_block₁ hAb
  refine excess_le_of_forall_infDist (mul_nonneg (setSupNorm_nonneg _) (excess_nonneg X Y)) ?_
  rintro Z ⟨M, hM, x, hx, hZ⟩
  subst hZ
  rcases eq_or_lt_of_le (norm_nonneg (block₁ M)) with hM0 | hMpos
  · obtain ⟨y₀, hy₀⟩ := hYne
    have hM1_zero : block₁ M = 0 := norm_eq_zero.mp hM0.symm
    have hmem : (block₁ M).comp y₀ + block₂ M ∈ affineSetMap A Y :=
      ⟨M, hM, y₀, hy₀, rfl⟩
    have hle : Metric.infDist ((block₁ M).comp x + block₂ M) (affineSetMap A Y) ≤
        dist ((block₁ M).comp x + block₂ M) ((block₁ M).comp y₀ + block₂ M) :=
      Metric.infDist_le_dist_of_mem hmem
    have h0 : Metric.infDist ((block₁ M).comp x + block₂ M) (affineSetMap A Y) ≤ 0 := by
      simpa [hM1_zero] using hle
    exact h0.trans (mul_nonneg (setSupNorm_nonneg _) (excess_nonneg X Y))
  · have h1 : ‖block₁ M‖⁻¹ *
        Metric.infDist ((block₁ M).comp x + block₂ M) (affineSetMap A Y) ≤
        Metric.infDist x Y := by
      refine (Metric.le_infDist hYne).mpr fun y hy ↦ ?_
      have hmem : (block₁ M).comp y + block₂ M ∈ affineSetMap A Y := ⟨M, hM, y, hy, rfl⟩
      have hle : Metric.infDist ((block₁ M).comp x + block₂ M) (affineSetMap A Y) ≤
          ‖((block₁ M).comp x + block₂ M) - ((block₁ M).comp y + block₂ M)‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hmem
      have hsub : ((block₁ M).comp x + block₂ M) - ((block₁ M).comp y + block₂ M) =
          (block₁ M).comp (x - y) := by
        ext v; simp
      rw [hsub] at hle
      have hop : ‖(block₁ M).comp (x - y)‖ ≤ ‖block₁ M‖ * dist x y := by
        rw [dist_eq_norm]
        exact ContinuousLinearMap.opNorm_comp_le (block₁ M) (x - y)
      exact (inv_mul_le_iff₀ hMpos).mpr (hle.trans hop)
    have h2 : Metric.infDist ((block₁ M).comp x + block₂ M) (affineSetMap A Y) ≤
        ‖block₁ M‖ * Metric.infDist x Y := (inv_mul_le_iff₀ hMpos).mp h1
    exact h2.trans (mul_le_mul (norm_le_setSupNorm hAb1 (mem_image_of_mem block₁ hM))
      (infDist_le_excess (B := Y) hXb hx) Metric.infDist_nonneg (setSupNorm_nonneg _))

/-- **Lemma `lm:gapprop` (vii), third bound**: Excess bound in the operator-set argument `A`. -/
theorem excess_affineSetMap_right_le {p₁ p₂ d : ℕ}
    {A B : Set (EucSum p₁ p₂ →L[ℝ] Euc d)} {X : Set (Euc p₂ →L[ℝ] Euc p₁)}
    (hAb : Bornology.IsBounded A) (hBne : B.Nonempty) (hXb : Bornology.IsBounded X) :
    excess (affineSetMap A X) (affineSetMap B X) ≤ (1 + setSupNorm X) * excess A B := by
  have h1X : 0 < 1 + setSupNorm X := by linarith [setSupNorm_nonneg X]
  refine excess_le_of_forall_infDist (mul_nonneg h1X.le (excess_nonneg A B)) ?_
  rintro Z ⟨M, hM, x, hx, hZ⟩
  subst hZ
  have h1 : (1 + setSupNorm X)⁻¹ *
      Metric.infDist ((block₁ M).comp x + block₂ M) (affineSetMap B X) ≤
      Metric.infDist M B := by
    refine (Metric.le_infDist hBne).mpr fun N hN ↦ ?_
    have hmem : (block₁ N).comp x + block₂ N ∈ affineSetMap B X := ⟨N, hN, x, hx, rfl⟩
    have hle : Metric.infDist ((block₁ M).comp x + block₂ M) (affineSetMap B X) ≤
        ‖((block₁ M).comp x + block₂ M) - ((block₁ N).comp x + block₂ N)‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hmem
    have hsub : ((block₁ M).comp x + block₂ M) - ((block₁ N).comp x + block₂ N) =
        (block₁ (M - N)).comp x + block₂ (M - N) := by
      ext v
      simp [block₁, block₂]
      abel
    rw [hsub] at hle
    have hnorm : ‖(block₁ (M - N)).comp x + block₂ (M - N)‖ ≤ (1 + setSupNorm X) * dist M N := by
      calc ‖(block₁ (M - N)).comp x + block₂ (M - N)‖
          ≤ ‖(block₁ (M - N)).comp x‖ + ‖block₂ (M - N)‖ := norm_add_le _ _
        _ ≤ ‖block₁ (M - N)‖ * ‖x‖ + ‖block₂ (M - N)‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
        _ ≤ ‖M - N‖ * setSupNorm X + ‖M - N‖ :=
            add_le_add
              (mul_le_mul (norm_block₁_le (M - N)) (norm_le_setSupNorm hXb hx)
                (norm_nonneg x) (norm_nonneg (M - N)))
              (norm_block₂_le (M - N))
        _ = (1 + setSupNorm X) * dist M N := by rw [dist_eq_norm]; ring
    exact (inv_mul_le_iff₀ h1X).mpr (hle.trans hnorm)
  exact ((inv_mul_le_iff₀ h1X).mp h1).trans
    (mul_le_mul_of_nonneg_left (infDist_le_excess (B := B) hAb hM) h1X.le)

/-! ### Contraction on `NonemptyCompacts` for $\D{w}^{\fix}(\lambda)$ -/

/-- Self-map $X \mapsto \mathcal{A}(X)$ on nonempty compact operator sets. -/
noncomputable def affineCompactMap {p₁ p₂ : ℕ}
    (A : NonemptyCompacts (EucSum p₁ p₂ →L[ℝ] Euc p₁)) :
    NonemptyCompacts (Euc p₂ →L[ℝ] Euc p₁) → NonemptyCompacts (Euc p₂ →L[ℝ] Euc p₁) :=
  fun X ↦ ⟨⟨affineSetMap (A : Set (EucSum p₁ p₂ →L[ℝ] Euc p₁)) (X : Set (Euc p₂ →L[ℝ] Euc p₁)),
    isCompact_affineSetMap A.isCompact X.isCompact⟩,
    nonempty_affineSetMap A.nonempty X.nonempty⟩

@[simp] lemma coe_affineCompactMap {p₁ p₂ : ℕ}
    (A : NonemptyCompacts (EucSum p₁ p₂ →L[ℝ] Euc p₁))
    (X : NonemptyCompacts (Euc p₂ →L[ℝ] Euc p₁)) :
    ((affineCompactMap A X : NonemptyCompacts (Euc p₂ →L[ℝ] Euc p₁)) :
        Set (Euc p₂ →L[ℝ] Euc p₁)) =
      affineSetMap (A : Set (EucSum p₁ p₂ →L[ℝ] Euc p₁)) (X : Set (Euc p₂ →L[ℝ] Euc p₁)) := rfl

/-- When $\lVert \mathcal{A}_1 \rVert_{\sup} \le q < 1$, `affineCompactMap A` is a `q`-contraction
on `NonemptyCompacts (Euc p₂ →L[ℝ] Euc p₁)`. -/
theorem contractingWith_affineCompactMap {p₁ p₂ : ℕ}
    (A : NonemptyCompacts (EucSum p₁ p₂ →L[ℝ] Euc p₁))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hA1 : setSupNorm (block₁ '' (A : Set (EucSum p₁ p₂ →L[ℝ] Euc p₁))) ≤ q) :
    ContractingWith ⟨q, hq0⟩ (affineCompactMap A) := by
  refine ⟨Subtype.coe_lt_coe.mp hq1, LipschitzWith.of_dist_le_mul fun X Y ↦ ?_⟩
  set sA : Set (EucSum p₁ p₂ →L[ℝ] Euc p₁) := (A : Set (EucSum p₁ p₂ →L[ℝ] Euc p₁))
  set sX : Set (Euc p₂ →L[ℝ] Euc p₁) := (X : Set (Euc p₂ →L[ℝ] Euc p₁))
  set sY : Set (Euc p₂ →L[ℝ] Euc p₁) := (Y : Set (Euc p₂ →L[ℝ] Euc p₁))
  have hAXne : (affineSetMap sA sX).Nonempty := nonempty_affineSetMap A.nonempty X.nonempty
  have hAYne : (affineSetMap sA sY).Nonempty := nonempty_affineSetMap A.nonempty Y.nonempty
  have hAXc : IsCompact (affineSetMap sA sX) := isCompact_affineSetMap A.isCompact X.isCompact
  have hAYc : IsCompact (affineSetMap sA sY) := isCompact_affineSetMap A.isCompact Y.isCompact
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, TopologicalSpace.NonemptyCompacts.dist_eq,
    coe_affineCompactMap, coe_affineCompactMap,
    hausdorffDist_eq_max_excess hAXne hAXc hAYne hAYc,
    hausdorffDist_eq_max_excess X.nonempty X.isCompact Y.nonempty Y.isCompact]
  have hXY : excess (affineSetMap sA sX) (affineSetMap sA sY) ≤
      q * max (excess sX sY) (excess sY sX) :=
    (excess_affineSetMap_left_le A.isCompact.isBounded X.isCompact.isBounded Y.nonempty).trans
      (mul_le_mul hA1 (le_max_left _ _) (excess_nonneg _ _) hq0)
  have hYX : excess (affineSetMap sA sY) (affineSetMap sA sX) ≤
      q * max (excess sX sY) (excess sY sX) :=
    (excess_affineSetMap_left_le A.isCompact.isBounded Y.isCompact.isBounded X.nonempty).trans
      (mul_le_mul hA1 (le_max_right _ _) (excess_nonneg _ _) hq0)
  exact max_le hXY hYX

private lemma affineSetMap_mono_right {p₁ p₂ d : ℕ}
    {A : Set (EucSum p₁ p₂ →L[ℝ] Euc d)} {X Y : Set (Euc p₂ →L[ℝ] Euc p₁)}
    (hXY : X ⊆ Y) : affineSetMap A X ⊆ affineSetMap A Y := by
  rintro Z ⟨M, hM, x, hx, hZ⟩
  exact ⟨M, hM, x, hXY hx, hZ⟩

/-- Existence and uniqueness of the compact nonempty fixed point of `affineCompactMap A` when
$\lVert \mathcal{A}_1 \rVert_{\sup} \le q < 1$, together with the sup-norm bound
$\lVert X^* \rVert_{\sup} \le \lVert \mathcal{A}_2 \rVert_{\sup} / (1 - q)$. -/
theorem existsUnique_fixedPoint_affineCompactMap {p₁ p₂ : ℕ}
    (A : NonemptyCompacts (EucSum p₁ p₂ →L[ℝ] Euc p₁))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hA1 : setSupNorm (block₁ '' (A : Set (EucSum p₁ p₂ →L[ℝ] Euc p₁))) ≤ q) :
    ∃! X : NonemptyCompacts (Euc p₂ →L[ℝ] Euc p₁),
      affineCompactMap A X = X ∧
      setSupNorm (X : Set (Euc p₂ →L[ℝ] Euc p₁)) ≤
        setSupNorm (block₂ '' (A : Set (EucSum p₁ p₂ →L[ℝ] Euc p₁))) / (1 - q) := by
  set sA : Set (EucSum p₁ p₂ →L[ℝ] Euc p₁) := (A : Set (EucSum p₁ p₂ →L[ℝ] Euc p₁))
  have hAb : Bornology.IsBounded sA := A.isCompact.isBounded
  have hAb1 : Bornology.IsBounded (block₁ '' sA) := isBounded_image_block₁ hAb
  have hAb2 : Bornology.IsBounded (block₂ '' sA) := isBounded_image_block₂ hAb
  set B₂ : ℝ := setSupNorm (block₂ '' sA)
  have hB₂ : 0 ≤ B₂ := setSupNorm_nonneg _
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  set R : ℝ := B₂ / (1 - q)
  have hR0 : 0 ≤ R := div_nonneg hB₂ h1q.le
  let X₀ : NonemptyCompacts (Euc p₂ →L[ℝ] Euc p₁) :=
    ⟨⟨Metric.closedBall 0 R, isCompact_closedBall 0 R⟩, ⟨0, Metric.mem_closedBall_self hR0⟩⟩
  let seq : ℕ → NonemptyCompacts (Euc p₂ →L[ℝ] Euc p₁) :=
    fun n ↦ (affineCompactMap A)^[n] X₀
  have hseq0 : (seq 0 : Set (Euc p₂ →L[ℝ] Euc p₁)) = Metric.closedBall 0 R := rfl
  have hseq1 : (seq 1 : Set (Euc p₂ →L[ℝ] Euc p₁)) =
      affineSetMap sA (Metric.closedBall 0 R) := rfl
  have hseq_succ : ∀ n : ℕ, (seq (n + 1) : Set (Euc p₂ →L[ℝ] Euc p₁)) =
      affineSetMap sA (seq n : Set (Euc p₂ →L[ℝ] Euc p₁)) := fun n ↦ by
    dsimp only [seq]
    rw [Function.iterate_succ_apply', coe_affineCompactMap]
  have hsub₀ : (seq 1 : Set (Euc p₂ →L[ℝ] Euc p₁)) ⊆ (seq 0 : Set (Euc p₂ →L[ℝ] Euc p₁)) := by
    rw [hseq0, hseq1]
    rintro Y ⟨M, hM, x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have hM1 : ‖block₁ M‖ ≤ q :=
      (norm_le_setSupNorm hAb1 (mem_image_of_mem block₁ hM)).trans hA1
    have hM2 : ‖block₂ M‖ ≤ B₂ := norm_le_setSupNorm hAb2 (mem_image_of_mem block₂ hM)
    calc ‖(block₁ M).comp x + block₂ M‖
        ≤ ‖(block₁ M).comp x‖ + ‖block₂ M‖ := norm_add_le _ _
      _ ≤ ‖block₁ M‖ * ‖x‖ + ‖block₂ M‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
      _ ≤ q * R + B₂ :=
          add_le_add (mul_le_mul hM1 hx (norm_nonneg x) hq0) hM2
      _ = R := by
          dsimp only [R]
          field_simp [h1q.ne']
          ring
  have hanti : Antitone (fun n ↦ (seq n : Set (Euc p₂ →L[ℝ] Euc p₁))) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    induction n with
    | zero => exact hsub₀
    | succ n ih =>
      rw [hseq_succ (n + 1)]
      exact (affineSetMap_mono_right ih).trans_eq (hseq_succ n).symm
  let F : Set (Euc p₂ →L[ℝ] Euc p₁) := ⋂ n : ℕ, (seq n : Set (Euc p₂ →L[ℝ] Euc p₁))
  have hFc : IsCompact F :=
    (seq 0).isCompact.of_isClosed_subset
      (isClosed_iInter fun n ↦ (seq n).isCompact.isClosed) (iInter_subset _ 0)
  have hFne : F.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ (seq n : Set (Euc p₂ →L[ℝ] Euc p₁)))
      (fun n ↦ hanti (Nat.le_succ n))
      (fun n ↦ (seq n).nonempty)
      (seq 0).isCompact
      (fun n ↦ (seq n).isCompact.isClosed)
  let Xstar : NonemptyCompacts (Euc p₂ →L[ℝ] Euc p₁) := ⟨⟨F, hFc⟩, hFne⟩
  have hfix_set : affineSetMap sA F = F := by
    refine Subset.antisymm ?_ ?_
    · rw [subset_iInter_iff]
      intro n
      cases n with
      | zero =>
        exact (affineSetMap_mono_right (iInter_subset _ 0)).trans hsub₀
      | succ n =>
        rw [hseq_succ n]
        exact affineSetMap_mono_right (iInter_subset _ n)
    · intro Y hY
      have hY_n : ∀ n : ℕ, Y ∈ affineSetMap sA (seq n : Set (Euc p₂ →L[ℝ] Euc p₁)) := fun n ↦
        hseq_succ n ▸ mem_iInter.mp hY (n + 1)
      choose M hMA Z hZX hYZ using hY_n
      have hpair : ∀ n : ℕ, (M n, Z n) ∈ sA ×ˢ (seq 0 : Set (Euc p₂ →L[ℝ] Euc p₁)) := fun n ↦
        ⟨hMA n, hanti (Nat.zero_le n) (hZX n)⟩
      obtain ⟨⟨M₀, Z₀⟩, hMZ₀, φ, hφ_mono, hφ_lim⟩ :=
        (A.isCompact.prod (seq 0).isCompact).tendsto_subseq hpair
      have hZ₀_mem : Z₀ ∈ F := by
        rw [mem_iInter]
        intro k
        have hev : ∀ᶠ n in atTop, Z (φ n) ∈ (seq k : Set (Euc p₂ →L[ℝ] Euc p₁)) := by
          rw [eventually_atTop]
          refine ⟨k, fun n hn ↦ hanti (hn.trans (hφ_mono.id_le n)) (hZX (φ n))⟩
        exact (seq k).isCompact.isClosed.mem_of_tendsto
          (continuous_snd.continuousAt.tendsto.comp hφ_lim) hev
      have hcont : Continuous (fun p : (EucSum p₁ p₂ →L[ℝ] Euc p₁) × (Euc p₂ →L[ℝ] Euc p₁) ↦
          (block₁ p.1).comp p.2 + block₂ p.1) := by
        refine Continuous.add ?_ (continuous_block₂.comp continuous_fst)
        exact (ContinuousLinearMap.compL ℝ (Euc p₂) (Euc p₁) (Euc p₁)).continuous₂.comp
          ((continuous_block₁.comp continuous_fst).prodMk continuous_snd)
      have hlimY : Tendsto (fun _ : ℕ ↦ Y) atTop (𝓝 ((block₁ M₀).comp Z₀ + block₂ M₀)) :=
        (hcont.continuousAt.tendsto.comp hφ_lim).congr fun n ↦ (hYZ (φ n)).symm
      exact ⟨M₀, hMZ₀.1, Z₀, hZ₀_mem, tendsto_nhds_unique tendsto_const_nhds hlimY⟩
  have hfix : affineCompactMap A Xstar = Xstar :=
    NonemptyCompacts.ext hfix_set
  have hnorm_bound : setSupNorm (Xstar : Set (Euc p₂ →L[ℝ] Euc p₁)) ≤ R := by
    refine setSupNorm_le hR0 fun x hx ↦ ?_
    have hx0 : x ∈ (seq 0 : Set (Euc p₂ →L[ℝ] Euc p₁)) := iInter_subset _ 0 hx
    rw [hseq0, Metric.mem_closedBall, dist_zero_right] at hx0
    exact hx0
  refine ⟨Xstar, ⟨hfix, hnorm_bound⟩, ?_⟩
  rintro Y ⟨hYfix, _⟩
  have hc : ContractingWith ⟨q, hq0⟩ (affineCompactMap A) :=
    contractingWith_affineCompactMap A hq0 hq1 hA1
  exact (hc.fixedPoint_unique hYfix).trans (hc.fixedPoint_unique hfix).symm

end Papers.arxiv_2403_11687
