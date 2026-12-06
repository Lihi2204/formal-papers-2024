module

/- Source paper attribution (adapted work):
   Adapted from: Fatma Kılınç-Karzan and Shengding Sun, "On the strength of Burer's lifted
   convex relaxation to quadratic programming with ball constraints", arXiv:2407.14992 (v1),
   https://arxiv.org/abs/2407.14992v1 (DOI: 10.1007/s10107-025-02278-1). Copyright (c) 2024
   Fatma Kılınç-Karzan and Shengding Sun, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original authors is implied.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Burer's Lifted Convex Relaxation for Ball-Constrained Quadratic Programming: Definitions

This module formalizes the geometric carriers, lifted semidefinite and second-order cone
relaxations, matrix projections, rank-one extreme ray preliminaries, and Kronecker and Zhen
reformulation-linearization technique (RLT) matrix operators from `arXiv:2407.14992v1`.

## Main declarations

- `Papers.arxiv_2407_14992.liftVec`, `Papers.arxiv_2407_14992.liftHead`,
  `Papers.arxiv_2407_14992.liftQuad`, `Papers.arxiv_2407_14992.liftHomog`.
- `Papers.arxiv_2407_14992.ballConstraintSet`, `Papers.arxiv_2407_14992.liftedQuadCone`,
  `Papers.arxiv_2407_14992.burerQ`, `Papers.arxiv_2407_14992.burerP`,
  `Papers.arxiv_2407_14992.burerPInv`, `Papers.arxiv_2407_14992.burerBallVecSingle`,
  `Papers.arxiv_2407_14992.burerBallVec`, `Papers.arxiv_2407_14992.homogBallSet`.
- `Papers.arxiv_2407_14992.lorentzInit`, `Papers.arxiv_2407_14992.lorentzLastEquiv`,
  `Papers.arxiv_2407_14992.lorentzConeLast`,
  `Papers.arxiv_2407_14992.mem_frontier_lorentzConeLast_iff`,
  `Papers.arxiv_2407_14992.isFaceOf_lorentzConeLast_of_mem_frontier`.
- `Papers.arxiv_2407_14992.burerAct`, `Papers.arxiv_2407_14992.burerCone`,
  `Papers.arxiv_2407_14992.burerPairCone`, `Papers.arxiv_2407_14992.burerConeTwo`,
  `Papers.arxiv_2407_14992.burerExactConeTwo`, `Papers.arxiv_2407_14992.burerSingleCone`,
  `Papers.arxiv_2407_14992.projX`, `Papers.arxiv_2407_14992.projx`,
  `Papers.arxiv_2407_14992.projPair`.
- `Papers.arxiv_2407_14992.inner_burerQ_outerSelf_nonneg_iff`,
  `Papers.arxiv_2407_14992.inner_burerQ_outerSelf_eq_zero_iff_mem_frontier`,
  `Papers.arxiv_2407_14992.rank_one_extreme_ray_burerCone`.
- `Papers.arxiv_2407_14992.ballArrow`, `Papers.arxiv_2407_14992.kronBlockH`,
  `Papers.arxiv_2407_14992.kroneckerRLTTwo`, `Papers.arxiv_2407_14992.kroneckerRLT`,
  `Papers.arxiv_2407_14992.homogKroneckerRLTTwo`, `Papers.arxiv_2407_14992.homogKroneckerRLT`,
  `Papers.arxiv_2407_14992.zhenBlock`, `Papers.arxiv_2407_14992.zhenMatrix`.

## Source correspondence

Formalizes Sections 1, 2, and 3.1 (and RLT operators of Sections 3, 3.3, 3.4) of
`main2.4.tex` (`arXiv:2407.14992v1`):
- Eq. (1) (`main2.4.tex:65-68`), Eq. (2) (`main2.4.tex:74-76`):
  `Papers.arxiv_2407_14992.ballConstraintSet`, `Papers.arxiv_2407_14992.radius_nonneg_of_nonempty`,
  `Papers.arxiv_2407_14992.liftedQuadCone`.
- Eq. (3) (`main2.4.tex:112-116`): `Papers.arxiv_2407_14992.lorentzConeLast`,
  `Papers.arxiv_2407_14992.burerQ`, `Papers.arxiv_2407_14992.burerP`,
  `Papers.arxiv_2407_14992.burerBallVec`, `Papers.arxiv_2407_14992.homogBallSet`,
  `Papers.arxiv_2407_14992.image_liftHead_homogBallSet`,
  `Papers.arxiv_2407_14992.convexHull_ballConstraintSet_eq`, `Papers.arxiv_2407_14992.burerCone`.
- Eq. (4) (`main2.4.tex:162-164`), Lemma 2 (`main2.4.tex:340-345`): `Papers.arxiv_2407_14992.projX`,
  `Papers.arxiv_2407_14992.projx`, `Papers.arxiv_2407_14992.projPair`,
  `Papers.arxiv_2407_14992.ballArrow`, `Papers.arxiv_2407_14992.posSemidef_ballArrow_iff`,
  `Papers.arxiv_2407_14992.kronBlockH`, `Papers.arxiv_2407_14992.kroneckerRLTTwo`,
  `Papers.arxiv_2407_14992.kroneckerRLT`, `Papers.arxiv_2407_14992.kroneckerRLTTwo_outerSelf`,
  `Papers.arxiv_2407_14992.homogKroneckerRLTTwo`, `Papers.arxiv_2407_14992.homogKroneckerRLT`.
- Eq. (5) (`main2.4.tex:186-189`), Eq. (6) (`main2.4.tex:231-238`), Proposition 2
  (`main2.4.tex:244-251`): `Papers.arxiv_2407_14992.burerPairCone`,
  `Papers.arxiv_2407_14992.burerCone_eq_iInter_burerPairCone`,
  `Papers.arxiv_2407_14992.burerConeTwo`, `Papers.arxiv_2407_14992.burerExactConeTwo`,
  `Papers.arxiv_2407_14992.burerSingleCone`.
- Fact 1 (`main2.4.tex:198-200`): `Papers.arxiv_2407_14992.inner_burerQ_outerSelf_nonneg_iff`,
  `Papers.arxiv_2407_14992.dotProduct_burerQ_mulVec_nonneg_iff`,
  `Papers.arxiv_2407_14992.inner_burerQ_outerSelf_eq_zero_iff_mem_frontier`,
  `Papers.arxiv_2407_14992.dotProduct_burerQ_mulVec_eq_zero_iff_mem_frontier`.
- Proposition 1 (`main2.4.tex:213-215`): `Papers.arxiv_2407_14992.rank_one_mem_burerCone`,
  `Papers.arxiv_2407_14992.rank_one_extreme_ray_burerCone`,
  `Papers.arxiv_2407_14992.inv_smul_mem_homogBallSet_of_rank_one_extreme_ray`.
- Eq. (11) (`main2.4.tex:475-483`): `Papers.arxiv_2407_14992.zhenBlock`,
  `Papers.arxiv_2407_14992.zhenMatrix`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Kronecker Pointwise

namespace Papers.arxiv_2407_14992

section LiftedCoords
variable {m n : ℕ}

/-! ### 1. Lifted coordinates on `EuclideanSpace ℝ (Fin (n + 2))` -/

/-- Lifted vector `(x, t, x₀)` in `EuclideanSpace ℝ (Fin (n + 2))` sending `Fin.castAdd 2 k ↦ x k`,
`Fin.natAdd n 0 ↦ t`, and `Fin.natAdd n 1 ↦ x₀`. -/
@[nolint defsWithUnderscore] def liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    EuclideanSpace ℝ (Fin (n + 2)) := WithLp.toLp 2 (Fin.append x.ofLp ![t, x₀])

lemma liftVec_def (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    liftVec x t x₀ = WithLp.toLp 2 (Fin.append x.ofLp ![t, x₀]) := by rfl
@[simp, grind =] lemma liftVec_castAdd (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) (k : Fin n) :
    liftVec x t x₀ (Fin.castAdd 2 k) = x k := Fin.append_left x.ofLp ![t, x₀] k
@[simp, grind =] lemma liftVec_natAdd_zero (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    liftVec x t x₀ (Fin.natAdd n 0) = t := by
  change Fin.append x.ofLp ![t, x₀] (Fin.natAdd n 0) = t; rw [Fin.append_right]; rfl
@[simp, grind =] lemma liftVec_natAdd_one (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    liftVec x t x₀ (Fin.natAdd n 1) = x₀ := by
  change Fin.append x.ofLp ![t, x₀] (Fin.natAdd n 1) = x₀; rw [Fin.append_right]; rfl

/-- Spatial projection onto the first `n` coordinates of `w : EuclideanSpace ℝ (Fin (n + 2))`. -/
@[nolint defsWithUnderscore] def liftHead (w : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ w (Fin.castAdd 2 k)

lemma liftHead_def (w : EuclideanSpace ℝ (Fin (n + 2))) :
    liftHead w = WithLp.toLp 2 fun k ↦ w (Fin.castAdd 2 k) := by rfl
@[simp, grind =] lemma liftHead_apply (w : EuclideanSpace ℝ (Fin (n + 2))) (k : Fin n) :
    liftHead w k = w (Fin.castAdd 2 k) := by rfl

/-- Projection onto the `(n + 1)`-st quadratic coordinate `w (Fin.natAdd n 0)`. -/
@[nolint defsWithUnderscore] def liftQuad (w : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  w (Fin.natAdd n 0)
lemma liftQuad_def (w : EuclideanSpace ℝ (Fin (n + 2))) :
    liftQuad w = w (Fin.natAdd n 0) := by rfl

/-- Projection onto the `(n + 2)`-nd homogenizing coordinate `w (Fin.natAdd n 1)`. -/
@[nolint defsWithUnderscore] def liftHomog (w : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  w (Fin.natAdd n 1)
lemma liftHomog_def (w : EuclideanSpace ℝ (Fin (n + 2))) :
    liftHomog w = w (Fin.natAdd n 1) := by rfl

@[simp, grind =] lemma liftHead_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    liftHead (liftVec x t x₀) = x := by ext k; simp
@[simp, grind =] lemma liftQuad_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    liftQuad (liftVec x t x₀) = t := liftVec_natAdd_zero x t x₀
@[simp, grind =] lemma liftHomog_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    liftHomog (liftVec x t x₀) = x₀ := liftVec_natAdd_one x t x₀

/-- Eta-expansion `liftVec (liftHead w) (liftQuad w) (liftHomog w) = w`. -/
@[simp] theorem liftVec_eta (w : EuclideanSpace ℝ (Fin (n + 2))) :
    liftVec (liftHead w) (liftQuad w) (liftHomog w) = w := by
  ext i; refine Fin.addCases (fun k ↦ by simp) (fun j ↦ ?_) i
  fin_cases j <;> simp [liftQuad_def, liftHomog_def]

@[simp] lemma liftHead_zero : liftHead (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by ext k; rfl
@[simp] lemma liftHead_add (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 2))) :
    liftHead (w₁ + w₂) = liftHead w₁ + liftHead w₂ := by ext k; rfl
@[simp] lemma liftHead_neg (w : EuclideanSpace ℝ (Fin (n + 2))) :
    liftHead (-w) = -liftHead w := by ext k; rfl
@[simp] lemma liftHead_smul (α : ℝ) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    liftHead (α • w) = α • liftHead w := by ext k; rfl
@[simp] lemma liftQuad_zero : liftQuad (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by rfl
@[simp] lemma liftQuad_add (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 2))) :
    liftQuad (w₁ + w₂) = liftQuad w₁ + liftQuad w₂ := by rfl
@[simp] lemma liftQuad_smul (α : ℝ) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    liftQuad (α • w) = α * liftQuad w := by rfl
@[simp] lemma liftHomog_zero : liftHomog (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by rfl
@[simp] lemma liftHomog_add (w₁ w₂ : EuclideanSpace ℝ (Fin (n + 2))) :
    liftHomog (w₁ + w₂) = liftHomog w₁ + liftHomog w₂ := by rfl
@[simp] lemma liftHomog_smul (α : ℝ) (w : EuclideanSpace ℝ (Fin (n + 2))) :
    liftHomog (α • w) = α * liftHomog w := by rfl

@[simp] lemma liftVec_zero : liftVec (0 : EuclideanSpace ℝ (Fin n)) 0 0 = 0 := by
  ext i; refine Fin.addCases (fun k ↦ by simp) (fun j ↦ ?_) i; fin_cases j <;> simp
@[simp] lemma liftVec_add (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ x₀₁ x₀₂ : ℝ) :
    liftVec (x₁ + x₂) (t₁ + t₂) (x₀₁ + x₀₂) = liftVec x₁ t₁ x₀₁ + liftVec x₂ t₂ x₀₂ := by
  ext i; refine Fin.addCases (fun k ↦ by simp) (fun j ↦ ?_) i; fin_cases j <;> simp
@[simp] lemma liftVec_neg (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    liftVec (-x) (-t) (-x₀) = -liftVec x t x₀ := by
  ext i; refine Fin.addCases (fun k ↦ by simp) (fun j ↦ ?_) i; fin_cases j <;> simp
@[simp] lemma liftVec_smul (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    liftVec (α • x) (α * t) (α * x₀) = α • liftVec x t x₀ := by
  ext i; refine Fin.addCases (fun k ↦ by simp) (fun j ↦ ?_) i; fin_cases j <;> simp

lemma smul_liftVec (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    α • liftVec x t x₀ = liftVec (α • x) (α * t) (α * x₀) := (liftVec_smul α x t x₀).symm
@[simp] lemma liftVec_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} {t x₀ : ℝ} :
    liftVec x t x₀ = 0 ↔ x = 0 ∧ t = 0 ∧ x₀ = 0 :=
  ⟨fun h ↦ ⟨by simpa using congrArg liftHead h, by simpa using congrArg liftQuad h,
    by simpa using congrArg liftHomog h⟩, fun ⟨hx, ht, hx₀⟩ ↦ by simp [hx, ht, hx₀]⟩

/-- Continuous `ℝ`-linear map projecting `EuclideanSpace ℝ (Fin (n + 2))` via `liftHead`. -/
@[nolint defsWithUnderscore] noncomputable def liftHeadCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap ⟨⟨liftHead, liftHead_add⟩, liftHead_smul⟩
@[simp, grind =] lemma liftHeadCLM_apply (w : EuclideanSpace ℝ (Fin (n + 2))) :
    liftHeadCLM n w = liftHead w := by rfl

/-- Euclidean inner product of two lifted vectors `liftVec x₁ t₁ x₀₁` and `liftVec x₂ t₂ x₀₂`. -/
@[simp] theorem inner_liftVec (x₁ : EuclideanSpace ℝ (Fin n)) (t₁ x₀₁ : ℝ)
    (x₂ : EuclideanSpace ℝ (Fin n)) (t₂ x₀₂ : ℝ) :
    inner ℝ (liftVec x₁ t₁ x₀₁) (liftVec x₂ t₂ x₀₂) = inner ℝ x₁ x₂ + t₁ * t₂ + x₀₁ * x₀₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [liftVec_castAdd, liftVec_natAdd_zero, liftVec_natAdd_one, RCLike.inner_apply,
    conj_trivial]; ring

/-- Squared Euclidean norm of `liftVec x t x₀`. -/
@[simp] theorem norm_sq_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    ‖liftVec x t x₀‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 + x₀ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_liftVec, real_inner_self_eq_norm_sq]; ring

/-! ### 2. Ball constraint set, lifted cone, and homogenized set -/

/-- Intersection of `m` closed Euclidean balls $\{x \in \mathbb{R}^n : \forall i, \lVert x - c_i
\rVert_2 \le r_i\}$. -/
@[expose, nolint defsWithUnderscore]
def ballConstraintSet (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, ‖x - c i‖ ≤ r i}

lemma ballConstraintSet_def (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    ballConstraintSet c r = {x | ∀ i, ‖x - c i‖ ≤ r i} := by rfl
@[simp, grind =] lemma mem_ballConstraintSet_iff {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {r : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ballConstraintSet c r ↔ ∀ i, ‖x - c i‖ ≤ r i := .rfl

/-- Every radius `r i` is nonnegative whenever `ballConstraintSet c r` is nonempty. -/
theorem radius_nonneg_of_nonempty {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty) (i : Fin m) : 0 ≤ r i :=
  let ⟨x, hx⟩ := hS; (norm_nonneg (x - c i)).trans (hx i)

/-- Conical hull $\mathcal{D} = \mathrm{cone}\{(x x^\top, x) : x \in S\}$ of lifted quadratic
pairs over `ballConstraintSet c r`. -/
@[nolint defsWithUnderscore]
noncomputable def liftedQuadCone (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    PointedCone ℝ (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  PointedCone.hull ℝ ((fun x ↦ (Matrix.SymmFrobenius.outerSelf x, x)) '' ballConstraintSet c r)

lemma liftedQuadCone_def (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    liftedQuadCone c r = PointedCone.hull ℝ
      ((fun x ↦ (Matrix.SymmFrobenius.outerSelf x, x)) '' ballConstraintSet c r) := by rfl

/-- Every feasible `x ∈ ballConstraintSet c r` lifts to `(outerSelf x, x) ∈ liftedQuadCone c r`. -/
theorem outerSelf_pair_mem_liftedQuadCone {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ballConstraintSet c r) :
    (Matrix.SymmFrobenius.outerSelf x, x) ∈ liftedQuadCone c r :=
  PointedCone.subset_hull ⟨x, hx, rfl⟩

/-- Symmetric indefinite matrix $Q = \mathrm{diag}(-2 I_n, \begin{smallmatrix} 0 & 1 \\ 1 & 0
\end{smallmatrix})$ in `Matrix.SymmFrobenius (Fin (n + 2))`. -/
@[expose, nolint defsWithUnderscore] def burerQ (n : ℕ) : Matrix.SymmFrobenius (Fin (n + 2)) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j ↦ Fin.addCases
      (fun k ↦ Fin.addCases (fun l ↦ if k = l then (-2 : ℝ) else 0) (fun _ ↦ 0) j)
      (fun a ↦ Fin.addCases (fun _ ↦ 0)
        (fun b ↦ if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then (1 : ℝ) else 0) j) i)
    (by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
        refine Fin.addCases (fun k ↦ ?_) (fun a ↦ ?_) i <;>
          refine Fin.addCases (fun l ↦ ?_) (fun b ↦ ?_) j <;>
          simp only [Fin.addCases_left, Fin.addCases_right]
        · by_cases h : k = l <;> simp [h, eq_comm]
        · fin_cases a <;> fin_cases b <;> simp)

@[simp, grind =] lemma toMatrix_burerQ_castAdd_castAdd (k l : Fin n) :
    (burerQ n).toMatrix (Fin.castAdd 2 k) (Fin.castAdd 2 l) = if k = l then -2 else 0 := by
  simp [burerQ]
@[simp, grind =] lemma toMatrix_burerQ_castAdd_natAdd (k : Fin n) (b : Fin 2) :
    (burerQ n).toMatrix (Fin.castAdd 2 k) (Fin.natAdd n b) = 0 := by simp [burerQ]
@[simp, grind =] lemma toMatrix_burerQ_natAdd_castAdd (a : Fin 2) (l : Fin n) :
    (burerQ n).toMatrix (Fin.natAdd n a) (Fin.castAdd 2 l) = 0 := by simp [burerQ]
@[simp, grind =] lemma toMatrix_burerQ_natAdd_zero_zero (n : ℕ) :
    (burerQ n).toMatrix (Fin.natAdd n 0) (Fin.natAdd n 0) = 0 := by simp [burerQ]
@[simp, grind =] lemma toMatrix_burerQ_natAdd_zero_one (n : ℕ) :
    (burerQ n).toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1) = 1 := by simp [burerQ]
@[simp, grind =] lemma toMatrix_burerQ_natAdd_one_zero (n : ℕ) :
    (burerQ n).toMatrix (Fin.natAdd n 1) (Fin.natAdd n 0) = 1 := by simp [burerQ]
@[simp, grind =] lemma toMatrix_burerQ_natAdd_one_one (n : ℕ) :
    (burerQ n).toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 0 := by simp [burerQ]

/-- Action of `(burerQ n).toMatrix` on `liftVec x t x₀`. -/
@[simp] theorem burerQ_mulVec_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    WithLp.toLp 2 ((burerQ n).toMatrix *ᵥ (liftVec x t x₀).ofLp) =
      liftVec ((-2 : ℝ) • x) x₀ t := by
  ext i; refine Fin.addCases (fun k ↦ ?_) (fun a ↦ ?_) i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, ite_mul]
  · fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_two]

/-- Quadratic form evaluation `(liftVec x t x₀)ᵀ Q (liftVec x t x₀) = 2 * (t * x₀ - ‖x‖ ^ 2)`. -/
@[simp] theorem dotProduct_burerQ_mulVec_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    (liftVec x t x₀).ofLp ⬝ᵥ ((burerQ n).toMatrix *ᵥ (liftVec x t x₀).ofLp) =
      2 * (t * x₀ - ‖x‖ ^ 2) := by
  rw [← Matrix.SymmFrobenius.inner_outerSelf_left,
    Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp, burerQ_mulVec_liftVec, inner_liftVec,
    inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- Frobenius inner product `inner ℝ (burerQ n) (outerSelf (liftVec x t x₀))` equals
`2 * (t * x₀ - ‖x‖ ^ 2)`. -/
theorem inner_burerQ_outerSelf_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    inner ℝ (burerQ n) (Matrix.SymmFrobenius.outerSelf (liftVec x t x₀)) =
      2 * (t * x₀ - ‖x‖ ^ 2) := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_right, dotProduct_burerQ_mulVec_liftVec]

/-- Explicit expansion of `inner ℝ (burerQ n) Z` for any symmetric matrix `Z`. -/
theorem inner_burerQ_eq (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    inner ℝ (burerQ n) Z = -2 * (∑ k : Fin n, Z.toMatrix (Fin.castAdd 2 k) (Fin.castAdd 2 k)) +
      2 * Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_add, Fin.sum_univ_two]
  have htop : ∑ k : Fin n, ∑ j : Fin (n + 2),
        (burerQ n).toMatrix (Fin.castAdd 2 k) j * Z.toMatrix (Fin.castAdd 2 k) j =
      -2 * ∑ k : Fin n, Z.toMatrix (Fin.castAdd 2 k) (Fin.castAdd 2 k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp [ite_mul]
  rw [htop, Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_add, Fin.sum_univ_two,
    Z.toMatrix_apply_comm (Fin.natAdd n 1) (Fin.natAdd n 0)]
  simp only [Fin.isValue, toMatrix_burerQ_natAdd_castAdd, zero_mul, Finset.sum_const_zero,
    toMatrix_burerQ_natAdd_zero_zero, toMatrix_burerQ_natAdd_zero_one, one_mul, zero_add,
    toMatrix_burerQ_natAdd_one_zero, toMatrix_burerQ_natAdd_one_one, add_zero]; ring

/-- Nonsingular block matrix $P = \mathrm{diag}(2 I_n, \begin{smallmatrix} 1 & -1 \\ 1 & 1
\end{smallmatrix})$ mapping `(x, t, x₀)` to `(2x, t - x₀, t + x₀)`. -/
@[nolint defsWithUnderscore] def burerP (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases
    (fun k ↦ Fin.addCases (fun l ↦ if k = l then (2 : ℝ) else 0) (fun _ ↦ 0) j)
    (fun a ↦ Fin.addCases (fun _ ↦ 0) (fun b ↦ if a = 0 ∧ b = 1 then (-1 : ℝ) else 1) j) i

/-- Explicit inverse matrix $P^{-1}$ of `burerP n`. -/
@[nolint defsWithUnderscore] noncomputable def burerPInv (n : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases
    (fun k ↦ Fin.addCases (fun l ↦ if k = l then (2⁻¹ : ℝ) else 0) (fun _ ↦ 0) j)
    (fun a ↦ Fin.addCases (fun _ ↦ 0) (fun b ↦ if a = 1 ∧ b = 0 then (-2⁻¹ : ℝ) else 2⁻¹) j) i

private lemma castAdd_ne_natAdd (k : Fin n) (b : Fin 2) :
    Fin.castAdd 2 k ≠ Fin.natAdd n b := by simp [Fin.ext_iff]; omega

private lemma burerP_inv_entry_aux (A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (cA cB : ℝ)
    (h1 : ∀ k l : Fin n, A (Fin.castAdd 2 k) (Fin.castAdd 2 l) = if k = l then cA else 0)
    (h2 : ∀ k l : Fin n, B (Fin.castAdd 2 k) (Fin.castAdd 2 l) = if k = l then cB else 0)
    (hc : cA * cB = 1) (h10 : ∀ k b, A (Fin.castAdd 2 k) (Fin.natAdd n b) = 0)
    (h01 : ∀ a l, A (Fin.natAdd n a) (Fin.castAdd 2 l) = 0)
    (g10 : ∀ k b, B (Fin.castAdd 2 k) (Fin.natAdd n b) = 0)
    (g01 : ∀ a l, B (Fin.natAdd n a) (Fin.castAdd 2 l) = 0)
    (h22 : ∀ a b : Fin 2, ∑ c : Fin 2, A (Fin.natAdd n a) (Fin.natAdd n c) *
      B (Fin.natAdd n c) (Fin.natAdd n b) = if a = b then 1 else 0) : A * B = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
  refine Fin.addCases (fun k ↦ ?_) (fun a ↦ ?_) i <;>
    refine Fin.addCases (fun l ↦ ?_) (fun b ↦ ?_) j
  · by_cases h : k = l <;> simp [h1, h2, h10, g01, ite_mul, h, hc]
  · simp [h10, g10, castAdd_ne_natAdd]
  · simp [h01, g01, (castAdd_ne_natAdd l a).symm]
  · simp [h01, g10, Fin.natAdd_inj, h22 a b]

/-- Right-inverse identity `burerP n * burerPInv n = 1`. -/
@[simp] theorem burerP_mul_burerPInv (n : ℕ) : burerP n * burerPInv n = 1 :=
  burerP_inv_entry_aux _ _ 2 2⁻¹ (by simp [burerP]) (by simp [burerPInv]) (by norm_num)
    (by simp [burerP]) (by simp [burerP]) (by simp [burerPInv]) (by simp [burerPInv]) fun a b ↦ by
      fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, burerP, burerPInv]

/-- Left-inverse identity `burerPInv n * burerP n = 1`. -/
@[simp] theorem burerPInv_mul_burerP (n : ℕ) : burerPInv n * burerP n = 1 :=
  burerP_inv_entry_aux _ _ 2⁻¹ 2 (by simp [burerPInv]) (by simp [burerP]) (by norm_num)
    (by simp [burerPInv]) (by simp [burerPInv]) (by simp [burerP]) (by simp [burerP]) fun a b ↦ by
      fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, burerP, burerPInv]

/-- `burerP n` is an invertible `(n + 2) × (n + 2)` real matrix. -/
theorem isUnit_burerP (n : ℕ) : IsUnit (burerP n) :=
  ⟨⟨burerP n, burerPInv n, burerP_mul_burerPInv n, burerPInv_mul_burerP n⟩, rfl⟩

/-- Matrix-vector multiplication by `burerP n` is injective. -/
theorem mulVec_burerP_injective (n : ℕ) : Function.Injective (burerP n).mulVec := fun _ _ h ↦ by
  simpa only [Matrix.mulVec_mulVec, burerPInv_mul_burerP, Matrix.one_mulVec] using
    congrArg (burerPInv n).mulVec h

/-- Action of `burerP n` on `liftVec x t x₀`, producing `liftVec (2 • x) (t - x₀) (t + x₀)`. -/
@[simp, grind =] theorem burerP_mulVec_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    WithLp.toLp 2 (burerP n *ᵥ (liftVec x t x₀).ofLp) =
      liftVec ((2 : ℝ) • x) (t - x₀) (t + x₀) := by
  ext i; refine Fin.addCases (fun k ↦ ?_) (fun a ↦ ?_) i
  · simp [burerP, Matrix.mulVec, dotProduct, Fin.sum_univ_add, ite_mul]
  · fin_cases a <;> simp [burerP, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_two]
    ring

/-- Coordinate formula for `WithLp.toLp 2 (burerP n *ᵥ w.ofLp)` on any `w`. -/
theorem burerP_mulVec_eq (w : EuclideanSpace ℝ (Fin (n + 2))) :
    WithLp.toLp 2 (burerP n *ᵥ w.ofLp) =
      liftVec ((2 : ℝ) • liftHead w) (liftQuad w - liftHomog w) (liftQuad w + liftHomog w) := by
  conv_lhs => rw [← liftVec_eta w]
  exact burerP_mulVec_liftVec (liftHead w) (liftQuad w) (liftHomog w)

/-- Lifted single-ball vector $d = (2 c, -1, r^2 - \lVert c \rVert_2^2)$. -/
@[nolint defsWithUnderscore] noncomputable def burerBallVecSingle (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : EuclideanSpace ℝ (Fin (n + 2)) := liftVec ((2 : ℝ) • c) (-1) (r ^ 2 - ‖c‖ ^ 2)

lemma burerBallVecSingle_def (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    burerBallVecSingle c r = liftVec ((2 : ℝ) • c) (-1) (r ^ 2 - ‖c‖ ^ 2) := by rfl
@[simp, grind =] lemma liftHead_burerBallVecSingle (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    liftHead (burerBallVecSingle c r) = (2 : ℝ) • c := by simp [burerBallVecSingle_def]
@[simp, grind =] lemma liftQuad_burerBallVecSingle (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    liftQuad (burerBallVecSingle c r) = -1 := by simp [burerBallVecSingle_def]
@[simp, grind =] lemma liftHomog_burerBallVecSingle (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    liftHomog (burerBallVecSingle c r) = r ^ 2 - ‖c‖ ^ 2 := by simp [burerBallVecSingle_def]

/-- Inner product of `burerBallVecSingle c r` with `liftVec x t x₀`. -/
theorem inner_burerBallVecSingle_liftVec (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    inner ℝ (burerBallVecSingle c r) (liftVec x t x₀) =
      2 * inner ℝ c x - t + (r ^ 2 - ‖c‖ ^ 2) * x₀ := by
  rw [burerBallVecSingle_def, inner_liftVec, inner_smul_left, RCLike.conj_to_real]; ring

/-- Pairing `burerBallVecSingle c r` with `(x, ‖x‖², 1)` evaluates to `r ^ 2 - ‖x - c‖ ^ 2`. -/
@[simp] theorem inner_burerBallVecSingle_liftVec_one (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (burerBallVecSingle c r) (liftVec x (‖x‖ ^ 2) 1) = r ^ 2 - ‖x - c‖ ^ 2 := by
  rw [inner_burerBallVecSingle_liftVec, norm_sub_sq_real, real_inner_comm c x]; ring

/-- Indexed lifted ball vector $d^i = (2 c_i, -1, r_i^2 - \lVert c_i \rVert_2^2)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def burerBallVec (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i : Fin m) : EuclideanSpace ℝ (Fin (n + 2)) := burerBallVecSingle (c i) (r i)

lemma burerBallVec_def (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) (i : Fin m) :
    burerBallVec c r i = burerBallVecSingle (c i) (r i) := by rfl
@[simp, grind =] lemma liftHead_burerBallVec (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i : Fin m) : liftHead (burerBallVec c r i) = (2 : ℝ) • c i :=
  liftHead_burerBallVecSingle (c i) (r i)
@[simp, grind =] lemma liftQuad_burerBallVec (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i : Fin m) : liftQuad (burerBallVec c r i) = -1 := liftQuad_burerBallVecSingle (c i) (r i)
@[simp, grind =] lemma liftHomog_burerBallVec (c : Fin m → EuclideanSpace ℝ (Fin n))
    (r : Fin m → ℝ) (i : Fin m) : liftHomog (burerBallVec c r i) = r i ^ 2 - ‖c i‖ ^ 2 :=
  liftHomog_burerBallVecSingle (c i) (r i)
@[simp] theorem inner_burerBallVec_liftVec_one (c : Fin m → EuclideanSpace ℝ (Fin n))
    (r : Fin m → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (burerBallVec c r i) (liftVec x (‖x‖ ^ 2) 1) = r i ^ 2 - ‖x - c i‖ ^ 2 :=
  inner_burerBallVecSingle_liftVec_one (c i) (r i) x

/-- Homogenized lifted ball set $\widetilde{S} = \{w = (x, t, x_0) \in \mathbb{R}^{n+2} :
x_0 = 1,\ \lVert x \rVert_2^2 = t x_0,\ \forall i,\ \langle d^i, w \rangle \ge 0\}$. -/
@[nolint defsWithUnderscore] def homogBallSet (c : Fin m → EuclideanSpace ℝ (Fin n))
    (r : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  {w | liftHomog w = 1 ∧ ‖liftHead w‖ ^ 2 = liftQuad w * liftHomog w ∧
    ∀ i, 0 ≤ inner ℝ (burerBallVec c r i) w}

lemma homogBallSet_def (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    homogBallSet c r = {w | liftHomog w = 1 ∧ ‖liftHead w‖ ^ 2 = liftQuad w * liftHomog w ∧
      ∀ i, 0 ≤ inner ℝ (burerBallVec c r i) w} := by rfl
@[simp, grind =] lemma mem_homogBallSet_iff {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 2))} :
    w ∈ homogBallSet c r ↔ liftHomog w = 1 ∧ ‖liftHead w‖ ^ 2 = liftQuad w * liftHomog w ∧
      ∀ i, 0 ≤ inner ℝ (burerBallVec c r i) w := .rfl

/-- Every `x ∈ ballConstraintSet c r` lifts via `(x, ‖x‖², 1)` into `homogBallSet c r`. -/
theorem liftVec_one_mem_homogBallSet_of_mem_ballConstraintSet {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {r : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ballConstraintSet c r) :
    liftVec x (‖x‖ ^ 2) 1 ∈ homogBallSet c r := by
  refine ⟨by simp, by simp, fun i ↦ ?_⟩
  rw [inner_burerBallVec_liftVec_one, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg (x - c i)) (hx i) 2

/-- Under `(ballConstraintSet c r).Nonempty`, `liftHead '' homogBallSet c r` equals
`ballConstraintSet c r`. -/
theorem image_liftHead_homogBallSet {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty) :
    liftHead '' homogBallSet c r = ballConstraintSet c r := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨liftVec x (‖x‖ ^ 2) 1,
    liftVec_one_mem_homogBallSet_of_mem_ballConstraintSet hx, liftHead_liftVec x (‖x‖ ^ 2) 1⟩⟩
  rintro ⟨w, ⟨hx₀, hquad, hball⟩, rfl⟩ i
  have hw : w = liftVec (liftHead w) (‖liftHead w‖ ^ 2) 1 := by
    simpa [hx₀, hquad] using (liftVec_eta w).symm
  have hi := hball i
  rw [hw, inner_burerBallVec_liftVec_one, sub_nonneg] at hi
  exact (sq_le_sq₀ (norm_nonneg _) (radius_nonneg_of_nonempty hS i)).mp hi

/-- Under `(ballConstraintSet c r).Nonempty`, `convexHull ℝ (ballConstraintSet c r)` equals
`liftHead '' convexHull ℝ (homogBallSet c r)`. -/
theorem convexHull_ballConstraintSet_eq {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty) :
    convexHull ℝ (ballConstraintSet c r) = liftHead '' convexHull ℝ (homogBallSet c r) := by
  rw [← image_liftHead_homogBallSet hS]
  exact ((liftHeadCLM n).toLinearMap.image_convexHull (homogBallSet c r)).symm

/-! ### 3. Lorentz cone $\mathbb{L}^{n+2}$ (`lorentzConeLast n`) and boundary geometry -/

/-- Projection onto the first `n + 1` coordinates `k ↦ u k.castSucc` of
`u : EuclideanSpace ℝ (Fin (n + 2))`. -/
@[nolint defsWithUnderscore] def lorentzInit (u : EuclideanSpace ℝ (Fin (n + 2))) :
    EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun k ↦ u k.castSucc

lemma lorentzInit_def (u : EuclideanSpace ℝ (Fin (n + 2))) :
    lorentzInit u = WithLp.toLp 2 fun k ↦ u k.castSucc := by rfl
@[simp, grind =] lemma lorentzInit_apply (u : EuclideanSpace ℝ (Fin (n + 2))) (k : Fin (n + 1)) :
    lorentzInit u k = u k.castSucc := by rfl
@[simp] lemma lorentzInit_zero : lorentzInit (0 : EuclideanSpace ℝ (Fin (n + 2))) = 0 := by
  ext k; rfl
@[simp] lemma lorentzInit_add (u₁ u₂ : EuclideanSpace ℝ (Fin (n + 2))) :
    lorentzInit (u₁ + u₂) = lorentzInit u₁ + lorentzInit u₂ := by ext k; rfl
@[simp] lemma lorentzInit_neg (u : EuclideanSpace ℝ (Fin (n + 2))) :
    lorentzInit (-u) = -lorentzInit u := by ext k; rfl
@[simp] lemma lorentzInit_smul (α : ℝ) (u : EuclideanSpace ℝ (Fin (n + 2))) :
    lorentzInit (α • u) = α • lorentzInit u := by ext k; rfl

private lemma fin_natAdd_one_eq_last (n : ℕ) : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) := by
  ext; simp
private lemma fin_last_castSucc_eq_natAdd_zero (n : ℕ) :
    (Fin.last n).castSucc = Fin.natAdd n (0 : Fin 2) := by ext; simp
private lemma fin_castSucc_castSucc_eq_castAdd (n : ℕ) (k : Fin n) :
    k.castSucc.castSucc = Fin.castAdd 2 k := by ext; simp

/-- Squared norm of `lorentzInit (liftVec x t x₀)` equals `‖x‖ ^ 2 + t ^ 2`. -/
@[simp] theorem norm_sq_lorentzInit_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    ‖lorentzInit (liftVec x t x₀)‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [lorentzInit_apply, fin_castSucc_castSucc_eq_castAdd, liftVec_castAdd,
    fin_last_castSucc_eq_natAdd_zero, liftVec_natAdd_zero, Real.norm_eq_abs, sq_abs]

/-- Linear isometric equivalence sending `u : EuclideanSpace ℝ (Fin (n + 2))` to
`(u (Fin.natAdd n 1), lorentzInit u)`. -/
@[nolint defsWithUnderscore] noncomputable def lorentzLastEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 2)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1))) where
  toFun u := WithLp.toLp 2 (u (Fin.natAdd n 1), lorentzInit u)
  invFun z := WithLp.toLp 2 (Fin.snoc z.snd.ofLp z.fst)
  left_inv u := by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ by simp) i; simp [fin_natAdd_one_eq_last]
  right_inv z :=
    (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))).injective
      (Prod.ext (by simp [fin_natAdd_one_eq_last]) (by ext k; simp))
  map_add' u₁ u₂ :=
    (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))).injective
      (Prod.ext rfl (lorentzInit_add u₁ u₂))
  map_smul' α u :=
    (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))).injective
      (Prod.ext rfl (lorentzInit_smul α u))
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖u (Fin.natAdd n 1)‖ ^ 2 + ‖lorentzInit u‖ ^ 2 = ‖u‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq (lorentzInit u), EuclideanSpace.norm_sq_eq u]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [fin_natAdd_one_eq_last]; simp only [lorentzInit_apply]; ring

@[simp, grind =] lemma lorentzLastEquiv_fst (u : EuclideanSpace ℝ (Fin (n + 2))) :
    (lorentzLastEquiv n u).fst = u (Fin.natAdd n 1) := by rfl
@[simp, grind =] lemma lorentzLastEquiv_snd (u : EuclideanSpace ℝ (Fin (n + 2))) :
    (lorentzLastEquiv n u).snd = lorentzInit u := by rfl
@[simp, grind =] lemma lorentzLastEquiv_symm_natAdd_one
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) :
    (lorentzLastEquiv n).symm z (Fin.natAdd n 1) = z.fst := by
  change Fin.snoc (α := fun _ ↦ ℝ) z.snd.ofLp z.fst (Fin.natAdd n (1 : Fin 2)) = z.fst
  rw [fin_natAdd_one_eq_last, Fin.snoc_last]
@[simp, grind =] lemma lorentzLastEquiv_symm_castSucc
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n + 1)))) (k : Fin (n + 1)) :
    (lorentzLastEquiv n).symm z k.castSucc = z.snd k := by
  change Fin.snoc (α := fun _ ↦ ℝ) z.snd.ofLp z.fst k.castSucc = z.snd k; rw [Fin.snoc_castSucc]

/-- The Lorentz cone $\mathbb{L}^{n+2}$, pulled back from
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (n + 1)))` along `lorentzLastEquiv n`. -/
@[nolint defsWithUnderscore] noncomputable def lorentzConeLast (n : ℕ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (n + 2))) :=
  (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (n + 1)))).comap
    (lorentzLastEquiv n).toContinuousLinearEquiv.toContinuousLinearMap

lemma lorentzConeLast_def (n : ℕ) :
    lorentzConeLast n = (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (n + 1)))).comap
      (lorentzLastEquiv n).toContinuousLinearEquiv.toContinuousLinearMap := by rfl
@[simp, grind =] theorem mem_lorentzConeLast_iff {u : EuclideanSpace ℝ (Fin (n + 2))} :
    u ∈ lorentzConeLast n ↔ ‖lorentzInit u‖ ≤ u (Fin.natAdd n 1) := .rfl

/-- Every vector in `lorentzConeLast n` has nonnegative last coordinate `u (Fin.natAdd n 1)`. -/
theorem natAdd_one_nonneg_of_mem_lorentzConeLast {u : EuclideanSpace ℝ (Fin (n + 2))}
    (hu : u ∈ lorentzConeLast n) : 0 ≤ u (Fin.natAdd n 1) :=
  (norm_nonneg (lorentzInit u)).trans (mem_lorentzConeLast_iff.mp hu)

/-- Every nonzero vector in `lorentzConeLast n` has strictly positive last coordinate. -/
theorem natAdd_one_pos_of_mem_lorentzConeLast {u : EuclideanSpace ℝ (Fin (n + 2))}
    (hu : u ∈ lorentzConeLast n) (hu0 : u ≠ 0) : 0 < u (Fin.natAdd n 1) :=
  ProperCone.fst_pos_of_mem_secondOrderCone hu
    fun h ↦ hu0 ((lorentzLastEquiv n).injective (h.trans (map_zero _).symm))

/-- Membership in `interior (lorentzConeLast n)` holds iff
`‖lorentzInit u‖ < u (Fin.natAdd n 1)`. -/
@[simp, grind =] theorem mem_interior_lorentzConeLast_iff {u : EuclideanSpace ℝ (Fin (n + 2))} :
    u ∈ interior (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) ↔
      ‖lorentzInit u‖ < u (Fin.natAdd n 1) := by
  rw [show (lorentzConeLast n : Set _) = (lorentzLastEquiv n).toHomeomorph ⁻¹'
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (n + 1))) : Set _) from rfl,
    ← (lorentzLastEquiv n).toHomeomorph.preimage_interior, Set.mem_preimage]
  exact ProperCone.mem_interior_secondOrderCone_iff

/-- Membership in `frontier (lorentzConeLast n)` holds iff
`‖lorentzInit u‖ = u (Fin.natAdd n 1)`. -/
@[simp, grind =] theorem mem_frontier_lorentzConeLast_iff {u : EuclideanSpace ℝ (Fin (n + 2))} :
    u ∈ frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) ↔
      ‖lorentzInit u‖ = u (Fin.natAdd n 1) := by
  rw [(lorentzConeLast n).isClosed.frontier_eq, Set.mem_sdiff, SetLike.mem_coe,
    mem_lorentzConeLast_iff, mem_interior_lorentzConeLast_iff, not_lt]
  exact le_antisymm_iff.symm

@[simp, grind =] theorem mem_frontier_neg_lorentzConeLast_iff {u : EuclideanSpace ℝ (Fin (n + 2))} :
    u ∈ frontier (-(lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2))))) ↔
      ‖lorentzInit u‖ = -u (Fin.natAdd n 1) := by
  let e := Homeomorph.neg (EuclideanSpace ℝ (Fin (n + 2)))
  have hpre : -(lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) =
      e ⁻¹' (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) := rfl
  rw [hpre, ← e.preimage_frontier, Set.mem_preimage]
  exact (mem_frontier_lorentzConeLast_iff (u := -u)).trans (by simp [lorentzInit_neg])

/-- `lorentzConeLast n` is salient (pointed). -/
theorem isSalient_lorentzConeLast (n : ℕ) : (lorentzConeLast n).IsSalient :=
  ProperCone.isSalient_secondOrderCone.comap_of_injective (lorentzLastEquiv n).injective

/-- `lorentzConeLast n` equals its Euclidean inner dual cone. -/
@[simp] theorem innerDual_lorentzConeLast (n : ℕ) :
    ProperCone.innerDual (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) =
      lorentzConeLast n := by
  let Φ := lorentzLastEquiv n
  ext y; change y ∈ ProperCone.innerDual _ ↔ Φ y ∈ ProperCone.secondOrderCone _
  conv_rhs => rw [← ProperCone.innerDual_secondOrderCone]
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe]
  exact ⟨fun h w hw ↦ by obtain ⟨x, rfl⟩ := Φ.surjective w; rw [Φ.inner_map_map]; exact h hw,
    fun h x hx ↦ by rw [← Φ.inner_map_map]; exact h hx⟩

/-- `lorentzConeLast n` is self-dual as a `ProperCone`. -/
theorem isSelfDual_lorentzConeLast (n : ℕ) : (lorentzConeLast n).IsSelfDual :=
  ProperCone.isSelfDual_iff.mpr (innerDual_lorentzConeLast n)

/-- For nonzero `u ∈ lorentzConeLast n`, `(ℝ ∙₊ u).IsFaceOf (lorentzConeLast n).toPointedCone`
holds iff `u ∈ frontier (lorentzConeLast n)`. -/
theorem isFaceOf_lorentzConeLast_iff {u : EuclideanSpace ℝ (Fin (n + 2))}
    (hu : u ∈ lorentzConeLast n) (hu0 : u ≠ 0) :
    (ℝ ∙₊ u).IsFaceOf (lorentzConeLast n).toPointedCone ↔
      u ∈ frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) := by
  let e := (lorentzLastEquiv n).toLinearEquiv
  have hray : (ℝ ∙₊ e u).comap e.toLinearMap = ℝ ∙₊ u := by
    ext y; simp only [PointedCone.mem_comap, PointedCone.mem_hull_singleton]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨r, hr, e.injective ((e.map_smul r u).trans h)⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨r, hr, (e.map_smul r u).symm.trans (congrArg e h)⟩⟩
  have hcone : (lorentzConeLast n).toPointedCone =
      (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin (n + 1)))).toPointedCone.comap
        e.toLinearMap := rfl
  rw [hcone, ← hray, PointedCone.isFaceOf_comap_iff e.surjective,
    ProperCone.isFaceOf_secondOrderCone_iff (show e u ∈ ProperCone.secondOrderCone _ from hu)
      fun h ↦ hu0 (e.injective (h.trans (map_zero e).symm)),
    mem_frontier_lorentzConeLast_iff]; rfl

/-- Every nonzero frontier vector of `lorentzConeLast n` generates an extreme ray (face) of
`(lorentzConeLast n).toPointedCone`. -/
theorem isFaceOf_lorentzConeLast_of_mem_frontier {u : EuclideanSpace ℝ (Fin (n + 2))}
    (hu : u ∈ frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2))))) (hu0 : u ≠ 0) :
    (ℝ ∙₊ u).IsFaceOf (lorentzConeLast n).toPointedCone :=
  (isFaceOf_lorentzConeLast_iff (mem_lorentzConeLast_iff.mpr
    (mem_frontier_lorentzConeLast_iff.mp hu).le) hu0).mpr hu

end LiftedCoords

/-! ### 4. Burer cones and matrix projections -/

/-- Symmetrized outer product $\frac{1}{2}(u v^\top + v u^\top)$ representing `Z ↦ uᵀ Z v`. -/
@[nolint defsWithUnderscore]
noncomputable def symmOuter {ι : Type*} (u v : EuclideanSpace ℝ ι) : Matrix.SymmFrobenius ι :=
  (2⁻¹ : ℝ) • (Matrix.SymmFrobenius.outerSelf (u + v) -
    Matrix.SymmFrobenius.outerSelf u - Matrix.SymmFrobenius.outerSelf v)

theorem symmOuter_comm {ι : Type*} (u v : EuclideanSpace ℝ ι) : symmOuter u v = symmOuter v u := by
  rw [symmOuter, symmOuter, add_comm u v]; module

/-- Frobenius inner product of `symmOuter u v` with `Z` equals `uᵀ Z v`. -/
@[simp] theorem inner_symmOuter_left {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι)
    (Z : Matrix.SymmFrobenius ι) :
    inner ℝ (symmOuter u v) Z = u.ofLp ⬝ᵥ (Z.toMatrix *ᵥ v.ofLp) := by
  rw [symmOuter, inner_smul_left, inner_sub_left, inner_sub_left, RCLike.conj_to_real,
    Matrix.SymmFrobenius.inner_outerSelf_left, Matrix.SymmFrobenius.inner_outerSelf_left,
    Matrix.SymmFrobenius.inner_outerSelf_left, WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct,
    dotProduct_add, dotProduct_add]
  have hcomm : v.ofLp ⬝ᵥ (Z.toMatrix *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (Z.toMatrix *ᵥ v.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Z.transpose_toMatrix, Matrix.vecMul_transpose, dotProduct_comm,
      Z.transpose_toMatrix]
  rw [hcomm]; ring

@[simp] theorem inner_symmOuter_right {ι : Type*} [Fintype ι] (Z : Matrix.SymmFrobenius ι)
    (u v : EuclideanSpace ℝ ι) :
    inner ℝ Z (symmOuter u v) = u.ofLp ⬝ᵥ (Z.toMatrix *ᵥ v.ofLp) := by
  rw [real_inner_comm, inner_symmOuter_left]

section BurerCones
variable {m n : ℕ}

/-- Continuous `ℝ`-linear map sending `Z : Matrix.SymmFrobenius (Fin (n + 2))` to $P Z d$. -/
@[expose, nolint defsWithUnderscore] noncomputable def burerAct (n : ℕ)
    (d : EuclideanSpace ℝ (Fin (n + 2))) :
    Matrix.SymmFrobenius (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ WithLp.toLp 2 (burerP n *ᵥ (Z.toMatrix *ᵥ d.ofLp))
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.add_mulVec, Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.smul_mulVec, Matrix.mulVec_smul] }

lemma burerAct_def (n : ℕ) (d : EuclideanSpace ℝ (Fin (n + 2)))
    (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    burerAct n d Z = WithLp.toLp 2 (burerP n *ᵥ (Z.toMatrix *ᵥ d.ofLp)) := by rfl
@[simp, grind =] lemma burerAct_apply (n : ℕ) (d : EuclideanSpace ℝ (Fin (n + 2)))
    (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    burerAct n d Z = WithLp.toLp 2 (burerP n *ᵥ (Z.toMatrix *ᵥ d.ofLp)) := by rfl

/-- On `outerSelf w`, `burerAct n d (outerSelf w) = inner ℝ w d • (P w)`. -/
theorem burerAct_outerSelf (n : ℕ) (d w : EuclideanSpace ℝ (Fin (n + 2))) :
    burerAct n d (Matrix.SymmFrobenius.outerSelf w) =
      inner ℝ w d • WithLp.toLp 2 (burerP n *ᵥ w.ofLp) := by
  have hmul : (Matrix.SymmFrobenius.outerSelf w).toMatrix *ᵥ d.ofLp = inner ℝ w d • w.ofLp := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext i; simp [burerAct_apply, hmul, Matrix.mulVec_smul]

/-- Burer's `m`-ball lifted convex cone
$\mathcal{C}_m = \{Z \in \mathbb{S}_+^{n+2} : \langle Q, Z \rangle = 0,\ \forall i, P Z d^i \in
\mathbb{L}^{n+2},\ \forall i, j, (d^i)^\top Z d^j \ge 0\}$. -/
@[nolint defsWithUnderscore]
noncomputable def burerCone (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin (n + 2))) :=
  ProperCone.psdCone (Fin (n + 2)) ⊓
    ((⊥ : ProperCone ℝ ℝ).comap (innerSL ℝ (burerQ n)) ⊓
      ((⨅ i, (lorentzConeLast n).comap (burerAct n (burerBallVec c r i))) ⊓
        ⨅ i, ⨅ j, (ProperCone.positive ℝ ℝ).comap
          (innerSL ℝ (symmOuter (burerBallVec c r i) (burerBallVec c r j)))))

@[simp, grind =] lemma mem_burerCone_iff {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} :
    Z ∈ burerCone c r ↔ Z.toMatrix.PosSemidef ∧ inner ℝ (burerQ n) Z = 0 ∧
      (∀ i, burerAct n (burerBallVec c r i) Z ∈ lorentzConeLast n) ∧
      ∀ i j, 0 ≤ (burerBallVec c r i).ofLp ⬝ᵥ (Z.toMatrix *ᵥ (burerBallVec c r j).ofLp) := by
  simp [burerCone]

/-- `burerCone c r` is salient. -/
theorem isSalient_burerCone (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    (burerCone c r).IsSalient := (ProperCone.isSalient_psdCone (Fin (n + 2))).anti inf_le_left

/-- Burer's two-ball cone $\mathcal{C}_2$ parameterized directly by `(c₁, r₁)` and `(c₂, r₂)`. -/
@[nolint defsWithUnderscore] noncomputable def burerConeTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin (n + 2))) :=
  ProperCone.psdCone (Fin (n + 2)) ⊓
    ((⊥ : ProperCone ℝ ℝ).comap (innerSL ℝ (burerQ n)) ⊓
      ((lorentzConeLast n).comap (burerAct n (burerBallVecSingle c₁ r₁)) ⊓
        ((lorentzConeLast n).comap (burerAct n (burerBallVecSingle c₂ r₂)) ⊓
          (ProperCone.positive ℝ ℝ).comap
            (innerSL ℝ (symmOuter (burerBallVecSingle c₁ r₁) (burerBallVecSingle c₂ r₂))))))

@[simp, grind =] lemma mem_burerConeTwo_iff {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ}
    {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ} {Z : Matrix.SymmFrobenius (Fin (n + 2))} :
    Z ∈ burerConeTwo c₁ r₁ c₂ r₂ ↔ Z.toMatrix.PosSemidef ∧ inner ℝ (burerQ n) Z = 0 ∧
      burerAct n (burerBallVecSingle c₁ r₁) Z ∈ lorentzConeLast n ∧
      burerAct n (burerBallVecSingle c₂ r₂) Z ∈ lorentzConeLast n ∧
      0 ≤ (burerBallVecSingle c₁ r₁).ofLp ⬝ᵥ
        (Z.toMatrix *ᵥ (burerBallVecSingle c₂ r₂).ofLp) := by simp [burerConeTwo]

/-- Symmetry of `burerConeTwo` under swapping `(c₁, r₁)` and `(c₂, r₂)`. -/
theorem burerConeTwo_symm (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) :
    burerConeTwo c₁ r₁ c₂ r₂ = burerConeTwo c₂ r₂ c₁ r₁ := by
  ext Z
  have hsymm : (burerBallVecSingle c₁ r₁).ofLp ⬝ᵥ
      (Z.toMatrix *ᵥ (burerBallVecSingle c₂ r₂).ofLp) =
      (burerBallVecSingle c₂ r₂).ofLp ⬝ᵥ (Z.toMatrix *ᵥ (burerBallVecSingle c₁ r₁).ofLp) := by
    rw [← inner_symmOuter_left, ← inner_symmOuter_left, symmOuter_comm]
  simp only [mem_burerConeTwo_iff, hsymm]; tauto

/-- Pairwise Burer relaxation cone $\mathcal{C}_{\{i, j\}}$ for `i, j : Fin m`. -/
@[nolint defsWithUnderscore]
noncomputable def burerPairCone (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i j : Fin m) : ProperCone ℝ (Matrix.SymmFrobenius (Fin (n + 2))) :=
  burerConeTwo (c i) (r i) (c j) (r j)

theorem burerPairCone_eq_burerConeTwo (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i j : Fin m) :
    burerPairCone c r i j = burerConeTwo (c i) (r i) (c j) (r j) := by rfl
@[simp, grind =] lemma mem_burerPairCone_iff {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {i j : Fin m} {Z : Matrix.SymmFrobenius (Fin (n + 2))} :
    Z ∈ burerPairCone c r i j ↔ Z.toMatrix.PosSemidef ∧ inner ℝ (burerQ n) Z = 0 ∧
      burerAct n (burerBallVec c r i) Z ∈ lorentzConeLast n ∧
      burerAct n (burerBallVec c r j) Z ∈ lorentzConeLast n ∧
      0 ≤ (burerBallVec c r i).ofLp ⬝ᵥ (Z.toMatrix *ᵥ (burerBallVec c r j).ofLp) :=
  mem_burerConeTwo_iff

/-- `burerCone c r` is contained in `burerPairCone c r i j` for all `i, j : Fin m`. -/
theorem burerCone_le_burerPairCone (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i j : Fin m) : burerCone c r ≤ burerPairCone c r i j := fun _ hZ ↦ by
  obtain ⟨hp, hq, hl, hd⟩ := mem_burerCone_iff.mp hZ
  exact mem_burerPairCone_iff.mpr ⟨hp, hq, hl i, hl j, hd i j⟩

/-- For `2 ≤ m`, `burerCone c r` equals the infimum of `burerPairCone c r i j` over `j < i`. -/
theorem burerCone_eq_iInf_burerPairCone (hm : 2 ≤ m) (c : Fin m → EuclideanSpace ℝ (Fin n))
    (r : Fin m → ℝ) : burerCone c r = ⨅ i : Fin m, ⨅ j < i, burerPairCone c r i j := by
  ext Z; simp only [ClosedSubmodule.mem_iInf]
  refine ⟨fun hZ i j _ ↦ burerCone_le_burerPairCone c r i j hZ, fun h ↦ ?_⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hlt01 : i₀ < i₁ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  obtain ⟨hp, hq, -, -, -⟩ := mem_burerPairCone_iff.mp (h i₁ i₀ hlt01)
  refine mem_burerCone_iff.mpr ⟨hp, hq, fun k ↦ ?_, fun i j ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hkpos
    · rw [show k = i₀ from Fin.ext hk0.symm]
      exact (mem_burerPairCone_iff.mp (h i₁ i₀ hlt01)).2.2.2.1
    · exact (mem_burerPairCone_iff.mp (h k i₀ hkpos)).2.2.1
  · rcases lt_trichotomy j i with hji | rfl | hij
    · exact (mem_burerPairCone_iff.mp (h i j hji)).2.2.2.2
    · simpa only [star_trivial] using hp.dotProduct_mulVec_nonneg (burerBallVec c r j).ofLp
    · have hji : Z ∈ burerPairCone c r i j := by
        rw [burerPairCone_eq_burerConeTwo, burerConeTwo_symm]; exact h j i hij
      exact (mem_burerPairCone_iff.mp hji).2.2.2.2

/-- Set-level pairwise intersection
$\mathcal{C}_m = \bigcap_{i \in [m]} \bigcap_{j < i} \mathcal{C}_{\{i, j\}}$ for `2 ≤ m`. -/
theorem burerCone_eq_iInter_burerPairCone (hm : 2 ≤ m) (c : Fin m → EuclideanSpace ℝ (Fin n))
    (r : Fin m → ℝ) :
    (burerCone c r : Set (Matrix.SymmFrobenius (Fin (n + 2)))) =
      ⋂ i : Fin m, ⋂ j < i, (burerPairCone c r i j : Set (Matrix.SymmFrobenius (Fin (n + 2)))) := by
  ext Z; rw [SetLike.mem_coe, burerCone_eq_iInf_burerPairCone hm c r]; simp

/-- Single-SOC Burer cone $\mathcal{C}_1(d) = \{Z \succeq 0 : \langle Q, Z \rangle \ge 0,\
P Z d \in \mathbb{L}^{n+2}\}$. -/
@[nolint defsWithUnderscore] noncomputable def burerSingleCone
    (d : EuclideanSpace ℝ (Fin (n + 2))) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin (n + 2))) :=
  ProperCone.psdCone (Fin (n + 2)) ⊓
    ((ProperCone.positive ℝ ℝ).comap (innerSL ℝ (burerQ n)) ⊓
      (lorentzConeLast n).comap (burerAct n d))

@[simp, grind =] lemma mem_burerSingleCone_iff {d : EuclideanSpace ℝ (Fin (n + 2))}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} :
    Z ∈ burerSingleCone d ↔ Z.toMatrix.PosSemidef ∧ 0 ≤ inner ℝ (burerQ n) Z ∧
      burerAct n d Z ∈ lorentzConeLast n := by simp [burerSingleCone]

/-- Burer's exact two-ball cone $\tilde{\mathcal{C}}_2 = \{Z \succeq 0 :
\langle Q, Z \rangle \ge 0,\ P Z d^1 \in \mathbb{L}^{n+2},\ P Z d^2 \in \mathbb{L}^{n+2},\
(d^1)^\top Z d^2 = 0\}$. -/
@[nolint defsWithUnderscore]
noncomputable def burerExactConeTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) :
    ProperCone ℝ (Matrix.SymmFrobenius (Fin (n + 2))) :=
  ProperCone.psdCone (Fin (n + 2)) ⊓
    ((ProperCone.positive ℝ ℝ).comap (innerSL ℝ (burerQ n)) ⊓
      ((lorentzConeLast n).comap (burerAct n (burerBallVecSingle c₁ r₁)) ⊓
        ((lorentzConeLast n).comap (burerAct n (burerBallVecSingle c₂ r₂)) ⊓
          (⊥ : ProperCone ℝ ℝ).comap
            (innerSL ℝ (symmOuter (burerBallVecSingle c₁ r₁) (burerBallVecSingle c₂ r₂))))))

@[simp, grind =] lemma mem_burerExactConeTwo_iff {c₁ : EuclideanSpace ℝ (Fin n)} {r₁ : ℝ}
    {c₂ : EuclideanSpace ℝ (Fin n)} {r₂ : ℝ} {Z : Matrix.SymmFrobenius (Fin (n + 2))} :
    Z ∈ burerExactConeTwo c₁ r₁ c₂ r₂ ↔ Z.toMatrix.PosSemidef ∧ 0 ≤ inner ℝ (burerQ n) Z ∧
      burerAct n (burerBallVecSingle c₁ r₁) Z ∈ lorentzConeLast n ∧
      burerAct n (burerBallVecSingle c₂ r₂) Z ∈ lorentzConeLast n ∧
      (burerBallVecSingle c₁ r₁).ofLp ⬝ᵥ
        (Z.toMatrix *ᵥ (burerBallVecSingle c₂ r₂).ofLp) = 0 := by simp [burerExactConeTwo]

/-- Principal `n × n` matrix projection $\pi_X : \mathbb{S}^{n+2} \to \mathbb{S}^n$. -/
@[nolint defsWithUnderscore]
def projX : Matrix.SymmFrobenius (Fin (n + 2)) →ₗ[ℝ] Matrix.SymmFrobenius (Fin n) where
  toFun Z := Matrix.SymmFrobenius.ofIsSymm
    (Z.toMatrix.submatrix (Fin.castAdd 2) (Fin.castAdd 2))
    (Z.isSymm_toMatrix.submatrix (Fin.castAdd 2))
  map_add' _ _ := by ext k l; rfl
  map_smul' _ _ := by ext k l; rfl

lemma projX_def (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    (projX Z).toMatrix = Z.toMatrix.submatrix (Fin.castAdd 2) (Fin.castAdd 2) := by rfl
@[simp, grind =] lemma toMatrix_projX_apply (Z : Matrix.SymmFrobenius (Fin (n + 2)))
    (k l : Fin n) :
    (projX Z).toMatrix k l = Z.toMatrix (Fin.castAdd 2 k) (Fin.castAdd 2 l) := by rfl

/-- Positive semidefiniteness of `Z` transfers to `projX Z`. -/
theorem posSemidef_projX {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z.toMatrix.PosSemidef) : (projX Z).toMatrix.PosSemidef := hZ.submatrix (Fin.castAdd 2)

/-- Linear vector projection $\pi_x : \mathbb{S}^{n+2} \to \mathbb{R}^n$ extracting column
`Fin.natAdd n 1` on rows `Fin.castAdd 2 k`. -/
@[nolint defsWithUnderscore]
def projx : Matrix.SymmFrobenius (Fin (n + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun Z := WithLp.toLp 2 fun k ↦ Z.toMatrix (Fin.castAdd 2 k) (Fin.natAdd n 1)
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

lemma projx_def (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    projx Z = WithLp.toLp 2 fun k ↦ Z.toMatrix (Fin.castAdd 2 k) (Fin.natAdd n 1) := by rfl
@[simp, grind =] lemma projx_apply (Z : Matrix.SymmFrobenius (Fin (n + 2))) (k : Fin n) :
    projx Z k = Z.toMatrix (Fin.castAdd 2 k) (Fin.natAdd n 1) := by rfl

/-- Combined linear projection $\pi(Z) = (\pi_X(Z), \pi_x(Z))$. -/
@[nolint defsWithUnderscore] def projPair :
    Matrix.SymmFrobenius (Fin (n + 2)) →ₗ[ℝ]
      Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n) := LinearMap.prod projX projx

lemma projPair_def : (projPair (n := n)) = LinearMap.prod projX projx := by rfl
@[simp, grind =] lemma projPair_apply (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    projPair Z = (projX Z, projx Z) := by rfl
@[simp] theorem projX_outerSelf_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    projX (Matrix.SymmFrobenius.outerSelf (liftVec x t x₀)) = Matrix.SymmFrobenius.outerSelf x := by
  ext k l; simp
@[simp] theorem projx_outerSelf_liftVec (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    projx (Matrix.SymmFrobenius.outerSelf (liftVec x t x₀)) = x₀ • x := by ext k; simp [mul_comm]
theorem projPair_outerSelf_liftVec_one (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    projPair (Matrix.SymmFrobenius.outerSelf (liftVec x t 1)) =
      (Matrix.SymmFrobenius.outerSelf x, x) := by simp

/-! ### 5. Section 3.1 preliminaries: quadratic-Lorentz correspondence and rank-one rays -/

/-- Quadratic-Lorentz inequality equivalence: `0 ≤ inner ℝ (burerQ n) (outerSelf w)` holds iff
`P w ∈ lorentzConeLast n ∪ -lorentzConeLast n`. -/
theorem inner_burerQ_outerSelf_nonneg_iff (w : EuclideanSpace ℝ (Fin (n + 2))) :
    0 ≤ inner ℝ (burerQ n) (Matrix.SymmFrobenius.outerSelf w) ↔
      WithLp.toLp 2 (burerP n *ᵥ w.ofLp) ∈
        (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) ∪
          -(lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) := by
  conv_lhs => rw [← liftVec_eta w]
  rw [inner_burerQ_outerSelf_liftVec, burerP_mulVec_eq, Set.mem_union, Set.mem_neg,
    SetLike.mem_coe, SetLike.mem_coe, mem_lorentzConeLast_iff, mem_lorentzConeLast_iff,
    lorentzInit_neg, norm_neg, PiLp.neg_apply, ← le_abs,
    ← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sq_lorentzInit_liftVec,
    liftVec_natAdd_one, norm_smul, Real.norm_of_nonneg zero_le_two]
  constructor <;> intro h <;> nlinarith

/-- Quadratic-form version of `inner_burerQ_outerSelf_nonneg_iff`. -/
theorem dotProduct_burerQ_mulVec_nonneg_iff (w : EuclideanSpace ℝ (Fin (n + 2))) :
    0 ≤ w.ofLp ⬝ᵥ ((burerQ n).toMatrix *ᵥ w.ofLp) ↔
      WithLp.toLp 2 (burerP n *ᵥ w.ofLp) ∈
        (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) ∪
          -(lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) := by
  rw [← Matrix.SymmFrobenius.inner_outerSelf_right, inner_burerQ_outerSelf_nonneg_iff]

private lemma eq_or_eq_neg_iff_eq_abs {a b : ℝ} (ha : 0 ≤ a) : (a = b ∨ a = -b) ↔ a = |b| := by
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb]; exact ⟨fun h ↦ h.elim id fun h' ↦ by linarith, Or.inl⟩
  · rw [abs_of_nonpos hb]; exact ⟨fun h ↦ h.elim (fun h' ↦ by linarith) id, Or.inr⟩

/-- Quadratic-Lorentz boundary equivalence: `inner ℝ (burerQ n) (outerSelf w) = 0` holds iff
`P w ∈ frontier (lorentzConeLast n) ∪ frontier (-lorentzConeLast n)`. -/
theorem inner_burerQ_outerSelf_eq_zero_iff_mem_frontier (w : EuclideanSpace ℝ (Fin (n + 2))) :
    inner ℝ (burerQ n) (Matrix.SymmFrobenius.outerSelf w) = 0 ↔
      WithLp.toLp 2 (burerP n *ᵥ w.ofLp) ∈
        frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) ∪
          frontier (-(lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2))))) := by
  conv_lhs => rw [← liftVec_eta w]
  rw [inner_burerQ_outerSelf_liftVec, burerP_mulVec_eq, Set.mem_union,
    mem_frontier_lorentzConeLast_iff, mem_frontier_neg_lorentzConeLast_iff,
    eq_or_eq_neg_iff_eq_abs (norm_nonneg _), ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs,
    norm_sq_lorentzInit_liftVec, liftVec_natAdd_one, norm_smul, Real.norm_of_nonneg zero_le_two]
  constructor <;> intro h <;> nlinarith

/-- Quadratic-form version of `inner_burerQ_outerSelf_eq_zero_iff_mem_frontier`. -/
theorem dotProduct_burerQ_mulVec_eq_zero_iff_mem_frontier (w : EuclideanSpace ℝ (Fin (n + 2))) :
    w.ofLp ⬝ᵥ ((burerQ n).toMatrix *ᵥ w.ofLp) = 0 ↔
      WithLp.toLp 2 (burerP n *ᵥ w.ofLp) ∈
        frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) ∪
          frontier (-(lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2))))) := by
  rw [← Matrix.SymmFrobenius.inner_outerSelf_right, inner_burerQ_outerSelf_eq_zero_iff_mem_frontier]

/-- When `‖x‖ ^ 2 = t * x₀` and `0 < x₀`, `P (liftVec x t x₀)` is a nonzero frontier vector of
`lorentzConeLast n`. -/
theorem burerP_mulVec_mem_frontier_lorentzConeLast_of_pos {x : EuclideanSpace ℝ (Fin n)} {t x₀ : ℝ}
    (hquad : ‖x‖ ^ 2 = t * x₀) (hx₀ : 0 < x₀) :
    WithLp.toLp 2 (burerP n *ᵥ (liftVec x t x₀).ofLp) ∈
      frontier (lorentzConeLast n : Set (EuclideanSpace ℝ (Fin (n + 2)))) ∧
      WithLp.toLp 2 (burerP n *ᵥ (liftVec x t x₀).ofLp) ≠ 0 := by
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_left (hquad ▸ sq_nonneg ‖x‖) hx₀
  have hzero : inner ℝ (burerQ n) (Matrix.SymmFrobenius.outerSelf (liftVec x t x₀)) = 0 := by
    rw [inner_burerQ_outerSelf_liftVec, hquad, sub_self, mul_zero]
  refine ⟨?_, ?_⟩
  · rcases (inner_burerQ_outerSelf_eq_zero_iff_mem_frontier (liftVec x t x₀)).mp hzero with hp | hn
    · exact hp
    · rw [mem_frontier_neg_lorentzConeLast_iff, burerP_mulVec_liftVec, liftVec_natAdd_one] at hn
      linarith [norm_nonneg (lorentzInit (liftVec ((2 : ℝ) • x) (t - x₀) (t + x₀)))]
  · rw [burerP_mulVec_liftVec]; intro h0
    have hlast := congrArg liftHomog h0
    simp only [liftHomog_liftVec, liftHomog_zero] at hlast; linarith

/-- Every `w ∈ homogBallSet c r` generates a feasible `outerSelf w ∈ burerCone c r`. -/
theorem outerSelf_mem_burerCone_of_mem_homogBallSet {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {r : Fin m → ℝ} {w : EuclideanSpace ℝ (Fin (n + 2))} (hw : w ∈ homogBallSet c r) :
    Matrix.SymmFrobenius.outerSelf w ∈ burerCone c r := by
  rcases hw with ⟨hx₀, hquad, hball⟩
  have hw_eq : w = liftVec (liftHead w) (‖liftHead w‖ ^ 2) 1 := by
    simpa [hx₀, hquad] using (liftVec_eta w).symm
  have hfr := (burerP_mulVec_mem_frontier_lorentzConeLast_of_pos
    (x := liftHead w) (t := ‖liftHead w‖ ^ 2) (x₀ := 1) (by ring) zero_lt_one).1
  have hPw : WithLp.toLp 2 (burerP n *ᵥ w.ofLp) ∈ lorentzConeLast n := by
    rw [hw_eq]; exact mem_lorentzConeLast_iff.mpr (mem_frontier_lorentzConeLast_iff.mp hfr).le
  refine mem_burerCone_iff.mpr
    ⟨Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf w, ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [hw_eq, inner_burerQ_outerSelf_liftVec]; ring
  · rw [burerAct_outerSelf, real_inner_comm]
    exact (lorentzConeLast n).smul_mem hPw (hball i)
  · have hmul : (burerBallVec c r i).ofLp ⬝ᵥ
        ((Matrix.SymmFrobenius.outerSelf w).toMatrix *ᵥ (burerBallVec c r j).ofLp) =
        inner ℝ (burerBallVec c r i) w * inner ℝ (burerBallVec c r j) w := by
      simp only [dotProduct, Matrix.mulVec, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]; exact mul_nonneg (hball i) (hball j)

/-- Conic relaxation validity $\mathcal{D} \subseteq \pi(\mathcal{C}_m)$. -/
theorem liftedQuadCone_le_map_burerCone (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    liftedQuadCone c r ≤ (burerCone c r).toPointedCone.map projPair := by
  rw [liftedQuadCone_def, Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩
  exact ⟨Matrix.SymmFrobenius.outerSelf (liftVec x (‖x‖ ^ 2) 1),
    outerSelf_mem_burerCone_of_mem_homogBallSet
      (liftVec_one_mem_homogBallSet_of_mem_ballConstraintSet hx),
    projPair_outerSelf_liftVec_one x (‖x‖ ^ 2)⟩

/-- Single-ball rank-one structure when `outerSelf w ≠ 0`, `inner ℝ (burerQ n) (outerSelf w) = 0`,
and `burerAct n (burerBallVecSingle c₀ r₀) (outerSelf w) ∈ lorentzConeLast n`. -/
theorem rank_one_mem_burerSingleCone_eq_zero {c₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 2))} {x : EuclideanSpace ℝ (Fin n)} {t x₀ : ℝ}
    (hw : w = liftVec x t x₀) (hZ0 : Matrix.SymmFrobenius.outerSelf w ≠ 0)
    (hq : inner ℝ (burerQ n) (Matrix.SymmFrobenius.outerSelf w) = 0)
    (hl : burerAct n (burerBallVecSingle c₀ r₀) (Matrix.SymmFrobenius.outerSelf w) ∈
      lorentzConeLast n) :
    ‖x‖ ^ 2 = t * x₀ ∧ x₀ ≠ 0 ∧ (0 < x₀ → 0 ≤ inner ℝ w (burerBallVecSingle c₀ r₀)) := by
  subst hw
  have hw0 : liftVec x t x₀ ≠ 0 := Matrix.SymmFrobenius.outerSelf_eq_zero_iff.not.mp hZ0
  rw [inner_burerQ_outerSelf_liftVec] at hq
  have hquad : ‖x‖ ^ 2 = t * x₀ := by linarith
  have hx₀_ne : x₀ ≠ 0 := fun hx₀0 ↦ by
    have hx0 : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hquad, hx₀0, mul_zero]))
    have ht_ne : t ≠ 0 := fun ht0 ↦ hw0 (by simp [hx0, ht0, hx₀0])
    rw [burerAct_outerSelf, hx0, hx₀0, burerBallVecSingle_def, inner_liftVec, inner_zero_left,
      burerP_mulVec_liftVec, smul_zero, sub_zero, add_zero, smul_liftVec, smul_zero] at hl
    have hlast := natAdd_one_nonneg_of_mem_lorentzConeLast hl
    simp only [liftVec_natAdd_one] at hlast; nlinarith [sq_pos_of_ne_zero ht_ne]
  refine ⟨hquad, hx₀_ne, fun hx₀_pos ↦ ?_⟩
  obtain ⟨hfr, hPw0⟩ := burerP_mulVec_mem_frontier_lorentzConeLast_of_pos hquad hx₀_pos
  have hPw : WithLp.toLp 2 (burerP n *ᵥ (liftVec x t x₀).ofLp) ∈ lorentzConeLast n :=
    mem_lorentzConeLast_iff.mpr (mem_frontier_lorentzConeLast_iff.mp hfr).le
  rw [burerAct_outerSelf] at hl
  by_contra hneg; push Not at hneg
  have hpos_neg : 0 < -inner ℝ (liftVec x t x₀) (burerBallVecSingle c₀ r₀) := neg_pos.mpr hneg
  have hneg_mem : -WithLp.toLp 2 (burerP n *ᵥ (liftVec x t x₀).ofLp) ∈ lorentzConeLast n := by
    have hscaled := (lorentzConeLast n).smul_mem hl (inv_nonneg.mpr hpos_neg.le)
    rwa [smul_smul, inv_mul_eq_div, div_neg, div_self hneg.ne, neg_one_smul] at hscaled
  exact hPw0 (isSalient_lorentzConeLast n hPw hneg_mem)

/-- Nonzero rank-one membership in `burerCone c r` (`1 ≤ m`): `‖x‖ ^ 2 = t * x₀`, `x₀ ≠ 0`, and
`0 < x₀ → ∀ i, 0 ≤ inner ℝ w (burerBallVec c r i)`. -/
theorem rank_one_mem_burerCone (hm : 1 ≤ m) {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 2))} {x : EuclideanSpace ℝ (Fin n)} {t x₀ : ℝ}
    (hw : w = liftVec x t x₀) (hZ : Matrix.SymmFrobenius.outerSelf w ∈ burerCone c r)
    (hZ0 : Matrix.SymmFrobenius.outerSelf w ≠ 0) :
    ‖x‖ ^ 2 = t * x₀ ∧ x₀ ≠ 0 ∧ (0 < x₀ → ∀ i, 0 ≤ inner ℝ w (burerBallVec c r i)) := by
  obtain ⟨-, hq, hl, -⟩ := mem_burerCone_iff.mp hZ
  obtain ⟨hquad, hx₀, -⟩ := rank_one_mem_burerSingleCone_eq_zero hw hZ0 hq (hl ⟨0, hm⟩)
  exact ⟨hquad, hx₀, fun hx₀_pos i ↦
    (rank_one_mem_burerSingleCone_eq_zero hw hZ0 hq (hl i)).2.2 hx₀_pos⟩

/-- Characterization of rank-one extreme rays of `burerCone c r` for `2 ≤ m`. -/
theorem rank_one_extreme_ray_burerCone (hm : 2 ≤ m) {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {r : Fin m → ℝ} {w : EuclideanSpace ℝ (Fin (n + 2))} {x : EuclideanSpace ℝ (Fin n)} {t x₀ : ℝ}
    (hw : w = liftVec x t x₀) (hZ0 : Matrix.SymmFrobenius.outerSelf w ≠ 0)
    (hface : (ℝ ∙₊ Matrix.SymmFrobenius.outerSelf w).IsFaceOf (burerCone c r).toPointedCone) :
    ‖x‖ ^ 2 = t * x₀ ∧ x₀ ≠ 0 ∧ (0 < x₀ → ∀ i, 0 ≤ inner ℝ w (burerBallVec c r i)) :=
  rank_one_mem_burerCone (Nat.one_le_of_lt hm) hw
    (hface.le (PointedCone.subset_hull (Set.mem_singleton _))) hZ0

/-- Rescaling any nonzero rank-one `outerSelf w ∈ burerCone c r` (`1 ≤ m`) by `x₀⁻¹` yields
`x₀⁻¹ • w ∈ homogBallSet c r`. -/
theorem inv_smul_mem_homogBallSet_of_rank_one_mem_burerCone (hm : 1 ≤ m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 2))} {x : EuclideanSpace ℝ (Fin n)} {t x₀ : ℝ}
    (hw : w = liftVec x t x₀) (hZ : Matrix.SymmFrobenius.outerSelf w ∈ burerCone c r)
    (hZ0 : Matrix.SymmFrobenius.outerSelf w ≠ 0) : x₀⁻¹ • w ∈ homogBallSet c r := by
  have hx₀ : x₀ ≠ 0 := (rank_one_mem_burerCone hm hw hZ hZ0).2.1
  have hw' : x₀⁻¹ • w = liftVec (x₀⁻¹ • x) (x₀⁻¹ * t) 1 := by
    rw [hw, smul_liftVec, inv_mul_cancel₀ hx₀]
  have hZ' : Matrix.SymmFrobenius.outerSelf (x₀⁻¹ • w) ∈ burerCone c r := by
    rw [Matrix.SymmFrobenius.outerSelf_smul]
    exact (burerCone c r).smul_mem hZ (sq_nonneg x₀⁻¹)
  have hZ0' : Matrix.SymmFrobenius.outerSelf (x₀⁻¹ • w) ≠ 0 := by
    rw [ne_eq, Matrix.SymmFrobenius.outerSelf_eq_zero_iff, smul_eq_zero]; push Not
    exact ⟨inv_ne_zero hx₀, Matrix.SymmFrobenius.outerSelf_eq_zero_iff.not.mp hZ0⟩
  obtain ⟨hquad', -, hball'⟩ := rank_one_mem_burerCone hm hw' hZ' hZ0'
  refine ⟨by rw [hw', liftHomog_liftVec], ?_, fun i ↦ ?_⟩
  · rw [hw', liftHead_liftVec, liftQuad_liftVec, liftHomog_liftVec, hquad']
  · rw [real_inner_comm]; exact hball' zero_lt_one i

/-- Rescaling a rank-one extreme ray generator `w = liftVec x t x₀` of `burerCone c r` (`2 ≤ m`) by
`x₀⁻¹` places `x₀⁻¹ • w` in `homogBallSet c r`. -/
theorem inv_smul_mem_homogBallSet_of_rank_one_extreme_ray (hm : 2 ≤ m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {w : EuclideanSpace ℝ (Fin (n + 2))} {x : EuclideanSpace ℝ (Fin n)} {t x₀ : ℝ}
    (hw : w = liftVec x t x₀) (hZ0 : Matrix.SymmFrobenius.outerSelf w ≠ 0)
    (hface : (ℝ ∙₊ Matrix.SymmFrobenius.outerSelf w).IsFaceOf (burerCone c r).toPointedCone) :
    x₀⁻¹ • w ∈ homogBallSet c r :=
  inv_smul_mem_homogBallSet_of_rank_one_mem_burerCone (Nat.one_le_of_lt hm) hw
    (hface.le (PointedCone.subset_hull (Set.mem_singleton _))) hZ0

/-! ### 6. Kronecker and Zhen RLT matrix operators -/

/-- `(n + 1) × (n + 1)` arrow matrix with diagonal entry `r` and border vector `v : Fin n → α`. -/
@[nolint defsWithUnderscore] def arrowOf {α : Type*} [Zero α] (r : α) (v : Fin n → α) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  Matrix.of fun p q ↦ Fin.lastCases (Fin.lastCases r v q)
    (fun k ↦ Fin.lastCases (v k) (fun l ↦ if k = l then r else 0) q) p

@[simp] lemma arrowOf_castSucc_castSucc {α : Type*} [Zero α] (r : α) (v : Fin n → α)
    (k l : Fin n) : arrowOf r v k.castSucc l.castSucc = if k = l then r else 0 := by simp [arrowOf]
@[simp] lemma arrowOf_castSucc_last {α : Type*} [Zero α] (r : α) (v : Fin n → α) (k : Fin n) :
    arrowOf r v k.castSucc (Fin.last n) = v k := by simp [arrowOf]
@[simp] lemma arrowOf_last_castSucc {α : Type*} [Zero α] (r : α) (v : Fin n → α) (l : Fin n) :
    arrowOf r v (Fin.last n) l.castSucc = v l := by simp [arrowOf]
@[simp] lemma arrowOf_last_last {α : Type*} [Zero α] (r : α) (v : Fin n → α) :
    arrowOf r v (Fin.last n) (Fin.last n) = r := by simp [arrowOf]

lemma isSymm_arrowOf {α : Type*} [Zero α] (r : α) (v : Fin n → α) : (arrowOf r v).IsSymm := by
  ext p q; refine Fin.lastCases ?_ (fun k ↦ ?_) p <;> refine Fin.lastCases ?_ (fun l ↦ ?_) q <;>
    simp only [Matrix.transpose_apply, arrowOf_last_last, arrowOf_last_castSucc,
      arrowOf_castSucc_last, arrowOf_castSucc_castSucc]
  by_cases h : k = l <;> simp [h, eq_comm]

lemma arrowOf_add {α : Type*} [AddZeroClass α] (r₁ r₂ : α) (v₁ v₂ : Fin n → α) :
    arrowOf (r₁ + r₂) (v₁ + v₂) = arrowOf r₁ v₁ + arrowOf r₂ v₂ := by
  ext p q; refine Fin.lastCases ?_ (fun k ↦ ?_) p <;> refine Fin.lastCases ?_ (fun l ↦ ?_) q <;>
    simp only [Matrix.add_apply, Pi.add_apply, arrowOf_last_last, arrowOf_last_castSucc,
      arrowOf_castSucc_last, arrowOf_castSucc_castSucc]
  by_cases h : k = l <;> simp [h]

lemma arrowOf_smul {R α : Type*} [Zero α] [SMulZeroClass R α] (c : R) (r : α) (v : Fin n → α) :
    arrowOf (c • r) (c • v) = c • arrowOf r v := by
  ext p q; refine Fin.lastCases ?_ (fun k ↦ ?_) p <;> refine Fin.lastCases ?_ (fun l ↦ ?_) q <;>
    simp only [Matrix.smul_apply, Pi.smul_apply, arrowOf_last_last, arrowOf_last_castSucc,
      arrowOf_castSucc_last, arrowOf_castSucc_castSucc]
  by_cases h : k = l <;> simp [h]

lemma arrowOf_congr {α : Type*} [Zero α] {r₁ r₂ : α} {v₁ v₂ : Fin n → α}
    (hr : r₁ = r₂) (hv : ∀ k, v₁ k = v₂ k) : arrowOf r₁ v₁ = arrowOf r₂ v₂ := by
  subst hr; rw [funext hv]

/-- Block-arrow Kronecker border matrix assembling diagonal block `r • A` and border `v k`. -/
@[nolint defsWithUnderscore] def arrowBorder (r : ℝ)
    (v : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℝ :=
  Matrix.of fun p q ↦ arrowOf (r • A) v p.1 q.1 p.2 q.2

lemma arrowBorder_smul_right (r c : ℝ) (v : Fin n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    arrowBorder r v (c • A) = arrowBorder (c * r) v A := by
  simp only [arrowBorder, smul_smul, mul_comm]

lemma arrowBorder_eq_kronecker (r : ℝ) (v : Fin n → ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    arrowBorder r (fun k ↦ v k • A) A = arrowOf r v ⊗ₖ A := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  refine Fin.lastCases ?_ (fun k ↦ ?_) p₁ <;> refine Fin.lastCases ?_ (fun l ↦ ?_) q₁ <;>
    simp only [arrowBorder, Matrix.of_apply, Matrix.kroneckerMap_apply, arrowOf_last_last,
      arrowOf_last_castSucc, arrowOf_castSucc_last, arrowOf_castSucc_castSucc, Matrix.smul_apply,
      smul_eq_mul]
  by_cases h : k = l <;> simp [h]

/-- `(n + 1) × (n + 1)` arrow matrix $\mathcal{A}(x - c, r)$ indexed by `Fin.castSucc k` and
`Fin.last n`. -/
@[nolint defsWithUnderscore] def ballArrow (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := arrowOf r (x - c).ofLp

@[simp, grind =] lemma ballArrow_castSucc_castSucc (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (k l : Fin n) : ballArrow x c r k.castSucc l.castSucc = if k = l then r else 0 := by
  simp [ballArrow]
@[simp, grind =] lemma ballArrow_castSucc_last (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (k : Fin n) : ballArrow x c r k.castSucc (Fin.last n) = x k - c k := by simp [ballArrow]
@[simp, grind =] lemma ballArrow_last_castSucc (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (l : Fin n) : ballArrow x c r (Fin.last n) l.castSucc = x l - c l := by simp [ballArrow]
@[simp, grind =] lemma ballArrow_last_last (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ballArrow x c r (Fin.last n) (Fin.last n) = r := by simp [ballArrow]

/-- `ballArrow x c r` is symmetric. -/
theorem isSymm_ballArrow (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : (ballArrow x c r).IsSymm :=
  isSymm_arrowOf r (x - c).ofLp

private def finSuccEquivUnitSum (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := Fin.lastCases (.inl ()) .inr
  invFun := Sum.elim (fun _ ↦ Fin.last n) Fin.castSucc
  left_inv p := Fin.lastCases (by simp) (fun _ ↦ by simp) p
  right_inv s := by rcases s with ⟨⟨⟩⟩ | _ <;> simp

private lemma ballArrow_eq_submatrix_arrowSymm (x c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ballArrow x c r = (Matrix.arrowSymm r (x - c)).toMatrix.submatrix
      (finSuccEquivUnitSum n) (finSuccEquivUnitSum n) := by
  ext p q; refine Fin.lastCases ?_ (fun _ ↦ ?_) p <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) q <;>
    simp [finSuccEquivUnitSum]

/-- `ballArrow x c r` is positive semidefinite if and only if `‖x - c‖ ≤ r`. -/
@[simp, grind =] theorem posSemidef_ballArrow_iff {x c : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    (ballArrow x c r).PosSemidef ↔ ‖x - c‖ ≤ r := by
  rw [ballArrow_eq_submatrix_arrowSymm, ← Matrix.posSemidef_toMatrix_arrowSymm_iff]
  exact ⟨fun h ↦ by simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm,
    Matrix.submatrix_id_id] using h.submatrix (finSuccEquivUnitSum n).symm,
    fun h ↦ h.submatrix (finSuccEquivUnitSum n)⟩

/-- `ballArrow x c r` is positive definite if and only if `‖x - c‖ < r`. -/
@[simp, grind =] theorem posDef_ballArrow_iff {x c : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    (ballArrow x c r).PosDef ↔ ‖x - c‖ < r := by
  rw [ballArrow_eq_submatrix_arrowSymm, ← Matrix.posDef_toMatrix_arrowSymm_iff]
  exact ⟨fun h ↦ by simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm,
    Matrix.submatrix_id_id] using h.submatrix (finSuccEquivUnitSum n).symm.injective,
    fun h ↦ h.submatrix (finSuccEquivUnitSum n).injective⟩

/-- Off-diagonal `(n + 1) × (n + 1)` RLT block $H_j(X, x)$. -/
@[nolint defsWithUnderscore] def kronBlockH (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  arrowOf ((x j - c₂ j) * r₁) fun k ↦ X.toMatrix k j - x j * c₁ k - c₂ j * x k + c₂ j * c₁ k

@[simp, grind =] lemma kronBlockH_castSucc_castSucc (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j k l : Fin n) :
    kronBlockH c₁ r₁ c₂ X x j k.castSucc l.castSucc =
      if k = l then (x j - c₂ j) * r₁ else 0 := by simp [kronBlockH]
@[simp, grind =] lemma kronBlockH_castSucc_last (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    kronBlockH c₁ r₁ c₂ X x j k.castSucc (Fin.last n) =
      X.toMatrix k j - x j * c₁ k - c₂ j * x k + c₂ j * c₁ k := by simp [kronBlockH]
@[simp, grind =] lemma kronBlockH_last_castSucc (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j l : Fin n) :
    kronBlockH c₁ r₁ c₂ X x j (Fin.last n) l.castSucc =
      X.toMatrix l j - x j * c₁ l - c₂ j * x l + c₂ j * c₁ l := by simp [kronBlockH]
@[simp, grind =] lemma kronBlockH_last_last (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    kronBlockH c₁ r₁ c₂ X x j (Fin.last n) (Fin.last n) = (x j - c₂ j) * r₁ := by simp [kronBlockH]

/-- `kronBlockH c₁ r₁ c₂ X x j` is symmetric. -/
theorem isSymm_kronBlockH (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) : (kronBlockH c₁ r₁ c₂ X x j).IsSymm :=
  isSymm_arrowOf _ _

/-- On `X = outerSelf x`, `kronBlockH` equals `(x j - c₂ j) • ballArrow x c₁ r₁`. -/
@[simp] theorem kronBlockH_outerSelf (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    kronBlockH c₁ r₁ c₂ (Matrix.SymmFrobenius.outerSelf x) x j =
      (x j - c₂ j) • ballArrow x c₁ r₁ := by
  rw [kronBlockH, ballArrow, ← arrowOf_smul]
  exact arrowOf_congr (by simp) fun k ↦ by simp [Pi.smul_apply]; ring

/-- Two-ball Kronecker RLT matrix operator $\mathcal{K}(X, x)$ on `Fin (n + 1) × Fin (n + 1)`. -/
@[nolint defsWithUnderscore]
def kroneckerRLTTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) (c₂ : EuclideanSpace ℝ (Fin n))
    (r₂ : ℝ) (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℝ :=
  arrowBorder r₂ (kronBlockH c₁ r₁ c₂ X x) (ballArrow x c₁ r₁)

@[simp, grind =] lemma kroneckerRLTTwo_castSucc_castSucc (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k₁ k₂ : Fin n) (p₂ q₂ : Fin (n + 1)) :
    kroneckerRLTTwo c₁ r₁ c₂ r₂ X x (k₁.castSucc, p₂) (k₂.castSucc, q₂) =
      if k₁ = k₂ then r₂ * ballArrow x c₁ r₁ p₂ q₂ else 0 := by
  by_cases h : k₁ = k₂ <;> simp [kroneckerRLTTwo, arrowBorder, h]
@[simp, grind =] lemma kroneckerRLTTwo_castSucc_last (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) (p₂ q₂ : Fin (n + 1)) :
    kroneckerRLTTwo c₁ r₁ c₂ r₂ X x (k.castSucc, p₂) (Fin.last n, q₂) =
      kronBlockH c₁ r₁ c₂ X x k p₂ q₂ := by simp [kroneckerRLTTwo, arrowBorder]
@[simp, grind =] lemma kroneckerRLTTwo_last_castSucc (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (l : Fin n) (p₂ q₂ : Fin (n + 1)) :
    kroneckerRLTTwo c₁ r₁ c₂ r₂ X x (Fin.last n, p₂) (l.castSucc, q₂) =
      kronBlockH c₁ r₁ c₂ X x l p₂ q₂ := by simp [kroneckerRLTTwo, arrowBorder]
@[simp, grind =] lemma kroneckerRLTTwo_last_last (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (p₂ q₂ : Fin (n + 1)) :
    kroneckerRLTTwo c₁ r₁ c₂ r₂ X x (Fin.last n, p₂) (Fin.last n, q₂) =
      r₂ * ballArrow x c₁ r₁ p₂ q₂ := by simp [kroneckerRLTTwo, arrowBorder]

/-- `kroneckerRLTTwo c₁ r₁ c₂ r₂ X x` is symmetric. -/
theorem isSymm_kroneckerRLTTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : (kroneckerRLTTwo c₁ r₁ c₂ r₂ X x).IsSymm := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  have hA := congrFun (congrFun (isSymm_ballArrow x c₁ r₁) p₂) q₂
  simp only [Matrix.transpose_apply] at hA ⊢
  refine Fin.lastCases ?_ (fun k ↦ ?_) p₁ <;> refine Fin.lastCases ?_ (fun l ↦ ?_) q₁
  · simp [hA]
  · simp [(isSymm_kronBlockH c₁ r₁ c₂ X x l).apply p₂ q₂]
  · simp [(isSymm_kronBlockH c₁ r₁ c₂ X x k).apply p₂ q₂]
  · simp only [kroneckerRLTTwo_castSucc_castSucc]; by_cases h : k = l <;> simp [h, eq_comm, hA]

/-- On `(outerSelf x, x)`, `kroneckerRLTTwo` equals `ballArrow x c₂ r₂ ⊗ₖ ballArrow x c₁ r₁`. -/
@[simp] theorem kroneckerRLTTwo_outerSelf (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    kroneckerRLTTwo c₁ r₁ c₂ r₂ (Matrix.SymmFrobenius.outerSelf x) x =
      ballArrow x c₂ r₂ ⊗ₖ ballArrow x c₁ r₁ := by
  simp only [kroneckerRLTTwo, funext (kronBlockH_outerSelf c₁ r₁ c₂ x), arrowBorder_eq_kronecker]
  rfl

/-- Indexed Kronecker RLT matrix operator $\mathcal{K}_{i, j}(X, x)$ for `i, j : Fin m`. -/
@[nolint defsWithUnderscore] def kroneckerRLT (c : Fin m → EuclideanSpace ℝ (Fin n))
    (r : Fin m → ℝ) (i j : Fin m) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℝ :=
  kroneckerRLTTwo (c i) (r i) (c j) (r j) X x

lemma kroneckerRLT_def (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) (i j : Fin m)
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    kroneckerRLT c r i j X x = kroneckerRLTTwo (c i) (r i) (c j) (r j) X x := by rfl
@[simp] theorem kroneckerRLT_outerSelf (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i j : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    kroneckerRLT c r i j (Matrix.SymmFrobenius.outerSelf x) x =
      ballArrow x (c j) (r j) ⊗ₖ ballArrow x (c i) (r i) :=
  kroneckerRLTTwo_outerSelf (c i) (r i) (c j) (r j) x

/-- Homogenized `ℝ`-linear arrow block map `Z ↦ ballArrow (projx Z) (z₀ • c₁) (z₀ * r₁)`. -/
@[nolint defsWithUnderscore] def homogArrowMap (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) :
    Matrix.SymmFrobenius (Fin (n + 2)) →ₗ[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ where
  toFun Z := arrowOf (Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) * r₁)
    (projx Z - Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) • c₁).ofLp
  map_add' Z₁ Z₂ := by
    rw [← arrowOf_add]; exact arrowOf_congr (by simp; ring) fun k ↦ by simp; ring
  map_smul' α Z := by
    rw [RingHom.id_apply, ← arrowOf_smul]
    exact arrowOf_congr (by simp; ring) fun k ↦ by simp; ring

/-- Homogenized `ℝ`-linear off-diagonal RLT block map `Z ↦ H_j(Z)`. -/
@[nolint defsWithUnderscore] def homogKronBlockMap (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Matrix.SymmFrobenius (Fin (n + 2)) →ₗ[ℝ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ where
  toFun Z :=
    let z₀ := Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1)
    arrowOf ((projx Z j - z₀ * c₂ j) * r₁)
      fun k ↦ (projX Z).toMatrix k j - projx Z j * c₁ k - c₂ j * projx Z k + z₀ * (c₂ j * c₁ k)
  map_add' Z₁ Z₂ := by
    rw [← arrowOf_add]; exact arrowOf_congr (by simp; ring) fun k ↦ by simp; ring
  map_smul' α Z := by
    rw [RingHom.id_apply, ← arrowOf_smul]
    exact arrowOf_congr (by simp; ring) fun k ↦ by simp; ring

/-- Homogenized `ℝ`-linear Kronecker RLT operator on `Z : Matrix.SymmFrobenius (Fin (n + 2))`,
multiplying constant terms by `Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1)`. -/
@[nolint defsWithUnderscore] def homogKroneckerRLTTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) :
    Matrix.SymmFrobenius (Fin (n + 2)) →ₗ[ℝ]
      Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℝ where
  toFun Z := arrowBorder r₂ (fun j ↦ homogKronBlockMap c₁ r₁ c₂ j Z) (homogArrowMap c₁ r₁ Z)
  map_add' Z₁ Z₂ := by
    have h0 : r₂ • homogArrowMap c₁ r₁ (Z₁ + Z₂) =
        r₂ • homogArrowMap c₁ r₁ Z₁ + r₂ • homogArrowMap c₁ r₁ Z₂ := by rw [map_add, smul_add]
    have h1 : (fun j ↦ homogKronBlockMap c₁ r₁ c₂ j (Z₁ + Z₂)) =
        (fun j ↦ homogKronBlockMap c₁ r₁ c₂ j Z₁) + fun j ↦ homogKronBlockMap c₁ r₁ c₂ j Z₂ := by
      ext j p q; simp [map_add]
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [arrowBorder, Matrix.of_apply, Matrix.add_apply]
    rw [h0, h1, arrowOf_add, Matrix.add_apply, Matrix.add_apply]
  map_smul' α Z := by
    have h0 : r₂ • homogArrowMap c₁ r₁ (α • Z) = α • (r₂ • homogArrowMap c₁ r₁ Z) := by
      rw [map_smul, smul_comm]
    have h1 : (fun j ↦ homogKronBlockMap c₁ r₁ c₂ j (α • Z)) =
        α • fun j ↦ homogKronBlockMap c₁ r₁ c₂ j Z := by ext j p q; simp [map_smul]
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [arrowBorder, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    rw [h0, h1, arrowOf_smul, Matrix.smul_apply, Matrix.smul_apply]

/-- When `Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, `homogKroneckerRLTTwo c₁ r₁ c₂ r₂ Z`
equals `kroneckerRLTTwo c₁ r₁ c₂ r₂ (projX Z) (projx Z)`. -/
theorem homogKroneckerRLTTwo_eq_kroneckerRLTTwo (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    homogKroneckerRLTTwo c₁ r₁ c₂ r₂ Z = kroneckerRLTTwo c₁ r₁ c₂ r₂ (projX Z) (projx Z) := by
  have hA : homogArrowMap c₁ r₁ Z = ballArrow (projx Z) c₁ r₁ := by
    simp [homogArrowMap, ballArrow, hZ]
  have hH : (fun j ↦ homogKronBlockMap c₁ r₁ c₂ j Z) = kronBlockH c₁ r₁ c₂ (projX Z) (projx Z) := by
    ext j p q; simp [homogKronBlockMap, kronBlockH, hZ]
  rw [homogKroneckerRLTTwo, LinearMap.coe_mk, AddHom.coe_mk, kroneckerRLTTwo, hA, hH]

/-- On `outerSelf (liftVec x t x₀)`, `homogKroneckerRLTTwo c₁ r₁ c₂ r₂` factors as
`ballArrow x (x₀ • c₂) (x₀ * r₂) ⊗ₖ ballArrow x (x₀ • c₁) (x₀ * r₁)`. -/
theorem homogKroneckerRLTTwo_outerSelf_liftVec (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ)
    (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t x₀ : ℝ) :
    homogKroneckerRLTTwo c₁ r₁ c₂ r₂ (Matrix.SymmFrobenius.outerSelf (liftVec x t x₀)) =
      ballArrow x (x₀ • c₂) (x₀ * r₂) ⊗ₖ ballArrow x (x₀ • c₁) (x₀ * r₁) := by
  let Z := Matrix.SymmFrobenius.outerSelf (liftVec x t x₀)
  have hA : homogArrowMap c₁ r₁ Z = x₀ • ballArrow x (x₀ • c₁) (x₀ * r₁) := by
    rw [homogArrowMap, LinearMap.coe_mk, AddHom.coe_mk, ballArrow, ← arrowOf_smul]
    exact arrowOf_congr (by simp [Z]; ring) fun k ↦ by simp [Z, Pi.smul_apply]; ring
  have hH (j : Fin n) :
      homogKronBlockMap c₁ r₁ c₂ j Z = (x j - x₀ * c₂ j) • ballArrow x (x₀ • c₁) (x₀ * r₁) := by
    rw [homogKronBlockMap, LinearMap.coe_mk, AddHom.coe_mk, ballArrow, ← arrowOf_smul]
    exact arrowOf_congr (by simp [Z]; ring) fun k ↦ by simp [Z, Pi.smul_apply]; ring
  change arrowBorder r₂ (fun j ↦ homogKronBlockMap c₁ r₁ c₂ j Z) (homogArrowMap c₁ r₁ Z) = _
  rw [hA, funext hH, arrowBorder_smul_right, arrowBorder_eq_kronecker]; rfl

/-- On `outerSelf (liftVec x t 1)`, `homogKroneckerRLTTwo` evaluates to
`ballArrow x c₂ r₂ ⊗ₖ ballArrow x c₁ r₁`. -/
@[simp] theorem homogKroneckerRLTTwo_outerSelf_liftVec_one
    (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    homogKroneckerRLTTwo c₁ r₁ c₂ r₂ (Matrix.SymmFrobenius.outerSelf (liftVec x t 1)) =
      ballArrow x c₂ r₂ ⊗ₖ ballArrow x c₁ r₁ := by
  simpa only [one_smul, one_mul] using homogKroneckerRLTTwo_outerSelf_liftVec c₁ r₁ c₂ r₂ x t 1

/-- Affine-combination identity for `kroneckerRLTTwo` when `∑ i ∈ s, α i = 1`. -/
theorem kroneckerRLTTwo_sum_outerSelf_of_sum_eq_one {ι : Type*} (s : Finset ι)
    (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ)
    (α : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin n)) (hα : ∑ i ∈ s, α i = 1) :
    kroneckerRLTTwo c₁ r₁ c₂ r₂
        (∑ i ∈ s, α i • Matrix.SymmFrobenius.outerSelf (x i)) (∑ i ∈ s, α i • x i) =
      ∑ i ∈ s, α i • (ballArrow (x i) c₂ r₂ ⊗ₖ ballArrow (x i) c₁ r₁) := by
  let Z : Matrix.SymmFrobenius (Fin (n + 2)) :=
    ∑ i ∈ s, α i • Matrix.SymmFrobenius.outerSelf (liftVec (x i) 0 1)
  have hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1 := by
    simp [Z, map_sum, Matrix.sum_apply, hα]
  have hX : projX Z = ∑ i ∈ s, α i • Matrix.SymmFrobenius.outerSelf (x i) := by simp [Z, map_sum]
  have hx : projx Z = ∑ i ∈ s, α i • x i := by simp [Z, map_sum]
  rw [← hX, ← hx, ← homogKroneckerRLTTwo_eq_kroneckerRLTTwo c₁ r₁ c₂ r₂ hZ1]; simp [Z, map_sum]

/-- Indexed homogenized Kronecker RLT linear map on `Matrix.SymmFrobenius (Fin (n + 2))`. -/
@[nolint defsWithUnderscore] def homogKroneckerRLT (c : Fin m → EuclideanSpace ℝ (Fin n))
    (r : Fin m → ℝ) (i j : Fin m) :
    Matrix.SymmFrobenius (Fin (n + 2)) →ₗ[ℝ]
      Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℝ :=
  homogKroneckerRLTTwo (c i) (r i) (c j) (r j)

lemma homogKroneckerRLT_def (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) (i j : Fin m) :
    homogKroneckerRLT c r i j = homogKroneckerRLTTwo (c i) (r i) (c j) (r j) := by rfl
theorem homogKroneckerRLT_eq_kroneckerRLT (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i j : Fin m) {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    homogKroneckerRLT c r i j Z = kroneckerRLT c r i j (projX Z) (projx Z) :=
  homogKroneckerRLTTwo_eq_kroneckerRLTTwo (c i) (r i) (c j) (r j) hZ
@[simp] theorem homogKroneckerRLT_outerSelf_liftVec_one (c : Fin m → EuclideanSpace ℝ (Fin n))
    (r : Fin m → ℝ) (i j : Fin m) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    homogKroneckerRLT c r i j (Matrix.SymmFrobenius.outerSelf (liftVec x t 1)) =
      ballArrow x (c j) (r j) ⊗ₖ ballArrow x (c i) (r i) :=
  homogKroneckerRLTTwo_outerSelf_liftVec_one (c i) (r i) (c j) (r j) x t

/-- Off-diagonal `n × n` block $X - x (c^j)^\top - c^i x^\top + c^i (c^j)^\top$ of Zhen's RLT
matrix inequality. -/
@[nolint defsWithUnderscore] def zhenBlock (cᵢ cⱼ : EuclideanSpace ℝ (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  X.toMatrix - Matrix.vecMulVec x.ofLp cⱼ.ofLp - Matrix.vecMulVec cᵢ.ofLp x.ofLp +
    Matrix.vecMulVec cᵢ.ofLp cⱼ.ofLp

lemma zhenBlock_def (cᵢ cⱼ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    zhenBlock cᵢ cⱼ X x = X.toMatrix - Matrix.vecMulVec x.ofLp cⱼ.ofLp -
      Matrix.vecMulVec cᵢ.ofLp x.ofLp + Matrix.vecMulVec cᵢ.ofLp cⱼ.ofLp := by rfl
@[simp, grind =] lemma zhenBlock_apply (cᵢ cⱼ : EuclideanSpace ℝ (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (k l : Fin n) :
    zhenBlock cᵢ cⱼ X x k l = X.toMatrix k l - x k * cⱼ l - cᵢ k * x l + cᵢ k * cⱼ l := by rfl

/-- Explicit transpose formula `(zhenBlock cᵢ cⱼ X x)ᵀ = X - cⱼ xᵀ - x cᵢᵀ + cⱼ cᵢᵀ`. -/
theorem transpose_zhenBlock (cᵢ cⱼ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (zhenBlock cᵢ cⱼ X x)ᵀ = X.toMatrix - Matrix.vecMulVec cⱼ.ofLp x.ofLp -
      Matrix.vecMulVec x.ofLp cᵢ.ofLp + Matrix.vecMulVec cⱼ.ofLp cᵢ.ofLp := by
  ext k l; rw [Matrix.transpose_apply, zhenBlock_apply, ← X.toMatrix_apply_comm k l]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply]; ring

@[simp] theorem transpose_zhenBlock_eq_swap (cᵢ cⱼ : EuclideanSpace ℝ (Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (zhenBlock cᵢ cⱼ X x)ᵀ = zhenBlock cⱼ cᵢ X x := by rw [transpose_zhenBlock, zhenBlock_def]; abel

@[simp] theorem zhenBlock_outerSelf (cᵢ cⱼ x : EuclideanSpace ℝ (Fin n)) :
    zhenBlock cᵢ cⱼ (Matrix.SymmFrobenius.outerSelf x) x =
      Matrix.vecMulVec (x - cᵢ).ofLp (x - cⱼ).ofLp := by
  ext k l; simp only [zhenBlock_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
    Matrix.vecMulVec_apply, PiLp.sub_apply]; ring

/-- Diagonal-pair identity `zhenBlock cᵢ cᵢ X x = (X - x xᵀ) + (x - cᵢ)(x - cᵢ)ᵀ`. -/
theorem zhenBlock_self_eq (cᵢ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    zhenBlock cᵢ cᵢ X x = (X.toMatrix - Matrix.vecMulVec x.ofLp x.ofLp) +
      Matrix.vecMulVec (x - cᵢ).ofLp (x - cᵢ).ofLp := by
  ext k l; simp only [zhenBlock_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    PiLp.sub_apply]; ring

/-- Trace formula `(zhenBlock cᵢ cᵢ X x).trace = X.toMatrix.trace - 2 * inner ℝ x cᵢ + ‖cᵢ‖ ^ 2`. -/
theorem trace_zhenBlock_self (cᵢ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (zhenBlock cᵢ cᵢ X x).trace = X.toMatrix.trace - 2 * inner ℝ x cᵢ + ‖cᵢ‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, zhenBlock_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Finset.mul_sum]; simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Zhen RLT `2n × 2n` block matrix $\mathcal{Z}_{i, j}(X, x)$ on `Fin n ⊕ Fin n`. -/
@[nolint defsWithUnderscore] def zhenMatrix (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i j : Fin m) (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (r i ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (zhenBlock (c i) (c j) X x)
    (zhenBlock (c i) (c j) X x)ᵀ (r j ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))

lemma zhenMatrix_def (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) (i j : Fin m)
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    zhenMatrix c r i j X x =
      Matrix.fromBlocks (r i ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (zhenBlock (c i) (c j) X x)
        (zhenBlock (c i) (c j) X x)ᵀ (r j ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- `zhenMatrix c r i j X x` is symmetric. -/
theorem isSymm_zhenMatrix (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) (i j : Fin m)
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (zhenMatrix c r i j X x).IsSymm := by
  rw [zhenMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_transpose,
    Matrix.isSymm_one.smul (r i ^ 2), Matrix.isSymm_one.smul (r j ^ 2)]

end BurerCones
end Papers.arxiv_2407_14992
