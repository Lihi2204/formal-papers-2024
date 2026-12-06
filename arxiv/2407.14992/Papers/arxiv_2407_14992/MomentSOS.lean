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

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import Papers.arxiv_2407_14992.Defs

/-!
# The Moment-SOS Viewpoint on Burer's Lifted Convex Relaxation

This module formalizes Section 4 ("The moment-SOS viewpoint") of `arXiv:2407.14992v1`, deriving
Burer's `(n + 2) × (n + 2)` lifted semidefinite and second-order cone relaxation `burerCone c r`
from multivariate polynomial pseudomoment functionals `M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ` and
connecting it to the second-level Lasserre–Parrilo moment–sum-of-squares (SOS) hierarchy.

## Main declarations

- `Papers.arxiv_2407_14992.burerBasisPoly`, `Papers.arxiv_2407_14992.aeval_burerBasisPoly`,
  `Papers.arxiv_2407_14992.totalDegree_burerBasisPoly_le`.
- `Papers.arxiv_2407_14992.ballPolySingle`, `Papers.arxiv_2407_14992.ballPoly`,
  `Papers.arxiv_2407_14992.ballPolySingle_eq_sum_burerBasisPoly`,
  `Papers.arxiv_2407_14992.ballPoly_eq_sum_burerBasisPoly`,
  `Papers.arxiv_2407_14992.aeval_ballPoly_nonneg_iff_mem_ballConstraintSet`.
- `Papers.arxiv_2407_14992.burerPseudoMomentMatrix`,
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_aeval`,
  `Papers.arxiv_2407_14992.toMatrix_burerPseudoMomentMatrix_natAdd_one_one`.
- `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_mem_psdCone_iff`,
  `Papers.arxiv_2407_14992.inner_burerQ_burerPseudoMomentMatrix`,
  `Papers.arxiv_2407_14992.burerBallVec_quad_burerPseudoMomentMatrix`,
  `Papers.arxiv_2407_14992.burerBallVec_quad_burerPseudoMomentMatrix_nonneg_iff`.
- `Papers.arxiv_2407_14992.coordLocalizingMatrix`,
  `Papers.arxiv_2407_14992.posSemidef_coordLocalizingMatrix_iff`,
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_mulVec_burerBallVecSingle`,
  `Papers.arxiv_2407_14992.burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast`,
  `Papers.arxiv_2407_14992.burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast_of_one_le`.
- `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_mem_burerCone`,
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_mem_burerCone_of_one_le`,
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_mem_burerCone_of_levelTwo`.

## Source correspondence

Formalizes Section 4 (lines 599–640) of `main2.4.tex`
(`arXiv:2407.14992v1`):
- Lines 606–616 (basis $x_1, \dots, x_n, \sum_k x_k^2, 1$, ball polynomials
  $g_i(x) = r_i^2 - \lVert x - c^i \rVert_2^2$, and $(n + 2) \times (n + 2)$ pseudomoment matrix
  $Z(\mathcal{M})$): `Papers.arxiv_2407_14992.burerBasisPoly`,
  `Papers.arxiv_2407_14992.ballPolySingle`, `Papers.arxiv_2407_14992.ballPoly`,
  `Papers.arxiv_2407_14992.ballPolySingle_eq_sum_burerBasisPoly`,
  `Papers.arxiv_2407_14992.aeval_ballPoly_nonneg_iff_mem_ballConstraintSet`,
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix`,
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_aeval`.
- Line 622 (item 1, $Z \succeq 0$ via $\mathcal{M}(\sigma^2) \ge 0$ on the lifted polynomial span):
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_mem_psdCone_iff`.
- Line 623 (item 2, $\langle Q, Z \rangle = 0$ by linearity of $\mathcal{M}$):
  `Papers.arxiv_2407_14992.inner_burerQ_burerPseudoMomentMatrix`.
- Line 624 (item 3, $(d^i)^\top Z d^j = \mathcal{M}(g_i g_j) \ge 0$):
  `Papers.arxiv_2407_14992.burerBallVec_quad_burerPseudoMomentMatrix`,
  `Papers.arxiv_2407_14992.burerBallVec_quad_burerPseudoMomentMatrix_nonneg_iff`.
- Lines 625–636 (item 4, $2 \times 2$ coordinate localizing PSD matrices and
  $P Z d^i \in \mathbb{L}^{n+2}$): `Papers.arxiv_2407_14992.coordLocalizingMatrix`,
  `Papers.arxiv_2407_14992.posSemidef_coordLocalizingMatrix_iff`,
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_mulVec_burerBallVecSingle`,
  `Papers.arxiv_2407_14992.burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast`,
  `Papers.arxiv_2407_14992.burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast_of_one_le`.
- Lines 639–640 (derivation of Burer's cone $\mathcal{C}_m$ and implication from the full
  second-level moment–SOS hierarchy):
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_mem_burerCone`,
  `Papers.arxiv_2407_14992.burerPseudoMomentMatrix_mem_burerCone_of_levelTwo`.

## Formalization Notes

- In Section 4, item 4 (lines 625 and 628), the coordinate index in $a x_j + b$ is written
  $j \in [m]$ rather than $j \in [n]$ (matching the spatial coordinates $x_1, \dots, x_n$ in the
  displayed vector on lines 631–633). We index $j$ over `Fin n`; for the degenerate dimension
  `n = 0`, `burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast` includes the explicit scalar
  guard `0 ≤ M (ballPolySingle cᵢ rᵢ)`, while
  `burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast_of_one_le` omits it for `1 ≤ n` (where it
  is implied by `(coordLocalizingMatrix M (ballPolySingle cᵢ rᵢ) ⟨0, hn⟩).PosSemidef`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_14992

/-! ### 1. Lifted basis polynomials, ball constraint polynomials, and pseudomoment matrix -/

section BasisAndBallPolys
variable {m n : ℕ}

/-- Lifted polynomial basis `(X 0, …, X (n - 1), ∑ k, X k ^ 2, 1)` of length `n + 2` indexing
Burer's pseudomoment matrix, sending `Fin.castAdd 2 k ↦ X k`,
`Fin.natAdd n 0 ↦ ∑ k : Fin n, X k ^ 2`, and `Fin.natAdd n 1 ↦ 1`. -/
@[nolint defsWithUnderscore]
noncomputable def burerBasisPoly (n : ℕ) : Fin (n + 2) → MvPolynomial (Fin n) ℝ :=
  Fin.addCases (fun k ↦ MvPolynomial.X k)
    (fun b ↦ if b = 0 then ∑ k : Fin n, MvPolynomial.X k ^ 2 else 1)

lemma burerBasisPoly_def (n : ℕ) :
    burerBasisPoly n = Fin.addCases (fun k ↦ MvPolynomial.X k)
      (fun b ↦ if b = 0 then ∑ k : Fin n, MvPolynomial.X k ^ 2 else 1) := by rfl

@[simp, grind =] lemma burerBasisPoly_castAdd (n : ℕ) (k : Fin n) :
    burerBasisPoly n (Fin.castAdd 2 k) = MvPolynomial.X k :=
  Fin.addCases_left k

@[simp, grind =] lemma burerBasisPoly_natAdd_zero (n : ℕ) :
    burerBasisPoly n (Fin.natAdd n 0) = ∑ k : Fin n, MvPolynomial.X k ^ 2 := by
  simp [burerBasisPoly_def]

@[simp, grind =] lemma burerBasisPoly_natAdd_one (n : ℕ) :
    burerBasisPoly n (Fin.natAdd n 1) = 1 := by
  simp [burerBasisPoly_def]

/-- Every polynomial in `burerBasisPoly n` has total degree at most `2`. -/
theorem totalDegree_burerBasisPoly_le (n : ℕ) (a : Fin (n + 2)) :
    (burerBasisPoly n a).totalDegree ≤ 2 := by
  refine Fin.addCases (fun k ↦ ?_) (fun b ↦ ?_) a
  · rw [burerBasisPoly_castAdd, MvPolynomial.totalDegree_X]
    omega
  · fin_cases b
    · rw [Fin.zero_eta, burerBasisPoly_natAdd_zero]
      refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun k _ ↦ ?_)
      refine (MvPolynomial.totalDegree_pow _ 2).trans ?_
      rw [MvPolynomial.totalDegree_X]
    · simp

/-- Every polynomial in the `ℝ`-linear span of `burerBasisPoly n` has total degree at most `2`. -/
theorem totalDegree_le_two_of_mem_span_burerBasisPoly
    {σ : MvPolynomial (Fin n) ℝ}
    (hσ : σ ∈ Submodule.span ℝ (Set.range (burerBasisPoly n))) :
    σ.totalDegree ≤ 2 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun p q _ _ hp hq ↦ (MvPolynomial.totalDegree_add p q).trans (max_le hp hq))
    (fun α p _ hp ↦ (MvPolynomial.totalDegree_smul_le α p).trans hp) hσ
  rintro _ ⟨a, rfl⟩
  exact totalDegree_burerBasisPoly_le n a

private lemma sum_sq_eq_norm_sq (x : EuclideanSpace ℝ (Fin n)) :
    ∑ k : Fin n, x k ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Point evaluation (`MvPolynomial.eval`) of `burerBasisPoly n a` at
`x : EuclideanSpace ℝ (Fin n)` equals `(liftVec x (‖x‖ ^ 2) 1).ofLp a`. -/
@[simp, grind =] theorem eval_burerBasisPoly (x : EuclideanSpace ℝ (Fin n)) (a : Fin (n + 2)) :
    MvPolynomial.eval x.ofLp (burerBasisPoly n a) = (liftVec x (‖x‖ ^ 2) 1).ofLp a := by
  refine Fin.addCases (fun k ↦ by simp) (fun b ↦ ?_) a
  fin_cases b
  · simp [Fin.zero_eta, ← sum_sq_eq_norm_sq x]
  · simp

/-- Point evaluation (`MvPolynomial.aeval`) of `burerBasisPoly n a` at
`x : EuclideanSpace ℝ (Fin n)` equals the `a`-th coordinate of `liftVec x (‖x‖ ^ 2) 1`. -/
@[simp, grind =] theorem aeval_burerBasisPoly (x : EuclideanSpace ℝ (Fin n)) (a : Fin (n + 2)) :
    MvPolynomial.aeval x.ofLp (burerBasisPoly n a) = (liftVec x (‖x‖ ^ 2) 1).ofLp a := by
  rw [MvPolynomial.aeval_eq_eval, eval_burerBasisPoly]

/-- Single-ball constraint polynomial $g(x) = r^2 - \sum_{k=1}^n (x_k - c_k)^2$ in
`MvPolynomial (Fin n) ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def ballPolySingle (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.C (r ^ 2) - ∑ k : Fin n, (MvPolynomial.X k - MvPolynomial.C (c k)) ^ 2

lemma ballPolySingle_def (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ballPolySingle c r =
      MvPolynomial.C (r ^ 2) - ∑ k : Fin n, (MvPolynomial.X k - MvPolynomial.C (c k)) ^ 2 := by
  rfl

/-- Indexed `i`-th ball constraint polynomial $g_i(x) = r_i^2 - \sum_{k=1}^n (x_k - c_{i,k})^2$. -/
@[nolint defsWithUnderscore]
noncomputable def ballPoly (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) (i : Fin m) :
    MvPolynomial (Fin n) ℝ :=
  ballPolySingle (c i) (r i)

lemma ballPoly_def (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) (i : Fin m) :
    ballPoly c r i = ballPolySingle (c i) (r i) := by rfl

/-- Evaluating `ballPolySingle c r` at `x` yields `r ^ 2 - ‖x - c‖ ^ 2`. -/
@[simp, grind =] theorem aeval_ballPolySingle (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.aeval x.ofLp (ballPolySingle c r) = r ^ 2 - ‖x - c‖ ^ 2 := by
  rw [ballPolySingle_def, map_sub, MvPolynomial.aeval_C, map_sum, ← sum_sq_eq_norm_sq (x - c)]
  simp

/-- Evaluating `ballPoly c r i` at `x` yields `r i ^ 2 - ‖x - c i‖ ^ 2`. -/
@[simp, grind =] theorem aeval_ballPoly (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.aeval x.ofLp (ballPoly c r i) = r i ^ 2 - ‖x - c i‖ ^ 2 :=
  aeval_ballPolySingle (c i) (r i) x

/-- Expansion of `ballPolySingle c r` in the lifted polynomial basis `burerBasisPoly n` with
coefficient vector `burerBallVecSingle c r = (2 c, -1, r ^ 2 - ‖c‖ ^ 2)`. -/
theorem ballPolySingle_eq_sum_burerBasisPoly (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ballPolySingle c r =
      ∑ a : Fin (n + 2), MvPolynomial.C ((burerBallVecSingle c r).ofLp a) * burerBasisPoly n a := by
  rw [Fin.sum_univ_add, Fin.sum_univ_two, burerBallVecSingle_def]
  simp only [Fin.isValue, burerBasisPoly_castAdd, burerBasisPoly_natAdd_zero,
    burerBasisPoly_natAdd_one]
  have hc_vec : ∀ k : Fin n,
      (liftVec ((2 : ℝ) • c) (-1) (r ^ 2 - ‖c‖ ^ 2)).ofLp (Fin.castAdd 2 k) = 2 * c k := fun k ↦ by
    simpa only [PiLp.smul_apply, smul_eq_mul] using liftVec_castAdd ((2 : ℝ) • c) (-1) _ k
  have hc_quad : (liftVec ((2 : ℝ) • c) (-1) (r ^ 2 - ‖c‖ ^ 2)).ofLp (Fin.natAdd n 0) = -1 :=
    liftVec_natAdd_zero _ _ _
  have hc_hom : (liftVec ((2 : ℝ) • c) (-1) (r ^ 2 - ‖c‖ ^ 2)).ofLp (Fin.natAdd n 1) =
      r ^ 2 - ‖c‖ ^ 2 :=
    liftVec_natAdd_one _ _ _
  simp only [hc_vec, hc_quad, hc_hom, mul_one]
  rw [← sum_sq_eq_norm_sq c]
  simp only [map_sub, map_sum, map_pow, map_neg, map_one, map_mul, map_ofNat]
  have hsub : ∑ k : Fin n, (MvPolynomial.X k - MvPolynomial.C (c k)) ^ 2 =
      ∑ k : Fin n, MvPolynomial.X k ^ 2 -
        ∑ k : Fin n, 2 * MvPolynomial.C (c k) * MvPolynomial.X k +
          ∑ k : Fin n, MvPolynomial.C (c k) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [ballPolySingle_def, hsub, map_pow, neg_mul, one_mul]
  ring

/-- Expansion of `ballPoly c r i` in the lifted polynomial basis `burerBasisPoly n` with
coefficient vector `burerBallVec c r i`. -/
theorem ballPoly_eq_sum_burerBasisPoly (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ)
    (i : Fin m) :
    ballPoly c r i =
      ∑ a : Fin (n + 2), MvPolynomial.C ((burerBallVec c r i).ofLp a) * burerBasisPoly n a :=
  ballPolySingle_eq_sum_burerBasisPoly (c i) (r i)

/-- Every `ballPolySingle c r` has total degree at most `2`. -/
theorem totalDegree_ballPolySingle_le (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (ballPolySingle c r).totalDegree ≤ 2 := by
  rw [ballPolySingle_eq_sum_burerBasisPoly]
  refine totalDegree_le_two_of_mem_span_burerBasisPoly ?_
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- For nonnegative radii `∀ i, 0 ≤ r i`, a point `x : EuclideanSpace ℝ (Fin n)` satisfies all
polynomial inequalities `0 ≤ MvPolynomial.aeval x.ofLp (ballPoly c r i)` if and only if
`x ∈ ballConstraintSet c r`. -/
theorem aeval_ballPoly_nonneg_iff_mem_ballConstraintSet
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ i, 0 ≤ MvPolynomial.aeval x.ofLp (ballPoly c r i)) ↔ x ∈ ballConstraintSet c r := by
  rw [mem_ballConstraintSet_iff]
  refine forall_congr' fun i ↦ ?_
  rw [aeval_ballPoly, sub_nonneg, sq_le_sq₀ (norm_nonneg _) (hr i)]

/-- When `ballConstraintSet c r` is nonempty, `0 ≤ MvPolynomial.aeval x.ofLp (ballPoly c r i)` holds
for all `i` if and only if `x ∈ ballConstraintSet c r`. -/
theorem aeval_ballPoly_nonneg_iff_mem_ballConstraintSet_of_nonempty
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ i, 0 ≤ MvPolynomial.aeval x.ofLp (ballPoly c r i)) ↔ x ∈ ballConstraintSet c r :=
  aeval_ballPoly_nonneg_iff_mem_ballConstraintSet (radius_nonneg_of_nonempty hS) x

/-- Burer's `(n + 2) × (n + 2)` symmetric pseudomoment matrix `Z(M)` associated to a linear
functional `M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ`, with `(a, b)`-entry
`M (burerBasisPoly n a * burerBasisPoly n b)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def burerPseudoMomentMatrix :
    (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) →ₗ[ℝ] Matrix.SymmFrobenius (Fin (n + 2)) where
  toFun M := Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun a b ↦ M (burerBasisPoly n a * burerBasisPoly n b))
    (by ext a b; simp [mul_comm])
  map_add' _ _ := by ext a b; simp
  map_smul' _ _ := by ext a b; simp

lemma burerPseudoMomentMatrix_def (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    (burerPseudoMomentMatrix M).toMatrix =
      Matrix.of fun a b ↦ M (burerBasisPoly n a * burerBasisPoly n b) := by rfl

@[simp, grind =] lemma toMatrix_burerPseudoMomentMatrix_apply
    (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (a b : Fin (n + 2)) :
    (burerPseudoMomentMatrix M).toMatrix a b =
      M (burerBasisPoly n a * burerBasisPoly n b) := by rfl

/-- The `(n + 2, n + 2)` homogenizing entry of `burerPseudoMomentMatrix M` equals `M 1`. -/
theorem toMatrix_burerPseudoMomentMatrix_natAdd_one_one (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    (burerPseudoMomentMatrix M).toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = M 1 := by
  simp

/-- The principal `n × n` block `projX (burerPseudoMomentMatrix M)` has `(k, l)`-entry
`M (X k * X l)`. -/
theorem toMatrix_projX_burerPseudoMomentMatrix_apply (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (k l : Fin n) :
    (projX (burerPseudoMomentMatrix M)).toMatrix k l =
      M (MvPolynomial.X k * MvPolynomial.X l) := by
  simp

/-- The linear block `projx (burerPseudoMomentMatrix M)` has `k`-th coordinate `M (X k)`. -/
theorem projx_burerPseudoMomentMatrix_apply (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (k : Fin n) :
    projx (burerPseudoMomentMatrix M) k = M (MvPolynomial.X k) := by
  simp

/-- Point-evaluation pseudomoment matrix identity: on `MvPolynomial.aeval x.ofLp`,
`burerPseudoMomentMatrix` produces `outerSelf (liftVec x (‖x‖ ^ 2) 1)`. -/
@[simp, grind =] theorem burerPseudoMomentMatrix_aeval (x : EuclideanSpace ℝ (Fin n)) :
    burerPseudoMomentMatrix (MvPolynomial.aeval x.ofLp).toLinearMap =
      Matrix.SymmFrobenius.outerSelf (liftVec x (‖x‖ ^ 2) 1) := by
  ext a b
  simp

end BasisAndBallPolys

/-! ### 2. Pseudomoment constraints: PSD, quadratic trace, RLT products, and SOC localization -/

section PseudoMomentConstraints
variable {m n : ℕ}

/-- Bilinear form identity `u ⬝ᵥ (Z(M) *ᵥ v) = M ((∑ a, C (u a) * f_a) * (∑ b, C (v b) * f_b))`
for `burerPseudoMomentMatrix M`. -/
theorem dotProduct_burerPseudoMomentMatrix_mulVec (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (u v : Fin (n + 2) → ℝ) :
    u ⬝ᵥ ((burerPseudoMomentMatrix M).toMatrix *ᵥ v) =
      M ((∑ a : Fin (n + 2), MvPolynomial.C (u a) * burerBasisPoly n a) *
        (∑ b : Fin (n + 2), MvPolynomial.C (v b) * burerBasisPoly n b)) := by
  rw [Finset.sum_mul, map_sum]
  simp only [dotProduct, Matrix.mulVec, toMatrix_burerPseudoMomentMatrix_apply, Finset.mul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hmul : MvPolynomial.C (u a) * burerBasisPoly n a *
        (MvPolynomial.C (v b) * burerBasisPoly n b) =
      (u a * v b) • (burerBasisPoly n a * burerBasisPoly n b) := by
    rw [MvPolynomial.smul_eq_C_mul, map_mul]
    ring
  rw [hmul, map_smul, smul_eq_mul]
  ring

/-- **Item 1 (PSD pseudomoment characterization)**: `burerPseudoMomentMatrix M` belongs to
`ProperCone.psdCone (Fin (n + 2))` if and only if `0 ≤ M (σ ^ 2)` for every polynomial `σ` in the
`ℝ`-linear span of `burerBasisPoly n`. -/
theorem burerPseudoMomentMatrix_mem_psdCone_iff {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} :
    burerPseudoMomentMatrix M ∈ ProperCone.psdCone (Fin (n + 2)) ↔
      ∀ σ ∈ Submodule.span ℝ (Set.range (burerBasisPoly n)), 0 ≤ M (σ ^ 2) := by
  rw [ProperCone.mem_psdCone_iff]
  refine ⟨fun hPSD σ hσ ↦ ?_, fun hspan ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hσ
    have hquad : 0 ≤ v ⬝ᵥ ((burerPseudoMomentMatrix M).toMatrix *ᵥ v) := by
      simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg v
    rw [dotProduct_burerPseudoMomentMatrix_mulVec, ← sq] at hquad
    simpa only [MvPolynomial.smul_eq_C_mul] using hquad
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (burerPseudoMomentMatrix M).isHermitian_toMatrix fun v ↦ ?_
    rw [star_trivial, dotProduct_burerPseudoMomentMatrix_mulVec, ← sq]
    refine hspan _ (Submodule.sum_mem _ fun a _ ↦ ?_)
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **Item 2 (Quadratic trace identity)**: for every linear functional
`M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ`, `inner ℝ (burerQ n) (burerPseudoMomentMatrix M) = 0` holds
unconditionally by linearity of `M` across `∑ k, X k ^ 2`. -/
@[simp] theorem inner_burerQ_burerPseudoMomentMatrix (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    inner ℝ (burerQ n) (burerPseudoMomentMatrix M) = 0 := by
  rw [inner_burerQ_eq]
  simp only [toMatrix_burerPseudoMomentMatrix_apply, burerBasisPoly_castAdd,
    burerBasisPoly_natAdd_zero, burerBasisPoly_natAdd_one, mul_one, ← sq, map_sum]
  ring

/-- Single-ball bilinear pairing `(d^1)ᵀ Z(M) d^2 = M (g_1 * g_2)`. -/
theorem burerBallVecSingle_quad_burerPseudoMomentMatrix (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (c₁ : EuclideanSpace ℝ (Fin n)) (r₁ : ℝ) (c₂ : EuclideanSpace ℝ (Fin n)) (r₂ : ℝ) :
    (burerBallVecSingle c₁ r₁).ofLp ⬝ᵥ
        ((burerPseudoMomentMatrix M).toMatrix *ᵥ (burerBallVecSingle c₂ r₂).ofLp) =
      M (ballPolySingle c₁ r₁ * ballPolySingle c₂ r₂) := by
  rw [dotProduct_burerPseudoMomentMatrix_mulVec, ← ballPolySingle_eq_sum_burerBasisPoly,
    ← ballPolySingle_eq_sum_burerBasisPoly]

/-- **Item 3 (RLT ball-product identity)**: for all `i, j : Fin m`, the quadratic pairing
`(burerBallVec c r i)ᵀ Z(M) (burerBallVec c r j)` equals `M (ballPoly c r i * ballPoly c r j)`. -/
theorem burerBallVec_quad_burerPseudoMomentMatrix (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) (i j : Fin m) :
    (burerBallVec c r i).ofLp ⬝ᵥ
        ((burerPseudoMomentMatrix M).toMatrix *ᵥ (burerBallVec c r j).ofLp) =
      M (ballPoly c r i * ballPoly c r j) :=
  burerBallVecSingle_quad_burerPseudoMomentMatrix M (c i) (r i) (c j) (r j)

/-- Equivalence between the RLT inequality `0 ≤ (d^i)ᵀ Z(M) d^j` and pseudomoment nonnegativity
`0 ≤ M (ballPoly c r i * ballPoly c r j)`. -/
theorem burerBallVec_quad_burerPseudoMomentMatrix_nonneg_iff (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (c : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) (i j : Fin m) :
    0 ≤ (burerBallVec c r i).ofLp ⬝ᵥ
        ((burerPseudoMomentMatrix M).toMatrix *ᵥ (burerBallVec c r j).ofLp) ↔
      0 ≤ M (ballPoly c r i * ballPoly c r j) := by
  rw [burerBallVec_quad_burerPseudoMomentMatrix]

/-- `2 × 2` coordinate localizing matrix
$\begin{bmatrix} \mathcal{M}(x_j^2 g) & \mathcal{M}(x_j g) \\ \mathcal{M}(x_j g) & \mathcal{M}(g)
\end{bmatrix}$ associated to `M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ`, `g : MvPolynomial (Fin n) ℝ`,
and coordinate `j : Fin n`. -/
@[nolint defsWithUnderscore]
noncomputable def coordLocalizingMatrix (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p q ↦
    if p = 0 then (if q = 0 then M (MvPolynomial.X j ^ 2 * g) else M (MvPolynomial.X j * g))
    else (if q = 0 then M (MvPolynomial.X j * g) else M g)

lemma coordLocalizingMatrix_def (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    coordLocalizingMatrix M g j = Matrix.of fun p q ↦
      if p = 0 then (if q = 0 then M (MvPolynomial.X j ^ 2 * g) else M (MvPolynomial.X j * g))
      else (if q = 0 then M (MvPolynomial.X j * g) else M g) := by rfl

@[simp, grind =] lemma coordLocalizingMatrix_zero_zero (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    coordLocalizingMatrix M g j 0 0 = M (MvPolynomial.X j ^ 2 * g) := by rfl

@[simp, grind =] lemma coordLocalizingMatrix_zero_one (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    coordLocalizingMatrix M g j 0 1 = M (MvPolynomial.X j * g) := by rfl

@[simp, grind =] lemma coordLocalizingMatrix_one_zero (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    coordLocalizingMatrix M g j 1 0 = M (MvPolynomial.X j * g) := by rfl

@[simp, grind =] lemma coordLocalizingMatrix_one_one (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    coordLocalizingMatrix M g j 1 1 = M g := by rfl

/-- `coordLocalizingMatrix M g j` is symmetric. -/
theorem isSymm_coordLocalizingMatrix (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    (coordLocalizingMatrix M g j).IsSymm := by
  ext p q; fin_cases p <;> fin_cases q <;> simp

/-- `coordLocalizingMatrix M g j` is Hermitian (real symmetric). -/
theorem isHermitian_coordLocalizingMatrix (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    (coordLocalizingMatrix M g j).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_coordLocalizingMatrix M g j)

/-- Quadratic form of `coordLocalizingMatrix M g j` on `v : Fin 2 → ℝ`, evaluating `M` on
`g * (C (v 0) * X j + C (v 1)) ^ 2`. -/
theorem dotProduct_coordLocalizingMatrix_mulVec (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (g : MvPolynomial (Fin n) ℝ) (j : Fin n) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (coordLocalizingMatrix M g j *ᵥ v) =
      M (g * (MvPolynomial.C (v 0) * MvPolynomial.X j + MvPolynomial.C (v 1)) ^ 2) := by
  have hpoly : g * (MvPolynomial.C (v 0) * MvPolynomial.X j + MvPolynomial.C (v 1)) ^ 2 =
      (v 0 ^ 2) • (MvPolynomial.X j ^ 2 * g) + (2 * v 0 * v 1) • (MvPolynomial.X j * g) +
        (v 1 ^ 2) • g := by
    simp only [MvPolynomial.smul_eq_C_mul, map_pow, map_mul, map_ofNat]
    ring
  rw [hpoly, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    coordLocalizingMatrix_zero_zero, coordLocalizingMatrix_zero_one,
    coordLocalizingMatrix_one_zero, coordLocalizingMatrix_one_one, smul_eq_mul]
  ring

/-- **Item 4a (Coordinate localizing PSD characterization)**: `coordLocalizingMatrix M g j` is
positive semidefinite if and only if `0 ≤ M (g * (C a * X j + C b) ^ 2)` for all `a, b : ℝ`. -/
theorem posSemidef_coordLocalizingMatrix_iff {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    {g : MvPolynomial (Fin n) ℝ} {j : Fin n} :
    (coordLocalizingMatrix M g j).PosSemidef ↔
      ∀ a b : ℝ, 0 ≤ M (g * (MvPolynomial.C a * MvPolynomial.X j + MvPolynomial.C b) ^ 2) := by
  refine ⟨fun hPSD a b ↦ ?_, fun h ↦ ?_⟩
  · have hq : 0 ≤ ![a, b] ⬝ᵥ (coordLocalizingMatrix M g j *ᵥ ![a, b]) := by
      simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg ![a, b]
    simpa only [dotProduct_coordLocalizingMatrix_mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] using hq
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_coordLocalizingMatrix M g j) fun v ↦ ?_
    rw [star_trivial, dotProduct_coordLocalizingMatrix_mulVec]
    exact h (v 0) (v 1)

/-- Positive semidefiniteness of `coordLocalizingMatrix M g j` implies `0 ≤ M g`. -/
theorem map_nonneg_of_posSemidef_coordLocalizingMatrix {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    {g : MvPolynomial (Fin n) ℝ} {j : Fin n}
    (h : (coordLocalizingMatrix M g j).PosSemidef) : 0 ≤ M g := by
  have h01 := posSemidef_coordLocalizingMatrix_iff.mp h 0 1
  simpa using h01

/-- Positive semidefiniteness of `coordLocalizingMatrix M g j` implies `0 ≤ M (X j ^ 2 * g)` and
the Cauchy–Schwarz determinant bound `M (X j * g) ^ 2 ≤ M (X j ^ 2 * g) * M g`. -/
theorem sq_map_X_mul_le_of_posSemidef_coordLocalizingMatrix {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    {g : MvPolynomial (Fin n) ℝ} {j : Fin n}
    (h : (coordLocalizingMatrix M g j).PosSemidef) :
    0 ≤ M (MvPolynomial.X j ^ 2 * g) ∧
      M (MvPolynomial.X j * g) ^ 2 ≤ M (MvPolynomial.X j ^ 2 * g) * M g := by
  have hquad : ∀ a b : ℝ,
      0 ≤ a ^ 2 * M (MvPolynomial.X j ^ 2 * g) + 2 * a * b * M (MvPolynomial.X j * g) +
        b ^ 2 * M g := fun a b ↦ by
    have hab := h.dotProduct_mulVec_nonneg ![a, b]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      coordLocalizingMatrix_zero_zero, coordLocalizingMatrix_zero_one,
      coordLocalizingMatrix_one_zero, coordLocalizingMatrix_one_one] at hab
    linarith
  have hτ : 0 ≤ M (MvPolynomial.X j ^ 2 * g) := by simpa using hquad 1 0
  have hs : 0 ≤ M g := by simpa using hquad 0 1
  refine ⟨hτ, ?_⟩
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · by_contra hlt
    push Not at hlt
    rw [← hs0, mul_zero] at hlt
    have hu_ne : M (MvPolynomial.X j * g) ≠ 0 := fun hu0 ↦ by simp [hu0] at hlt
    have hbad := hquad 1 (-(M (MvPolynomial.X j ^ 2 * g) + 1) / (2 * M (MvPolynomial.X j * g)))
    rw [← hs0, mul_zero, add_zero] at hbad
    have hcalc : 1 ^ 2 * M (MvPolynomial.X j ^ 2 * g) +
        2 * 1 * (-(M (MvPolynomial.X j ^ 2 * g) + 1) / (2 * M (MvPolynomial.X j * g))) *
          M (MvPolynomial.X j * g) = -1 := by
      field_simp [hu_ne]
      ring
    linarith
  · have hdisc := hquad (M g) (-M (MvPolynomial.X j * g))
    nlinarith

/-- Matrix-vector product identity `Z(M) d = [M(X_0 g), …, M(X_{n-1} g), M(g ∑ X_j^2), M(g)]ᵀ`
for `g = ballPolySingle c r` and `d = burerBallVecSingle c r`. -/
theorem burerPseudoMomentMatrix_mulVec_burerBallVecSingle (M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    WithLp.toLp 2 ((burerPseudoMomentMatrix M).toMatrix *ᵥ (burerBallVecSingle c r).ofLp) =
      liftVec (WithLp.toLp 2 fun k ↦ M (MvPolynomial.X k * ballPolySingle c r))
        (M (ballPolySingle c r * ∑ j : Fin n, MvPolynomial.X j ^ 2))
        (M (ballPolySingle c r)) := by
  have hrow : ∀ a : Fin (n + 2),
      ((burerPseudoMomentMatrix M).toMatrix *ᵥ (burerBallVecSingle c r).ofLp) a =
        M (burerBasisPoly n a * ballPolySingle c r) := fun a ↦ by
    rw [ballPolySingle_eq_sum_burerBasisPoly, Finset.mul_sum, map_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [toMatrix_burerPseudoMomentMatrix_apply]
    have hmul : burerBasisPoly n a *
        (MvPolynomial.C ((burerBallVecSingle c r).ofLp b) * burerBasisPoly n b) =
        ((burerBallVecSingle c r).ofLp b) • (burerBasisPoly n a * burerBasisPoly n b) := by
      rw [MvPolynomial.smul_eq_C_mul]
      ring
    rw [hmul, map_smul, smul_eq_mul, mul_comm]
  ext a
  refine Fin.addCases (fun k ↦ ?_) (fun b ↦ ?_) a
  · simpa only [WithLp.ofLp_toLp, liftVec_castAdd, burerBasisPoly_castAdd] using
      hrow (Fin.castAdd 2 k)
  · fin_cases b
    · simpa only [Fin.zero_eta, WithLp.ofLp_toLp, liftVec_natAdd_zero, burerBasisPoly_natAdd_zero,
        mul_comm] using hrow (Fin.natAdd n 0)
    · simpa only [Fin.mk_one, WithLp.ofLp_toLp, liftVec_natAdd_one, burerBasisPoly_natAdd_one,
        one_mul] using hrow (Fin.natAdd n 1)

/-- **Item 4b (Second-order cone localization)**: if `0 ≤ M (ballPolySingle cᵢ rᵢ)` and
`coordLocalizingMatrix M (ballPolySingle cᵢ rᵢ) j` is positive semidefinite for every coordinate
`j : Fin n`, then `burerAct n (burerBallVecSingle cᵢ rᵢ) (burerPseudoMomentMatrix M)` belongs to
`lorentzConeLast n`. -/
theorem burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast
    {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ}
    (hg : 0 ≤ M (ballPolySingle cᵢ rᵢ))
    (hloc : ∀ j : Fin n, (coordLocalizingMatrix M (ballPolySingle cᵢ rᵢ) j).PosSemidef) :
    burerAct n (burerBallVecSingle cᵢ rᵢ) (burerPseudoMomentMatrix M) ∈ lorentzConeLast n := by
  let g := ballPolySingle cᵢ rᵢ
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ M (MvPolynomial.X j * g)
  let t : ℝ := M (g * ∑ j : Fin n, MvPolynomial.X j ^ 2)
  let s : ℝ := M g
  have ht_eq : t = ∑ j : Fin n, M (MvPolynomial.X j ^ 2 * g) := by
    dsimp only [t]
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  have ht_nonneg : 0 ≤ t := by
    rw [ht_eq]
    exact Finset.sum_nonneg fun j _ ↦ (sq_map_X_mul_le_of_posSemidef_coordLocalizingMatrix
      (hloc j)).1
  have hu_sq : ‖u‖ ^ 2 ≤ t * s := by
    rw [← sum_sq_eq_norm_sq u, ht_eq, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      (sq_map_X_mul_le_of_posSemidef_coordLocalizingMatrix (hloc j)).2
  have hact : burerAct n (burerBallVecSingle cᵢ rᵢ) (burerPseudoMomentMatrix M) =
      liftVec ((2 : ℝ) • u) (t - s) (t + s) := by
    rw [burerAct_apply]
    have hmul : (burerPseudoMomentMatrix M).toMatrix *ᵥ (burerBallVecSingle cᵢ rᵢ).ofLp =
        (liftVec u t s).ofLp :=
      congrArg WithLp.ofLp (burerPseudoMomentMatrix_mulVec_burerBallVecSingle M cᵢ rᵢ)
    rw [hmul, burerP_mulVec_liftVec]
  rw [hact, mem_lorentzConeLast_iff, liftVec_natAdd_one,
    ← sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ t + s), norm_sq_lorentzInit_liftVec,
    norm_smul, Real.norm_of_nonneg zero_le_two]
  nlinarith

/-- For `1 ≤ n`, positive semidefiniteness of `coordLocalizingMatrix M (ballPolySingle cᵢ rᵢ) j`
for all `j : Fin n` suffices for `burerAct n (burerBallVecSingle cᵢ rᵢ) (burerPseudoMomentMatrix M)
∈ lorentzConeLast n` without a separate nonnegativity hypothesis on `M (ballPolySingle cᵢ rᵢ)`. -/
theorem burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast_of_one_le (hn : 1 ≤ n)
    {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ}
    (hloc : ∀ j : Fin n, (coordLocalizingMatrix M (ballPolySingle cᵢ rᵢ) j).PosSemidef) :
    burerAct n (burerBallVecSingle cᵢ rᵢ) (burerPseudoMomentMatrix M) ∈ lorentzConeLast n :=
  burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast
    (map_nonneg_of_posSemidef_coordLocalizingMatrix (hloc ⟨0, hn⟩)) hloc

end PseudoMomentConstraints

/-! ### 3. Culminating Burer cone membership and second-level moment–SOS bridge -/

section HierarchyBridge
variable {m n : ℕ}

/-- **Moment–SOS Derivation of Burer's Cone**: if a pseudomoment functional
`M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ` satisfies
1. `0 ≤ M (σ ^ 2)` for all `σ` in the span of `burerBasisPoly n`,
2. `0 ≤ M (ballPoly c r i)` for all `i : Fin m`,
3. `(coordLocalizingMatrix M (ballPoly c r i) j).PosSemidef` for all `i : Fin m` and `j : Fin n`,
4. `0 ≤ M (ballPoly c r i * ballPoly c r j)` for all `i, j : Fin m`,

then `burerPseudoMomentMatrix M ∈ burerCone c r`. -/
theorem burerPseudoMomentMatrix_mem_burerCone
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hpsd : ∀ σ ∈ Submodule.span ℝ (Set.range (burerBasisPoly n)), 0 ≤ M (σ ^ 2))
    (hg : ∀ i : Fin m, 0 ≤ M (ballPoly c r i))
    (hloc : ∀ (i : Fin m) (j : Fin n), (coordLocalizingMatrix M (ballPoly c r i) j).PosSemidef)
    (hpair : ∀ i j : Fin m, 0 ≤ M (ballPoly c r i * ballPoly c r j)) :
    burerPseudoMomentMatrix M ∈ burerCone c r :=
  mem_burerCone_iff.mpr
    ⟨ProperCone.mem_psdCone_iff.mp (burerPseudoMomentMatrix_mem_psdCone_iff.mpr hpsd),
      inner_burerQ_burerPseudoMomentMatrix M,
      fun i ↦ burerAct_burerPseudoMomentMatrix_mem_lorentzConeLast (hg i) (hloc i),
      fun i j ↦ (burerBallVec_quad_burerPseudoMomentMatrix_nonneg_iff M c r i j).mpr (hpair i j)⟩

/-- Normalized pseudomoment relaxation: under the hypotheses of
`burerPseudoMomentMatrix_mem_burerCone` together with `M 1 = 1`, `burerPseudoMomentMatrix M` lies
in the affine slice of `burerCone c r` with `(n + 2, n + 2)` entry equal to `1`. -/
theorem burerPseudoMomentMatrix_mem_burerCone_and_entry_one
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hpsd : ∀ σ ∈ Submodule.span ℝ (Set.range (burerBasisPoly n)), 0 ≤ M (σ ^ 2))
    (hg : ∀ i : Fin m, 0 ≤ M (ballPoly c r i))
    (hloc : ∀ (i : Fin m) (j : Fin n), (coordLocalizingMatrix M (ballPoly c r i) j).PosSemidef)
    (hpair : ∀ i j : Fin m, 0 ≤ M (ballPoly c r i * ballPoly c r j))
    (hM1 : M 1 = 1) :
    burerPseudoMomentMatrix M ∈ burerCone c r ∧
      (burerPseudoMomentMatrix M).toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1 :=
  ⟨burerPseudoMomentMatrix_mem_burerCone hpsd hg hloc hpair,
    (toMatrix_burerPseudoMomentMatrix_natAdd_one_one M).trans hM1⟩

/-- Specialization of `burerPseudoMomentMatrix_mem_burerCone` to ambient dimensions `1 ≤ n`, where
`0 ≤ M (ballPoly c r i)` is implied by `hloc i ⟨0, hn⟩`. -/
theorem burerPseudoMomentMatrix_mem_burerCone_of_one_le (hn : 1 ≤ n)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hpsd : ∀ σ ∈ Submodule.span ℝ (Set.range (burerBasisPoly n)), 0 ≤ M (σ ^ 2))
    (hloc : ∀ (i : Fin m) (j : Fin n), (coordLocalizingMatrix M (ballPoly c r i) j).PosSemidef)
    (hpair : ∀ i j : Fin m, 0 ≤ M (ballPoly c r i * ballPoly c r j)) :
    burerPseudoMomentMatrix M ∈ burerCone c r :=
  burerPseudoMomentMatrix_mem_burerCone hpsd
    (fun i ↦ map_nonneg_of_posSemidef_coordLocalizingMatrix (hloc i ⟨0, hn⟩)) hloc hpair

/-- Positive semidefiniteness of the order-`1` localizing matrix
`Optimization.SumOfSquares.localizingMatrix 1 g M` implies `0 ≤ M g` and positive semidefiniteness
of `coordLocalizingMatrix M g j` for every coordinate `j : Fin n`. -/
theorem posSemidef_coordLocalizingMatrix_of_localizingMatrix_one
    {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ} {g : MvPolynomial (Fin n) ℝ}
    (hloc : (Optimization.SumOfSquares.localizingMatrix 1 g M).PosSemidef) :
    0 ≤ M g ∧ ∀ j : Fin n, (coordLocalizingMatrix M g j).PosSemidef := by
  have hSOS := Optimization.SumOfSquares.posSemidef_localizingMatrix_iff.mp hloc
  refine ⟨?_, fun j ↦ posSemidef_coordLocalizingMatrix_iff.mpr fun a b ↦ ?_⟩
  · simpa only [mul_one] using hSOS 1 (Optimization.SumOfSquares.isBoundedDegreeSOS_one 1)
  · refine hSOS _ (Optimization.SumOfSquares.isBoundedDegreeSOS_sq ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simp [MvPolynomial.totalDegree_X])

/-- **Second-Level Moment–SOS Hierarchy Bridge**: if `M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ` satisfies
the second-level moment–SOS conditions
- `(Optimization.SumOfSquares.momentMatrix 2 M).PosSemidef`,
- `∀ i, (Optimization.SumOfSquares.localizingMatrix 1 (ballPoly c r i) M).PosSemidef`, and
- `∀ i j, 0 ≤ M (ballPoly c r i * ballPoly c r j)`,

then `burerPseudoMomentMatrix M ∈ burerCone c r`. -/
theorem burerPseudoMomentMatrix_mem_burerCone_of_levelTwo
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hmom : (Optimization.SumOfSquares.momentMatrix 2 M).PosSemidef)
    (hloc : ∀ i : Fin m,
      (Optimization.SumOfSquares.localizingMatrix 1 (ballPoly c r i) M).PosSemidef)
    (hpair : ∀ i j : Fin m, 0 ≤ M (ballPoly c r i * ballPoly c r j)) :
    burerPseudoMomentMatrix M ∈ burerCone c r := by
  have hmom_sos := Optimization.SumOfSquares.posSemidef_momentMatrix_iff.mp hmom
  refine burerPseudoMomentMatrix_mem_burerCone
    (fun σ hσ ↦ hmom_sos (σ ^ 2)
      (Optimization.SumOfSquares.isBoundedDegreeSOS_sq
        (totalDegree_le_two_of_mem_span_burerBasisPoly hσ)))
    (fun i ↦ (posSemidef_coordLocalizingMatrix_of_localizingMatrix_one (hloc i)).1)
    (fun i j ↦ (posSemidef_coordLocalizingMatrix_of_localizingMatrix_one (hloc i)).2 j)
    hpair

/-- Normalized second-level moment–SOS bridge: when `M 1 = 1` in addition to the hypotheses of
`burerPseudoMomentMatrix_mem_burerCone_of_levelTwo`, `burerPseudoMomentMatrix M` belongs to
`burerCone c r` with `(n + 2, n + 2)` entry equal to `1`. -/
theorem burerPseudoMomentMatrix_mem_burerCone_and_entry_one_of_levelTwo
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {M : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ}
    (hmom : (Optimization.SumOfSquares.momentMatrix 2 M).PosSemidef)
    (hloc : ∀ i : Fin m,
      (Optimization.SumOfSquares.localizingMatrix 1 (ballPoly c r i) M).PosSemidef)
    (hpair : ∀ i j : Fin m, 0 ≤ M (ballPoly c r i * ballPoly c r j))
    (hM1 : M 1 = 1) :
    burerPseudoMomentMatrix M ∈ burerCone c r ∧
      (burerPseudoMomentMatrix M).toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1 :=
  ⟨burerPseudoMomentMatrix_mem_burerCone_of_levelTwo hmom hloc hpair,
    (toMatrix_burerPseudoMomentMatrix_natAdd_one_one M).trans hM1⟩

/-- Every feasible point `x ∈ ballConstraintSet c r` induces a point-evaluation functional
`(MvPolynomial.aeval x.ofLp).toLinearMap` satisfying all hypotheses of the second-level moment–SOS
relaxation with `M 1 = 1`. -/
theorem levelTwo_hypotheses_aeval_of_mem_ballConstraintSet
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ballConstraintSet c r) :
    let M := (MvPolynomial.aeval x.ofLp).toLinearMap
    (Optimization.SumOfSquares.momentMatrix 2 M).PosSemidef ∧
      (∀ i : Fin m,
        (Optimization.SumOfSquares.localizingMatrix 1 (ballPoly c r i) M).PosSemidef) ∧
      (∀ i j : Fin m, 0 ≤ M (ballPoly c r i * ballPoly c r j)) ∧
      M 1 = 1 := by
  have hr : ∀ i : Fin m, 0 ≤ r i := radius_nonneg_of_nonempty ⟨x, hx⟩
  have hnonneg : ∀ i : Fin m, 0 ≤ MvPolynomial.aeval x.ofLp (ballPoly c r i) :=
    (aeval_ballPoly_nonneg_iff_mem_ballConstraintSet hr x).mpr hx
  refine ⟨Optimization.SumOfSquares.posSemidef_momentMatrix_eval 2 x.ofLp, fun i ↦ ?_,
    fun i j ↦ ?_, by simp⟩
  · refine Optimization.SumOfSquares.posSemidef_localizingMatrix_eval_of_nonneg 1 ?_
    simpa only [MvPolynomial.aeval_eq_eval] using hnonneg i
  · simpa only [AlgHom.toLinearMap_apply, map_mul] using mul_nonneg (hnonneg i) (hnonneg j)

end HierarchyBridge

end Papers.arxiv_2407_14992
