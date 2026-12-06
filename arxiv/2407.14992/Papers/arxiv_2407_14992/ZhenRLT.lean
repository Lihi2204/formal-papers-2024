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

public import Papers.arxiv_2407_14992.Defs

import PaperLib.Optimization.Conic.RankOneGenerated

/-!
# Domination of Zhen et al. RLT Inequalities by Burer's Lifted Relaxation

This module formalizes Section 3.4 of `arXiv:2407.14992v1`, proving that the matrix `2`-norm
reformulation-linearization technique (RLT) linear matrix inequalities proposed by Zhen et al. are
redundant for Burer's lifted convex relaxation of ball-constrained quadratic programming.

Specifically, for any ball constraints $\lVert x - c^i \rVert_2 \le r_i$ and
$\lVert x - c^j \rVert_2 \le r_j$, the lifted contraction block matrix
$$\mathcal{Z}_{i, j}(X, x) =
  \begin{bmatrix} r_i^2 I_n & X - x(c^j)^\top - c^i x^\top + c^i(c^j)^\top \\
  X - c^j x^\top - x(c^i)^\top + c^j(c^i)^\top & r_j^2 I_n \end{bmatrix}$$
satisfies $\mathcal{Z}_{i, j}(\pi_X(Z), \pi_x(Z)) \succeq 0$ whenever $Z \in \mathcal{C}_{\{i, j\}}$
and $Z_{n+2, n+2} = 1$.

## Main declarations

- `Papers.arxiv_2407_14992.l2_opNorm_zhenBlock_outerSelf`,
  `Papers.arxiv_2407_14992.l2_opNorm_zhenBlock_outerSelf_le`,
  `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_iff_l2_opNorm_le`.
- `Papers.arxiv_2407_14992.posSemidef_projX_sub_outerSelf_projx`,
  `Papers.arxiv_2407_14992.entry_natAdd_zero_one_eq_trace_projX`,
  `Papers.arxiv_2407_14992.projtx`, `Papers.arxiv_2407_14992.zhenDelta`,
  `Papers.arxiv_2407_14992.zhenBeta`, `Papers.arxiv_2407_14992.zhenXi`,
  `Papers.arxiv_2407_14992.burerAct_eq_liftVec_zhen`,
  `Papers.arxiv_2407_14992.zhenDelta_nonneg`, `Papers.arxiv_2407_14992.zhenBeta_nonneg`.
- `Papers.arxiv_2407_14992.trace_zhenBlock_self_le_sq`,
  `Papers.arxiv_2407_14992.posSemidef_zhenBlock_self`,
  `Papers.arxiv_2407_14992.posSemidef_sq_smul_one_sub_zhenBlock_self`,
  `Papers.arxiv_2407_14992.posSemidef_fromBlocks_zhenBlock`.
- `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_of_mem_burerConeTwo`,
  `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_of_mem_burerPairCone`,
  `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_of_mem_burerCone`,
  `Papers.arxiv_2407_14992.l2_opNorm_zhenBlock_proj_le_of_mem_burerCone`.

## Source correspondence

Formalizes Section 3.4 of `main2.4.tex` (`arXiv:2407.14992v1`):
- Eq. (11) (`main2.4.tex:475-483`): `Papers.arxiv_2407_14992.l2_opNorm_zhenBlock_outerSelf`,
  `Papers.arxiv_2407_14992.l2_opNorm_zhenBlock_outerSelf_le`,
  `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_iff_l2_opNorm_le`,
  `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_outerSelf_of_mem_ballConstraintSet`.
- Eq. (12) (`main2.4.tex:566-568`): `Papers.arxiv_2407_14992.posSemidef_projX_sub_outerSelf_projx`,
  `Papers.arxiv_2407_14992.entry_natAdd_zero_one_eq_trace_projX`,
  `Papers.arxiv_2407_14992.zhenDelta`, `Papers.arxiv_2407_14992.zhenBeta`,
  `Papers.arxiv_2407_14992.zhenXi`, `Papers.arxiv_2407_14992.burerAct_eq_liftVec_zhen`,
  `Papers.arxiv_2407_14992.mem_lorentzConeLast_burerAct_iff_norm_sq_le`,
  `Papers.arxiv_2407_14992.zhenDelta_nonneg`, `Papers.arxiv_2407_14992.zhenBeta_nonneg`,
  `Papers.arxiv_2407_14992.zhenDelta_eq_sq_sub_trace_zhenBlock_self`,
  `Papers.arxiv_2407_14992.trace_zhenBlock_self_le_sq`,
  `Papers.arxiv_2407_14992.trace_zhenBlock_self_outerSelf`.
- Eq. (13) (`main2.4.tex:573-575`): `Papers.arxiv_2407_14992.posSemidef_zhenBlock_self`,
  `Papers.arxiv_2407_14992.posSemidef_sq_smul_one_sub_zhenBlock_self`.
- Eq. (14) (`main2.4.tex:590-594`):
  `Papers.arxiv_2407_14992.posSemidef_fromBlocks_zhenBlock_outerSelf`,
  `Papers.arxiv_2407_14992.posSemidef_fromBlocks_sub_outerSelf`,
  `Papers.arxiv_2407_14992.posSemidef_fromBlocks_zhenBlock`.
- Theorem 6 (`main2.4.tex:487-492`):
  `Papers.arxiv_2407_14992.posSemidef_zhenFromBlocks_of_mem_burerSingleCone`,
  `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_of_mem_burerConeTwo`,
  `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_of_mem_burerExactConeTwo`,
  `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_of_mem_burerPairCone`,
  `Papers.arxiv_2407_14992.posSemidef_zhenMatrix_of_mem_burerCone`,
  `Papers.arxiv_2407_14992.l2_opNorm_zhenBlock_proj_le_of_mem_burerPairCone`,
  `Papers.arxiv_2407_14992.l2_opNorm_zhenBlock_proj_le_of_mem_burerPairCone_of_nonempty`,
  `Papers.arxiv_2407_14992.l2_opNorm_zhenBlock_proj_le_of_mem_burerCone`,
  `Papers.arxiv_2407_14992.exists_strict_shor_mem_burerCone_zhenMatrix_posSemidef`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2407_14992

/-! ### 1. Rank-one operator norm origin and contraction block LMI equivalence -/

section OperatorNormSingle
variable {n : ℕ}

/-- On a rank-one lifted pair `(outerSelf x, x)`, the Euclidean operator norm of
`zhenBlock cᵢ cⱼ (outerSelf x) x` equals `‖x - cᵢ‖ * ‖x - cⱼ‖`. -/
theorem l2_opNorm_zhenBlock_outerSelf (cᵢ cⱼ x : EuclideanSpace ℝ (Fin n)) :
    ‖zhenBlock cᵢ cⱼ (Matrix.SymmFrobenius.outerSelf x) x‖ = ‖x - cᵢ‖ * ‖x - cⱼ‖ := by
  rw [zhenBlock_outerSelf, Matrix.l2_opNorm_vecMulVec]

end OperatorNormSingle

section OperatorNormIndexed
variable {m n : ℕ}

/-- If `‖x - c i‖ ≤ r i` and `‖x - c j‖ ≤ r j`, then the Euclidean operator norm of
`zhenBlock (c i) (c j) (outerSelf x) x` is at most `r i * r j`. -/
theorem l2_opNorm_zhenBlock_outerSelf_le {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {i j : Fin m} {x : EuclideanSpace ℝ (Fin n)} (hi : ‖x - c i‖ ≤ r i) (hj : ‖x - c j‖ ≤ r j) :
    ‖zhenBlock (c i) (c j) (Matrix.SymmFrobenius.outerSelf x) x‖ ≤ r i * r j := by
  rw [l2_opNorm_zhenBlock_outerSelf]
  exact mul_le_mul hi hj (norm_nonneg _) ((norm_nonneg _).trans hi)

/-- For nonnegative radii `0 ≤ r i` and `0 ≤ r j`, `zhenMatrix c r i j X x` is positive
semidefinite if and only if `‖zhenBlock (c i) (c j) X x‖ ≤ r i * r j` in the Euclidean operator
norm. -/
theorem posSemidef_zhenMatrix_iff_l2_opNorm_le {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {r : Fin m → ℝ} {i j : Fin m} (hri : 0 ≤ r i) (hrj : 0 ≤ r j)
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (zhenMatrix c r i j X x).PosSemidef ↔ ‖zhenBlock (c i) (c j) X x‖ ≤ r i * r j := by
  rw [zhenMatrix_def]
  exact Matrix.posSemidef_fromBlocks_sq_smul_one_iff_l2_opNorm_le hri hrj
    (zhenBlock (c i) (c j) X x)

/-- Every feasible point `x ∈ ballConstraintSet c r` satisfies Zhen's lifted LMI
`(zhenMatrix c r i j (outerSelf x) x).PosSemidef` for all `i, j : Fin m`. -/
theorem posSemidef_zhenMatrix_outerSelf_of_mem_ballConstraintSet
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ballConstraintSet c r) (i j : Fin m) :
    (zhenMatrix c r i j (Matrix.SymmFrobenius.outerSelf x) x).PosSemidef := by
  have hS : (ballConstraintSet c r).Nonempty := ⟨x, hx⟩
  rw [posSemidef_zhenMatrix_iff_l2_opNorm_le (radius_nonneg_of_nonempty hS i)
    (radius_nonneg_of_nonempty hS j)]
  exact l2_opNorm_zhenBlock_outerSelf_le (mem_ballConstraintSet_iff.mp hx i)
    (mem_ballConstraintSet_iff.mp hx j)

end OperatorNormIndexed

/-! ### 2. Shor Schur complement, trace identity, and SOC-RLT decomposition -/

section SOCRLTDecomp
variable {n : ℕ}

/-- **Shor Schur complement**: if `Z ∈ ProperCone.psdCone (Fin (n + 2))` satisfies
`Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, then
`(projX Z).toMatrix - (outerSelf (projx Z)).toMatrix` is positive semidefinite. -/
theorem posSemidef_projX_sub_outerSelf_projx {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z ∈ ProperCone.psdCone (Fin (n + 2)))
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    ((projX Z).toMatrix - (Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix).PosSemidef := by
  have hHerm :
      ((projX Z).toMatrix - (Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix).IsHermitian :=
    (projX Z).isHermitian_toMatrix.sub
      (Matrix.SymmFrobenius.outerSelf (projx Z)).isHermitian_toMatrix
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let α : ℝ := -(v ⬝ᵥ (projx Z).ofLp)
  let u : Fin (n + 2) → ℝ := (liftVec (WithLp.toLp 2 v) 0 α).ofLp
  have hu := (ProperCone.mem_psdCone_iff.mp hZ).dotProduct_mulVec_nonneg u
  have hZu_head : ∀ k : Fin n,
      (Z.toMatrix *ᵥ u) (Fin.castAdd 2 k) = ((projX Z).toMatrix *ᵥ v) k + projx Z k * α := by
    intro k
    simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_two, Fin.isValue,
      liftVec_castAdd, liftVec_natAdd_zero, liftVec_natAdd_one, mul_zero, ← toMatrix_projX_apply,
      ← projx_apply]
    ring
  have hZu_last : (Z.toMatrix *ᵥ u) (Fin.natAdd n 1) = v ⬝ᵥ (projx Z).ofLp + α := by
    simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_two, Fin.isValue,
      liftVec_castAdd, liftVec_natAdd_zero, liftVec_natAdd_one, mul_zero, hZ1, one_mul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Z.toMatrix_apply_comm (Fin.natAdd n 1) (Fin.castAdd 2 l), projx_apply, mul_comm]
  have hlhs : star u ⬝ᵥ (Z.toMatrix *ᵥ u) =
      v ⬝ᵥ ((projX Z).toMatrix *ᵥ v) - (v ⬝ᵥ (projx Z).ofLp) ^ 2 := by
    rw [star_trivial, dotProduct, Fin.sum_univ_add, Fin.sum_univ_two]
    simp only [Fin.isValue, u, liftVec_castAdd, liftVec_natAdd_zero, zero_mul, zero_add,
      liftVec_natAdd_one, hZu_head, hZu_last, mul_add, Finset.sum_add_distrib]
    have hvp : ∑ k : Fin n, v k * (projx Z k * α) = (v ⬝ᵥ (projx Z).ofLp) * α := by
      rw [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hvX : ∑ k : Fin n, v k * ((projX Z).toMatrix *ᵥ v) k =
        v ⬝ᵥ ((projX Z).toMatrix *ᵥ v) := rfl
    rw [hvX, hvp]; dsimp [α]; ring
  have hrhs : star v ⬝ᵥ (((projX Z).toMatrix -
        (Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix) *ᵥ v) =
      v ⬝ᵥ ((projX Z).toMatrix *ᵥ v) - (v ⬝ᵥ (projx Z).ofLp) ^ 2 := by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
      Matrix.SymmFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
      dotProduct_smul, smul_eq_mul, dotProduct_comm (projx Z).ofLp v, sq]
  rwa [hlhs, ← hrhs] at hu

/-- Whenever `0 ≤ inner ℝ (burerQ n) Z`, the trace `(projX Z).toMatrix.trace` is at most
`Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1)`. -/
theorem trace_projX_le_entry_natAdd_zero_one {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hQ : 0 ≤ inner ℝ (burerQ n) Z) :
    (projX Z).toMatrix.trace ≤ Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1) := by
  have htr : (projX Z).toMatrix.trace =
      ∑ k : Fin n, Z.toMatrix (Fin.castAdd 2 k) (Fin.castAdd 2 k) := by simp [Matrix.trace]
  rw [inner_burerQ_eq, ← htr] at hQ; linarith

/-- Whenever `inner ℝ (burerQ n) Z = 0`, the `(n + 1, n + 2)` entry
`Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1)` equals `(projX Z).toMatrix.trace`. -/
theorem entry_natAdd_zero_one_eq_trace_projX {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hQ : inner ℝ (burerQ n) Z = 0) :
    Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1) = (projX Z).toMatrix.trace := by
  have htr : (projX Z).toMatrix.trace =
      ∑ k : Fin n, Z.toMatrix (Fin.castAdd 2 k) (Fin.castAdd 2 k) := by simp [Matrix.trace]
  rw [inner_burerQ_eq, ← htr] at hQ; linarith

/-- Linear vector projection extracting column `Fin.natAdd n 0` ($Z_{t, x}$) on rows
`Fin.castAdd 2 k`. -/
@[nolint defsWithUnderscore]
def projtx : Matrix.SymmFrobenius (Fin (n + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun Z := WithLp.toLp 2 fun k ↦ Z.toMatrix (Fin.castAdd 2 k) (Fin.natAdd n 0)
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

lemma projtx_def (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    projtx Z = WithLp.toLp 2 fun k ↦ Z.toMatrix (Fin.castAdd 2 k) (Fin.natAdd n 0) := by rfl

@[simp, grind =] lemma projtx_apply (Z : Matrix.SymmFrobenius (Fin (n + 2))) (k : Fin n) :
    projtx Z k = Z.toMatrix (Fin.castAdd 2 k) (Fin.natAdd n 0) := by rfl

/-- Scalar $\delta_i = 2 \langle \pi_x(Z), c_i \rangle - Z_{n+1, n+2} + r_i^2 -
\lVert c_i \rVert_2^2$ appearing in the SOC-RLT decomposition of $P Z d^i$. -/
@[nolint defsWithUnderscore]
noncomputable def zhenDelta (cᵢ : EuclideanSpace ℝ (Fin n)) (rᵢ : ℝ)
    (Z : Matrix.SymmFrobenius (Fin (n + 2))) : ℝ :=
  2 * inner ℝ (projx Z) cᵢ - Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1) + rᵢ ^ 2 - ‖cᵢ‖ ^ 2

lemma zhenDelta_def (cᵢ : EuclideanSpace ℝ (Fin n)) (rᵢ : ℝ)
    (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    zhenDelta cᵢ rᵢ Z =
      2 * inner ℝ (projx Z) cᵢ - Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1) +
        rᵢ ^ 2 - ‖cᵢ‖ ^ 2 := by rfl

/-- Scalar $\beta_i = 2 \langle Z_{t, x}, c_i \rangle - Z_{n+1, n+1} + Z_{n+1, n+2} (r_i^2 -
\lVert c_i \rVert_2^2)$ appearing in the SOC-RLT decomposition of $P Z d^i$. -/
@[nolint defsWithUnderscore]
noncomputable def zhenBeta (cᵢ : EuclideanSpace ℝ (Fin n)) (rᵢ : ℝ)
    (Z : Matrix.SymmFrobenius (Fin (n + 2))) : ℝ :=
  2 * inner ℝ (projtx Z) cᵢ - Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 0) +
    Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1) * (rᵢ ^ 2 - ‖cᵢ‖ ^ 2)

lemma zhenBeta_def (cᵢ : EuclideanSpace ℝ (Fin n)) (rᵢ : ℝ)
    (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    zhenBeta cᵢ rᵢ Z =
      2 * inner ℝ (projtx Z) cᵢ - Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 0) +
        Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1) * (rᵢ ^ 2 - ‖cᵢ‖ ^ 2) := by rfl

/-- Spatial vector $\xi^i = 4 \pi_X(Z) c_i - 4 \pi_x(Z) \pi_x(Z)^\top c_i - 2 Z_{t, x} +
2 Z_{n+1, n+2} \pi_x(Z)$ appearing in the SOC-RLT decomposition of $P Z d^i$. -/
@[nolint defsWithUnderscore]
noncomputable def zhenXi (cᵢ : EuclideanSpace ℝ (Fin n))
    (Z : Matrix.SymmFrobenius (Fin (n + 2))) : EuclideanSpace ℝ (Fin n) :=
  (4 : ℝ) • WithLp.toLp 2 ((projX Z).toMatrix *ᵥ cᵢ.ofLp) -
    (4 : ℝ) • WithLp.toLp 2 ((Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix *ᵥ cᵢ.ofLp) -
    (2 : ℝ) • projtx Z + (2 * Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1)) • projx Z

lemma zhenXi_def (cᵢ : EuclideanSpace ℝ (Fin n)) (Z : Matrix.SymmFrobenius (Fin (n + 2))) :
    zhenXi cᵢ Z =
      (4 : ℝ) • WithLp.toLp 2 ((projX Z).toMatrix *ᵥ cᵢ.ofLp) -
        (4 : ℝ) • WithLp.toLp 2 ((Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix *ᵥ cᵢ.ofLp) -
        (2 : ℝ) • projtx Z + (2 * Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1)) • projx Z := by
  rfl

@[simp, grind =] lemma zhenXi_apply (cᵢ : EuclideanSpace ℝ (Fin n))
    (Z : Matrix.SymmFrobenius (Fin (n + 2))) (k : Fin n) :
    zhenXi cᵢ Z k =
      4 * ((projX Z).toMatrix *ᵥ cᵢ.ofLp) k -
        4 * inner ℝ (projx Z) cᵢ * projx Z k -
        2 * projtx Z k + 2 * Z.toMatrix (Fin.natAdd n 0) (Fin.natAdd n 1) * projx Z k := by
  have houter : ((Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix *ᵥ cᵢ.ofLp) k =
      inner ℝ (projx Z) cᵢ * projx Z k := by
    simp only [Matrix.mulVec, dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [zhenXi_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, houter]
  ring

/-- Coordinate decomposition $P Z d^i = (\xi^i + 2 \delta_i \pi_x(Z), \beta_i - \delta_i,
\beta_i + \delta_i)$ whenever $Z_{n+2, n+2} = 1$. -/
theorem burerAct_eq_liftVec_zhen (cᵢ : EuclideanSpace ℝ (Fin n)) (rᵢ : ℝ)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    burerAct n (burerBallVecSingle cᵢ rᵢ) Z =
      liftVec (zhenXi cᵢ Z + (2 * zhenDelta cᵢ rᵢ Z) • projx Z)
        (zhenBeta cᵢ rᵢ Z - zhenDelta cᵢ rᵢ Z)
        (zhenBeta cᵢ rᵢ Z + zhenDelta cᵢ rᵢ Z) := by
  let w : EuclideanSpace ℝ (Fin (n + 2)) :=
    WithLp.toLp 2 (Z.toMatrix *ᵥ (burerBallVecSingle cᵢ rᵢ).ofLp)
  have hhead : (2 : ℝ) • liftHead w = zhenXi cᵢ Z + (2 * zhenDelta cᵢ rᵢ Z) • projx Z := by
    ext k
    simp only [w, burerBallVecSingle_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      liftHead_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_two, Fin.isValue,
      liftVec_castAdd, liftVec_natAdd_zero, liftVec_natAdd_one, zhenXi_apply, zhenDelta_def,
      ← toMatrix_projX_apply, ← projtx_apply, ← projx_apply]
    have hsum : ∑ l : Fin n, (projX Z).toMatrix k l * (2 * cᵢ l) =
        2 * ∑ l : Fin n, (projX Z).toMatrix k l * cᵢ l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring
  have hquad : liftQuad w = zhenBeta cᵢ rᵢ Z := by
    simp only [w, burerBallVecSingle_def, liftQuad_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_add, Fin.sum_univ_two, Fin.isValue, liftVec_castAdd, PiLp.smul_apply,
      smul_eq_mul, liftVec_natAdd_zero, liftVec_natAdd_one, zhenBeta_def, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    have hsum : ∑ l : Fin n, Z.toMatrix (Fin.natAdd n 0) (Fin.castAdd 2 l) * (2 * cᵢ l) =
        2 * ∑ l : Fin n, cᵢ l * projtx Z l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Z.toMatrix_apply_comm (Fin.natAdd n 0) (Fin.castAdd 2 l), projtx_apply]; ring
    rw [hsum]; ring
  have hhomog : liftHomog w = zhenDelta cᵢ rᵢ Z := by
    simp only [w, burerBallVecSingle_def, liftHomog_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_add, Fin.sum_univ_two, Fin.isValue, liftVec_castAdd, PiLp.smul_apply,
      smul_eq_mul, liftVec_natAdd_zero, liftVec_natAdd_one, hZ1, zhenDelta_def, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    have hsum : ∑ l : Fin n, Z.toMatrix (Fin.natAdd n 1) (Fin.castAdd 2 l) * (2 * cᵢ l) =
        2 * ∑ l : Fin n, cᵢ l * projx Z l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Z.toMatrix_apply_comm (Fin.natAdd n 1) (Fin.castAdd 2 l), projx_apply]; ring
    rw [hsum, Z.toMatrix_apply_comm (Fin.natAdd n 1) (Fin.natAdd n 0)]; ring
  rw [burerAct_apply]
  exact (burerP_mulVec_eq w).trans (by rw [hhead, hquad, hhomog])

/-- When $Z_{n+2, n+2} = 1$, membership $P Z d^i \in \mathbb{L}^{n+2}$ is equivalent to
$\beta_i + \delta_i \ge 0$ together with
$\lVert \xi^i + 2 \delta_i \pi_x(Z) \rVert_2^2 \le 4 \beta_i \delta_i$. -/
theorem mem_lorentzConeLast_burerAct_iff_norm_sq_le {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    burerAct n (burerBallVecSingle cᵢ rᵢ) Z ∈ lorentzConeLast n ↔
      0 ≤ zhenBeta cᵢ rᵢ Z + zhenDelta cᵢ rᵢ Z ∧
        ‖zhenXi cᵢ Z + (2 * zhenDelta cᵢ rᵢ Z) • projx Z‖ ^ 2 ≤
          4 * zhenBeta cᵢ rᵢ Z * zhenDelta cᵢ rᵢ Z := by
  rw [burerAct_eq_liftVec_zhen cᵢ rᵢ hZ1, mem_lorentzConeLast_iff, liftVec_natAdd_one]
  refine ⟨fun h ↦ ?_, fun ⟨hsum, hsq⟩ ↦ ?_⟩
  · have hsum : 0 ≤ zhenBeta cᵢ rᵢ Z + zhenDelta cᵢ rᵢ Z := (norm_nonneg _).trans h
    have hsq := (sq_le_sq₀ (norm_nonneg _) hsum).mpr h
    rw [norm_sq_lorentzInit_liftVec] at hsq
    exact ⟨hsum, by nlinarith⟩
  · refine (sq_le_sq₀ (norm_nonneg _) hsum).mp ?_
    rw [norm_sq_lorentzInit_liftVec]
    nlinarith

/-- Under $P Z d^i \in \mathbb{L}^{n+2}$ and $Z_{n+2, n+2} = 1$, the squared norm bound
$\lVert \xi^i + 2 \delta_i \pi_x(Z) \rVert_2^2 \le 4 \beta_i \delta_i$ holds. -/
theorem norm_sq_zhenXi_add_le {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hl : burerAct n (burerBallVecSingle cᵢ rᵢ) Z ∈ lorentzConeLast n)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    ‖zhenXi cᵢ Z + (2 * zhenDelta cᵢ rᵢ Z) • projx Z‖ ^ 2 ≤
      4 * zhenBeta cᵢ rᵢ Z * zhenDelta cᵢ rᵢ Z :=
  ((mem_lorentzConeLast_burerAct_iff_norm_sq_le hZ1).mp hl).2

/-- Under $P Z d^i \in \mathbb{L}^{n+2}$ and $Z_{n+2, n+2} = 1$, the scalar $\delta_i$ is
nonnegative. -/
theorem zhenDelta_nonneg {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hl : burerAct n (burerBallVecSingle cᵢ rᵢ) Z ∈ lorentzConeLast n)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    0 ≤ zhenDelta cᵢ rᵢ Z := by
  obtain ⟨hsum, hsq⟩ := (mem_lorentzConeLast_burerAct_iff_norm_sq_le hZ1).mp hl
  have hprod : 0 ≤ 4 * zhenBeta cᵢ rᵢ Z * zhenDelta cᵢ rᵢ Z := (sq_nonneg _).trans hsq
  by_contra hneg; push Not at hneg
  have hpos : 0 < zhenBeta cᵢ rᵢ Z := by linarith
  nlinarith

/-- Under $P Z d^i \in \mathbb{L}^{n+2}$ and $Z_{n+2, n+2} = 1$, the scalar $\beta_i$ is
nonnegative. -/
theorem zhenBeta_nonneg {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hl : burerAct n (burerBallVecSingle cᵢ rᵢ) Z ∈ lorentzConeLast n)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    0 ≤ zhenBeta cᵢ rᵢ Z := by
  obtain ⟨hsum, hsq⟩ := (mem_lorentzConeLast_burerAct_iff_norm_sq_le hZ1).mp hl
  have hprod : 0 ≤ 4 * zhenBeta cᵢ rᵢ Z * zhenDelta cᵢ rᵢ Z := (sq_nonneg _).trans hsq
  by_contra hneg; push Not at hneg
  have hpos : 0 < zhenDelta cᵢ rᵢ Z := by linarith
  nlinarith

/-- When $\langle Q, Z \rangle = 0$, $\delta_i$ equals
$r_i^2 - \mathrm{tr}(\mathrm{zhenBlock}(c_i, c_i, \pi_X(Z), \pi_x(Z)))$. -/
theorem zhenDelta_eq_sq_sub_trace_zhenBlock_self (cᵢ : EuclideanSpace ℝ (Fin n)) (rᵢ : ℝ)
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hQ : inner ℝ (burerQ n) Z = 0) :
    zhenDelta cᵢ rᵢ Z = rᵢ ^ 2 - (zhenBlock cᵢ cᵢ (projX Z) (projx Z)).trace := by
  rw [zhenDelta_def, entry_natAdd_zero_one_eq_trace_projX hQ, trace_zhenBlock_self]
  ring

/-- When $\langle Q, Z \rangle = 0$, nonnegativity $0 \le \delta_i$ is equivalent to the trace
bound $\mathrm{tr}(\mathrm{zhenBlock}(c_i, c_i, \pi_X(Z), \pi_x(Z))) \le r_i^2$. -/
theorem zhenDelta_nonneg_iff_trace_zhenBlock_self_le_sq {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hQ : inner ℝ (burerQ n) Z = 0) :
    0 ≤ zhenDelta cᵢ rᵢ Z ↔ (zhenBlock cᵢ cᵢ (projX Z) (projx Z)).trace ≤ rᵢ ^ 2 := by
  rw [zhenDelta_eq_sq_sub_trace_zhenBlock_self cᵢ rᵢ hQ, sub_nonneg]

/-- Implied scalar trace inequality: for any `Z ∈ burerSingleCone (burerBallVecSingle cᵢ rᵢ)` with
`Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, the diagonal Zhen block has trace at most
`rᵢ ^ 2`. -/
theorem trace_zhenBlock_self_le_sq {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z ∈ burerSingleCone (burerBallVecSingle cᵢ rᵢ))
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (zhenBlock cᵢ cᵢ (projX Z) (projx Z)).trace ≤ rᵢ ^ 2 := by
  obtain ⟨-, hQ, hl⟩ := mem_burerSingleCone_iff.mp hZ
  have htr := trace_projX_le_entry_natAdd_zero_one hQ
  have hδ := zhenDelta_nonneg hl hZ1
  rw [zhenDelta_def] at hδ; rw [trace_zhenBlock_self]; linarith

/-- On a rank-one lifted pair `(outerSelf x, x)`, the trace of `zhenBlock cᵢ cᵢ (outerSelf x) x`
equals `‖x - cᵢ‖ ^ 2`. -/
theorem trace_zhenBlock_self_outerSelf (cᵢ x : EuclideanSpace ℝ (Fin n)) :
    (zhenBlock cᵢ cᵢ (Matrix.SymmFrobenius.outerSelf x) x).trace = ‖x - cᵢ‖ ^ 2 := by
  have htr : (Matrix.SymmFrobenius.outerSelf x).toMatrix.trace = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [trace_zhenBlock_self, htr, norm_sub_sq_real]

/-- Whenever `X.toMatrix - (outerSelf x).toMatrix` is positive semidefinite, the diagonal Zhen
block `zhenBlock cᵢ cᵢ X x` is positive semidefinite. -/
theorem posSemidef_zhenBlock_self (cᵢ : EuclideanSpace ℝ (Fin n))
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix).PosSemidef) :
    (zhenBlock cᵢ cᵢ X x).PosSemidef := by
  rw [zhenBlock_self_eq, ← Matrix.SymmFrobenius.toMatrix_outerSelf,
    ← Matrix.SymmFrobenius.toMatrix_outerSelf]
  exact hX.add (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf (x - cᵢ))

/-- Implied diagonal block LMI: for any `Z ∈ burerSingleCone (burerBallVecSingle cᵢ rᵢ)` with
`Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, the difference
`rᵢ ^ 2 • 1 - zhenBlock cᵢ cᵢ (projX Z) (projx Z)` is positive semidefinite. -/
theorem posSemidef_sq_smul_one_sub_zhenBlock_self {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z ∈ burerSingleCone (burerBallVecSingle cᵢ rᵢ))
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (rᵢ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) -
      zhenBlock cᵢ cᵢ (projX Z) (projx Z)).PosSemidef := by
  let B : Matrix (Fin n) (Fin n) ℝ := zhenBlock cᵢ cᵢ (projX Z) (projx Z)
  have hZ_psd : Z ∈ ProperCone.psdCone (Fin (n + 2)) :=
    ProperCone.mem_psdCone_iff.mpr (mem_burerSingleCone_iff.mp hZ).1
  have hB : B.PosSemidef :=
    posSemidef_zhenBlock_self cᵢ (posSemidef_projX_sub_outerSelf_projx hZ_psd hZ1)
  have hscalar : ((rᵢ ^ 2 - B.trace) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sub_nonneg.mpr (trace_zhenBlock_self_le_sq hZ hZ1))
  have heq : (rᵢ ^ 2 - B.trace) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      (B.trace • (1 : Matrix (Fin n) (Fin n) ℝ) - B) =
      rᵢ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - B := by module
  rw [← heq]; exact hscalar.add hB.sub_posSemidef_trace_smul_one

end SOCRLTDecomp

/-! ### 3. Block PSD inequality and domination of Zhen et al. RLT inequalities -/

section ZhenDominationSingle
variable {n : ℕ}

/-- On a rank-one lifted pair `(outerSelf x, x)`, the `2 × 2` block matrix of `zhenBlock`s equals
the outer product of `(x - cᵢ, x - cⱼ)` with itself and is positive semidefinite. -/
theorem posSemidef_fromBlocks_zhenBlock_outerSelf (cᵢ cⱼ x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.fromBlocks (zhenBlock cᵢ cᵢ (Matrix.SymmFrobenius.outerSelf x) x)
      (zhenBlock cᵢ cⱼ (Matrix.SymmFrobenius.outerSelf x) x)
      (zhenBlock cⱼ cᵢ (Matrix.SymmFrobenius.outerSelf x) x)
      (zhenBlock cⱼ cⱼ (Matrix.SymmFrobenius.outerSelf x) x)).PosSemidef := by
  let u : Fin n ⊕ Fin n → ℝ := Sum.elim (x - cᵢ).ofLp (x - cⱼ).ofLp
  have heq : Matrix.fromBlocks (zhenBlock cᵢ cᵢ (Matrix.SymmFrobenius.outerSelf x) x)
      (zhenBlock cᵢ cⱼ (Matrix.SymmFrobenius.outerSelf x) x)
      (zhenBlock cⱼ cᵢ (Matrix.SymmFrobenius.outerSelf x) x)
      (zhenBlock cⱼ cⱼ (Matrix.SymmFrobenius.outerSelf x) x) = Matrix.vecMulVec u (star u) := by
    ext (k | k) (l | l) <;> simp [u, zhenBlock_outerSelf, Matrix.vecMulVec_apply]
  rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star u

/-- Whenever `X.toMatrix - (outerSelf x).toMatrix` is positive semidefinite, the `2 × 2` repeated
block matrix with all four blocks equal to `X.toMatrix - (outerSelf x).toMatrix` is positive
semidefinite. -/
theorem posSemidef_fromBlocks_sub_outerSelf {X : Matrix.SymmFrobenius (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hX : (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix).PosSemidef) :
    (Matrix.fromBlocks (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix)
      (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix)
      (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix)
      (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix)).PosSemidef := by
  let D : Matrix (Fin n) (Fin n) ℝ := X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix
  have heq : Matrix.fromBlocks D D D D = D.submatrix (Sum.elim id id) (Sum.elim id id) := by
    ext (k | k) (l | l) <;> rfl
  rw [heq]; exact hX.submatrix (Sum.elim id id)

/-- Implied `2n × 2n` block PSD inequality: whenever `X.toMatrix - (outerSelf x).toMatrix` is
positive semidefinite, the `2 × 2` block matrix of `zhenBlock`s at `(cᵢ, cⱼ)` is positive
semidefinite. -/
theorem posSemidef_fromBlocks_zhenBlock (cᵢ cⱼ : EuclideanSpace ℝ (Fin n))
    {X : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hX : (X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix).PosSemidef) :
    (Matrix.fromBlocks (zhenBlock cᵢ cᵢ X x) (zhenBlock cᵢ cⱼ X x)
      (zhenBlock cⱼ cᵢ X x) (zhenBlock cⱼ cⱼ X x)).PosSemidef := by
  let D : Matrix (Fin n) (Fin n) ℝ := X.toMatrix - (Matrix.SymmFrobenius.outerSelf x).toMatrix
  let X₀ : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.outerSelf x
  have heq : Matrix.fromBlocks (zhenBlock cᵢ cᵢ X x) (zhenBlock cᵢ cⱼ X x)
      (zhenBlock cⱼ cᵢ X x) (zhenBlock cⱼ cⱼ X x) =
      Matrix.fromBlocks (zhenBlock cᵢ cᵢ X₀ x) (zhenBlock cᵢ cⱼ X₀ x)
        (zhenBlock cⱼ cᵢ X₀ x) (zhenBlock cⱼ cⱼ X₀ x) + Matrix.fromBlocks D D D D := by
    ext (k | k) (l | l) <;>
      { simp only [D, X₀, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.sub_apply, zhenBlock_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
        ring }
  rw [heq]
  exact (posSemidef_fromBlocks_zhenBlock_outerSelf cᵢ cⱼ x).add
    (posSemidef_fromBlocks_sub_outerSelf hX)

private lemma posSemidef_fromBlocks_diag {A D : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  have hHerm : (Matrix.fromBlocks A 0 0 D).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.isHermitian.eq, hD.isHermitian.eq,
      Matrix.conjTranspose_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
  rw [star_trivial, ← Sum.elim_comp_inl_inr w, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  exact add_nonneg
    (by simpa only [star_trivial, dotProduct] using hA.dotProduct_mulVec_nonneg (w ∘ Sum.inl))
    (by simpa only [star_trivial, dotProduct] using hD.dotProduct_mulVec_nonneg (w ∘ Sum.inr))

/-- Two-single-cone domination of Zhen's RLT block matrix: if `Z` belongs to both
`burerSingleCone (burerBallVecSingle cᵢ rᵢ)` and `burerSingleCone (burerBallVecSingle cⱼ rⱼ)` with
`Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, then the `2n × 2n` Zhen block matrix for
`(cᵢ, rᵢ)` and `(cⱼ, rⱼ)` at `(projX Z, projx Z)` is positive semidefinite. -/
theorem posSemidef_zhenFromBlocks_of_mem_burerSingleCone
    {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ} {cⱼ : EuclideanSpace ℝ (Fin n)} {rⱼ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZᵢ : Z ∈ burerSingleCone (burerBallVecSingle cᵢ rᵢ))
    (hZⱼ : Z ∈ burerSingleCone (burerBallVecSingle cⱼ rⱼ))
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (Matrix.fromBlocks (rᵢ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (zhenBlock cᵢ cⱼ (projX Z) (projx Z)) (zhenBlock cᵢ cⱼ (projX Z) (projx Z))ᵀ
      (rⱼ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef := by
  let X := projX Z
  let x := projx Z
  have hZ_psd : Z ∈ ProperCone.psdCone (Fin (n + 2)) :=
    ProperCone.mem_psdCone_iff.mpr (mem_burerSingleCone_iff.mp hZᵢ).1
  have hM₁ :=
    posSemidef_fromBlocks_zhenBlock cᵢ cⱼ (posSemidef_projX_sub_outerSelf_projx hZ_psd hZ1)
  have hM₂ := posSemidef_fromBlocks_diag
    (posSemidef_sq_smul_one_sub_zhenBlock_self hZᵢ hZ1)
    (posSemidef_sq_smul_one_sub_zhenBlock_self hZⱼ hZ1)
  have hsum : Matrix.fromBlocks (zhenBlock cᵢ cᵢ X x) (zhenBlock cᵢ cⱼ X x)
        (zhenBlock cⱼ cᵢ X x) (zhenBlock cⱼ cⱼ X x) +
      Matrix.fromBlocks (rᵢ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - zhenBlock cᵢ cᵢ X x) 0 0
        (rⱼ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - zhenBlock cⱼ cⱼ X x) =
      Matrix.fromBlocks (rᵢ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (zhenBlock cᵢ cⱼ X x)
        (zhenBlock cᵢ cⱼ X x)ᵀ (rⱼ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Matrix.fromBlocks_add, transpose_zhenBlock_eq_swap, add_sub_cancel, add_sub_cancel,
      add_zero, add_zero]
  rw [← hsum]; exact hM₁.add hM₂

/-- Domination of Zhen's RLT block LMI on `burerConeTwo cᵢ rᵢ cⱼ rⱼ` at homogenizing slice
`Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`. -/
theorem posSemidef_zhenMatrix_of_mem_burerConeTwo
    {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ} {cⱼ : EuclideanSpace ℝ (Fin n)} {rⱼ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerConeTwo cᵢ rᵢ cⱼ rⱼ)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (Matrix.fromBlocks (rᵢ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (zhenBlock cᵢ cⱼ (projX Z) (projx Z)) (zhenBlock cᵢ cⱼ (projX Z) (projx Z))ᵀ
      (rⱼ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef := by
  obtain ⟨hp, hq, hlᵢ, hlⱼ, -⟩ := mem_burerConeTwo_iff.mp hZ
  exact posSemidef_zhenFromBlocks_of_mem_burerSingleCone
    (mem_burerSingleCone_iff.mpr ⟨hp, hq.symm.le, hlᵢ⟩)
    (mem_burerSingleCone_iff.mpr ⟨hp, hq.symm.le, hlⱼ⟩) hZ1

/-- Domination of Zhen's RLT block LMI on `burerExactConeTwo cᵢ rᵢ cⱼ rⱼ` at homogenizing slice
`Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`. -/
theorem posSemidef_zhenMatrix_of_mem_burerExactConeTwo
    {cᵢ : EuclideanSpace ℝ (Fin n)} {rᵢ : ℝ} {cⱼ : EuclideanSpace ℝ (Fin n)} {rⱼ : ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerExactConeTwo cᵢ rᵢ cⱼ rⱼ)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (Matrix.fromBlocks (rᵢ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (zhenBlock cᵢ cⱼ (projX Z) (projx Z)) (zhenBlock cᵢ cⱼ (projX Z) (projx Z))ᵀ
      (rⱼ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef := by
  obtain ⟨hp, hq, hlᵢ, hlⱼ, -⟩ := mem_burerExactConeTwo_iff.mp hZ
  exact posSemidef_zhenFromBlocks_of_mem_burerSingleCone
    (mem_burerSingleCone_iff.mpr ⟨hp, hq, hlᵢ⟩)
    (mem_burerSingleCone_iff.mpr ⟨hp, hq, hlⱼ⟩) hZ1

end ZhenDominationSingle

section ZhenDominationIndexed
variable {m n : ℕ}

/-- **Domination of Zhen et al. RLT inequalities**: for any `i, j : Fin m` and any
`Z ∈ burerPairCone c r i j` satisfying `Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1`, the
projected matrix `zhenMatrix c r i j (projX Z) (projx Z)` is positive semidefinite. -/
theorem posSemidef_zhenMatrix_of_mem_burerPairCone
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ} {i j : Fin m}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerPairCone c r i j)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    (zhenMatrix c r i j (projX Z) (projx Z)).PosSemidef := by
  rw [zhenMatrix_def]; rw [burerPairCone_eq_burerConeTwo] at hZ
  exact posSemidef_zhenMatrix_of_mem_burerConeTwo hZ hZ1

/-- Redundancy of Zhen's RLT inequalities for Burer's full `m`-ball cone: for any
`Z ∈ burerCone c r` with `Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1` and all `i, j : Fin m`,
`zhenMatrix c r i j (projX Z) (projx Z)` is positive semidefinite. -/
theorem posSemidef_zhenMatrix_of_mem_burerCone
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerCone c r)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) (i j : Fin m) :
    (zhenMatrix c r i j (projX Z) (projx Z)).PosSemidef :=
  posSemidef_zhenMatrix_of_mem_burerPairCone (burerCone_le_burerPairCone c r i j hZ) hZ1

/-- Operator-norm form of Zhen's RLT inequality on `burerPairCone c r i j` for nonnegative radii
`0 ≤ r i` and `0 ≤ r j`. -/
theorem l2_opNorm_zhenBlock_proj_le_of_mem_burerPairCone
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ} {i j : Fin m}
    (hri : 0 ≤ r i) (hrj : 0 ≤ r j) {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z ∈ burerPairCone c r i j) (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    ‖zhenBlock (c i) (c j) (projX Z) (projx Z)‖ ≤ r i * r j :=
  (posSemidef_zhenMatrix_iff_l2_opNorm_le hri hrj (projX Z) (projx Z)).mp
    (posSemidef_zhenMatrix_of_mem_burerPairCone hZ hZ1)

/-- Operator-norm form of Zhen's RLT inequality on `burerPairCone c r i j` whenever
`(ballConstraintSet c r).Nonempty`. -/
theorem l2_opNorm_zhenBlock_proj_le_of_mem_burerPairCone_of_nonempty
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty) {i j : Fin m}
    {Z : Matrix.SymmFrobenius (Fin (n + 2))} (hZ : Z ∈ burerPairCone c r i j)
    (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1) :
    ‖zhenBlock (c i) (c j) (projX Z) (projx Z)‖ ≤ r i * r j :=
  l2_opNorm_zhenBlock_proj_le_of_mem_burerPairCone (radius_nonneg_of_nonempty hS i)
    (radius_nonneg_of_nonempty hS j) hZ hZ1

/-- Operator-norm form of Zhen's RLT inequality on `burerCone c r` whenever
`(ballConstraintSet c r).Nonempty`. -/
theorem l2_opNorm_zhenBlock_proj_le_of_mem_burerCone
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {r : Fin m → ℝ}
    (hS : (ballConstraintSet c r).Nonempty) {Z : Matrix.SymmFrobenius (Fin (n + 2))}
    (hZ : Z ∈ burerCone c r) (hZ1 : Z.toMatrix (Fin.natAdd n 1) (Fin.natAdd n 1) = 1)
    (i j : Fin m) :
    ‖zhenBlock (c i) (c j) (projX Z) (projx Z)‖ ≤ r i * r j :=
  l2_opNorm_zhenBlock_proj_le_of_mem_burerPairCone_of_nonempty hS
    (burerCone_le_burerPairCone c r i j hZ) hZ1

end ZhenDominationIndexed

section NonVacuityWitness

/-- Concrete two-ball witness in `ℝ²` (`m = 2`, `n = 2`) with distinct centers and a strict Shor
gap `(projX Z).toMatrix ≠ (outerSelf (projx Z)).toMatrix` inhabiting `burerCone c r` on the
homogenizing slice `Z_{4, 4} = 1` and satisfying Zhen's LMI and operator-norm bound. -/
theorem exists_strict_shor_mem_burerCone_zhenMatrix_posSemidef :
    ∃ (c : Fin 2 → EuclideanSpace ℝ (Fin 2)) (r : Fin 2 → ℝ)
      (Z : Matrix.SymmFrobenius (Fin (2 + 2))),
      c 0 ≠ c 1 ∧ (ballConstraintSet c r).Nonempty ∧ Z ∈ burerCone c r ∧
      Z.toMatrix (Fin.natAdd 2 (1 : Fin 2)) (Fin.natAdd 2 (1 : Fin 2)) = 1 ∧
      (projX Z).toMatrix ≠ (Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix ∧
      (zhenMatrix c r 0 1 (projX Z) (projx Z)).PosSemidef ∧
      ‖zhenBlock (c 0) (c 1) (projX Z) (projx Z)‖ ≤ r 0 * r 1 := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![x₀, x₁]
  let r : Fin 2 → ℝ := fun _ ↦ 2
  have hc_ne : c 0 ≠ c 1 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [c, x₀, x₁, EuclideanSpace.single] at h0
  have hx₁_norm : ‖x₁‖ = 1 := by simp [x₁]
  have hx₀_mem : x₀ ∈ ballConstraintSet c r := by
    rw [mem_ballConstraintSet_iff]; intro i; fin_cases i <;> simp [c, r, x₀, hx₁_norm]
  have hx₁_mem : x₁ ∈ ballConstraintSet c r := by
    rw [mem_ballConstraintSet_iff]; intro i; fin_cases i <;> simp [c, r, x₀, x₁, hx₁_norm]
  let w₀ : EuclideanSpace ℝ (Fin (2 + 2)) := liftVec x₀ (‖x₀‖ ^ 2) 1
  let w₁ : EuclideanSpace ℝ (Fin (2 + 2)) := liftVec x₁ (‖x₁‖ ^ 2) 1
  let Z : Matrix.SymmFrobenius (Fin (2 + 2)) :=
    (2⁻¹ : ℝ) • Matrix.SymmFrobenius.outerSelf w₀ +
      (2⁻¹ : ℝ) • Matrix.SymmFrobenius.outerSelf w₁
  have hZ_mem : Z ∈ burerCone c r :=
    (burerCone c r).add_mem
      ((burerCone c r).smul_mem (outerSelf_mem_burerCone_of_mem_homogBallSet
        (liftVec_one_mem_homogBallSet_of_mem_ballConstraintSet hx₀_mem)) (by norm_num))
      ((burerCone c r).smul_mem (outerSelf_mem_burerCone_of_mem_homogBallSet
        (liftVec_one_mem_homogBallSet_of_mem_ballConstraintSet hx₁_mem)) (by norm_num))
  have hZ1 : Z.toMatrix (Fin.natAdd 2 (1 : Fin 2)) (Fin.natAdd 2 (1 : Fin 2)) = 1 := by
    simp only [Z, w₀, w₁, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, liftVec_natAdd_one]; norm_num
  have hgap : (projX Z).toMatrix ≠ (Matrix.SymmFrobenius.outerSelf (projx Z)).toMatrix := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    have hpx : projx Z 0 = 2⁻¹ := by simp [Z, w₀, w₁, x₀, x₁, EuclideanSpace.single]
    have hpX : (projX Z).toMatrix 0 0 = 2⁻¹ := by simp [Z, w₀, w₁, x₀, x₁, EuclideanSpace.single]
    rw [hpX, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, hpx] at h00; norm_num at h00
  have hS : (ballConstraintSet c r).Nonempty := ⟨x₀, hx₀_mem⟩
  exact ⟨c, r, Z, hc_ne, hS, hZ_mem, hZ1, hgap,
    posSemidef_zhenMatrix_of_mem_burerCone hZ_mem hZ1 0 1,
    l2_opNorm_zhenBlock_proj_le_of_mem_burerCone hS hZ_mem hZ1 0 1⟩

end NonVacuityWitness

end Papers.arxiv_2407_14992
