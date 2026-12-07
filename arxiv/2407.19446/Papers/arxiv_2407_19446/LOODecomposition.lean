module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v2), https://arxiv.org/abs/2407.19446v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19446.Thresholding

/-!
# Leave-One-Out SVD Factorizations and Induction Predicates (`arXiv:2407.19446v2`)

Canonical singular value decompositions for the leave-one-out iterates $L^{t,i}$, stacked singular
vector matrices $F^\star, \widetilde{F}^\star, F^{t,i}$, Procrustes rotations $G^{t,i}$ and
$G^{t,i,m}$, residual matrices $\Delta^{t,i}$, $D^{t,i,m}$, and $S^{t,m,i}$, the structural
difference decomposition of $L^{t,m} - L^{t,i}$ (`\eqref{eq:decomposition}`), and the shared
probabilistic and inductive predicates `RMCGoodEvent` and `RMCInductionHyp`.

## Main declarations

* `rmcFstar`, `rmcFtildeStar`, `blockDilation_Lstar_eq`.
* `rmcLooU`, `rmcLooV`, `rmcLooσ`, `rmcLooF`, `rmcLooH`, `rmcLooG`, `rmcLooDelta`.
* `rmcLooGpair`, `rmcLooD`, `rmcLooDU`, `rmcLooDV`, `rmcLooScomm`.
* `rmcLooGpair_swap`, `frobNorm_rmcLooD_swap`, `frobNorm_rmcLooD_triangle`, `rmcLooL_sub_decomp`.
* `RMCGoodEvent`, `RMCInductionHyp`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v2`):
* Section 3 and Section 5
  (`\eqref{eq:decomposition}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Ground-Truth Stacked Singular Matrices and Symmetrization -/

section GroundTruthFactors

/-- Stacked ground-truth singular vector matrix $F^\star = [(U^\star)^{\mathsf{T}},
(V^\star)^{\mathsf{T}}]^{\mathsf{T}} \in \mathbb{R}^{(n+n) \times r}$. -/
def rmcFstar {n r : ℕ} (P : RMCProblem n r) : Matrix (Fin n ⊕ Fin n) (Fin r) ℝ :=
  Matrix.fromRows P.Ustar P.Vstar

/-- Signed stacked ground-truth singular vector matrix
$\widetilde{F}^\star = [(-U^\star)^{\mathsf{T}}, (V^\star)^{\mathsf{T}}]^{\mathsf{T}}$. -/
def rmcFtildeStar {n r : ℕ} (P : RMCProblem n r) : Matrix (Fin n ⊕ Fin n) (Fin r) ℝ :=
  Matrix.fromRows (-P.Ustar) P.Vstar

theorem rmcFstar_def {n r : ℕ} (P : RMCProblem n r) :
    rmcFstar P = Matrix.fromRows P.Ustar P.Vstar := by rfl

theorem rmcFtildeStar_def {n r : ℕ} (P : RMCProblem n r) :
    rmcFtildeStar P = Matrix.fromRows (-P.Ustar) P.Vstar := by rfl

theorem rmcFstar_half_isOrthonormalCols {n r : ℕ} (P : RMCProblem n r) :
    ((1 / Real.sqrt 2) • rmcFstar P).IsOrthonormalCols :=
  Matrix.halfScaleFromRows_isOrthonormalCols (Matrix.isOrthonormalCols_iff.mpr P.hU_orth)
    (Matrix.isOrthonormalCols_iff.mpr P.hV_orth)

theorem rmcFtildeStar_half_isOrthonormalCols {n r : ℕ} (P : RMCProblem n r) :
    ((1 / Real.sqrt 2) • rmcFtildeStar P).IsOrthonormalCols :=
  Matrix.halfScaleFromRows_isOrthonormalCols
    (Matrix.isOrthonormalCols_iff.mpr
      (by rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact P.hU_orth))
    (Matrix.isOrthonormalCols_iff.mpr P.hV_orth)

/-- Orthogonality $(F^\star)^{\mathsf{T}} \widetilde{F}^\star = 0$. -/
theorem rmcFstar_transpose_mul_rmcFtildeStar {n r : ℕ} (P : RMCProblem n r) :
    (rmcFstar P)ᵀ * rmcFtildeStar P = 0 := by
  rw [rmcFstar_def, rmcFtildeStar_def, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.mul_neg, P.hU_orth, P.hV_orth, neg_add_cancel]

/-- Jordan–Wielandt spectral decomposition of $\widehat{L^\star}$ (`main.tex:441`). -/
theorem blockDilation_Lstar_eq {n r : ℕ} (P : RMCProblem n r) :
    Matrix.blockDilation P.Lstar =
      (1 / 2 : ℝ) • (rmcFstar P * Matrix.diagonal P.σstar * (rmcFstar P)ᵀ -
        rmcFtildeStar P * Matrix.diagonal P.σstar * (rmcFtildeStar P)ᵀ) := by
  rw [Matrix.blockDilation_def, show P.Lstarᴴ = P.Lstarᵀ by
    ext i j; simp [Matrix.conjTranspose_apply], P.hL_eq, rmcFstar_def, rmcFtildeStar_def]
  ext (i | i) (j | j) <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.neg_apply, Matrix.diagonal_apply]
  · have h : (∑ x, (∑ x_1, P.Ustar i x_1 * if x_1 = x then P.σstar x_1 else 0) * P.Ustar j x) -
        ∑ x, (∑ x_1, -P.Ustar i x_1 * if x_1 = x then P.σstar x_1 else 0) * -P.Ustar j x = 0 := by
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hneg : (∑ x_1, -P.Ustar i x_1 * if x_1 = x then P.σstar x_1 else 0) =
          -(∑ x_1, P.Ustar i x_1 * if x_1 = x then P.σstar x_1 else 0) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x_1 _ ↦ by ring
      rw [hneg]; ring
    rw [h, mul_zero]
  · have h : (∑ x, (∑ x_1, -P.Ustar i x_1 * if x_1 = x then P.σstar x_1 else 0) * P.Vstar j x) =
        -(∑ x, (∑ x_1, P.Ustar i x_1 * if x_1 = x then P.σstar x_1 else 0) * P.Vstar j x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hneg : (∑ x_1, -P.Ustar i x_1 * if x_1 = x then P.σstar x_1 else 0) =
          -(∑ x_1, P.Ustar i x_1 * if x_1 = x then P.σstar x_1 else 0) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x_1 _ ↦ by ring
      rw [hneg]; ring
    rw [h]; ring
  · have h : (∑ x, (∑ x_1, P.Vstar i x_1 * if x_1 = x then P.σstar x_1 else 0) * -P.Ustar j x) =
        -(∑ x, (∑ x_1, P.Vstar i x_1 * if x_1 = x then P.σstar x_1 else 0) * P.Ustar j x) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h]
    have hlhs : (∑ x, (∑ x_1, P.Ustar j x_1 * if x_1 = x then P.σstar x_1 else 0) * P.Vstar i x) =
        ∑ x, (∑ x_1, P.Vstar i x_1 * if x_1 = x then P.σstar x_1 else 0) * P.Ustar j x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single x _ (fun h ↦ absurd (Finset.mem_univ x) h),
        Finset.sum_eq_single x _ (fun h ↦ absurd (Finset.mem_univ x) h)]
      · simp; ring
      · intro k _ hkx; simp [hkx]
      · intro k _ hkx; simp [hkx]
    rw [hlhs]; ring
  · ring

theorem maxRowEuclideanNorm_rmcFstar_le {n r : ℕ} (P : RMCProblem n r) {μ : ℝ}
    (hinc : P.IsIncoherent μ) :
    (rmcFstar P).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) := by
  rw [RMCProblem.isIncoherent_def] at hinc
  rw [rmcFstar_def, maxRowEuclideanNorm_fromRows]
  exact max_le hinc.2.1 hinc.2.2

theorem maxRowEuclideanNorm_rmcFtildeStar_le {n r : ℕ} (P : RMCProblem n r) {μ : ℝ}
    (hinc : P.IsIncoherent μ) :
    (rmcFtildeStar P).maxRowEuclideanNorm ≤ Real.sqrt (μ * r / n) := by
  rw [RMCProblem.isIncoherent_def] at hinc
  rw [rmcFtildeStar_def, maxRowEuclideanNorm_fromRows, maxRowEuclideanNorm_neg]
  exact max_le hinc.2.1 hinc.2.2

theorem spectralNorm_rmcFstar_le {n r : ℕ} (P : RMCProblem n r) :
    Matrix.spectralNorm (rmcFstar P) ≤ Real.sqrt 2 := by
  have heq : rmcFstar P = Real.sqrt 2 • ((1 / Real.sqrt 2) • rmcFstar P) := by
    rw [smul_smul]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']; exact (one_smul _ _).symm
  rw [heq, Matrix.spectralNorm_smul, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2)
    (spectralNorm_le_one_of_orthonormalCols
      (Matrix.isOrthonormalCols_iff.mp (rmcFstar_half_isOrthonormalCols P)))

theorem spectralNorm_rmcFtildeStar_le {n r : ℕ} (P : RMCProblem n r) :
    Matrix.spectralNorm (rmcFtildeStar P) ≤ Real.sqrt 2 := by
  have heq : rmcFtildeStar P = Real.sqrt 2 • ((1 / Real.sqrt 2) • rmcFtildeStar P) := by
    rw [smul_smul]; field_simp [(Real.sqrt_pos.mpr two_pos).ne']; exact (one_smul _ _).symm
  rw [heq, Matrix.spectralNorm_smul, abs_of_pos (Real.sqrt_pos.mpr two_pos)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2)
    (spectralNorm_le_one_of_orthonormalCols
      (Matrix.isOrthonormalCols_iff.mp (rmcFtildeStar_half_isOrthonormalCols P)))

end GroundTruthFactors

/-! ### 2. Unconditional Spectral Norm Bounds for Canonical Singular Columns -/

section CanonicalSingularNorms

/-- `topRightSingularCols M r` always has spectral norm at most `1` when `r ≤ n`. -/
theorem spectralNorm_topRightSingularCols_le_one {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hr : r ≤ n) :
    Matrix.spectralNorm (Matrix.topRightSingularCols M r) ≤ 1 := by
  have hr' : r ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  exact spectralNorm_le_one_of_orthonormalCols
    (Matrix.isOrthonormalCols_iff.mp (Matrix.topRightSingularCols_isOrthonormalCols M hr'))

/-- `topLeftSingularCols M r` always has spectral norm at most `1` when `r ≤ n` (even when singular
values vanish, as zeroed left singular vectors remain pairwise orthogonal with norm `≤ 1`). -/
theorem spectralNorm_topLeftSingularCols_le_one {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hr : r ≤ n) :
    Matrix.spectralNorm (Matrix.topLeftSingularCols M r) ≤ 1 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hr_fin : r ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by omega
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp ?_
  rw [one_mul]
  let u : Fin r → EuclideanSpace ℝ (Fin n) := fun k ↦
    M.toEuclideanLin.leftSingularVector ⟨k.1, lt_of_lt_of_le k.2 hr_fin⟩
  have hx_eq : (Matrix.topLeftSingularCols M r).toEuclideanLin x = ∑ k : Fin r, x.ofLp k • u k := by
    have hx_sum : x = ∑ k : Fin r, x.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_lhs => rw [hx_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul]
    congr 1
    have hk : (k : ℕ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := lt_of_lt_of_le k.2 hr_fin
    ext i
    change ((Matrix.topLeftSingularCols M r) *ᵥ (EuclideanSpace.single k (1 : ℝ)).ofLp) i = _
    simp only [Matrix.mulVec, dotProduct, Matrix.topLeftSingularCols_apply, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hk,
      ↓reduceDIte, u]
  have hinner (k₁ k₂ : Fin r) :
      ⟪u k₁, u k₂⟫_ℝ =
        if k₁ = k₂ then (if M.toEuclideanLin.singularValues k₁.1 = 0 then 0 else 1) else 0 := by
    dsimp only [u]
    rw [M.toEuclideanLin.inner_leftSingularVector]
    by_cases h : k₁ = k₂
    · subst h; simp
    · have hv : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun e ↦ h (Fin.ext e)
      simp [h, hv]
  rw [hx_eq, ← real_inner_self_eq_norm_sq, inner_sum]
  calc ∑ k₂ : Fin r, ⟪∑ k₁ : Fin r, x.ofLp k₁ • u k₁, x.ofLp k₂ • u k₂⟫_ℝ
      = ∑ k₂ : Fin r, (x.ofLp k₂) ^ 2 *
          (if M.toEuclideanLin.singularValues k₂.1 = 0 then (0 : ℝ) else 1) := by
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [sum_inner]
        rw [Finset.sum_eq_single k₂ _ (fun h ↦ absurd (Finset.mem_univ k₂) h)]
        · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hinner]
          simp [sq]
        · intro k₁ _ hk₁₂
          rw [inner_smul_left, inner_smul_right, hinner]
          simp [hk₁₂]
    _ ≤ ∑ k₂ : Fin r, (x.ofLp k₂) ^ 2 * 1 := by
        refine Finset.sum_le_sum fun k₂ _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        split_ifs <;> norm_num
    _ = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k₂ _ ↦ by simp [Real.norm_eq_abs, sq_abs]

end CanonicalSingularNorms

/-! ### 3. Leave-One-Out SVD Factorizations, Procrustes Rotations, and Difference Identities -/

section LOOFactors

/-- Canonical left singular vector matrix $U^{t,i}$ of $L^{t,i}$ (`0` at `t = 0`). -/
noncomputable def rmcLooU {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) : ℕ → Matrix (Fin n) (Fin r) ℝ
  | 0 => 0
  | t + 1 => Matrix.topLeftSingularCols (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) r

/-- Canonical right singular vector matrix $V^{t,i}$ of $L^{t,i}$ (`0` at `t = 0`). -/
noncomputable def rmcLooV {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) : ℕ → Matrix (Fin n) (Fin r) ℝ
  | 0 => 0
  | t + 1 => Matrix.topRightSingularCols (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) r

/-- Canonical top-`r` singular value vector $\sigma^{t,i}$ of $L^{t,i}$ (`0` at `t = 0`). -/
noncomputable def rmcLooσ {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) : ℕ → Fin r → ℝ
  | 0 => 0
  | t + 1 => Matrix.topSingularValues (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) r

/-- Stacked singular vector matrix $F^{t,i} = [(U^{t,i})^{\mathsf{T}},
(V^{t,i})^{\mathsf{T}}]^{\mathsf{T}}$. -/
noncomputable def rmcLooF {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin r) ℝ :=
  Matrix.fromRows (rmcLooU P Ω T p β γ i t) (rmcLooV P Ω T p β γ i t)

/-- Cross-Gram matrix $H^{t,i} = \frac{1}{2} (F^\star)^{\mathsf{T}} F^{t,i}$. -/
noncomputable def rmcLooH {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  (1 / 2 : ℝ) • ((rmcFstar P)ᵀ * rmcLooF P Ω T p β γ i t)

/-- Optimal orthogonal Procrustes rotation $G^{t,i} \in \mathcal{O}(r)$ aligning $F^\star$ to
$F^{t,i}$. -/
noncomputable def rmcLooG {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  svdPolar (rmcLooH P Ω T p β γ i t)

/-- Ground-truth alignment error $\Delta^{t,i} = F^{t,i} - F^\star G^{t,i}$. -/
noncomputable def rmcLooDelta {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin r) ℝ :=
  rmcLooF P Ω T p β γ i t - rmcFstar P * rmcLooG P Ω T p β γ i t

/-- Pairwise Procrustes rotation $G^{t,i,m} \in \mathcal{O}(r)$ aligning $F^{t,m}$ to $F^{t,i}$,
defined anti-symmetrically in $(i, m)$ so that $G^{t,m,i} = (G^{t,i,m})^{\mathsf{T}}$ holds
identically even in the presence of repeated singular values (`main.tex:774`). -/
noncomputable def rmcLooGpair {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  if i < m then
    svdPolar ((1 / 2 : ℝ) • ((rmcLooF P Ω T p β γ m t)ᵀ * rmcLooF P Ω T p β γ i t))
  else if i = m then
    1
  else
    (svdPolar ((1 / 2 : ℝ) • ((rmcLooF P Ω T p β γ i t)ᵀ * rmcLooF P Ω T p β γ m t)))ᵀ

/-- Pairwise leave-one-out proximity residual $D^{t,i,m} = F^{t,i} - F^{t,m} G^{t,i,m}$. -/
noncomputable def rmcLooD {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    Matrix (Fin n ⊕ Fin n) (Fin r) ℝ :=
  rmcLooF P Ω T p β γ i t - rmcLooF P Ω T p β γ m t * rmcLooGpair P Ω T p β γ i m t

/-- Upper block $D_U^{t,i,m} = U^{t,i} - U^{t,m} G^{t,i,m}$ (`main.tex:772`). -/
noncomputable def rmcLooDU {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin n) (Fin r) ℝ :=
  rmcLooU P Ω T p β γ i t - rmcLooU P Ω T p β γ m t * rmcLooGpair P Ω T p β γ i m t

/-- Lower block $D_V^{t,i,m} = V^{t,i} - V^{t,m} G^{t,i,m}$ (`main.tex:774`). -/
noncomputable def rmcLooDV {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin n) (Fin r) ℝ :=
  rmcLooV P Ω T p β γ i t - rmcLooV P Ω T p β γ m t * rmcLooGpair P Ω T p β γ i m t

/-- Singular-value Procrustes commutator $S^{t,m,i} = G^{t,m,i} \Sigma^{t,m} -
\Sigma^{t,i} G^{t,m,i}$ (`main.tex:773`). -/
noncomputable def rmcLooScomm {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m i : Fin (2 * n + 1)) (t : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  rmcLooGpair P Ω T p β γ m i t * Matrix.diagonal (rmcLooσ P Ω T p β γ m t) -
    Matrix.diagonal (rmcLooσ P Ω T p β γ i t) * rmcLooGpair P Ω T p β γ m i t

theorem rmcLooU_succ {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooU P Ω T p β γ i (t + 1) =
      Matrix.topLeftSingularCols (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) r := by rfl

theorem rmcLooV_succ {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooV P Ω T p β γ i (t + 1) =
      Matrix.topRightSingularCols (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) r := by rfl

theorem rmcLooσ_succ {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooσ P Ω T p β γ i (t + 1) =
      Matrix.topSingularValues (P.Lstar + rmcLooE P.Lstar P.Sstar Ω T p β γ r i t) r := by rfl

theorem rmcLooF_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooF P Ω T p β γ i t =
      Matrix.fromRows (rmcLooU P Ω T p β γ i t) (rmcLooV P Ω T p β γ i t) := by rfl

theorem rmcLooH_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooH P Ω T p β γ i t = (1 / 2 : ℝ) • ((rmcFstar P)ᵀ * rmcLooF P Ω T p β γ i t) := by rfl

theorem rmcLooG_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooG P Ω T p β γ i t = svdPolar (rmcLooH P Ω T p β γ i t) := by rfl

theorem rmcLooDelta_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooDelta P Ω T p β γ i t =
      rmcLooF P Ω T p β γ i t - rmcFstar P * rmcLooG P Ω T p β γ i t := by rfl

theorem rmcLooD_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooD P Ω T p β γ i m t =
      rmcLooF P Ω T p β γ i t - rmcLooF P Ω T p β γ m t * rmcLooGpair P Ω T p β γ i m t := by rfl

theorem rmcLooDU_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooDU P Ω T p β γ i m t =
      rmcLooU P Ω T p β γ i t - rmcLooU P Ω T p β γ m t * rmcLooGpair P Ω T p β γ i m t := by rfl

theorem rmcLooDV_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooDV P Ω T p β γ i m t =
      rmcLooV P Ω T p β γ i t - rmcLooV P Ω T p β γ m t * rmcLooGpair P Ω T p β γ i m t := by rfl

theorem rmcLooScomm_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooScomm P Ω T p β γ m i t =
      rmcLooGpair P Ω T p β γ m i t * Matrix.diagonal (rmcLooσ P Ω T p β γ m t) -
        Matrix.diagonal (rmcLooσ P Ω T p β γ i t) * rmcLooGpair P Ω T p β γ m i t := by rfl

/-- Unconditional spectral norm bound $\lVert U^{t,i}\rVert_2 \le 1$ for all $t, i$. -/
theorem spectralNorm_rmcLooU_le_one {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    Matrix.spectralNorm (rmcLooU P Ω T p β γ i t) ≤ 1 := by
  cases t with
  | zero => simp [rmcLooU]
  | succ t => exact spectralNorm_topLeftSingularCols_le_one _ P.hr_lt.le

/-- Unconditional spectral norm bound $\lVert V^{t,i}\rVert_2 \le 1$ for all $t, i$. -/
theorem spectralNorm_rmcLooV_le_one {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    Matrix.spectralNorm (rmcLooV P Ω T p β γ i t) ≤ 1 := by
  cases t with
  | zero => simp [rmcLooV]
  | succ t => exact spectralNorm_topRightSingularCols_le_one _ P.hr_lt.le

theorem rmcLooG_transpose_mul_self {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    (rmcLooG P Ω T p β γ i t)ᵀ * rmcLooG P Ω T p β γ i t = 1 :=
  svdPolar_transpose_mul_self _

theorem rmcLooG_mul_transpose_self {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooG P Ω T p β γ i t * (rmcLooG P Ω T p β γ i t)ᵀ = 1 :=
  svdPolar_mul_transpose_self _

theorem spectralNorm_rmcLooG_le_one {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    Matrix.spectralNorm (rmcLooG P Ω T p β γ i t) ≤ 1 :=
  spectralNorm_svdPolar_le_one _

/-- Block decomposition of $\Delta^{t,i}$. -/
theorem rmcLooDelta_eq_fromRows {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooDelta P Ω T p β γ i t =
      Matrix.fromRows (rmcLooU P Ω T p β γ i t - P.Ustar * rmcLooG P Ω T p β γ i t)
        (rmcLooV P Ω T p β γ i t - P.Vstar * rmcLooG P Ω T p β γ i t) := by
  rw [rmcLooDelta_def, rmcLooF_def, rmcFstar_def, Matrix.fromRows_mul]
  ext (j | j) k <;> simp

/-- Triangle bound $\lVert F^{t,i}\rVert_{2,\infty} \le \sqrt{\frac{\mu r}{n}} +
\lVert \Delta^{t,i}\rVert_{2,\infty}$. -/
theorem maxRowEuclideanNorm_rmcLooF_le {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) {μ : ℝ} (hinc : P.IsIncoherent μ)
    (i : Fin (2 * n + 1)) (t : ℕ) :
    (rmcLooF P Ω T p β γ i t).maxRowEuclideanNorm ≤
      Real.sqrt (μ * r / n) + (rmcLooDelta P Ω T p β γ i t).maxRowEuclideanNorm := by
  have heq : rmcLooF P Ω T p β γ i t =
      rmcFstar P * rmcLooG P Ω T p β γ i t + rmcLooDelta P Ω T p β γ i t := by
    rw [rmcLooDelta_def]; abel
  rw [heq]
  refine (maxRowEuclideanNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (maxRowEuclideanNorm_mul_le _ _).trans
    ((mul_le_of_le_one_right (rmcFstar P).maxRowEuclideanNorm_nonneg
      (spectralNorm_rmcLooG_le_one P Ω T p β γ i t)).trans
      (maxRowEuclideanNorm_rmcFstar_le P hinc))

theorem maxRowEuclideanNorm_rmcLooU_le_rmcLooF {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    (rmcLooU P Ω T p β γ i t).maxRowEuclideanNorm ≤
      (rmcLooF P Ω T p β γ i t).maxRowEuclideanNorm := by
  rw [rmcLooF_def, maxRowEuclideanNorm_fromRows]; exact le_max_left _ _

theorem maxRowEuclideanNorm_rmcLooV_le_rmcLooF {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    (rmcLooV P Ω T p β γ i t).maxRowEuclideanNorm ≤
      (rmcLooF P Ω T p β γ i t).maxRowEuclideanNorm := by
  rw [rmcLooF_def, maxRowEuclideanNorm_fromRows]; exact le_max_right _ _

@[simp] theorem rmcLooGpair_self {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooGpair P Ω T p β γ i i t = 1 := by
  simp [rmcLooGpair]

theorem rmcLooGpair_of_lt {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) {i m : Fin (2 * n + 1)} (hlt : i < m) (t : ℕ) :
    rmcLooGpair P Ω T p β γ i m t =
      svdPolar ((1 / 2 : ℝ) • ((rmcLooF P Ω T p β γ m t)ᵀ * rmcLooF P Ω T p β γ i t)) := by
  simp [rmcLooGpair, hlt]

/-- Exact swap identity $G^{t,m,i} = (G^{t,i,m})^{\mathsf{T}}$ (`main.tex:774`). -/
theorem rmcLooGpair_swap {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooGpair P Ω T p β γ m i t = (rmcLooGpair P Ω T p β γ i m t)ᵀ := by
  rcases lt_trichotomy i m with hlt | rfl | hgt
  · have hnot_lt : ¬ m < i := not_lt.mpr hlt.le
    have hne : m ≠ i := hlt.ne'
    simp [rmcLooGpair, hlt, hnot_lt, hne]
  · simp [rmcLooGpair]
  · have hnot_lt : ¬ i < m := not_lt.mpr hgt.le
    have hne : i ≠ m := hgt.ne'
    simp [rmcLooGpair, hgt, hnot_lt, hne]

theorem rmcLooGpair_transpose_mul_self {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    (rmcLooGpair P Ω T p β γ i m t)ᵀ * rmcLooGpair P Ω T p β γ i m t = 1 := by
  rcases lt_trichotomy i m with hlt | rfl | hgt
  · simp [rmcLooGpair, hlt, svdPolar_transpose_mul_self]
  · simp
  · have hnot_lt : ¬ i < m := not_lt.mpr hgt.le
    have hne : i ≠ m := hgt.ne'
    simp [rmcLooGpair, hnot_lt, hne, svdPolar_mul_transpose_self]

theorem rmcLooGpair_mul_transpose_self {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooGpair P Ω T p β γ i m t * (rmcLooGpair P Ω T p β γ i m t)ᵀ = 1 :=
  mul_eq_one_comm.mp (rmcLooGpair_transpose_mul_self P Ω T p β γ i m t)

theorem spectralNorm_rmcLooGpair_le_one {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    Matrix.spectralNorm (rmcLooGpair P Ω T p β γ i m t) ≤ 1 :=
  spectralNorm_le_one_of_orthonormalCols (rmcLooGpair_transpose_mul_self P Ω T p β γ i m t)

/-- `rmcLooGpair ... i m t` minimizes $\lVert F^{t,i} - F^{t,m} Q\rVert_{\mathrm{F}}$ over all
orthogonal $Q \in \mathcal{O}(r)$. -/
theorem frobNorm_rmcLooD_le_of_orthogonal {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    frobNorm (rmcLooD P Ω T p β γ i m t) ≤
      frobNorm (rmcLooF P Ω T p β γ i t - rmcLooF P Ω T p β γ m t * Q) := by
  rcases lt_trichotomy i m with hlt | rfl | hgt
  · rw [rmcLooD_def]
    simp only [rmcLooGpair, hlt, ↓reduceIte]
    exact frobNorm_sub_mul_svdPolar_le _ _ (by positivity) hQ
  · rw [rmcLooD_def, rmcLooGpair_self, Matrix.mul_one, sub_self, frobNorm_zero]
    exact frobNorm_nonneg _
  · have hnot_lt : ¬ i < m := not_lt.mpr hgt.le
    have hne : i ≠ m := hgt.ne'
    have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
    have hsym_Q : frobNorm (rmcLooF P Ω T p β γ i t - rmcLooF P Ω T p β γ m t * Q) =
        frobNorm (rmcLooF P Ω T p β γ m t - rmcLooF P Ω T p β γ i t * Qᵀ) := by
      have heq : (rmcLooF P Ω T p β γ m t - rmcLooF P Ω T p β γ i t * Qᵀ) * Q =
          -(rmcLooF P Ω T p β γ i t - rmcLooF P Ω T p β γ m t * Q) := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, neg_sub]
      symm
      rw [← frobNorm_mul_orthogonal_right _ hQ, heq, frobNorm_neg]
    let G0 := svdPolar ((1 / 2 : ℝ) • ((rmcLooF P Ω T p β γ i t)ᵀ * rmcLooF P Ω T p β γ m t))
    have hG0 : G0ᵀ * G0 = 1 := svdPolar_transpose_mul_self _
    have hsym_G : frobNorm (rmcLooD P Ω T p β γ i m t) =
        frobNorm (rmcLooF P Ω T p β γ m t - rmcLooF P Ω T p β γ i t * G0) := by
      rw [rmcLooD_def]
      simp only [rmcLooGpair, hnot_lt, hne, ↓reduceIte]
      have heq : (rmcLooF P Ω T p β γ i t - rmcLooF P Ω T p β γ m t * G0ᵀ) * G0 =
          -(rmcLooF P Ω T p β γ m t - rmcLooF P Ω T p β γ i t * G0) := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, hG0, Matrix.mul_one, neg_sub]
      rw [← frobNorm_mul_orthogonal_right _ hG0, heq, frobNorm_neg]
    rw [hsym_G, hsym_Q]
    exact frobNorm_sub_mul_svdPolar_le _ _ (by positivity) hQ'

@[simp] theorem rmcLooD_self {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooD P Ω T p β γ i i t = 0 := by
  rw [rmcLooD_def, rmcLooGpair_self, Matrix.mul_one, sub_self]

/-- Symmetry $\lVert D^{t,m,i}\rVert_{\mathrm{F}} = \lVert D^{t,i,m}\rVert_{\mathrm{F}}$. -/
theorem frobNorm_rmcLooD_swap {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    frobNorm (rmcLooD P Ω T p β γ m i t) = frobNorm (rmcLooD P Ω T p β γ i m t) := by
  have hG : (rmcLooGpair P Ω T p β γ i m t)ᵀ * rmcLooGpair P Ω T p β γ i m t = 1 :=
    rmcLooGpair_transpose_mul_self P Ω T p β γ i m t
  have heq : rmcLooD P Ω T p β γ m i t * rmcLooGpair P Ω T p β γ i m t =
      -rmcLooD P Ω T p β γ i m t := by
    rw [rmcLooD_def, rmcLooD_def, rmcLooGpair_swap P Ω T p β γ i m t, Matrix.sub_mul,
      Matrix.mul_assoc, hG, Matrix.mul_one, neg_sub]
  rw [← frobNorm_mul_orthogonal_right (rmcLooD P Ω T p β γ m i t) hG, heq, frobNorm_neg]

/-- Procrustes triangle inequality (`main.tex:567–568`):
$\lVert D^{t,i,m}\rVert_{\mathrm{F}} \le \lVert D^{t,i,0}\rVert_{\mathrm{F}} +
\lVert D^{t,0,m}\rVert_{\mathrm{F}}$. -/
theorem frobNorm_rmcLooD_triangle {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    frobNorm (rmcLooD P Ω T p β γ i m t) ≤
      frobNorm (rmcLooD P Ω T p β γ i 0 t) + frobNorm (rmcLooD P Ω T p β γ 0 m t) := by
  let G0m := rmcLooGpair P Ω T p β γ 0 m t
  let Gi0 := rmcLooGpair P Ω T p β γ i 0 t
  have hG0m := rmcLooGpair_transpose_mul_self P Ω T p β γ 0 m t
  have hGi0 := rmcLooGpair_transpose_mul_self P Ω T p β γ i 0 t
  have hprod : (G0m * Gi0)ᵀ * (G0m * Gi0) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G0mᵀ G0m Gi0, hG0m,
      Matrix.one_mul, hGi0]
  refine (frobNorm_rmcLooD_le_of_orthogonal P Ω T p β γ i m t hprod).trans ?_
  have hsplit : rmcLooF P Ω T p β γ i t - rmcLooF P Ω T p β γ m t * (G0m * Gi0) =
      rmcLooD P Ω T p β γ i 0 t + rmcLooD P Ω T p β γ 0 m t * Gi0 := by
    rw [rmcLooD_def, rmcLooD_def, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [hsplit]
  exact (frobNorm_add_le _ _).trans
    (add_le_add le_rfl (frobNorm_mul_orthogonal_right _ hGi0).le)

theorem rmcLooD_eq_fromRows {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooD P Ω T p β γ i m t =
      Matrix.fromRows (rmcLooDU P Ω T p β γ i m t) (rmcLooDV P Ω T p β γ i m t) := by
  rw [rmcLooD_def, rmcLooF_def, rmcLooF_def, Matrix.fromRows_mul, rmcLooDU_def, rmcLooDV_def]
  ext (j | j) k <;> simp

theorem frobNorm_rmcLooDU_le {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    frobNorm (rmcLooDU P Ω T p β γ i m t) ≤ frobNorm (rmcLooD P Ω T p β γ i m t) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [rmcLooD_eq_fromRows, frobNorm_fromRows_sq]
  linarith [sq_nonneg (frobNorm (rmcLooDV P Ω T p β γ i m t))]

theorem frobNorm_rmcLooDV_le {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i m : Fin (2 * n + 1)) (t : ℕ) :
    frobNorm (rmcLooDV P Ω T p β γ i m t) ≤ frobNorm (rmcLooD P Ω T p β γ i m t) := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp ?_
  rw [rmcLooD_eq_fromRows, frobNorm_fromRows_sq]
  linarith [sq_nonneg (frobNorm (rmcLooDU P Ω T p β γ i m t))]

theorem rmcLooScomm_transpose {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m i : Fin (2 * n + 1)) (t : ℕ) :
    (rmcLooScomm P Ω T p β γ m i t)ᵀ =
      Matrix.diagonal (rmcLooσ P Ω T p β γ m t) * rmcLooGpair P Ω T p β γ i m t -
        rmcLooGpair P Ω T p β γ i m t * Matrix.diagonal (rmcLooσ P Ω T p β γ i t) := by
  rw [rmcLooScomm_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.diagonal_transpose, ← rmcLooGpair_swap]

/-- Exact SVD representation $L^{t+1,i} = U^{t+1,i} \Sigma^{t+1,i} (V^{t+1,i})^{\mathsf{T}}$. -/
theorem rmcLooL_succ_eq_svd {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (i : Fin (2 * n + 1)) (t : ℕ) :
    rmcLooL P.Lstar P.Sstar Ω T p β γ r i (t + 1) =
      rmcLooU P Ω T p β γ i (t + 1) * Matrix.diagonal (rmcLooσ P Ω T p β γ i (t + 1)) *
        (rmcLooV P Ω T p β γ i (t + 1))ᵀ := by
  have hr : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact P.hr_lt.le
  rw [rmcLooL_succ, rmcLooU_succ, rmcLooV_succ, rmcLooσ_succ]
  exact (Matrix.topLeftSingularCols_mul_diagonal_mul_transpose_topRightSingularCols _ hr).symm

/-- Structural difference identity for $L^{t,m} - L^{t,i}$ and its transpose
(`\eqref{eq:decomposition}`, `main.tex:760–768`) for $t \ge 1$. -/
theorem rmcLooL_sub_decomp {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (m i : Fin (2 * n + 1)) (t : ℕ) (ht : 1 ≤ t) :
    rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - rmcLooL P.Lstar P.Sstar Ω T p β γ r i t =
        rmcLooDU P Ω T p β γ m i t * Matrix.diagonal (rmcLooσ P Ω T p β γ m t) *
            (rmcLooV P Ω T p β γ m t)ᵀ +
          rmcLooU P Ω T p β γ i t * rmcLooScomm P Ω T p β γ m i t *
            (rmcLooV P Ω T p β γ m t)ᵀ -
          rmcLooU P Ω T p β γ i t * Matrix.diagonal (rmcLooσ P Ω T p β γ i t) *
            (rmcLooDV P Ω T p β γ i m t)ᵀ ∧
      (rmcLooL P.Lstar P.Sstar Ω T p β γ r m t - rmcLooL P.Lstar P.Sstar Ω T p β γ r i t)ᵀ =
        rmcLooDV P Ω T p β γ m i t * Matrix.diagonal (rmcLooσ P Ω T p β γ m t) *
            (rmcLooU P Ω T p β γ m t)ᵀ +
          rmcLooV P Ω T p β γ i t * rmcLooScomm P Ω T p β γ m i t *
            (rmcLooU P Ω T p β γ m t)ᵀ -
          rmcLooV P Ω T p β γ i t * Matrix.diagonal (rmcLooσ P Ω T p β γ i t) *
            (rmcLooDU P Ω T p β γ i m t)ᵀ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hLm := rmcLooL_succ_eq_svd P Ω T p β γ m s
  have hLi := rmcLooL_succ_eq_svd P Ω T p β γ i s
  have hGswap := rmcLooGpair_swap P Ω T p β γ i m (s + 1)
  have h1 :
      rmcLooL P.Lstar P.Sstar Ω T p β γ r m (s + 1) -
        rmcLooL P.Lstar P.Sstar Ω T p β γ r i (s + 1) =
        rmcLooDU P Ω T p β γ m i (s + 1) * Matrix.diagonal (rmcLooσ P Ω T p β γ m (s + 1)) *
            (rmcLooV P Ω T p β γ m (s + 1))ᵀ +
          rmcLooU P Ω T p β γ i (s + 1) * rmcLooScomm P Ω T p β γ m i (s + 1) *
            (rmcLooV P Ω T p β γ m (s + 1))ᵀ -
          rmcLooU P Ω T p β γ i (s + 1) * Matrix.diagonal (rmcLooσ P Ω T p β γ i (s + 1)) *
            (rmcLooDV P Ω T p β γ i m (s + 1))ᵀ := by
    rw [hLm, hLi, rmcLooDU_def, rmcLooDV_def, rmcLooScomm_def, Matrix.transpose_sub,
      Matrix.transpose_mul, ← hGswap]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  refine ⟨h1, ?_⟩
  rw [Matrix.transpose_sub, hLm, hLi, rmcLooDV_def, rmcLooDU_def, rmcLooScomm_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.transpose_sub, ← hGswap, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

end LOOFactors

/-! ### 4. Good Concentration Event and 4-Conjunct Induction Hypothesis -/

section EventsAndInduction

/-- Simultaneous high-probability concentration event on the Bernoulli mask `Ω` across horizon
`T_max`, parameterized by constants `c₄`, `c₅`, `C₁₀`:
1. `\label{lem:init}` spectral concentration on `P.Lstar`;
2. `\label{lem:uniform}` all-ones centered mask spectral bound;
3. row and column observation degree bounds `≤ 2 * p * n`;
4. decoupled row and column vector Bernstein bounds for `0 ≤ t < T_max`;
5. decoupled row and column `r × r` matrix Bernstein bounds for `1 ≤ t < T_max`. -/
def RMCGoodEvent {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (T_max : ℕ) (c₄ c₅ C₁₀ : ℝ) : Prop :=
  (Matrix.spectralNorm (centeredObsOp Ω p P.Lstar) ≤
      c₄ * ((Real.log n / p) * maxAbsNorm P.Lstar +
        Real.sqrt (Real.log n / p) *
          max P.Lstar.maxRowEuclideanNorm P.Lstarᵀ.maxRowEuclideanNorm)) ∧
    (Matrix.spectralNorm (centeredObsOp Ω p (Matrix.of fun _ _ ↦ (1 : ℝ))) ≤
      c₅ * Real.sqrt (n * Real.log n / p)) ∧
    ((∀ j : Fin n, ((Finset.univ.filter fun k : Fin n ↦ Ω j k = true).card : ℝ) ≤ 2 * p * n) ∧
      (∀ k : Fin n, ((Finset.univ.filter fun j : Fin n ↦ Ω j k = true).card : ℝ) ≤ 2 * p * n)) ∧
    (∀ t < T_max, ∀ m : Fin n,
      let Zrow := rmcLooL P.Lstar P.Sstar Ω T p β γ r (rowLOO m) t - P.Lstar
      let Vrow := rmcLooV P Ω T p β γ (rowLOO m) (t + 1)
      (centeredObsOp Ω p Zrow * Vrow).rowL2Norm m ≤
        (C₁₀ / 2) * (Real.sqrt (Real.log n / p) * Zrow.maxRowEuclideanNorm +
          (Real.log n / p) * maxAbsNorm Zrow) * Vrow.maxRowEuclideanNorm ∧
      let Zcol := (rmcLooL P.Lstar P.Sstar Ω T p β γ r (colLOO m) t - P.Lstar)ᵀ
      let Ucol := rmcLooU P Ω T p β γ (colLOO m) (t + 1)
      (centeredObsOp (fun j k ↦ Ω k j) p Zcol * Ucol).rowL2Norm m ≤
        (C₁₀ / 2) * (Real.sqrt (Real.log n / p) * Zcol.maxRowEuclideanNorm +
          (Real.log n / p) * maxAbsNorm Zcol) * Ucol.maxRowEuclideanNorm) ∧
    (∀ t, 1 ≤ t → t < T_max → ∀ m : Fin n,
      let Vt := rmcLooV P Ω T p β γ (rowLOO m) t
      let Vt1 := rmcLooV P Ω T p β γ (rowLOO m) (t + 1)
      Matrix.spectralNorm (Vtᵀ * rowCenteredDiag Ω p (fun _ ↦ true) m * Vt1) ≤
        (C₁₀ / 2) * (Real.sqrt (Real.log n / p) *
            max Vt1.maxRowEuclideanNorm Vt.maxRowEuclideanNorm +
          (Real.log n / p) * Vt.maxRowEuclideanNorm * Vt1.maxRowEuclideanNorm) ∧
      let Ut := rmcLooU P Ω T p β γ (colLOO m) t
      let Ut1 := rmcLooU P Ω T p β γ (colLOO m) (t + 1)
      Matrix.spectralNorm
          (Utᵀ * rowCenteredDiag (fun j k ↦ Ω k j) p (fun _ ↦ true) m * Ut1) ≤
        (C₁₀ / 2) * (Real.sqrt (Real.log n / p) *
            max Ut1.maxRowEuclideanNorm Ut.maxRowEuclideanNorm +
          (Real.log n / p) * Ut.maxRowEuclideanNorm * Ut1.maxRowEuclideanNorm))

theorem rmcGoodEvent_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ : ℝ) (T_max : ℕ) (c₄ c₅ C₁₀ : ℝ) :
    RMCGoodEvent P Ω T p β γ T_max c₄ c₅ C₁₀ ↔
      (Matrix.spectralNorm (centeredObsOp Ω p P.Lstar) ≤
          c₄ * ((Real.log n / p) * maxAbsNorm P.Lstar +
            Real.sqrt (Real.log n / p) *
              max P.Lstar.maxRowEuclideanNorm P.Lstarᵀ.maxRowEuclideanNorm)) ∧
        (Matrix.spectralNorm (centeredObsOp Ω p (Matrix.of fun _ _ ↦ (1 : ℝ))) ≤
          c₅ * Real.sqrt (n * Real.log n / p)) ∧
        ((∀ j : Fin n,
            ((Finset.univ.filter fun k : Fin n ↦ Ω j k = true).card : ℝ) ≤ 2 * p * n) ∧
          (∀ k : Fin n,
            ((Finset.univ.filter fun j : Fin n ↦ Ω j k = true).card : ℝ) ≤ 2 * p * n)) ∧
        (∀ t < T_max, ∀ m : Fin n,
          let Zrow := rmcLooL P.Lstar P.Sstar Ω T p β γ r (rowLOO m) t - P.Lstar
          let Vrow := rmcLooV P Ω T p β γ (rowLOO m) (t + 1)
          (centeredObsOp Ω p Zrow * Vrow).rowL2Norm m ≤
            (C₁₀ / 2) * (Real.sqrt (Real.log n / p) * Zrow.maxRowEuclideanNorm +
              (Real.log n / p) * maxAbsNorm Zrow) * Vrow.maxRowEuclideanNorm ∧
          let Zcol := (rmcLooL P.Lstar P.Sstar Ω T p β γ r (colLOO m) t - P.Lstar)ᵀ
          let Ucol := rmcLooU P Ω T p β γ (colLOO m) (t + 1)
          (centeredObsOp (fun j k ↦ Ω k j) p Zcol * Ucol).rowL2Norm m ≤
            (C₁₀ / 2) * (Real.sqrt (Real.log n / p) * Zcol.maxRowEuclideanNorm +
              (Real.log n / p) * maxAbsNorm Zcol) * Ucol.maxRowEuclideanNorm) ∧
        (∀ t, 1 ≤ t → t < T_max → ∀ m : Fin n,
          let Vt := rmcLooV P Ω T p β γ (rowLOO m) t
          let Vt1 := rmcLooV P Ω T p β γ (rowLOO m) (t + 1)
          Matrix.spectralNorm (Vtᵀ * rowCenteredDiag Ω p (fun _ ↦ true) m * Vt1) ≤
            (C₁₀ / 2) * (Real.sqrt (Real.log n / p) *
                max Vt1.maxRowEuclideanNorm Vt.maxRowEuclideanNorm +
              (Real.log n / p) * Vt.maxRowEuclideanNorm * Vt1.maxRowEuclideanNorm) ∧
          let Ut := rmcLooU P Ω T p β γ (colLOO m) t
          let Ut1 := rmcLooU P Ω T p β γ (colLOO m) (t + 1)
          Matrix.spectralNorm
              (Utᵀ * rowCenteredDiag (fun j k ↦ Ω k j) p (fun _ ↦ true) m * Ut1) ≤
            (C₁₀ / 2) * (Real.sqrt (Real.log n / p) *
                max Ut1.maxRowEuclideanNorm Ut.maxRowEuclideanNorm +
              (Real.log n / p) * Ut.maxRowEuclideanNorm * Ut1.maxRowEuclideanNorm)) := Iff.rfl

/-- Four-conjunct induction hypothesis at step `t ≥ 1`, comprising `(5a)–(5c)` of Theorem 2
together with the intermediate bound `\eqref{eq:WF_init_bound}` / `\eqref{eq:WF_induct_bound}`
recalled on `main.tex:925–928` for `\eqref{eq:S_F}` at step `t + 1`. -/
def RMCInductionHyp {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ μ C₁₀ C₀ : ℝ) (t : ℕ) : Prop :=
  (∀ i : Fin (2 * n + 1),
      Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i (t - 1)) ≤
        (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ t) ∧
    (∀ i : Fin (2 * n + 1),
      (rmcLooDelta P Ω T p β γ i t).maxRowEuclideanNorm ≤
        (5 * C₁₀ / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) ∧
    (∀ i m : Fin (2 * n + 1),
      frobNorm (rmcLooD P Ω T p β γ i m t) ≤
        (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) ∧
    (∀ m : Fin (2 * n + 1),
      frobNorm (Matrix.blockDilation
          (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 (t - 1) -
            rmcLooE P.Lstar P.Sstar Ω T p β γ r m (t - 1)) *
          rmcLooF P Ω T p β γ m t) ≤
        (2 * C₁₀ / C₀) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)

theorem rmcInductionHyp_def {n r : ℕ} (P : RMCProblem n r) (Ω : Fin n → Fin n → Bool)
    (T : ℝ → ℝ → ℝ) (p β γ μ C₁₀ C₀ : ℝ) (t : ℕ) :
    RMCInductionHyp P Ω T p β γ μ C₁₀ C₀ t ↔
      (∀ i : Fin (2 * n + 1),
          Matrix.spectralNorm (rmcLooE P.Lstar P.Sstar Ω T p β γ r i (t - 1)) ≤
            (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ t) ∧
        (∀ i : Fin (2 * n + 1),
          (rmcLooDelta P Ω T p β γ i t).maxRowEuclideanNorm ≤
            (5 * C₁₀ / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) ∧
        (∀ i m : Fin (2 * n + 1),
          frobNorm (rmcLooD P Ω T p β γ i m t) ≤
            (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) ∧
        (∀ m : Fin (2 * n + 1),
          frobNorm (Matrix.blockDilation
              (rmcLooE P.Lstar P.Sstar Ω T p β γ r 0 (t - 1) -
                rmcLooE P.Lstar P.Sstar Ω T p β γ r m (t - 1)) *
              rmcLooF P Ω T p β γ m t) ≤
            (2 * C₁₀ / C₀) * ((P.σr / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) := Iff.rfl

end EventsAndInduction

end Papers.arxiv_2407_19446
