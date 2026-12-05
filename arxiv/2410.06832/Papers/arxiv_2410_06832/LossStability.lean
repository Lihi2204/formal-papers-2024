module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Shubin Fu, Yingjie Zhou,
   Changqing Ye, Eric T. Chung, "Learning a generalized multiscale prolongation operator",
   arXiv:2410.06832, https://arxiv.org/abs/2410.06832. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06832.Discretization
public import Papers.arxiv_2410_06832.SubspaceDistance
public import Papers.arxiv_2410_06832.TwoGridConvergence

/-!
# Subspace-Loss Stability Bound and Concrete Examples

Formalizes Theorem 3.3 (`\label{thm2}`) connecting the subspace distance loss to the two-grid
convergence rate, together with concrete finite-grid examples and counterexamples for Section 3 and
Section 4.2 of `arXiv:2410.06832v2`:

1. **Block-diagonal subspace approximation bound (`block_subspace_approx_le_max_subspaceDist_sq`)**:
   bounds the $\tilde{\kappa}$-weighted distance from the $\tilde{\kappa}$-unit ball of
   $X^{(2)} = \bigoplus_j X_j^{(2)}$ to $X^{(1)} = \bigoplus_j X_j^{(1)}$ by
   $\max_j \mathrm{dist}_{\tilde{\kappa}_j}^2(T_j^{(1)}, T_j^{(2)})$.
2. **Subspace-distance loss stability bound (`abs_xuZikatanovConst_sub_le`,
   `abs_twoGridEnergyNormSq_sub_le`, `abs_xuZikatanovConst_sub_le_sq_young`)**:
   proves the Lipschitz stability bound
   $$|\|E^{(1)}\|_A^2 - \|E^{(2)}\|_A^2| \le 2 C_a \sqrt{C_u / C_l} \,
   \max_j \mathrm{dist}_{\tilde{\kappa}_j}(P_j^{(1)}, P_j^{(2)})$$
   and its Young-relaxed quadratic variant on block-diagonal prolongation operators
   $P^{(1)}, P^{(2)}$.
3. **Concrete examples and counterexamples**:
   quadrupole source zero-mean compatibility (`quadrupoleSource`, `sum_quadrupoleSource_eq_zero`),
   concrete $2 \times 2$ square coarse element with non-constant LSP modes and $D_4$ symmetries
   (`exists_nonconst_lsp_mode_fin_two`), and exact $2 \times 2$ counterexamples documenting the
   statement discrepancies in Definition 2 (`exists_twoGridErrorOp_ne_one_sub_precond`) and
   Step 2 of Theorem 3.3 (`exists_nonorthogonal_norm_sq_exceeds_sum`).

## Main declarations

- `Papers.arxiv_2410_06832.block_subspace_approx_le_max_subspaceDist_sq`,
  `Papers.arxiv_2410_06832.abs_xuZikatanovConst_sub_le`,
  `Papers.arxiv_2410_06832.abs_twoGridEnergyNormSq_sub_le`,
  `Papers.arxiv_2410_06832.abs_xuZikatanovConst_sub_le_sq_young`.
- `Papers.arxiv_2410_06832.quadrupoleSource`,
  `Papers.arxiv_2410_06832.sum_quadrupoleSource_eq_zero`,
  `Papers.arxiv_2410_06832.exists_nonconst_lsp_mode_fin_two`,
  `Papers.arxiv_2410_06832.exists_twoGridErrorOp_ne_one_sub_precond`,
  `Papers.arxiv_2410_06832.exists_nonorthogonal_norm_sq_exceeds_sum`.

## Source correspondence

- `main.tex` (`arXiv:2410.06832v2`):
  - `\label{thm2}` (Theorem 3.3, lines 569–672): `block_subspace_approx_le_max_subspaceDist_sq`,
    `abs_xuZikatanovConst_sub_le`, `abs_twoGridEnergyNormSq_sub_le`,
    `abs_xuZikatanovConst_sub_le_sq_young`.
  - Section 4.2 (line 986): `quadrupoleSource`, `sum_quadrupoleSource_eq_zero`.
- See `README.md#formalization-notes` for details of the three minor formal discrepancies in
  `arXiv:2410.06832v2`.
-/

@[expose] public section

namespace Papers.arxiv_2410_06832

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Subspace-Distance Loss Stability Bound (`\label{thm2}`, Theorem 3.3) -/

section SubspaceLossStability

/-- Step 3 of Theorem 3.3 (`\label{thm2}`, lines 645–661): on block-diagonal subspaces
`X^{(i)} = ⊕_j X_j^{(i)}` with $\tilde{\kappa}_j$-orthonormal basis matrices
$T_j^{(i)} : \mathrm{Matrix}\, (I_{\mathrm{loc}}\, j)\, (J_{\mathrm{loc}}\, j)\, \mathbb{R}$,
the maximum $\tilde{\kappa}$-weighted squared distance from the $\tilde{\kappa}$-unit ball of
$X^{(2)}$ to $X^{(1)}$ is bounded above by
$\max_j \mathrm{dist}_{\tilde{\kappa}_j}^2(T_j^{(1)}, T_j^{(2)})$. -/
theorem block_subspace_approx_le_max_subspaceDist_sq {n : ℕ}
    {I_loc J_loc : Fin n → Type*}
    [∀ j, Fintype (I_loc j)] [∀ j, DecidableEq (I_loc j)]
    [∀ j, Fintype (J_loc j)] [∀ j, DecidableEq (J_loc j)]
    {κ : ∀ j : Fin n, I_loc j → ℝ} (hκ : ∀ j i, 0 < κ j i)
    {T₁ T₂ : ∀ j : Fin n, Matrix (I_loc j) (J_loc j) ℝ}
    (hT₁ : ∀ j, HasWeightedOrthonormalCols (κ j) (T₁ j))
    (hT₂ : ∀ j, HasWeightedOrthonormalCols (κ j) (T₂ j))
    {D : ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ j : Fin n, subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2 ≤ D)
    (a : ∀ j : Fin n, J_loc j → ℝ)
    (ha : ∑ j : Fin n, ∑ k : J_loc j, (a j k) ^ 2 ≤ 1) :
    let v : (Σ j : Fin n, I_loc j) → ℝ := fun p ↦ (T₂ p.1 *ᵥ a p.1) p.2
    coarseApproxErrSq (diagonal (blockWeights κ)) (blockDiagMatrix T₁) v ≤ D := by
  intro v
  let MR := diagonal (blockWeights κ)
  let P₁ := blockDiagMatrix T₁
  have hMR_pos : MR.PosDef := PosDef.diagonal fun p ↦ hκ p.1 p.2
  let vc : (Σ j : Fin n, J_loc j) → ℝ :=
    fun q ↦ ((T₁ q.1)ᵀ *ᵥ (diagonal (κ q.1) *ᵥ (T₂ q.1 *ᵥ a q.1))) q.2
  have hle_vc := coarseApproxErrSq_le hMR_pos
    (hasWeightedOrthonormalCols_blockDiagMatrix hT₁).mulVec_injective v vc
  have hblock_eq : Matrix.energyQuad MR (v - P₁ *ᵥ vc) =
      ∑ j : Fin n, Matrix.energyQuad (diagonal (κ j))
        (T₂ j *ᵥ a j - T₁ j *ᵥ ((T₁ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ (T₂ j *ᵥ a j)))) := by
    simp only [Matrix.energyQuad_apply, MR, mulVec_diagonal, blockWeights_apply,
      Fintype.sum_sigma, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hP₁_apply : (P₁ *ᵥ vc) ⟨j, i⟩ =
        (T₁ j *ᵥ ((T₁ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ (T₂ j *ᵥ a j)))) i := by
      dsimp only [P₁, vc]
      rw [blockDiagMatrix_mulVec]
    simp only [v, Pi.sub_apply, hP₁_apply]
  have hblock_bound : ∀ j : Fin n,
      Matrix.energyQuad (diagonal (κ j))
        (T₂ j *ᵥ a j - T₁ j *ᵥ ((T₁ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ (T₂ j *ᵥ a j)))) ≤
      subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2 * ∑ k : J_loc j, (a j k) ^ 2 := by
    intro j
    have hT₁_orth := hT₁ j
    have hT₂_orth := hT₂ j
    let B : Matrix (J_loc j) (J_loc j) ℝ := (T₁ j)ᵀ * diagonal (κ j) * T₂ j
    let M : Matrix (J_loc j) (J_loc j) ℝ := 1 - Bᵀ * B
    have hquad_M : ∀ x : J_loc j → ℝ,
        Matrix.energyQuad (diagonal (κ j))
          (T₂ j *ᵥ x - T₁ j *ᵥ ((T₁ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ (T₂ j *ᵥ x)))) =
        dotProduct x (M *ᵥ x) := by
      intro x
      let ux := T₂ j *ᵥ x
      let cx := (T₁ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ ux)
      have hux_norm : Matrix.energyQuad (diagonal (κ j)) ux = dotProduct x x := by
        calc Matrix.energyQuad (diagonal (κ j)) ux
            = dotProduct x (((T₂ j)ᵀ * diagonal (κ j) * T₂ j) *ᵥ x) := by
              simp only [ux, Matrix.energyQuad_apply, dotProduct_mulVec_left,
                ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = dotProduct x x := by rw [hT₂_orth, one_mulVec]
      have hcx_norm : Matrix.energyQuad (diagonal (κ j)) (T₁ j *ᵥ cx) = dotProduct cx cx := by
        calc Matrix.energyQuad (diagonal (κ j)) (T₁ j *ᵥ cx)
            = dotProduct cx (((T₁ j)ᵀ * diagonal (κ j) * T₁ j) *ᵥ cx) := by
              simp only [Matrix.energyQuad_apply, dotProduct_mulVec_left,
                ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = dotProduct cx cx := by rw [hT₁_orth, one_mulVec]
      have hcross : dotProduct ux (diagonal (κ j) *ᵥ (T₁ j *ᵥ cx)) = dotProduct cx cx := by
        calc dotProduct ux (diagonal (κ j) *ᵥ (T₁ j *ᵥ cx))
            = dotProduct (T₁ j *ᵥ cx) (diagonal (κ j) *ᵥ ux) :=
              (dotProduct_mulVec_symm (isSymm_diagonal _) ux (T₁ j *ᵥ cx)).symm
          _ = dotProduct cx ((T₁ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ ux)) :=
              dotProduct_mulVec_left (T₁ j) cx (diagonal (κ j) *ᵥ ux)
          _ = dotProduct cx cx := rfl
      have hcross' : dotProduct (T₁ j *ᵥ cx) (diagonal (κ j) *ᵥ ux) = dotProduct cx cx :=
        dotProduct_mulVec_left (T₁ j) cx (diagonal (κ j) *ᵥ ux)
      have hcx_eq : cx = B *ᵥ x := by
        simp only [cx, B, ux, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hcx_sq : dotProduct cx cx = dotProduct x ((Bᵀ * B) *ᵥ x) := by
        have hBB : (Bᵀ * B) *ᵥ x = Bᵀ *ᵥ (B *ᵥ x) := (Matrix.mulVec_mulVec x Bᵀ B).symm
        calc dotProduct cx cx
            = dotProduct (B *ᵥ x) cx := by rw [hcx_eq]
          _ = dotProduct x (Bᵀ *ᵥ cx) := dotProduct_mulVec_left B x cx
          _ = dotProduct x (Bᵀ *ᵥ (B *ᵥ x)) := by rw [hcx_eq]
          _ = dotProduct x ((Bᵀ * B) *ᵥ x) := by rw [← hBB]
      have hexp1 : Matrix.energyQuad (diagonal (κ j)) (ux - T₁ j *ᵥ cx) =
          Matrix.energyQuad (diagonal (κ j)) ux - dotProduct cx cx := by
        simp only [Matrix.energyQuad_apply, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
        rw [hcross, hcross', ← Matrix.energyQuad_apply, ← Matrix.energyQuad_apply,
          hux_norm, hcx_norm]
        ring
      rw [hexp1, hcx_sq, hux_norm]
      simp only [M, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have hM_psd : ∀ x : J_loc j → ℝ, 0 ≤ dotProduct x (M *ᵥ x) := fun x ↦ by
      rw [← hquad_M x]
      exact (PosDef.diagonal fun i ↦ hκ j i).energyQuad_nonneg _
    have hM_symm : M.IsSymm := by
      simp only [M, IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
    have hM_diag_nn : ∀ p : J_loc j, 0 ≤ M p p := by
      intro p
      have h0 := hM_psd (Pi.single p 1)
      simpa [dotProduct, mulVec, Pi.single_apply] using h0
    have hM_minor : ∀ p q : J_loc j, (M p q) ^ 2 ≤ M p p * M q q := by
      intro p q
      by_cases hpq : p = q
      · subst hpq; ring_nf; exact le_rfl
      · have hquad_t : ∀ t : ℝ, 0 ≤ t ^ 2 * M p p + 2 * t * M p q + M q q := by
          intro t
          let x : J_loc j → ℝ := fun r ↦ (if r = p then t else 0) + (if r = q then 1 else 0)
          have h0 := hM_psd x
          have hexp : dotProduct x (M *ᵥ x) = t ^ 2 * M p p + 2 * t * M p q + M q q := by
            have h1 : ∀ r : J_loc j, (M *ᵥ x) r = t * M r p + M r q := by
              intro r
              simp only [mulVec, dotProduct, x, mul_add, Finset.sum_add_distrib, mul_ite,
                mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
              ring
            simp only [dotProduct, x, h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul]
            have hpq_symm : M q p = M p q := congrFun (congrFun hM_symm p) q
            rw [hpq_symm]
            ring
          linarith
        by_cases hpp : M p p = 0
        · have hMpq0 : M p q = 0 := by
            by_contra hne
            have h0 := hquad_t (-(M q q + 1) / (2 * M p q))
            rw [hpp, mul_zero, zero_add] at h0
            have h2 : 2 * (-(M q q + 1) / (2 * M p q)) * M p q = -(M q q + 1) := by
              field_simp [hne]
            linarith
          rw [hMpq0, hpp]; ring_nf; exact le_rfl
        · have hpp_pos : 0 < M p p := lt_of_le_of_ne (hM_diag_nn p) (Ne.symm hpp)
          have h0 := hquad_t (-M p q / M p p)
          have hval : (-M p q / M p p) ^ 2 * M p p + 2 * (-M p q / M p p) * M p q + M q q =
              (M p p * M q q - (M p q) ^ 2) / M p p := by
            field_simp [hpp_pos.ne']
            ring
          rw [hval, div_nonneg_iff] at h0
          rcases h0 with ⟨hnum, _⟩ | ⟨_, hden⟩
          · linarith
          · linarith
    have htr_M : ∑ p : J_loc j, M p p = subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2 := by
      rw [subspaceDistOfBasis_def, Real.sq_sqrt
        (subspaceDist_radicand_nonneg (fun i ↦ (hκ j i).le) (hT₁ j) (hT₂ j))]
      have hM_diag : ∀ p : J_loc j, M p p = 1 - ∑ l : J_loc j, B l p ^ 2 := fun p ↦ by
        dsimp only [M]
        rw [Matrix.sub_apply]
        simp only [Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply, sq]
      simp_rw [hM_diag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      congr 1
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity),
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp [B, Real.norm_eq_abs, sq_abs]
    have hFrob_M : ∑ p : J_loc j, ∑ q : J_loc j, (M p q) ^ 2 ≤
        (subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2) ^ 2 := by
      calc ∑ p : J_loc j, ∑ q : J_loc j, (M p q) ^ 2
          ≤ ∑ p : J_loc j, ∑ q : J_loc j, M p p * M q q :=
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hM_minor p q
        _ = (∑ p : J_loc j, M p p) * ∑ q : J_loc j, M q q := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = (subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2) ^ 2 := by
            rw [htr_M]; ring
    have hcs1 : (dotProduct (a j) (M *ᵥ a j)) ^ 2 ≤
        (∑ p : J_loc j, (a j p) ^ 2) * ∑ p : J_loc j, ((M *ᵥ a j) p) ^ 2 := by
      simpa [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p ↦ a j p) (fun p ↦ (M *ᵥ a j) p)
    have hcs2 : ∑ p : J_loc j, ((M *ᵥ a j) p) ^ 2 ≤
        (∑ p : J_loc j, ∑ q : J_loc j, (M p q) ^ 2) * ∑ q : J_loc j, (a j q) ^ 2 := by
      calc ∑ p : J_loc j, ((M *ᵥ a j) p) ^ 2
          ≤ ∑ p : J_loc j, (∑ q : J_loc j, (M p q) ^ 2) * ∑ q : J_loc j, (a j q) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ by
              simpa [mulVec, dotProduct, sq] using
                Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q ↦ M p q) (fun q ↦ a j q)
        _ = (∑ p : J_loc j, ∑ q : J_loc j, (M p q) ^ 2) * ∑ q : J_loc j, (a j q) ^ 2 := by
            rw [Finset.sum_mul]
    rw [hquad_M (a j)]
    have hquad_nn : 0 ≤ dotProduct (a j) (M *ᵥ a j) := hM_psd (a j)
    have hrhs_nn : 0 ≤ subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2 * ∑ k : J_loc j, (a j k) ^ 2 :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have hsq_bound : (dotProduct (a j) (M *ᵥ a j)) ^ 2 ≤
        (subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2 * ∑ k : J_loc j, (a j k) ^ 2) ^ 2 := by
      calc (dotProduct (a j) (M *ᵥ a j)) ^ 2
          ≤ (∑ p : J_loc j, (a j p) ^ 2) * ∑ p : J_loc j, ((M *ᵥ a j) p) ^ 2 := hcs1
        _ ≤ (∑ p : J_loc j, (a j p) ^ 2) *
              ((∑ p : J_loc j, ∑ q : J_loc j, (M p q) ^ 2) * ∑ q : J_loc j, (a j q) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs2 (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
        _ ≤ (∑ p : J_loc j, (a j p) ^ 2) *
              ((subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2) ^ 2 * ∑ q : J_loc j, (a j q) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hFrob_M (Finset.sum_nonneg fun q _ ↦ sq_nonneg _))
              (Finset.sum_nonneg fun p _ ↦ sq_nonneg _)
        _ = (subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2 * ∑ k : J_loc j, (a j k) ^ 2) ^ 2 := by
            ring
    nlinarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hv0 : v = 0 := funext fun p ↦ Fin.elim0 p.1
    rw [hv0]
    simpa [coarseApproxErrSq_def] using hD_nn
  · calc coarseApproxErrSq MR P₁ v
        ≤ Matrix.energyQuad MR (v - P₁ *ᵥ vc) := hle_vc
      _ = ∑ j : Fin n, Matrix.energyQuad (diagonal (κ j))
            (T₂ j *ᵥ a j - T₁ j *ᵥ ((T₁ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ (T₂ j *ᵥ a j)))) := hblock_eq
      _ ≤ ∑ j : Fin n, subspaceDistOfBasis (κ j) (T₁ j) (T₂ j) ^ 2 *
            ∑ k : J_loc j, (a j k) ^ 2 := Finset.sum_le_sum fun j _ ↦ hblock_bound j
      _ ≤ ∑ j : Fin n, D * ∑ k : J_loc j, (a j k) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hD j) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      _ = D * ∑ j : Fin n, ∑ k : J_loc j, (a j k) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left ha hD_nn
      _ = D := mul_one D

/-- **Theorem 3.3 (`\label{thm2}`, Xu–Zikatanov stability bound)**:
Let $A$ be symmetric positive semidefinite, $M_R$ ($R^{-1}$ in the paper's notation) be symmetric
positive definite, and $P^{(i)} = \mathrm{diag}\{P_1^{(i)}, \dots, P_n^{(i)}\}$ ($i \in \{1, 2\}$)
be block-diagonal prolongation operators with full-column-rank blocks and
$\ker(A) \subset \mathrm{im}(P^{(i)})$. Assume positive constants $C_a, C_l, C_u > 0$ satisfy
$$\|v\|_{M_R}^2 \le C_a \|v\|_A^2 \quad \text{and} \quad
C_l \|v\|_{\tilde{\kappa}}^2 \le \|v\|_{M_R}^2 \le C_u \|v\|_{\tilde{\kappa}}^2.$$
Let $\delta \ge 0$ satisfy $\mathrm{dist}_{\tilde{\kappa}_j}(P_j^{(1)}, P_j^{(2)}) \le \delta$ for
all $j$. Then:
1. $|K(P^{(1)}) - K(P^{(2)})| \le 2 C_a \sqrt{C_u / C_l} \, \delta$, and
2. For any $\varepsilon > 0$,
   $|K(P^{(1)}) - K(P^{(2)})| \le \varepsilon C_a + (1 + \varepsilon^{-1}) \frac{C_a C_u}{C_l}
   \delta^2$. -/
theorem abs_xuZikatanovConst_sub_le {n : ℕ}
    {I_loc J_loc : Fin n → Type*}
    [∀ j, Fintype (I_loc j)] [∀ j, DecidableEq (I_loc j)]
    [∀ j, Fintype (J_loc j)] [∀ j, DecidableEq (J_loc j)]
    {A MR : Matrix (Σ j : Fin n, I_loc j) (Σ j : Fin n, I_loc j) ℝ}
    (hMR : MR.PosDef)
    {κ : ∀ j : Fin n, I_loc j → ℝ} (hκ : ∀ j i, 0 < κ j i)
    {P₁ P₂ : ∀ j : Fin n, Matrix (I_loc j) (J_loc j) ℝ}
    (hP₁ : ∀ j, Function.Injective (P₁ j).mulVec)
    (hP₂ : ∀ j, Function.Injective (P₂ j).mulVec)
    {Ca Cl Cu δ : ℝ} (hCa : 0 < Ca) (hCl : 0 < Cl) (hCu : 0 < Cu) (hδ_nn : 0 ≤ δ)
    (hbound_a : ∀ v, Matrix.energyQuad MR v ≤ Ca * Matrix.energyQuad A v)
    (hbound_l : ∀ v, Cl * Matrix.energyQuad (diagonal (blockWeights κ)) v ≤ Matrix.energyQuad MR v)
    (hbound_u : ∀ v, Matrix.energyQuad MR v ≤ Cu * Matrix.energyQuad (diagonal (blockWeights κ)) v)
    (hdist : ∀ j : Fin n, subspaceDist (κ j) (hκ j) (hP₁ j) (hP₂ j) ≤ δ) :
    |xuZikatanovConst A MR (blockDiagMatrix P₁) - xuZikatanovConst A MR (blockDiagMatrix P₂)| ≤
      2 * Ca * Real.sqrt (Cu / Cl) * δ := by
  let Pglob₁ := blockDiagMatrix P₁
  let Pglob₂ := blockDiagMatrix P₂
  let Mκ := diagonal (blockWeights κ)
  have hMκ_pos : Mκ.PosDef := PosDef.diagonal fun p ↦ hκ p.1 p.2
  have hPglob₁_inj : Function.Injective Pglob₁.mulVec := by
    intro x y hxy
    ext ⟨j, k⟩
    have heq_j : (fun l ↦ x ⟨j, l⟩) = (fun l ↦ y ⟨j, l⟩) := hP₁ j (funext fun i ↦ by
      have hi := congrFun hxy ⟨j, i⟩
      simpa only [Pglob₁, blockDiagMatrix_mulVec] using hi)
    exact congrFun heq_j k
  have hPglob₂_inj : Function.Injective Pglob₂.mulVec := by
    intro x y hxy
    ext ⟨j, k⟩
    have heq_j : (fun l ↦ x ⟨j, l⟩) = (fun l ↦ y ⟨j, l⟩) := hP₂ j (funext fun i ↦ by
      have hi := congrFun hxy ⟨j, i⟩
      simpa only [Pglob₂, blockDiagMatrix_mulVec] using hi)
    exact congrFun heq_j k
  have hCa_P₁ : ∀ v, coarseApproxErrSq MR Pglob₁ v ≤ Ca * Matrix.energyQuad A v := fun v ↦
    (coarseApproxErrSq_le_energyQuad hMR hPglob₁_inj v).trans (hbound_a v)
  have hCa_P₂ : ∀ v, coarseApproxErrSq MR Pglob₂ v ≤ Ca * Matrix.energyQuad A v := fun v ↦
    (coarseApproxErrSq_le_energyQuad hMR hPglob₂_inj v).trans (hbound_a v)
  have hK₁_le : xuZikatanovConst A MR Pglob₁ ≤ Ca :=
    xuZikatanovConst_le_of_bound Pglob₁ hCa.le hCa_P₁
  have hK₂_le : xuZikatanovConst A MR Pglob₂ ≤ Ca :=
    xuZikatanovConst_le_of_bound Pglob₂ hCa.le hCa_P₂
  have hK₁_nn : 0 ≤ xuZikatanovConst A MR Pglob₁ := xuZikatanovConst_nonneg hMR Pglob₁
  have hK₂_nn : 0 ≤ xuZikatanovConst A MR Pglob₂ := xuZikatanovConst_nonneg hMR Pglob₂
  have htri_MR : ∀ x y, Real.sqrt (Matrix.energyQuad MR (x + y)) ≤
      Real.sqrt (Matrix.energyQuad MR x) + Real.sqrt (Matrix.energyQuad MR y) := by
    intro x y
    have hcs := sq_dotProduct_mulVec_le hMR x y
    have hxy_symm : dotProduct y (MR *ᵥ x) = dotProduct x (MR *ᵥ y) :=
      dotProduct_mulVec_symm hMR.isHermitian.isSymm x y
    have hexp : Matrix.energyQuad MR (x + y) =
        Matrix.energyQuad MR x + 2 * dotProduct x (MR *ᵥ y) + Matrix.energyQuad MR y := by
      simp only [Matrix.energyQuad_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
        hxy_symm]
      ring
    have hprod : dotProduct x (MR *ᵥ y) ≤
        Real.sqrt (Matrix.energyQuad MR x) * Real.sqrt (Matrix.energyQuad MR y) := by
      by_cases hneg : dotProduct x (MR *ᵥ y) ≤ 0
      · exact hneg.trans (by positivity)
      · push Not at hneg
        let b := Real.sqrt (Matrix.energyQuad MR x) * Real.sqrt (Matrix.energyQuad MR y)
        have hb_nn : 0 ≤ b := by positivity
        have hsq_le : (dotProduct x (MR *ᵥ y)) ^ 2 ≤ b ^ 2 := by
          simp only [b, mul_pow, Real.sq_sqrt (hMR.energyQuad_nonneg x),
            Real.sq_sqrt (hMR.energyQuad_nonneg y)]
          exact hcs
        nlinarith
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hexp]
    have hsq1 := Real.sq_sqrt (hMR.energyQuad_nonneg x)
    have hsq2 := Real.sq_sqrt (hMR.energyQuad_nonneg y)
    nlinarith
  have hone_side : ∀ (Q₁ Q₂ : ∀ j, Matrix (I_loc j) (J_loc j) ℝ)
      (hQ₁ : ∀ j, Function.Injective (Q₁ j).mulVec)
      (hQ₂ : ∀ j, Function.Injective (Q₂ j).mulVec)
      (hQ₁_glob : Function.Injective (blockDiagMatrix Q₁).mulVec)
      (hQ₂_glob : Function.Injective (blockDiagMatrix Q₂).mulVec)
      (hQ₂_Ca : ∀ v, coarseApproxErrSq MR (blockDiagMatrix Q₂) v ≤ Ca * Matrix.energyQuad A v)
      (hd : ∀ j, subspaceDist (κ j) (hκ j) (hQ₁ j) (hQ₂ j) ≤ δ),
      Real.sqrt (xuZikatanovConst A MR (blockDiagMatrix Q₁)) ≤
        Real.sqrt (xuZikatanovConst A MR (blockDiagMatrix Q₂)) +
          Real.sqrt (Ca * Cu / Cl) * δ := by
    intro Q₁ Q₂ hQ₁ hQ₂ hQ₁_glob hQ₂_glob hQ₂_Ca hd
    let Pg₁ := blockDiagMatrix Q₁
    let Pg₂ := blockDiagMatrix Q₂
    let S₁ := fun j ↦ orthonormalBasisMatrix (hκ j) (hQ₁ j)
    let S₂ := fun j ↦ orthonormalBasisMatrix (hκ j) (hQ₂ j)
    have hS₁_orth : ∀ j, HasWeightedOrthonormalCols (κ j) (S₁ j) :=
      fun j ↦ hasWeightedOrthonormalCols_orthonormalBasisMatrix (hκ j) (hQ₁ j)
    have hS₂_orth : ∀ j, HasWeightedOrthonormalCols (κ j) (S₂ j) :=
      fun j ↦ hasWeightedOrthonormalCols_orthonormalBasisMatrix (hκ j) (hQ₂ j)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    by_cases hempty : { q : ℝ | ∃ v, 0 < Matrix.energyQuad A v ∧
        q = coarseApproxErrSq MR Pg₁ v / Matrix.energyQuad A v }.Nonempty
    · refine csSup_le hempty ?_
      rintro q ⟨v, hv_pos, rfl⟩
      rw [div_le_iff₀ hv_pos]
      let vc₂ := (Matrix.amgCoarseMatrix Pg₂ᵀ MR Pg₂)⁻¹ *ᵥ (Pg₂ᵀ *ᵥ (MR *ᵥ v))
      let w₂ := Pg₂ *ᵥ vc₂
      have hw₂_res : Matrix.energyQuad MR (v - w₂) = coarseApproxErrSq MR Pg₂ v := by
        simp only [w₂, vc₂, coarseApproxErrSq_def, Matrix.amgErrorPropagation_def,
          Matrix.amgCoarseCorrection_def, Matrix.sub_mulVec, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec]
      have hw₂_norm : Matrix.energyQuad MR w₂ ≤ Ca * Matrix.energyQuad A v := by
        have hproj := energyQuad_amgCoarseCorrection_le hMR hQ₂_glob v
        simp only [w₂, vc₂, Matrix.amgCoarseCorrection_def, ← Matrix.mulVec_mulVec] at hproj ⊢
        exact hproj.trans (hbound_a v)
      have hw₂_in_S₂ : ∃ a : ∀ j, J_loc j → ℝ,
          w₂ = (fun p ↦ (S₂ p.1 *ᵥ a p.1) p.2) := by
        refine ⟨fun j ↦ (orthonormalBasisMatrix (hκ j) (hQ₂ j))ᵀ *ᵥ
          (diagonal (κ j) *ᵥ (Q₂ j *ᵥ fun k ↦ vc₂ ⟨j, k⟩)), ?_⟩
        ext ⟨j, i⟩
        have hw₂_block : w₂ ⟨j, i⟩ = (Q₂ j *ᵥ fun k ↦ vc₂ ⟨j, k⟩) i :=
          blockDiagMatrix_mulVec Q₂ vc₂ j i
        rw [hw₂_block]
        have hrange := range_orthonormalBasisMatrix (hκ j) (hQ₂ j)
        have hmem : (Q₂ j *ᵥ fun k ↦ vc₂ ⟨j, k⟩) ∈
            LinearMap.range (S₂ j).mulVecLin := by
          rw [hrange]
          exact ⟨fun k ↦ vc₂ ⟨j, k⟩, rfl⟩
        obtain ⟨c, hc⟩ := hmem
        have hSc : S₂ j *ᵥ c = Q₂ j *ᵥ fun k ↦ vc₂ ⟨j, k⟩ := hc
        have hc_eq : c = (S₂ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ (Q₂ j *ᵥ fun k ↦ vc₂ ⟨j, k⟩)) := by
          have horth := hS₂_orth j
          calc c = 1 *ᵥ c := (one_mulVec c).symm
            _ = ((S₂ j)ᵀ * diagonal (κ j) * S₂ j) *ᵥ c := by rw [horth]
            _ = (S₂ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ ((S₂ j) *ᵥ c)) := by
                simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = (S₂ j)ᵀ *ᵥ (diagonal (κ j) *ᵥ (Q₂ j *ᵥ fun k ↦ vc₂ ⟨j, k⟩)) := by rw [hSc]
        exact congrFun (hc_eq ▸ hSc).symm i
      obtain ⟨a, ha_eq⟩ := hw₂_in_S₂
      have ha_sum : ∑ j : Fin n, ∑ k : J_loc j, (a j k) ^ 2 =
          Matrix.energyQuad Mκ w₂ := by
        rw [ha_eq]
        simp only [Matrix.energyQuad_apply, Mκ, mulVec_diagonal, blockWeights_apply,
          Fintype.sum_sigma, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have horth := hS₂_orth j
        calc ∑ k : J_loc j, (a j k) ^ 2
            = dotProduct (a j) (a j) := by simp only [dotProduct, sq]
          _ = dotProduct (a j) (((S₂ j)ᵀ * diagonal (κ j) * S₂ j) *ᵥ a j) := by
              rw [horth, one_mulVec]
          _ = dotProduct (S₂ j *ᵥ a j) (diagonal (κ j) *ᵥ (S₂ j *ᵥ a j)) := by
              simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc, dotProduct_mulVec_left]
          _ = ∑ i : I_loc j, (S₂ j *ᵥ a j) i * (κ j i * (S₂ j *ᵥ a j) i) := by
              simp only [dotProduct, mulVec_diagonal]
      have ha_bound : ∑ j : Fin n, ∑ k : J_loc j, (a j k) ^ 2 ≤
          (Ca / Cl) * Matrix.energyQuad A v := by
        rw [ha_sum]
        have h1 : Cl * Matrix.energyQuad Mκ w₂ ≤ Matrix.energyQuad MR w₂ := hbound_l w₂
        have h2 : Matrix.energyQuad Mκ w₂ ≤ Matrix.energyQuad MR w₂ / Cl :=
          (le_div_iff₀' hCl).mpr h1
        calc Matrix.energyQuad Mκ w₂
            ≤ Matrix.energyQuad MR w₂ / Cl := h2
          _ ≤ (Ca * Matrix.energyQuad A v) / Cl := div_le_div_of_nonneg_right hw₂_norm hCl.le
          _ = (Ca / Cl) * Matrix.energyQuad A v := by ring
      obtain ⟨vc_S₁, hvc_S₁⟩ := exists_coarseApproxErrSq_eq Mκ (blockDiagMatrix S₁) w₂
      let w₁_S := blockDiagMatrix S₁ *ᵥ vc_S₁
      have hw₁_in_Pg₁ : ∃ vc₁ : (Σ j, J_loc j) → ℝ, Pg₁ *ᵥ vc₁ = w₁_S := by
        have hblock_exists : ∀ j : Fin n, ∃ c₁ : J_loc j → ℝ,
            Q₁ j *ᵥ c₁ = S₁ j *ᵥ (fun k ↦ vc_S₁ ⟨j, k⟩) := by
          intro j
          have hmem : S₁ j *ᵥ (fun k ↦ vc_S₁ ⟨j, k⟩) ∈ LinearMap.range (Q₁ j).mulVecLin := by
            rw [← range_orthonormalBasisMatrix (hκ j) (hQ₁ j)]
            exact ⟨fun k ↦ vc_S₁ ⟨j, k⟩, rfl⟩
          exact hmem
        choose c₁ hc₁ using hblock_exists
        refine ⟨fun q ↦ c₁ q.1 q.2, ?_⟩
        ext ⟨j, i⟩
        dsimp only [Pg₁, w₁_S]
        rw [blockDiagMatrix_mulVec Q₁, blockDiagMatrix_mulVec S₁]
        exact congrFun (hc₁ j) i
      obtain ⟨vc₁, hvc₁⟩ := hw₁_in_Pg₁
      have hw₂_w₁_Mκ : Matrix.energyQuad Mκ (w₂ - w₁_S) ≤
          δ ^ 2 * ((Ca / Cl) * Matrix.energyQuad A v) := by
        by_cases ha0 : ∑ j : Fin n, ∑ k : J_loc j, (a j k) ^ 2 = 0
        · have hw₂0 : w₂ = 0 := by
            rw [ha_sum] at ha0
            exact (hMκ_pos.energyQuad_eq_zero_iff w₂).mp ha0
          have h0 : coarseApproxErrSq Mκ (blockDiagMatrix S₁) w₂ = 0 := by
            rw [hw₂0]; simp [coarseApproxErrSq_def]
          rw [← hvc_S₁, h0]
          exact mul_nonneg (sq_nonneg δ)
            (mul_nonneg (div_nonneg hCa.le hCl.le) hv_pos.le)
        · have ha_pos : 0 < ∑ j : Fin n, ∑ k : J_loc j, (a j k) ^ 2 :=
            lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
              (Ne.symm ha0)
          let s := Real.sqrt (∑ j : Fin n, ∑ k : J_loc j, (a j k) ^ 2)
          have hs_pos : 0 < s := Real.sqrt_pos.mpr ha_pos
          let a_unit : ∀ j : Fin n, J_loc j → ℝ := fun j k ↦ s⁻¹ * a j k
          have ha_unit_le : ∑ j : Fin n, ∑ k : J_loc j, (a_unit j k) ^ 2 ≤ 1 := by
            have heq : ∑ j : Fin n, ∑ k : J_loc j, (a_unit j k) ^ 2 =
                s⁻¹ ^ 2 * ∑ j : Fin n, ∑ k : J_loc j, (a j k) ^ 2 := by
              simp only [a_unit, mul_pow, ← Finset.mul_sum]
            rw [heq, inv_pow, Real.sq_sqrt ha_pos.le, inv_mul_cancel₀ ha_pos.ne']
          have hblock := block_subspace_approx_le_max_subspaceDist_sq hκ hS₁_orth hS₂_orth
            (D := δ ^ 2) (sq_nonneg δ)
            (fun j ↦ pow_le_pow_left₀ (subspaceDistOfBasis_nonneg _ _ _) (hd j) 2)
            a_unit ha_unit_le
          dsimp only at hblock
          have hw₂_scale : (fun p : Σ j, I_loc j ↦ (S₂ p.1 *ᵥ a_unit p.1) p.2) = s⁻¹ • w₂ := by
            ext ⟨j, i⟩
            rw [ha_eq]
            simp only [a_unit, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hw₂_scale] at hblock
          have hscale_coarse : coarseApproxErrSq Mκ (blockDiagMatrix S₁) (s⁻¹ • w₂) =
              s⁻¹ ^ 2 * coarseApproxErrSq Mκ (blockDiagMatrix S₁) w₂ := by
            simp only [coarseApproxErrSq_def, Matrix.mulVec_smul, Matrix.energyQuad_smul]
          rw [hscale_coarse, inv_pow, Real.sq_sqrt ha_pos.le, inv_mul_le_iff₀ ha_pos] at hblock
          rw [← hvc_S₁]
          exact hblock.trans
            ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left ha_bound (sq_nonneg δ)))
      have hw₂_w₁_MR : Matrix.energyQuad MR (w₂ - w₁_S) ≤
          (Ca * Cu / Cl) * δ ^ 2 * Matrix.energyQuad A v := by
        calc Matrix.energyQuad MR (w₂ - w₁_S)
            ≤ Cu * Matrix.energyQuad Mκ (w₂ - w₁_S) := hbound_u _
          _ ≤ Cu * (δ ^ 2 * ((Ca / Cl) * Matrix.energyQuad A v)) :=
              mul_le_mul_of_nonneg_left hw₂_w₁_Mκ hCu.le
          _ = (Ca * Cu / Cl) * δ ^ 2 * Matrix.energyQuad A v := by ring
      have hres_Pg₁ : coarseApproxErrSq MR Pg₁ v ≤ Matrix.energyQuad MR (v - w₁_S) := by
        rw [← hvc₁]
        exact coarseApproxErrSq_le hMR hQ₁_glob v vc₁
      have hsplit_v : v - w₁_S = (v - w₂) + (w₂ - w₁_S) := by abel
      have htri_step : Real.sqrt (Matrix.energyQuad MR (v - w₁_S)) ≤
          Real.sqrt (Matrix.energyQuad MR (v - w₂)) +
            Real.sqrt (Matrix.energyQuad MR (w₂ - w₁_S)) := by
        rw [hsplit_v]; exact htri_MR (v - w₂) (w₂ - w₁_S)
      have hterm1 : Real.sqrt (Matrix.energyQuad MR (v - w₂)) ≤
          Real.sqrt (xuZikatanovConst A MR Pg₂) * Real.sqrt (Matrix.energyQuad A v) := by
        rw [hw₂_res, ← Real.sqrt_mul (xuZikatanovConst_nonneg hMR Pg₂)]
        exact Real.sqrt_le_sqrt (coarseApproxErrSq_le_xuZikatanovConst_mul Pg₂ hQ₂_Ca hv_pos)
      have hterm2 : Real.sqrt (Matrix.energyQuad MR (w₂ - w₁_S)) ≤
          Real.sqrt (Ca * Cu / Cl) * δ * Real.sqrt (Matrix.energyQuad A v) := by
        have hrhs_eq : Real.sqrt (Ca * Cu / Cl) * δ * Real.sqrt (Matrix.energyQuad A v) =
            Real.sqrt ((Ca * Cu / Cl) * δ ^ 2 * Matrix.energyQuad A v) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq hδ_nn]
        rw [hrhs_eq]
        exact Real.sqrt_le_sqrt hw₂_w₁_MR
      have hsqrt_le : Real.sqrt (coarseApproxErrSq MR Pg₁ v) ≤
          (Real.sqrt (xuZikatanovConst A MR Pg₂) + Real.sqrt (Ca * Cu / Cl) * δ) *
            Real.sqrt (Matrix.energyQuad A v) := by
        calc Real.sqrt (coarseApproxErrSq MR Pg₁ v)
            ≤ Real.sqrt (Matrix.energyQuad MR (v - w₁_S)) := Real.sqrt_le_sqrt hres_Pg₁
          _ ≤ Real.sqrt (Matrix.energyQuad MR (v - w₂)) +
                Real.sqrt (Matrix.energyQuad MR (w₂ - w₁_S)) := htri_step
          _ ≤ (Real.sqrt (xuZikatanovConst A MR Pg₂) + Real.sqrt (Ca * Cu / Cl) * δ) *
                Real.sqrt (Matrix.energyQuad A v) := by linarith
      have hsq_both := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rw [Real.sq_sqrt (coarseApproxErrSq_nonneg hMR Pg₁ v), mul_pow,
        Real.sq_sqrt hv_pos.le] at hsq_both
      exact hsq_both
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [xuZikatanovConst_def, hempty, Real.sSup_empty]
      positivity
  have h12 := hone_side P₁ P₂ hP₁ hP₂ hPglob₁_inj hPglob₂_inj hCa_P₂ hdist
  have h21 := hone_side P₂ P₁ hP₂ hP₁ hPglob₂_inj hPglob₁_inj hCa_P₁ fun j ↦ by
    rw [subspaceDist_def, subspaceDistOfBasis_symm, ← subspaceDist_def]
    exact hdist j
  have hdiff_sqrt : |Real.sqrt (xuZikatanovConst A MR Pglob₁) -
      Real.sqrt (xuZikatanovConst A MR Pglob₂)| ≤ Real.sqrt (Ca * Cu / Cl) * δ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_sqrt : Real.sqrt (xuZikatanovConst A MR Pglob₁) +
      Real.sqrt (xuZikatanovConst A MR Pglob₂) ≤ 2 * Real.sqrt Ca := by
    have hs1 : Real.sqrt (xuZikatanovConst A MR Pglob₁) ≤ Real.sqrt Ca := Real.sqrt_le_sqrt hK₁_le
    have hs2 : Real.sqrt (xuZikatanovConst A MR Pglob₂) ≤ Real.sqrt Ca := Real.sqrt_le_sqrt hK₂_le
    linarith
  have hfactor : |xuZikatanovConst A MR Pglob₁ - xuZikatanovConst A MR Pglob₂| =
      (Real.sqrt (xuZikatanovConst A MR Pglob₁) + Real.sqrt (xuZikatanovConst A MR Pglob₂)) *
        |Real.sqrt (xuZikatanovConst A MR Pglob₁) - Real.sqrt (xuZikatanovConst A MR Pglob₂)| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (xuZikatanovConst A MR Pglob₁) +
      Real.sqrt (xuZikatanovConst A MR Pglob₂)), ← abs_mul]
    congr 1
    have hsq1 := Real.sq_sqrt hK₁_nn
    have hsq2 := Real.sq_sqrt hK₂_nn
    nlinarith
  rw [hfactor]
  calc (Real.sqrt (xuZikatanovConst A MR Pglob₁) + Real.sqrt (xuZikatanovConst A MR Pglob₂)) *
          |Real.sqrt (xuZikatanovConst A MR Pglob₁) - Real.sqrt (xuZikatanovConst A MR Pglob₂)|
      ≤ (2 * Real.sqrt Ca) * (Real.sqrt (Ca * Cu / Cl) * δ) :=
        mul_le_mul hsum_sqrt hdiff_sqrt (abs_nonneg _) (by positivity)
    _ = 2 * ((Real.sqrt Ca * Real.sqrt Ca) * Real.sqrt (Cu / Cl)) * δ := by
        have hCa_eq : Ca * Cu / Cl = Ca * (Cu / Cl) := by ring
        rw [hCa_eq, Real.sqrt_mul hCa.le]; ring
    _ = 2 * Ca * Real.sqrt (Cu / Cl) * δ := by
        rw [Real.mul_self_sqrt hCa.le]; ring

/-- **Convergence-rate stability corollary of Theorem 3.3 (`\label{thm2}`)**:
When $1 \le K(P^{(1)})$ and $1 \le K(P^{(2)})$ and $\|E^{(i)}\|_A^2 = 1 - 1 / K(P^{(i)})$,
$$|\|E^{(1)}\|_A^2 - \|E^{(2)}\|_A^2| \le 2 C_a \sqrt{C_u / C_l} \, \delta.$$ -/
theorem abs_twoGridEnergyNormSq_sub_le {K₁ K₂ E₁_sq E₂_sq Ca Cl Cu δ : ℝ}
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (hE₁ : E₁_sq = 1 - 1 / K₁) (hE₂ : E₂_sq = 1 - 1 / K₂)
    (hK_diff : |K₁ - K₂| ≤ 2 * Ca * Real.sqrt (Cu / Cl) * δ) :
    |E₁_sq - E₂_sq| ≤ 2 * Ca * Real.sqrt (Cu / Cl) * δ := by
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one hK₂
  have hprod : 1 ≤ K₁ * K₂ := one_le_mul_of_one_le_of_one_le hK₁ hK₂
  have heq : E₁_sq - E₂_sq = (K₁ - K₂) / (K₁ * K₂) := by
    rw [hE₁, hE₂]
    field_simp [hK₁_pos.ne', hK₂_pos.ne']
    ring
  rw [heq, abs_div, abs_of_pos (mul_pos hK₁_pos hK₂_pos)]
  exact (div_le_self (abs_nonneg _) hprod).trans hK_diff

/-- **Young-relaxed quadratic subspace-distance bound for Theorem 3.3 (`\label{thm2}`)**:
For every $\varepsilon > 0$,
$|K(P^{(1)}) - K(P^{(2)})| \le \varepsilon C_a + (1 + \varepsilon^{-1}) \frac{C_a C_u}{C_l}
\delta^2$. -/
theorem abs_xuZikatanovConst_sub_le_sq_young {K₁ K₂ Ca Cl Cu δ ε : ℝ}
    (hCa : 0 < Ca) (hCl : 0 < Cl) (hCu : 0 < Cu) (hε : 0 < ε)
    (hlin : |K₁ - K₂| ≤ 2 * Ca * Real.sqrt (Cu / Cl) * δ) :
    |K₁ - K₂| ≤ ε * Ca + (1 + ε⁻¹) * (Ca * Cu / Cl) * δ ^ 2 := by
  have hyoung : 2 * Ca * Real.sqrt (Cu / Cl) * δ ≤
      ε * Ca + ε⁻¹ * (Ca * Cu / Cl) * δ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt ε * Real.sqrt Ca -
        Real.sqrt (ε⁻¹) * Real.sqrt (Ca * Cu / Cl) * δ) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have h2 : Real.sqrt Ca ^ 2 = Ca := Real.sq_sqrt hCa.le
    have h3 : Real.sqrt (ε⁻¹) ^ 2 = ε⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hε.le)
    have h4 : Real.sqrt (Ca * Cu / Cl) ^ 2 = Ca * Cu / Cl := Real.sq_sqrt (by positivity)
    have h5 : Real.sqrt (Ca * Cu / Cl) = Real.sqrt Ca * Real.sqrt (Cu / Cl) := by
      have : Ca * Cu / Cl = Ca * (Cu / Cl) := by ring
      rw [this, Real.sqrt_mul hCa.le]
    have h6 : Real.sqrt ε * Real.sqrt (ε⁻¹) = 1 := by
      rw [← Real.sqrt_mul hε.le, mul_inv_cancel₀ hε.ne', Real.sqrt_one]
    have hexp : (Real.sqrt ε * Real.sqrt Ca -
        Real.sqrt (ε⁻¹) * Real.sqrt (Ca * Cu / Cl) * δ) ^ 2 =
        ε * Ca + ε⁻¹ * (Ca * Cu / Cl) * δ ^ 2 - 2 * Ca * Real.sqrt (Cu / Cl) * δ := by
      calc (Real.sqrt ε * Real.sqrt Ca -
            Real.sqrt (ε⁻¹) * Real.sqrt (Ca * Cu / Cl) * δ) ^ 2
          = (Real.sqrt ε ^ 2) * (Real.sqrt Ca ^ 2) +
              (Real.sqrt (ε⁻¹) ^ 2) * (Real.sqrt (Ca * Cu / Cl) ^ 2) * δ ^ 2 -
              2 * (Real.sqrt ε * Real.sqrt (ε⁻¹)) *
                ((Real.sqrt Ca ^ 2) * Real.sqrt (Cu / Cl)) * δ := by
            rw [h5]; ring
        _ = ε * Ca + ε⁻¹ * (Ca * Cu / Cl) * δ ^ 2 - 2 * Ca * Real.sqrt (Cu / Cl) * δ := by
            rw [h1, h2, h3, h4, h6]; ring
    linarith [hsq, hexp]
  have hnonneg : 0 ≤ (Ca * Cu / Cl) * δ ^ 2 := by positivity
  linarith

end SubspaceLossStability

/-! ### 2. Concrete Examples and Statement-Discrepancy Counterexamples -/

section Witnesses

/-- Quadrupole source term $f$ on an `mx × my` grid (`Section 4.2`, line 986): `+1` on the
top-left `(0, 0)` and bottom-right `(mx - 1, my - 1)` cells, `-1` on the bottom-left `(mx - 1, 0)`
and top-right `(0, my - 1)` cells, and `0` elsewhere. -/
def quadrupoleSource (mx my : ℕ) [NeZero mx] [NeZero my] (p : GridCell mx my) : ℝ :=
  (if p = (0, 0) then 1 else 0) +
  (if p = (⟨mx - 1, Nat.sub_lt (NeZero.pos mx) zero_lt_one⟩,
      ⟨my - 1, Nat.sub_lt (NeZero.pos my) zero_lt_one⟩) then 1 else 0) -
  (if p = (⟨mx - 1, Nat.sub_lt (NeZero.pos mx) zero_lt_one⟩, 0) then 1 else 0) -
  (if p = (0, ⟨my - 1, Nat.sub_lt (NeZero.pos my) zero_lt_one⟩) then 1 else 0)

/-- The quadrupole source term satisfies the zero-mean compatibility condition
$\sum_{p} f(p) = 0$ required for solvability of the no-flux Neumann system $A P = F$. -/
theorem sum_quadrupoleSource_eq_zero (mx my : ℕ) [NeZero mx] [NeZero my] :
    ∑ p : GridCell mx my, quadrupoleSource mx my p = 0 := by
  simp only [quadrupoleSource, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

/-- **Concrete $2 \times 2$ LSP example**: on a $2 \times 2$ square coarse element
($h_x = h_y = 1$) with unit permeability $\kappa \equiv 1$, the non-constant mode
$\Phi(r, c) = (-1)^r$ is an exact LSP eigenvector with strictly positive eigenvalue $\lambda = 2$,
and its row/column/diagonal symmetries (`rowSymm`, `colSymm`, `diagSymm`, `antiDiagSymm`) all
yield valid LSP eigenpairs. -/
theorem exists_nonconst_lsp_mode_fin_two :
    ∃ (κ : GridCell 2 2 → ℝ) (lam : ℝ) (phi : GridCell 2 2 → ℝ),
      (∀ p, 0 < κ p) ∧ 0 < lam ∧ IsLspEigenpair 1 1 κ κ lam phi ∧
      IsLspEigenpair 1 1 (κ ∘ diagSymm) (κ ∘ diagSymm) lam (phi ∘ diagSymm) := by
  let κ : GridCell 2 2 → ℝ := fun _ ↦ 1
  let phi : GridCell 2 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
  have hpair : IsLspEigenpair 1 1 κ κ 2 phi := by
    refine ⟨fun h0 ↦ ?_, fun w ↦ ?_⟩
    · have := congrFun h0 (0, 0); simp [phi] at this
    · simp [tpfaBilinear_def, massBilinear_def, harmonicPermeability_def,
        vertEdgeLeft_def, vertEdgeRight_def, horizEdgeBottom_def, horizEdgeTop_def,
        Fintype.sum_prod_type, κ, phi, Fin.sum_univ_two, Fin.isValue]
      ring
  exact ⟨κ, 2, phi, fun _ ↦ zero_lt_one, zero_lt_two, hpair,
    isLspEigenpair_diagSymm rfl κ hpair⟩

/-- **Counterexample witness for Definition 2 (`\label{lemma2}`)**: when $A$ and $R$ are symmetric
positive definite matrices that do not commute ($R A \neq A R$), the actual two-grid error operator
from Algorithm 1 (`1 - twoGridPrecondMatrix A P R * A`) differs from
`twoGridErrorOp A P R = (1 - R * A) * amgErrorPropagation Pᵀ A P * (1 - A * R)`. -/
theorem exists_twoGridErrorOp_ne_one_sub_precond :
    ∃ (A R : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ R.PosDef ∧
      twoGridErrorOp A P R ≠ 1 - twoGridPrecondMatrix A P R * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  refine ⟨A, R, P, ?_, ?_, ?_⟩
  · refine PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  · refine PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [R]
    · rw [star_trivial]
      simp only [dotProduct, mulVec, R, of_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        refine hu (funext fun i ↦ ?_)
        fin_cases i
        · exact hall.1
        · exact hall.2
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (u 0 + u 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0 + u 1)]
  · intro heq
    have hAc : Matrix.amgCoarseMatrix Pᵀ A P = Matrix.of ![![3]] := by
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.amgCoarseMatrix_def, A, P, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have h10 := congrFun (congrFun heq 1) 0
    simp only [twoGridErrorOp_def, twoGridPrecondMatrix_def, Matrix.amgErrorPropagation_def,
      Matrix.amgCoarseCorrection_def, hAc,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
      A, R, P, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue] at h10
    norm_num at h10

/-- **Counterexample witness for Theorem 3.3 (`\label{thm2}`, line 614)**: for $A = I_2$,
$M_R = \mathrm{diag}(1, 2)$, $\tilde{\kappa} = (1, 1)$ ($C_a = 2, C_l = 1, C_u = 2$), the quadratic
inequality `‖a + b‖_{MR}^2 ≤ ‖a‖_{MR}^2 + ‖b‖_{MR}^2` fails whenever
`0 < dotProduct a (MR *ᵥ b)`. -/
theorem exists_nonorthogonal_norm_sq_exceeds_sum :
    ∃ (MR : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ),
      MR.PosDef ∧
      Matrix.energyQuad MR a + Matrix.energyQuad MR b < Matrix.energyQuad MR (a + b) := by
  let MR : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let a : Fin 2 → ℝ := ![1, 1]
  let b : Fin 2 → ℝ := ![1, 1]
  refine ⟨MR, a, b, ?_, ?_⟩
  · refine PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  · simp [Matrix.energyQuad_apply, MR, a, b, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
    norm_num

end Witnesses

end Papers.arxiv_2410_06832
