module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ariana N. Brown, Malena Sabaté Landman, James G. Nagy, "H-CMRH: An Inner Product Free Hybrid Krylov
Method for Large-Scale Inverse Problems", arXiv:2401.06918v2, https://arxiv.org/abs/2401.06918v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_06918/README.md. -/

public import Papers.arxiv_2401_06918.CMRH
public import PaperLib.NumericalAnalysis.LinearAlgebra.CrossValidation

/-!
# Hybrid CMRH (H-CMRH) and Residual Comparison with Hybrid GMRES

Formalizes Section 4 (through Section 4.1) of *H-CMRH: An Inner Product Free Hybrid Krylov Method
for Large-Scale Inverse Problems* (`arXiv:2401.06918`):

1. **Standard Tikhonov augmented system and hybrid residual**: `[A; λ I]`
   (`Matrix.tikhonovAugMatrix`), `[b; 0]` (`Matrix.tikhonovAugRhs`), and
   `hr(x) = [b; 0] - [A; λ I] x` (`Matrix.hybridResidual`) with
   `‖hr(x)‖² = ‖b - A x‖² + λ² ‖x‖²`.
2. **Projected H-CMRH problem and Algorithm 4.1**: `Matrix.hcmrhProjectedSol`
   (`y_{λ,k} = H_{k+1,k,λ}† (β e₀)`) and `Matrix.hcmrhIterate` (`x_k = x₀ + L_k y_{λ,k}`), with
   exact equivalence between minimizing `‖L_{k+1}† (b - A x)‖² + λ² ‖L_k† x‖²` over `K_k` (for
   `x₀ = 0`) and minimizing `‖β e₀ - H y‖² + λ² ‖y‖²` over `ℝ^k`.
3. **Block matrix `L̄_{k+1}` and H-CMRH / Hybrid GMRES residual sandwich**:
   `Matrix.hessenbergBlockDiag` (`diag(L_{k+1}, L_k)`), its pseudoinverse and condition number, and
   `‖hr_k^G‖ ≤ ‖hr_k^C‖ ≤ κ(L̄_{k+1}) ‖hr_k^G‖` (both for `x₀ = 0` and in the affine-shifted
   update formulation for arbitrary `x₀`).

## Main declarations

- `Papers.arxiv_2401_06918.tikhonovAugMatrix`, `Papers.arxiv_2401_06918.tikhonovAugRhs`,
  `Papers.arxiv_2401_06918.hybridResidual`, `Papers.arxiv_2401_06918.norm_hybridResidual_sq`.
- `Papers.arxiv_2401_06918.hessenbergBlockDiag`,
  `Papers.arxiv_2401_06918.pinv_hessenbergBlockDiag`,
  `Papers.arxiv_2401_06918.pinvCondNumber_hessenbergBlockDiag`.
- `Papers.arxiv_2401_06918.hcmrhProjectedSol`, `Papers.arxiv_2401_06918.hcmrhIterate`,
  `Papers.arxiv_2401_06918.hgmresIterate`.
- `Papers.arxiv_2401_06918.norm_pinv_hybridResidual_sq_eq`,
  `Papers.arxiv_2401_06918.norm_pinv_hybridResidual_shifted_sq_eq`,
  `Papers.arxiv_2401_06918.isLeast_hcmrhProjectedObjective`,
  `Papers.arxiv_2401_06918.hcmrhProjectedObjective_eq_iff`,
  `Papers.arxiv_2401_06918.norm_hybridResidual_sq_eq_of_isRectArnoldi`,
  `Papers.arxiv_2401_06918.isLeast_norm_hybridResidual_hgmresIterate`.
- `Papers.arxiv_2401_06918.norm_hybridResidual_hcmrh_sandwich_of_isLeast`,
  `Papers.arxiv_2401_06918.norm_hybridResidual_hcmrh_hgmres_sandwich`,
  `Papers.arxiv_2401_06918.norm_hybridResidual_hcmrh_hgmres_sandwich_shifted`.

## Source correspondence

Corresponds to `main.tex`, Section 4.1:
- Equation (21) and `hr(x)`: `Papers.arxiv_2401_06918.tikhonovAugMatrix`,
  `Papers.arxiv_2401_06918.tikhonovAugRhs`, `Papers.arxiv_2401_06918.hybridResidual`,
  `Papers.arxiv_2401_06918.norm_hybridResidual_sq`.
- Equations (22)–(23) and Algorithm 3: `Papers.arxiv_2401_06918.hcmrhProjectedSol`,
  `Papers.arxiv_2401_06918.hcmrhIterate`, `Papers.arxiv_2401_06918.norm_pinv_hybridResidual_sq_eq`,
  `Papers.arxiv_2401_06918.norm_pinv_hybridResidual_shifted_sq_eq`,
  `Papers.arxiv_2401_06918.isLeast_hcmrhProjectedObjective`,
  `Papers.arxiv_2401_06918.hcmrhProjectedObjective_eq_iff`.
- Equation (24): `Papers.arxiv_2401_06918.hessenbergBlockDiag`,
  `Papers.arxiv_2401_06918.pinv_hessenbergBlockDiag`,
  `Papers.arxiv_2401_06918.pinvCondNumber_hessenbergBlockDiag`.
- Theorem 4.1 and equation (25):
  `Papers.arxiv_2401_06918.norm_hybridResidual_hcmrh_sandwich_of_isLeast`,
  `Papers.arxiv_2401_06918.norm_hybridResidual_hcmrh_hgmres_sandwich`,
  `Papers.arxiv_2401_06918.norm_hybridResidual_hcmrh_hgmres_sandwich_shifted`.
  (Note: equations (22)–(23) and Theorem 4.1 require `x₀ = 0` or penalizing `‖x - x₀‖²` when
  `x₀ ≠ 0`; see `README.md#formalization-notes` and `Papers/arxiv_2401_06918/Errata.lean`.)
-/

@[expose] public section

namespace Papers.arxiv_2401_06918

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Augmented Tikhonov System and Hybrid Residual -/

section AugmentedSystem

variable {n : ℕ}

/-- The augmented Tikhonov system matrix `[A; λ I] : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ`. -/
def tikhonovAugMatrix (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of (Sum.elim A (lam • (1 : Matrix (Fin n) (Fin n) ℝ)))

/-- Definitional expansion of `Matrix.tikhonovAugMatrix`. -/
theorem tikhonovAugMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    tikhonovAugMatrix A lam =
      Matrix.of (Sum.elim A (lam • (1 : Matrix (Fin n) (Fin n) ℝ))) := rfl

/-- The augmented Tikhonov right-hand side `[b; 0] : EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
def tikhonovAugRhs (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim b.ofLp (0 : Fin n → ℝ))

/-- Definitional expansion of `Matrix.tikhonovAugRhs`. -/
theorem tikhonovAugRhs_def (b : EuclideanSpace ℝ (Fin n)) :
    tikhonovAugRhs b = WithLp.toLp 2 (Sum.elim b.ofLp (0 : Fin n → ℝ)) := rfl

/-- The hybrid Tikhonov residual `hr(x) = [b; 0] - [A; λ I] x`. -/
noncomputable def hybridResidual (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  tikhonovAugRhs b - (tikhonovAugMatrix A lam).toEuclideanLin x

/-- Definitional expansion of `Matrix.hybridResidual`. -/
theorem hybridResidual_def (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    hybridResidual A lam b x = tikhonovAugRhs b - (tikhonovAugMatrix A lam).toEuclideanLin x := rfl

private lemma tikhonovAugMatrix_mulVec_inl (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (tikhonovAugMatrix A lam *ᵥ x) (Sum.inl i) = (A *ᵥ x) i := rfl

private lemma tikhonovAugMatrix_mulVec_inr (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    (tikhonovAugMatrix A lam *ᵥ x) (Sum.inr i) = lam * x i := by
  change ((lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x) i = lam * x i
  rw [smul_mulVec, one_mulVec]; rfl

private lemma hybridResidual_ofLp (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    (hybridResidual A lam b x).ofLp =
      Sum.elim (b - A.toEuclideanLin x).ofLp (-lam • x.ofLp) := by
  ext (i | i)
  · simp [hybridResidual_def, tikhonovAugRhs_def, toLpLin_apply, tikhonovAugMatrix_mulVec_inl]
  · simp [hybridResidual_def, tikhonovAugRhs_def, toLpLin_apply, tikhonovAugMatrix_mulVec_inr]

/-- Squared Euclidean norm identity `‖hr(x)‖² = ‖b - A x‖² + λ² ‖x‖²`. -/
theorem norm_hybridResidual_sq (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (b x : EuclideanSpace ℝ (Fin n)) :
    ‖hybridResidual A lam b x‖ ^ 2 = ‖b - A.toEuclideanLin x‖ ^ 2 + lam ^ 2 * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type, hybridResidual_ofLp]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, neg_smul, Pi.neg_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs, norm_neg, mul_pow, ← Finset.mul_sum]

/-- For `lam ≠ 0`, `(tikhonovAugMatrix A lam).mulVec` is injective. -/
theorem mulVec_tikhonovAugMatrix_injective (A : Matrix (Fin n) (Fin n) ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) : Function.Injective (tikhonovAugMatrix A lam).mulVec := fun x y hxy ↦ by
  have h2 (i : Fin n) : lam * x i = lam * y i := by
    simpa only [tikhonovAugMatrix_mulVec_inr] using congr_fun hxy (Sum.inr i)
  exact funext fun i ↦ mul_left_cancel₀ hlam (h2 i)

end AugmentedSystem

/-! ### 2. Block Matrix `L̄_{k+1}`, H-CMRH, and Hybrid GMRES Iterates -/

section BlockAndIterates

variable {n k : ℕ}

/-- The block-diagonal basis matrix `L̄_{k+1} = diag(L_{k+1}, L_k)`. -/
def hessenbergBlockDiag (L : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin (k + 1) ⊕ Fin k) ℝ :=
  Matrix.fromBlocks L 0 0 L.firstCols

/-- Definitional expansion of `Matrix.hessenbergBlockDiag`. -/
theorem hessenbergBlockDiag_def (L : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    hessenbergBlockDiag L = Matrix.fromBlocks L 0 0 L.firstCols := rfl

/-- The Moore–Penrose pseudoinverse of `L̄_{k+1}` is `diag(L_{k+1}†, L_k†)`. -/
theorem pinv_hessenbergBlockDiag (L : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    (hessenbergBlockDiag L).pinv = Matrix.fromBlocks L.pinv 0 0 L.firstCols.pinv :=
  fromBlocks_zero_pinv L L.firstCols

/-- The spectral Moore–Penrose condition number of `L̄_{k+1}`. -/
theorem pinvCondNumber_hessenbergBlockDiag (L : Matrix (Fin n) (Fin (k + 1)) ℝ) :
    (hessenbergBlockDiag L).pinvCondNumber =
      max ‖L‖ ‖L.firstCols‖ * max ‖L.pinv‖ ‖L.firstCols.pinv‖ :=
  pinvCondNumber_fromBlocks_zero L L.firstCols

/-- For `A.IsHessenbergDecomp r₀ β σ L H` and `k + 1 ≤ n`, `(hessenbergBlockDiag L).mulVec` is
injective. -/
theorem mulVec_hessenbergBlockDiag_injective {A : Matrix (Fin n) (Fin n) ℝ}
    {r₀ : Fin n → ℝ} {β : ℝ} {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ} (hHD : A.IsHessenbergDecomp r₀ β σ L H)
    (hkn : k + 1 ≤ n) : Function.Injective (hessenbergBlockDiag L).mulVec :=
  (mulVec_fromBlocks_zero_injective_iff L L.firstCols).mpr
    ⟨hHD.mulVec_injective hkn, hHD.mulVec_firstCols_injective (Nat.le_of_succ_le hkn)⟩

/-- The projected H-CMRH Tikhonov solution
`y_{λ,k} = H_{k+1,k,λ}† (β e₀) : EuclideanSpace ℝ (Fin k)`. -/
noncomputable def hcmrhProjectedSol (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β lam : ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  (H.dampedTikhonovMatrix lam).toEuclideanLin (β • EuclideanSpace.single 0 1)

/-- Definitional expansion of `Matrix.hcmrhProjectedSol`. -/
theorem hcmrhProjectedSol_def (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β lam : ℝ) :
    hcmrhProjectedSol H β lam =
      (H.dampedTikhonovMatrix lam).toEuclideanLin (β • EuclideanSpace.single 0 1) := rfl

/-- The `k`-th H-CMRH iterate `x_k^C = x₀ + L_k y_{λ,k} : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hcmrhIterate (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β lam : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + L.firstCols.toEuclideanLin (hcmrhProjectedSol H β lam)

/-- Definitional expansion of `Matrix.hcmrhIterate`. -/
theorem hcmrhIterate_def (L : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β lam : ℝ) :
    hcmrhIterate L H x₀ β lam = x₀ + L.firstCols.toEuclideanLin (hcmrhProjectedSol H β lam) := rfl

/-- The `k`-th Hybrid GMRES iterate `x_k^G = x₀ + Q_k z_{λ,k}^G : EuclideanSpace ℝ (Fin n)`
associated with an Arnoldi decomposition `A.IsRectArnoldi Q H_A`. -/
noncomputable def hgmresIterate (Q : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H_A : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β_A lam : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + Q.firstCols.toEuclideanLin (hcmrhProjectedSol H_A β_A lam)

/-- Definitional expansion of `Matrix.hgmresIterate`. -/
theorem hgmresIterate_def (Q : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (H_A : Matrix (Fin (k + 1)) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (β_A lam : ℝ) :
    hgmresIterate Q H_A x₀ β_A lam =
      x₀ + Q.firstCols.toEuclideanLin (hcmrhProjectedSol H_A β_A lam) := rfl

end BlockAndIterates

/-! ### 3. Projected H-CMRH and Hybrid GMRES Variational Identities -/

section ProjectedVariational

variable {n k : ℕ}

private lemma sum_elim_comp_inl {α β γ : Type*} (f : α → γ) (g : β → γ) :
    Sum.elim f g ∘ Sum.inl = f := rfl

private lemma sum_elim_comp_inr {α β γ : Type*} (f : α → γ) (g : β → γ) :
    Sum.elim f g ∘ Sum.inr = g := rfl

private lemma pinv_hessenbergBlockDiag_hybridResidual_shifted_ofLp
    {A : Matrix (Fin n) (Fin n) ℝ} {b x₀ : EuclideanSpace ℝ (Fin n)} {β : ℝ}
    {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp (b - A.toEuclideanLin x₀).ofLp β σ L H) (hkn : k + 1 ≤ n)
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    ((hessenbergBlockDiag L).pinv.toEuclideanLin
        (hybridResidual A lam (b - A.toEuclideanLin x₀) (L.firstCols.toEuclideanLin y))).ofLp =
      Sum.elim (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y).ofLp (-lam • y.ofLp) := by
  have h1 : L.pinv.toEuclideanLin
      ((b - A.toEuclideanLin x₀) - A.toEuclideanLin (L.firstCols.toEuclideanLin y)) =
      β • EuclideanSpace.single 0 1 - H.toEuclideanLin y := by
    rw [sub_sub, ← map_add]
    exact hHD.pinv_toEuclideanLin_linearResidual_eq hkn rfl y
  have h2 : L.firstCols.pinv.toEuclideanLin (L.firstCols.toEuclideanLin y) = y :=
    pinv_toEuclideanLin_toEuclideanLin_of_mulVec_injective
      (hHD.mulVec_firstCols_injective (Nat.le_of_succ_le hkn)) y
  have h1' : L.pinv *ᵥ
      ((b - A.toEuclideanLin x₀) - A.toEuclideanLin (L.firstCols.toEuclideanLin y)).ofLp =
      (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y).ofLp := congrArg WithLp.ofLp h1
  have h2' : L.firstCols.pinv *ᵥ (L.firstCols.toEuclideanLin y).ofLp = y.ofLp :=
    congrArg WithLp.ofLp h2
  rw [pinv_hessenbergBlockDiag]
  change (Matrix.fromBlocks L.pinv 0 0 L.firstCols.pinv) *ᵥ
      (hybridResidual A lam (b - A.toEuclideanLin x₀) (L.firstCols.toEuclideanLin y)).ofLp = _
  rw [hybridResidual_ofLp, fromBlocks_mulVec, sum_elim_comp_inl, sum_elim_comp_inr]
  simp only [zero_mulVec, zero_add, h1', neg_smul, mulVec_neg, mulVec_smul, h2', smul_zero,
    neg_zero, add_zero]

/-- **Affine-shifted H-CMRH objective reduction (arbitrary `x₀`)**: under
`A.IsHessenbergDecomp (b - A x₀).ofLp β σ L H` and `k + 1 ≤ n`, for `x = x₀ + L_k y`:
`‖L̄_{k+1}† hr_{x₀}(x)‖² = ‖L_{k+1}† (b - A x)‖² + λ² ‖L_k† (x - x₀)‖² =
‖β e₀ - H y‖² + λ² ‖y‖²`, where `hr_{x₀}(x) = hybridResidual A lam (b - A x₀) (x - x₀)`. -/
theorem norm_pinv_hybridResidual_shifted_sq_eq {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp (b - A.toEuclideanLin x₀).ofLp β σ L H) (hkn : k + 1 ≤ n)
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    let x := x₀ + L.firstCols.toEuclideanLin y
    ‖(hessenbergBlockDiag L).pinv.toEuclideanLin
        (hybridResidual A lam (b - A.toEuclideanLin x₀) (x - x₀))‖ ^ 2 =
        ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 ∧
      ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin x)‖ ^ 2 +
          lam ^ 2 * ‖L.firstCols.pinv.toEuclideanLin (x - x₀)‖ ^ 2 =
        ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 := by
  intro x
  have hsub : x - x₀ = L.firstCols.toEuclideanLin y := add_sub_cancel_left x₀ _
  have hL : L.pinv.toEuclideanLin (b - A.toEuclideanLin x) =
      β • EuclideanSpace.single 0 1 - H.toEuclideanLin y :=
    hHD.pinv_toEuclideanLin_linearResidual_eq hkn rfl y
  have hLk : L.firstCols.pinv.toEuclideanLin (x - x₀) = y := by
    rw [hsub]
    exact pinv_toEuclideanLin_toEuclideanLin_of_mulVec_injective
      (hHD.mulVec_firstCols_injective (Nat.le_of_succ_le hkn)) y
  refine ⟨?_, by rw [hL, hLk]⟩
  rw [hsub, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type, pinv_hessenbergBlockDiag_hybridResidual_shifted_ofLp hHD hkn lam y]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, neg_smul, Pi.neg_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs, norm_neg, mul_pow, ← Finset.mul_sum]

/-- **Exact H-CMRH objective reduction (`x₀ = 0`)**: under `A.IsHessenbergDecomp b.ofLp β σ L H`
(`x₀ = 0`) and `k + 1 ≤ n`, for `x = L_k y`:
`‖L̄_{k+1}† hr(x)‖² = ‖L_{k+1}† (b - A x)‖² + λ² ‖L_k† x‖² = ‖β e₀ - H y‖² + λ² ‖y‖²`. -/
theorem norm_pinv_hybridResidual_sq_eq {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {β : ℝ} {σ : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp b.ofLp β σ L H) (hkn : k + 1 ≤ n)
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    let x := L.firstCols.toEuclideanLin y
    ‖(hessenbergBlockDiag L).pinv.toEuclideanLin (hybridResidual A lam b x)‖ ^ 2 =
        ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 ∧
      ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin x)‖ ^ 2 +
          lam ^ 2 * ‖L.firstCols.pinv.toEuclideanLin x‖ ^ 2 =
        ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 := by
  have hHD0 : A.IsHessenbergDecomp (b - A.toEuclideanLin 0).ofLp β σ L H := by
    simpa only [map_zero, sub_zero] using hHD
  simpa only [zero_add, map_zero, sub_zero] using
    norm_pinv_hybridResidual_shifted_sq_eq hHD0 hkn lam y

/-- **Global optimality of `hcmrhProjectedSol`**: for `lam ≠ 0`, `hcmrhProjectedSol H β lam`
minimizes `y ↦ ‖β e₀ - H y‖² + λ² ‖y‖²` over `EuclideanSpace ℝ (Fin k)`. -/
theorem isLeast_hcmrhProjectedObjective (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    IsLeast (Set.range fun y : EuclideanSpace ℝ (Fin k) ↦
        ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2)
      (‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin (hcmrhProjectedSol H β lam)‖ ^ 2 +
        lam ^ 2 * ‖hcmrhProjectedSol H β lam‖ ^ 2) :=
  isLeast_dampedTikhonovObjective H (β • EuclideanSpace.single 0 1) hlam

/-- **Uniqueness of the H-CMRH projected minimizer** for `lam ≠ 0`. -/
theorem hcmrhProjectedObjective_eq_iff (H : Matrix (Fin (k + 1)) (Fin k) ℝ) (β : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (y : EuclideanSpace ℝ (Fin k)) :
    ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 =
      ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin (hcmrhProjectedSol H β lam)‖ ^ 2 +
        lam ^ 2 * ‖hcmrhProjectedSol H β lam‖ ^ 2 ↔
      y = hcmrhProjectedSol H β lam :=
  dampedTikhonovObjective_eq_iff H (β • EuclideanSpace.single 0 1) hlam y

/-- **Hybrid GMRES projected residual identity (`x₀ = 0`)**: under `A.IsRectArnoldi Q H_A` and
`b = β_A • Q e₀`, for `x = Q_k z`, `‖hr(x)‖² = ‖β_A e₀ - H_A z‖² + λ² ‖z‖²`. -/
theorem norm_hybridResidual_sq_eq_of_isRectArnoldi {A : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin (k + 1)) ℝ} {H_A : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hArn : A.IsRectArnoldi Q H_A) {b : EuclideanSpace ℝ (Fin n)} {β_A : ℝ}
    (hb : b = β_A • Q.toEuclideanLin (EuclideanSpace.single 0 1))
    (lam : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    ‖hybridResidual A lam b (Q.firstCols.toEuclideanLin z)‖ ^ 2 =
      ‖β_A • EuclideanSpace.single 0 1 - H_A.toEuclideanLin z‖ ^ 2 + lam ^ 2 * ‖z‖ ^ 2 := by
  have hres0 : b - A.toEuclideanLin 0 = β_A • Q.toEuclideanLin (EuclideanSpace.single 0 1) := by
    simpa using hb
  have h1 : ‖b - A.toEuclideanLin (Q.firstCols.toEuclideanLin z)‖ =
      ‖β_A • EuclideanSpace.single 0 1 - H_A.toEuclideanLin z‖ := by
    simpa only [zero_add, linearResidual_def] using hArn.norm_linearResidual_eq hres0 z
  have hQ_first : Q.firstCols.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (isUnitaryCols_iff.mp (isRectArnoldi_iff.mp hArn).1) i.castSucc)
        j.castSucc
  rw [norm_hybridResidual_sq, h1, hQ_first.norm_toEuclideanLin]

/-- **Hybrid GMRES optimality (`x₀ = 0`)**: under `A.IsRectArnoldi Q H_A`, `b = β_A • Q e₀`, and
`lam ≠ 0`, `hgmresIterate Q H_A 0 β_A lam` minimizes `‖hr(x)‖` over `x ∈ LinearMap.range Q_k`. -/
theorem isLeast_norm_hybridResidual_hgmresIterate {A : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin (k + 1)) ℝ} {H_A : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hArn : A.IsRectArnoldi Q H_A) {b : EuclideanSpace ℝ (Fin n)} {β_A lam : ℝ}
    (hb : b = β_A • Q.toEuclideanLin (EuclideanSpace.single 0 1)) (hlam : lam ≠ 0) :
    ∀ x ∈ LinearMap.range Q.firstCols.toEuclideanLin,
      ‖hybridResidual A lam b (hgmresIterate Q H_A 0 β_A lam)‖ ≤ ‖hybridResidual A lam b x‖ := by
  rintro _ ⟨z, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hgmresIterate_def, zero_add, norm_hybridResidual_sq_eq_of_isRectArnoldi hArn hb lam,
    norm_hybridResidual_sq_eq_of_isRectArnoldi hArn hb lam z]
  exact (isLeast_hcmrhProjectedObjective H_A β_A hlam).2 ⟨z, rfl⟩

end ProjectedVariational

/-! ### 4. H-CMRH and Hybrid GMRES Residual Sandwiches -/

section HybridSandwich

variable {n k : ℕ}

/-- **H-CMRH / Hybrid GMRES residual sandwich (variational form, `x₀ = 0`)**: under `x₀ = 0`
(`A.IsHessenbergDecomp b.ofLp β σ L H`) and `k + 1 ≤ n`, if `x_G ∈ range L_k` minimizes `‖hr(x)‖`
over `range L_k` and `x_C = hcmrhIterate L H 0 β lam` (for `lam ≠ 0`), then
`‖hr(x_G)‖ ≤ ‖hr(x_C)‖ ≤ κ(L̄_{k+1}) ‖hr(x_G)‖`. -/
theorem norm_hybridResidual_hcmrh_sandwich_of_isLeast {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {β lam : ℝ} {σ : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) ℝ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp b.ofLp β σ L H) (hkn : k + 1 ≤ n) (hlam : lam ≠ 0)
    {x_G : EuclideanSpace ℝ (Fin n)} (hxG_mem : x_G ∈ LinearMap.range L.firstCols.toEuclideanLin)
    (hxG : ∀ x ∈ LinearMap.range L.firstCols.toEuclideanLin,
      ‖hybridResidual A lam b x_G‖ ≤ ‖hybridResidual A lam b x‖) :
    let x_C := hcmrhIterate L H 0 β lam
    ‖hybridResidual A lam b x_G‖ ≤ ‖hybridResidual A lam b x_C‖ ∧
      ‖hybridResidual A lam b x_C‖ ≤
        (hessenbergBlockDiag L).pinvCondNumber * ‖hybridResidual A lam b x_G‖ := by
  intro x_C
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range L.firstCols.toEuclideanLin
  have hrange : ∀ s ∈ S,
      tikhonovAugRhs b - (tikhonovAugMatrix A lam).toEuclideanLin s ∈
        LinearMap.range (hessenbergBlockDiag L).toEuclideanLin := by
    rintro _ ⟨y, rfl⟩
    let w : EuclideanSpace ℝ (Fin (k + 1) ⊕ Fin k) :=
      WithLp.toLp 2
        (Sum.elim (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y).ofLp (-lam • y.ofLp))
    refine ⟨w, WithLp.ofLp_injective 2 ?_⟩
    have hr0 : (b - A.toEuclideanLin 0).ofLp = b.ofLp := by simp
    have hLres : (b - A.toEuclideanLin (L.firstCols.toEuclideanLin y)).ofLp =
        L *ᵥ (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y).ofLp := by
      have hlin := hHD.linearResidual_eq hr0 y
      rw [zero_add, linearResidual_def] at hlin
      exact congrArg WithLp.ofLp hlin
    have hres_eq : (tikhonovAugRhs b -
        (tikhonovAugMatrix A lam).toEuclideanLin (L.firstCols.toEuclideanLin y)).ofLp =
        Sum.elim (b - A.toEuclideanLin (L.firstCols.toEuclideanLin y)).ofLp
          (-lam • (L.firstCols.toEuclideanLin y).ofLp) :=
      hybridResidual_ofLp A lam b (L.firstCols.toEuclideanLin y)
    change (hessenbergBlockDiag L) *ᵥ w.ofLp = _
    rw [hres_eq, hLres, hessenbergBlockDiag_def, fromBlocks_mulVec]
    simp only [w, sum_elim_comp_inl, sum_elim_comp_inr, zero_mulVec, zero_add, neg_smul,
      mulVec_neg, mulVec_smul, smul_zero, neg_zero, add_zero]
    rfl
  have hxC_mem : x_C ∈ S := ⟨hcmrhProjectedSol H β lam, by simp [x_C, hcmrhIterate_def]⟩
  have hxC_opt : ∀ s ∈ S,
      ‖(hessenbergBlockDiag L).pinv.toEuclideanLin
          (tikhonovAugRhs b - (tikhonovAugMatrix A lam).toEuclideanLin x_C)‖ ≤
        ‖(hessenbergBlockDiag L).pinv.toEuclideanLin
          (tikhonovAugRhs b - (tikhonovAugMatrix A lam).toEuclideanLin s)‖ := by
    rintro _ ⟨y, rfl⟩
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hC_eq : x_C = L.firstCols.toEuclideanLin (hcmrhProjectedSol H β lam) := by
      simp [x_C, hcmrhIterate_def]
    rw [hC_eq]
    change ‖(hessenbergBlockDiag L).pinv.toEuclideanLin
          (hybridResidual A lam b (L.firstCols.toEuclideanLin (hcmrhProjectedSol H β lam)))‖ ^ 2 ≤
        ‖(hessenbergBlockDiag L).pinv.toEuclideanLin
          (hybridResidual A lam b (L.firstCols.toEuclideanLin y))‖ ^ 2
    rw [(norm_pinv_hybridResidual_sq_eq hHD hkn lam (hcmrhProjectedSol H β lam)).1,
      (norm_pinv_hybridResidual_sq_eq hHD hkn lam y).1]
    exact (isLeast_hcmrhProjectedObjective H β hlam).2 ⟨y, rfl⟩
  simpa only [hybridResidual_def] using
    norm_sub_toEuclideanLin_sandwich_pinvCondNumber_zero (S := S) (hessenbergBlockDiag L)
      hrange hxG_mem hxC_mem hxG hxC_opt

/-- **H-CMRH / Hybrid GMRES residual sandwich (`x₀ = 0`)**: under `x₀ = 0`
(`A.IsHessenbergDecomp b.ofLp β σ L H`, `k + 1 ≤ n`), `A.IsRectArnoldi Q H_A` with
`b = β_A • Q e₀` and `L_k = Q_k R_k` (`IsUnit R_k`), and `lam ≠ 0`, the Hybrid GMRES iterate
`x_k^G = hgmresIterate Q H_A 0 β_A lam` and H-CMRH iterate `x_k^C = hcmrhIterate L H 0 β lam`
satisfy `‖hr(x_k^G)‖ ≤ ‖hr(x_k^C)‖ ≤ κ(L̄_{k+1}) ‖hr(x_k^G)‖`. -/
theorem norm_hybridResidual_hcmrh_hgmres_sandwich {A : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {β β_A lam : ℝ} {σ : Equiv.Perm (Fin n)}
    {L Q : Matrix (Fin n) (Fin (k + 1)) ℝ} {H H_A : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {R_k : Matrix (Fin k) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp b.ofLp β σ L H) (hkn : k + 1 ≤ n) (hlam : lam ≠ 0)
    (hArn : A.IsRectArnoldi Q H_A) (hb : b = β_A • Q.toEuclideanLin (EuclideanSpace.single 0 1))
    (hLk_qr : L.firstCols = Q.firstCols * R_k) (hRk_unit : IsUnit R_k) :
    let x_G := hgmresIterate Q H_A 0 β_A lam
    let x_C := hcmrhIterate L H 0 β lam
    ‖hybridResidual A lam b x_G‖ ≤ ‖hybridResidual A lam b x_C‖ ∧
      ‖hybridResidual A lam b x_C‖ ≤
        (hessenbergBlockDiag L).pinvCondNumber * ‖hybridResidual A lam b x_G‖ := by
  intro x_G x_C
  have hdet_k : IsUnit R_k.det := (isUnit_iff_isUnit_det R_k).mp hRk_unit
  have hxG_mem : x_G ∈ LinearMap.range L.firstCols.toEuclideanLin := by
    refine ⟨R_k⁻¹.toEuclideanLin (hcmrhProjectedSol H_A β_A lam), ?_⟩
    dsimp only [x_G]; rw [hgmresIterate_def, zero_add]
    calc L.firstCols.toEuclideanLin (R_k⁻¹.toEuclideanLin (hcmrhProjectedSol H_A β_A lam))
        = (Q.firstCols * (R_k * R_k⁻¹)).toEuclideanLin (hcmrhProjectedSol H_A β_A lam) := by
            rw [← Matrix.mul_assoc, ← hLk_qr]
            simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      _ = Q.firstCols.toEuclideanLin (hcmrhProjectedSol H_A β_A lam) := by
            rw [R_k.mul_nonsing_inv hdet_k, Matrix.mul_one]
  have hxG_opt : ∀ x ∈ LinearMap.range L.firstCols.toEuclideanLin,
      ‖hybridResidual A lam b x_G‖ ≤ ‖hybridResidual A lam b x‖ := by
    rintro x ⟨y, rfl⟩
    have hx_Q : L.firstCols.toEuclideanLin y ∈ LinearMap.range Q.firstCols.toEuclideanLin := by
      refine ⟨R_k.toEuclideanLin y, ?_⟩
      rw [hLk_qr]; simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    exact isLeast_norm_hybridResidual_hgmresIterate hArn hb hlam _ hx_Q
  exact norm_hybridResidual_hcmrh_sandwich_of_isLeast hHD hkn hlam hxG_mem hxG_opt

/-- **Affine-shifted H-CMRH / Hybrid GMRES residual sandwich (arbitrary `x₀`)**: for any initial
guess `x₀` with `r₀ = b - A x₀`, `A.IsHessenbergDecomp r₀.ofLp β σ L H`, `k + 1 ≤ n`,
`A.IsRectArnoldi Q H_A` with `r₀ = β_A • Q e₀` and `L_k = Q_k R_k` (`IsUnit R_k`), and
`lam ≠ 0`, the affine-shifted Tikhonov residuals `hr_{x₀}(x) = [r₀; 0] - [A; λ I] (x - x₀)` of
`x_k^G = hgmresIterate Q H_A x₀ β_A lam` and `x_k^C = hcmrhIterate L H x₀ β lam` satisfy
`‖hr_{x₀}(x_k^G)‖ ≤ ‖hr_{x₀}(x_k^C)‖ ≤ κ(L̄_{k+1}) ‖hr_{x₀}(x_k^G)‖`. -/
theorem norm_hybridResidual_hcmrh_hgmres_sandwich_shifted {A : Matrix (Fin n) (Fin n) ℝ}
    {b x₀ : EuclideanSpace ℝ (Fin n)} {β β_A lam : ℝ} {σ : Equiv.Perm (Fin n)}
    {L Q : Matrix (Fin n) (Fin (k + 1)) ℝ} {H H_A : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {R_k : Matrix (Fin k) (Fin k) ℝ}
    (hHD : A.IsHessenbergDecomp (b - A.toEuclideanLin x₀).ofLp β σ L H)
    (hkn : k + 1 ≤ n) (hlam : lam ≠ 0) (hArn : A.IsRectArnoldi Q H_A)
    (hres₀ : b - A.toEuclideanLin x₀ = β_A • Q.toEuclideanLin (EuclideanSpace.single 0 1))
    (hLk_qr : L.firstCols = Q.firstCols * R_k) (hRk_unit : IsUnit R_k) :
    let x_G := hgmresIterate Q H_A x₀ β_A lam
    let x_C := hcmrhIterate L H x₀ β lam
    ‖hybridResidual A lam (b - A.toEuclideanLin x₀) (x_G - x₀)‖ ≤
        ‖hybridResidual A lam (b - A.toEuclideanLin x₀) (x_C - x₀)‖ ∧
      ‖hybridResidual A lam (b - A.toEuclideanLin x₀) (x_C - x₀)‖ ≤
        (hessenbergBlockDiag L).pinvCondNumber *
          ‖hybridResidual A lam (b - A.toEuclideanLin x₀) (x_G - x₀)‖ := by
  intro x_G x_C
  have hxG_sub : x_G - x₀ = hgmresIterate Q H_A 0 β_A lam := by
    simp [x_G, hgmresIterate_def]
  have hxC_sub : x_C - x₀ = hcmrhIterate L H 0 β lam := by
    simp [x_C, hcmrhIterate_def]
  rw [hxG_sub, hxC_sub]
  exact norm_hybridResidual_hcmrh_hgmres_sandwich hHD hkn hlam hArn hres₀ hLk_qr hRk_unit

end HybridSandwich

end Papers.arxiv_2401_06918
