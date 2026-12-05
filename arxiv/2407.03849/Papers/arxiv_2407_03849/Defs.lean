module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bucci, Behnam Hashemi, "A
   sequential multilinear Nystr\"om algorithm for streaming low-rank approximation of tensors in
   Tucker format", arXiv:2407.03849 (v2), https://arxiv.org/abs/2407.03849v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import Mathlib.Algebra.Order.Star.Real

/-!
# Notations, Preliminaries, and Sequential Multilinear Nyström (SMLN) Definitions

This module formalizes Section 2 and Section 3 (`Sequential
Multilinear Nyström (SMLN)`) of Bucci and Hashemi, *A sequential multilinear Nyström algorithm for
streaming low-rank approximation of tensors in Tucker format* (`arXiv:2407.03849v2`,
`accepted_paper.tex`), on canonical `PaperLib` tensor and matrix carriers inside
`namespace Papers.arxiv_2407_03849`:

1. **Section 2 preliminaries (`modeProdCompl`, `modeUnfold_multilinearContract_eq`)**:
   - Mode-`k` matricization `Matrix.modeUnfold k A`, mode-`k` product `Matrix.modeProd k X A`,
     and all-but-mode-`k` contraction `A ×_{-k} Y = A_k Y` (`modeProdCompl`).
   - All-mode matricization and Kronecker product formula (`accepted_paper.tex` line 250):
     `(A ×_1 X_1 ×_2 ⋯ ×_d X_d)_k = X_k A_k (X_d ⊗ ⋯ ⊗ X_{k+1} ⊗ X_{k-1} ⊗ ⋯ ⊗ X_1)ᵀ`.
2. **Matrix Generalized Nyström (`gnQRApprox_eq_pinv`)**:
   - The Generalized Nyström (GN) rank-`r` matrix approximant `A X (Yᵀ A X)⁺ Yᵀ A`
     (`accepted_paper.tex` line 256) using `Matrix.pinv`, and its economy-size QR factorization
     identity `(A X R⁻¹) (Qᵀ Yᵀ A) = A X (Yᵀ A X)⁺ Yᵀ A` when `Yᵀ A X = Q R`
     has full column rank.
3. **Non-sequential Multilinear Nyström (`mlnModeProj`, `mlnCoreTucker`, `mlnApprox`)**:
   - Simultaneous multilinear Nyström (MLN, `accepted_paper.tex` lines 257–259) mode oblique
     projectors `P_k^{MLN} = A_k X_k (Y_kᵀ A_k X_k)⁺ Y_kᵀ`, core sketch `A ×_{k=1}^d Y_kᵀ`, mode
     factors `A_k X_k (Y_kᵀ A_k X_k)⁺`, and the equivalence between Tucker core contraction and
     simultaneous oblique projection `A ×_{k=1}^d P_k^{MLN}`.
4. **Sequential Multilinear Nyström (`prefixKronEmbed`, `smlnModeProj`, `smlnApprox`,
   `smlnCoreTucker`)**:
   - Prefix sketching matrix family `prefixSketchMatrix` and the prefix Kronecker embedding
     operator `I ⊗ Y_{⊗_{< k}}` (`prefixKronEmbed`), together with the exact unfolding identity
     `(A ×_{i < k} Y_iᵀ)_k = A_k (I ⊗ Y_{⊗_{< k}})` (`modeUnfold_prefixSketchedTensor_eq`).
   - Equation (1) (`\label{eq: projection}`, `accepted_paper.tex` line 262): sequential oblique
     mode projectors `P_k = A_k (I ⊗ Y_{⊗_{< k}}) X_k (Y_kᵀ A_k (I ⊗ Y_{⊗_{< k}}) X_k)⁺ Y_kᵀ` and
     their idempotence `P_k * P_k = P_k`.
   - Equation (2) (`\label{eq: smln_projection}`, `accepted_paper.tex` line 267): the SMLN
     approximant `Â := A ×_{k=1}^d P_k` and its exact equality with the Tucker core contraction
     `(A ×_{k=1}^d Y_kᵀ) ×_{k=1}^d A_k (I ⊗ Y_{⊗_{< k}}) X_k (Y_kᵀ A_k (I ⊗ Y_{⊗_{< k}}) X_k)⁺`
     (`smlnApprox_eq_core_contract`).
5. **Algorithm 2 output structure (`SMLNSketchOutput`)**:
   - Bundled sketch output `[B_d, {Ω_k}, {Ψ_k}]` for `SMLN_Sketch` (`\label{alg:SMLN_Sketch}`,
     `accepted_paper.tex` lines 305–317) equipped with componentwise `AddCommGroup` and
     `Module ℝ` structure for streaming linear combinations.
-/

public section

namespace Papers.arxiv_2407_03849

open Matrix
open scoped BigOperators Kronecker Matrix

/-! ### 1. Section 2: Mode-`(-k)` Product and Matricization–Kronecker Calculus -/

section Preliminaries

variable {d : ℕ} {n m : Fin d → ℕ} {R : Type*}

/-- Complement multi-index type `(j : {j : Fin d // j ≠ k}) → Fin (n j)` indexing the columns of
the mode-`k` matricization `Matrix.modeUnfold k A`, of cardinality `∏_{i ≠ k} n_i`. -/
abbrev ModeComplIdx (n : Fin d → ℕ) (k : Fin d) : Type :=
  (j : {j : Fin d // j ≠ k}) → Fin (n j.1)

/-- The **all-but-mode-`k` product** `A ×_{-k} Y` (`accepted_paper.tex` line 246) of an
order-`d` tensor `A : ((j : Fin d) → Fin (n j)) → R` with a matrix
`Y : Matrix (ModeComplIdx n k) (Fin p) R`, producing the `n_k × p` matrix `(modeUnfold k A) * Y`. -/
def modeProdCompl [CommSemiring R] (k : Fin d) {p : ℕ}
    (Y : Matrix (ModeComplIdx n k) (Fin p) R)
    (A : ((j : Fin d) → Fin (n j)) → R) : Matrix (Fin (n k)) (Fin p) R :=
  modeUnfold k A * Y

/-- Definitional expansion of `modeProdCompl`: `A ×_{-k} Y = A_k * Y`. -/
theorem modeProdCompl_def [CommSemiring R] (k : Fin d) {p : ℕ}
    (Y : Matrix (ModeComplIdx n k) (Fin p) R)
    (A : ((j : Fin d) → Fin (n j)) → R) :
    modeProdCompl k Y A = modeUnfold k A * Y := by rfl

/-- Coordinate entry formula for `A ×_{-k} Y` (`accepted_paper.tex` line 246):
`(A ×_{-k} Y)_{i_k, j} = ∑_{s ≠ k} A_{s_1, …, i_k, …, s_d} Y_{(s_1, …, s_d), j}`. -/
@[simp, grind =] theorem modeProdCompl_apply [CommSemiring R] (k : Fin d) {p : ℕ}
    (Y : Matrix (ModeComplIdx n k) (Fin p) R)
    (A : ((j : Fin d) → Fin (n j)) → R) (ik : Fin (n k)) (j : Fin p) :
    modeProdCompl k Y A ik j =
      ∑ rest : ModeComplIdx n k,
        A (fun t ↦ if h : t = k then h ▸ ik else rest ⟨t, h⟩) * Y rest j := by
  rw [modeProdCompl_def, Matrix.mul_apply]
  rfl

/-- `modeProdCompl k Y` maps the zero tensor to the zero matrix. -/
@[simp, grind =] theorem modeProdCompl_zero [CommSemiring R] (k : Fin d) {p : ℕ}
    (Y : Matrix (ModeComplIdx n k) (Fin p) R) :
    modeProdCompl k Y (0 : ((j : Fin d) → Fin (n j)) → R) = 0 := by
  ext ik j
  simp [modeProdCompl_apply]

/-- `modeProdCompl k Y` is additive in the tensor `A`. -/
theorem modeProdCompl_add [CommSemiring R] (k : Fin d) {p : ℕ}
    (Y : Matrix (ModeComplIdx n k) (Fin p) R)
    (A₁ A₂ : ((j : Fin d) → Fin (n j)) → R) :
    modeProdCompl k Y (A₁ + A₂) = modeProdCompl k Y A₁ + modeProdCompl k Y A₂ := by
  ext ik j
  simp [modeProdCompl_apply, add_mul, Finset.sum_add_distrib]

/-- `modeProdCompl k Y` commutes with scalar multiplication in the tensor `A`. -/
theorem modeProdCompl_smul [CommSemiring R] (k : Fin d) {p : ℕ}
    (Y : Matrix (ModeComplIdx n k) (Fin p) R) (c : R)
    (A : ((j : Fin d) → Fin (n j)) → R) :
    modeProdCompl k Y (c • A) = c • modeProdCompl k Y A := by
  ext ik j
  simp only [modeProdCompl_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc c _ _

/-- `modeProdCompl k Y` commutes with finite sums of tensors. -/
theorem modeProdCompl_sum [CommSemiring R] {α : Type*} (s : Finset α) (k : Fin d) {p : ℕ}
    (Y : Matrix (ModeComplIdx n k) (Fin p) R)
    (A : α → ((j : Fin d) → Fin (n j)) → R) :
    modeProdCompl k Y (∑ a ∈ s, A a) = ∑ a ∈ s, modeProdCompl k Y (A a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, modeProdCompl_add, ih]

/-- **All-mode product matricization formula** (`accepted_paper.tex` line 250):
`(A ×_1 X_1 ×_2 ⋯ ×_d X_d)_k = X_k A_k (⨂_{j ≠ k} X_j)ᵀ`. -/
theorem modeUnfold_multilinearContract_eq [CommSemiring R] (k : Fin d)
    (X : (j : Fin d) → Matrix (Fin (m j)) (Fin (n j)) R)
    (A : ((j : Fin d) → Fin (n j)) → R) :
    modeUnfold k (multilinearContract X A) =
      X k * modeUnfold k A * (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ X j.1))ᵀ :=
  modeUnfold_multilinearContract k X A

end Preliminaries

/-! ### 2. Section 3: Matrix Generalized Nyström (GN) and QR Factorization Equivalence -/

section MatrixGeneralizedNystrom

variable {m n r s : Type*} [Fintype m] [Fintype n] [Fintype r] [Fintype s]

/-- For a real matrix `L : Matrix α β ℝ` with orthonormal columns (`L.IsOrthonormalCols`) and an
invertible square matrix `R₀ : Matrix β β ℝ` (`IsUnit R₀`), the Moore–Penrose pseudoinverse of
`L * R₀` is `R₀⁻¹ * Lᵀ`. -/
theorem pinv_mul_of_isOrthonormalCols_of_isUnit {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {L : Matrix α β ℝ} {R₀ : Matrix β β ℝ}
    (hL : L.IsOrthonormalCols) (hR₀ : IsUnit R₀) :
    (L * R₀).pinv = R₀⁻¹ * Lᵀ := by
  have hdet : IsUnit R₀.det := (isUnit_iff_isUnit_det R₀).mp hR₀
  have hRR' : R₀ * R₀⁻¹ = 1 := R₀.mul_nonsing_inv hdet
  have hR'R : R₀⁻¹ * R₀ = 1 := R₀.nonsing_inv_mul hdet
  have hAG : (L * R₀) * (R₀⁻¹ * Lᵀ) = L * Lᵀ := by
    calc (L * R₀) * (R₀⁻¹ * Lᵀ) = L * (R₀ * R₀⁻¹) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = L * Lᵀ := by rw [hRR', Matrix.mul_one]
  have hGA : (R₀⁻¹ * Lᵀ) * (L * R₀) = 1 := by
    calc (R₀⁻¹ * Lᵀ) * (L * R₀) = R₀⁻¹ * (Lᵀ * L) * R₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [isOrthonormalCols_iff.mp hL, Matrix.mul_one, hR'R]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, Matrix.mul_assoc L Lᵀ (L * R₀), ← Matrix.mul_assoc Lᵀ L R₀,
      isOrthonormalCols_iff.mp hL, Matrix.one_mul]
  · rw [hGA, Matrix.one_mul]
  · rw [hAG, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  · rw [hGA]
    exact isHermitian_one

/-- If `Ψ = Q * R₀` where `Q` has orthonormal columns and `Ψ.mulVec` is injective (full column
rank), then `R₀` is invertible (`IsUnit R₀`) and `(Q * R₀).pinv = R₀⁻¹ * Qᵀ`. -/
theorem isUnit_and_pinv_of_qr_of_mulVec_injective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {Ψ Q : Matrix α β ℝ} {R₀ : Matrix β β ℝ}
    (hQR : Ψ = Q * R₀) (hQ : Q.IsOrthonormalCols) (hΨ : Function.Injective Ψ.mulVec) :
    IsUnit R₀ ∧ Ψ.pinv = R₀⁻¹ * Qᵀ := by
  have hR_inj : Function.Injective R₀.mulVec := fun u v huv ↦ hΨ <| by
    rw [hQR, ← mulVec_mulVec, ← mulVec_mulVec, huv]
  have hR_unit : IsUnit R₀ := (mulVec_injective_iff_isUnit).mp hR_inj
  exact ⟨hR_unit, hQR ▸ pinv_mul_of_isOrthonormalCols_of_isUnit hQ hR_unit⟩

/-- **QR factorization identity for Matrix Generalized Nyström** (`accepted_paper.tex` line 256):
if `Yᵀ * A * X = Q * R₀` is an economy-size QR factorization (`Q.IsOrthonormalCols`) and
`Yᵀ * A * X` has full column rank (`Function.Injective (Yᵀ * A * X).mulVec`), then
`(A * X * R₀⁻¹) * (Qᵀ * Yᵀ * A) = (A * X) * (Yᵀ * A * X)⁺ * (Yᵀ * A)` and
`(A * X * R₀⁺) * (Qᵀ * Yᵀ * A) = (A * X) * (Yᵀ * A * X)⁺ * (Yᵀ * A)`. -/
theorem gnQRApprox_eq_pinv [DecidableEq r] (A : Matrix m n ℝ)
    (X : Matrix n r ℝ) (Y : Matrix m s ℝ) (Q : Matrix s r ℝ) (R₀ : Matrix r r ℝ)
    (hQR : Yᵀ * A * X = Q * R₀) (hQ : Q.IsOrthonormalCols)
    (hfull : Function.Injective (Yᵀ * A * X).mulVec) :
    (A * X * R₀⁻¹) * (Qᵀ * Yᵀ * A) = (A * X) * (Yᵀ * A * X).pinv * (Yᵀ * A) ∧
      (A * X * R₀.pinv) * (Qᵀ * Yᵀ * A) = (A * X) * (Yᵀ * A * X).pinv * (Yᵀ * A) := by
  obtain ⟨hR_unit, hpinv⟩ := isUnit_and_pinv_of_qr_of_mulVec_injective hQR hQ hfull
  have hfirst :
      (A * X * R₀⁻¹) * (Qᵀ * Yᵀ * A) = (A * X) * (Yᵀ * A * X).pinv * (Yᵀ * A) := by
    rw [hpinv]
    simp only [Matrix.mul_assoc]
  refine ⟨hfirst, ?_⟩
  rwa [hR_unit.pinv_eq_inv]

end MatrixGeneralizedNystrom

/-! ### 3. Section 3: Non-Sequential Multilinear Nyström (MLN) -/

section MultilinearNystrom

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- Mode-`k` right sketch contraction `A_k X_k` of the non-sequential Multilinear Nyström (MLN)
algorithm (`accepted_paper.tex` line 257). -/
def mlnOmega (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  modeUnfold k A * X k

/-- Definitional expansion of `mlnOmega`. -/
theorem mlnOmega_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ) (k : Fin d) :
    mlnOmega A X k = modeUnfold k A * X k := by rfl

/-- Mode-`k` two-sided sketch `Y_kᵀ A_k X_k` of the non-sequential MLN algorithm
(`accepted_paper.tex` line 257). -/
def mlnPsi (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    Matrix (Fin (s k)) (Fin (r k)) ℝ :=
  (Y k)ᵀ * mlnOmega A X k

/-- Definitional expansion of `mlnPsi`. -/
theorem mlnPsi_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    mlnPsi A X Y k = (Y k)ᵀ * mlnOmega A X k := by rfl

/-- Mode-`k` factor matrix `A_k X_k (Y_kᵀ A_k X_k)⁺` of size `n_k × (r_k + ℓ_k)` (`Fin (n k) ×
Fin (s k)`) of the non-sequential MLN algorithm (`accepted_paper.tex` line 257). -/
noncomputable def mlnFactor (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (s k)) ℝ :=
  mlnOmega A X k * (mlnPsi A X Y k).pinv

/-- Definitional expansion of `mlnFactor`. -/
theorem mlnFactor_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    mlnFactor A X Y k = mlnOmega A X k * (mlnPsi A X Y k).pinv := by rfl

/-- Mode-`k` oblique projection `P_k^{MLN} = A_k X_k (Y_kᵀ A_k X_k)⁺ Y_kᵀ` of the non-sequential
MLN algorithm (`accepted_paper.tex` lines 257–259). -/
noncomputable def mlnModeProj (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (n k)) ℝ :=
  mlnFactor A X Y k * (Y k)ᵀ

/-- Definitional expansion of `mlnModeProj`. -/
theorem mlnModeProj_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    mlnModeProj A X Y k = mlnFactor A X Y k * (Y k)ᵀ := by rfl

/-- Bundled Tucker decomposition `((A ×_{k=1}^d Y_kᵀ), {A_k X_k (Y_kᵀ A_k X_k)⁺})` of the
non-sequential MLN algorithm (`accepted_paper.tex` line 257). -/
noncomputable def mlnCoreTucker (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    TuckerDecomp d n s ℝ :=
  ⟨multilinearContract (fun k ↦ (Y k)ᵀ) A, mlnFactor A X Y⟩

/-- Definitional expansion of `mlnCoreTucker`. -/
theorem mlnCoreTucker_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    mlnCoreTucker A X Y = ⟨multilinearContract (fun k ↦ (Y k)ᵀ) A, mlnFactor A X Y⟩ := by rfl

/-- Core tensor of `mlnCoreTucker`. -/
@[simp, grind =] theorem mlnCoreTucker_core (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    (mlnCoreTucker A X Y).core = multilinearContract (fun k ↦ (Y k)ᵀ) A := by rfl

/-- Factor matrices of `mlnCoreTucker`. -/
@[simp, grind =] theorem mlnCoreTucker_factors (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    (mlnCoreTucker A X Y).factors = mlnFactor A X Y := by rfl

/-- Reconstructed tensor `(A ×_{k=1}^d Y_kᵀ) ×_{k=1}^d A_k X_k (Y_kᵀ A_k X_k)⁺` of the
non-sequential MLN algorithm (`accepted_paper.tex` line 257). -/
noncomputable def mlnApprox (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    ((k : Fin d) → Fin (n k)) → ℝ :=
  multilinearContract (mlnFactor A X Y) (multilinearContract (fun k ↦ (Y k)ᵀ) A)

/-- Definitional expansion of `mlnApprox`. -/
theorem mlnApprox_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    mlnApprox A X Y =
      multilinearContract (mlnFactor A X Y) (multilinearContract (fun k ↦ (Y k)ᵀ) A) := by rfl

/-- Equivalence of the two MLN representations (`accepted_paper.tex` lines 257–259):
`(A ×_{k=1}^d Y_kᵀ) ×_{k=1}^d A_k X_k (Y_kᵀ A_k X_k)⁺ = A ×_{k=1}^d P_k^{MLN}`. -/
theorem mlnApprox_eq_multilinearContract_proj (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (ModeComplIdx n k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    mlnApprox A X Y = multilinearContract (mlnModeProj A X Y) A := by
  rw [mlnApprox_def, multilinearContract_multilinearContract]
  rfl

end MultilinearNystrom

/-! ### 4. Section 3: Sequential Multilinear Nyström (SMLN), Prefix Kronecker Embeddings,
and Equations (1)–(2) -/

section SequentialMultilinearNystrom

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- Column multi-index type of the mode-`k` unfolding of the `k`-step prefix-sketched tensor
`B_k = A ×_{i < k} Y_iᵀ`, where modes `j < k` have sketched dimension `s j` and modes `j > k`
retain original dimension `n j`, of cardinality `(∏_{i < k} s_i) (∏_{i > k} n_i)`
(`accepted_paper.tex` lines 281, 300). -/
abbrev SMLNSketchColIdx (n s : Fin d → ℕ) (k : Fin d) : Type :=
  ModeComplIdx (seqModeProdDim n s k.1) k

/-- Prefix mode-matrix family equal to `(Y j)ᵀ : Matrix (Fin (s j)) (Fin (n j)) R` on already
sketched modes `j < m` and the identity matrix `1 : Matrix (Fin (n j)) (Fin (n j)) R` on
unprocessed modes `j ≥ m`. -/
def prefixSketchMatrix {R : Type*} [Semiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R) (m : ℕ) (j : Fin d) :
    Matrix (Fin (seqModeProdDim n s m j)) (Fin (n j)) R :=
  Matrix.of fun a b ↦
    if hj : j.1 < m then
      (Y j)ᵀ (Fin.cast (seqModeProdDim_apply_lt n s hj) a) b
    else
      if a.1 = b.1 then 1 else 0

/-- Definitional expansion of `prefixSketchMatrix`. -/
theorem prefixSketchMatrix_def {R : Type*} [Semiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R) (m : ℕ) (j : Fin d) :
    prefixSketchMatrix Y m j = Matrix.of fun a b ↦
      if hj : j.1 < m then
        (Y j)ᵀ (Fin.cast (seqModeProdDim_apply_lt n s hj) a) b
      else
        if a.1 = b.1 then 1 else 0 := by rfl

/-- On prefix modes `j < m`, `(prefixSketchMatrix Y m j)ᵀ` equals `Y j` up to casting the column
dimension `seqModeProdDim n s m j = s j`. -/
theorem prefixSketchMatrix_transpose_of_lt {R : Type*} [Semiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R) {m : ℕ} {j : Fin d} (hj : j.1 < m) :
    (prefixSketchMatrix Y m j)ᵀ =
      (Y j).submatrix id (Fin.cast (seqModeProdDim_apply_lt n s hj)) := by
  ext b a
  simp [prefixSketchMatrix, hj]

/-- On unprocessed modes `j ≥ m`, `prefixSketchMatrix Y m j` is the identity matrix (up to
`seqModeProdDim_apply_ge`). -/
theorem prefixSketchMatrix_of_ge {R : Type*} [Semiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R) {m : ℕ} {j : Fin d} (hj : ¬ j.1 < m) :
    prefixSketchMatrix Y m j =
      (1 : Matrix (Fin (n j)) (Fin (n j)) R).submatrix
        (Fin.cast (seqModeProdDim_apply_ge n s hj)) id := by
  ext a b
  simp [prefixSketchMatrix, hj, Matrix.one_apply, Fin.ext_iff]

/-- The **prefix Kronecker embedding matrix** `I ⊗ Y_{⊗_{< k}}` (`accepted_paper.tex` lines 252,
262) at mode `k : Fin d`, defined as the Kronecker product over `j ≠ k` of `Y_j` (for `j < k`) and
`I_{n_j}` (for `j > k`). -/
def prefixKronEmbed {R : Type*} [CommSemiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R) (k : Fin d) :
    Matrix (ModeComplIdx n k) (SMLNSketchColIdx n s k) R :=
  (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ prefixSketchMatrix Y k.1 j.1))ᵀ

/-- Definitional expansion of `prefixKronEmbed`:
`I ⊗ Y_{⊗_{< k}} = (⨂_{j ≠ k} prefixSketchMatrix Y k j)ᵀ`. -/
theorem prefixKronEmbed_def {R : Type*} [CommSemiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R) (k : Fin d) :
    prefixKronEmbed Y k =
      (modeKronOp (fun j : {j : Fin d // j ≠ k} ↦ prefixSketchMatrix Y k.1 j.1))ᵀ := by rfl

/-- Entrywise evaluation of `prefixKronEmbed Y k`: the product over `j ≠ k` of `(Y j) (r j) (c j)`
for `j < k` and `δ_{r_j, c_j}` for `j > k`. -/
@[simp, grind =] theorem prefixKronEmbed_apply {R : Type*} [CommSemiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R) (k : Fin d)
    (r_idx : ModeComplIdx n k) (c_idx : SMLNSketchColIdx n s k) :
    prefixKronEmbed Y k r_idx c_idx =
      ∏ j : {j : Fin d // j ≠ k}, prefixSketchMatrix Y k.1 j.1 (c_idx j) (r_idx j) := by rfl

/-- The `m`-step prefix-sketched tensor `B_m = A ×_{i < m} Y_iᵀ` obtained by contracting modes
`0, …, m - 1` of `A` with `Y_iᵀ`. -/
def prefixSketchedTensor {R : Type*} [CommSemiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R)
    (A : ((k : Fin d) → Fin (n k)) → R) (m : ℕ) :
    ((k : Fin d) → Fin (seqModeProdDim n s m k)) → R :=
  multilinearContract (prefixSketchMatrix Y m) A

/-- Definitional expansion of `prefixSketchedTensor`. -/
theorem prefixSketchedTensor_def {R : Type*} [CommSemiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R)
    (A : ((k : Fin d) → Fin (n k)) → R) (m : ℕ) :
    prefixSketchedTensor Y A m = multilinearContract (prefixSketchMatrix Y m) A := by rfl

/-- **Prefix-sketch mode-`k` matricization identity** (`accepted_paper.tex` lines 250, 258, 262):
the mode-`k` matricization of the prefix-sketched tensor `B_k = A ×_{i < k} Y_iᵀ` equals
`A_k (I ⊗ Y_{⊗_{< k}})`. -/
theorem modeUnfold_prefixSketchedTensor_eq {R : Type*} [CommSemiring R]
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) R)
    (A : ((k : Fin d) → Fin (n k)) → R) (k : Fin d) :
    modeUnfold k (prefixSketchedTensor Y A k.1) =
      (modeUnfold k A * prefixKronEmbed Y k).submatrix
        (Fin.cast (seqModeProdDim_apply_ge n s (Nat.lt_irrefl k.1))) id := by
  rw [prefixSketchedTensor_def, modeUnfold_multilinearContract, prefixKronEmbed_def]
  ext i c
  simp only [Matrix.mul_apply, submatrix_apply, id_eq]
  refine Finset.sum_congr rfl fun j _ ↦ congr_arg (· * _) ?_
  rw [Finset.sum_eq_single (Fin.cast (seqModeProdDim_apply_ge n s (Nat.lt_irrefl k.1)) i)]
  · simp [prefixSketchMatrix]
  · intro x _ hx
    have hne : i.1 ≠ x.1 := fun hval ↦ hx (Fin.ext hval.symm)
    simp [prefixSketchMatrix, hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Mode-`k` right-sketched matrix `Ω_k = A_k (I ⊗ Y_{⊗_{< k}}) X_k` of the Sequential Multilinear
Nyström (SMLN) algorithm (`accepted_paper.tex` lines 262, 282, 312). -/
def smlnOmega (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  modeUnfold k A * prefixKronEmbed Y k * X k

/-- Definitional expansion of `smlnOmega`: `Ω_k = A_k (I ⊗ Y_{⊗_{< k}}) X_k`. -/
theorem smlnOmega_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    smlnOmega A X Y k = modeUnfold k A * prefixKronEmbed Y k * X k := by rfl

/-- Mode-`k` core sketch matrix `Ψ_k = Y_kᵀ A_k (I ⊗ Y_{⊗_{< k}}) X_k = Y_kᵀ Ω_k` of the SMLN
algorithm (`accepted_paper.tex` lines 262, 282, 312). -/
def smlnPsi (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    Matrix (Fin (s k)) (Fin (r k)) ℝ :=
  (Y k)ᵀ * smlnOmega A X Y k

/-- Definitional expansion of `smlnPsi`: `Ψ_k = Y_kᵀ Ω_k`. -/
theorem smlnPsi_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    smlnPsi A X Y k = (Y k)ᵀ * smlnOmega A X Y k := by rfl

/-- Expanded form of `smlnPsi`: `Ψ_k = Y_kᵀ * (A_k * (I ⊗ Y_{⊗_{< k}}) * X_k)`. -/
theorem smlnPsi_eq (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    smlnPsi A X Y k = (Y k)ᵀ * (modeUnfold k A * prefixKronEmbed Y k * X k) := by rfl

/-- Mode-`k` SMLN factor matrix
`A_k (I ⊗ Y_{⊗_{< k}}) X_k (Y_kᵀ A_k (I ⊗ Y_{⊗_{< k}}) X_k)⁺ = Ω_k Ψ_k⁺` of size
`n_k × (r_k + ℓ_k)` (`Fin (n k) × Fin (s k)`) (`accepted_paper.tex` Equation (2), line 267). -/
noncomputable def smlnFactor (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (s k)) ℝ :=
  smlnOmega A X Y k * (smlnPsi A X Y k).pinv

/-- Definitional expansion of `smlnFactor`: `smlnFactor A X Y k = Ω_k * Ψ_k⁺`. -/
theorem smlnFactor_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    smlnFactor A X Y k = smlnOmega A X Y k * (smlnPsi A X Y k).pinv := by rfl

/-- **Equation (1): SMLN mode-`k` oblique projection** (`\label{eq: projection}`,
`accepted_paper.tex` line 262):
`P_k = A_k (I ⊗ Y_{⊗_{< k}}) X_k (Y_kᵀ A_k (I ⊗ Y_{⊗_{< k}}) X_k)⁺ Y_kᵀ`. -/
noncomputable def smlnModeProj (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (n k)) ℝ :=
  smlnFactor A X Y k * (Y k)ᵀ

/-- Definitional expansion of `smlnModeProj` matching Equation (1). -/
theorem smlnModeProj_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    smlnModeProj A X Y k =
      (modeUnfold k A * prefixKronEmbed Y k * X k) *
        ((Y k)ᵀ * (modeUnfold k A * prefixKronEmbed Y k * X k)).pinv * (Y k)ᵀ := by rfl

/-- Factored form `P_k = smlnFactor A X Y k * (Y k)ᵀ` of the SMLN mode-`k` oblique projection. -/
theorem smlnModeProj_eq_mul_transpose (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    smlnModeProj A X Y k = smlnFactor A X Y k * (Y k)ᵀ := by rfl

/-- Transposed factorization `P_kᵀ = Y_k * (smlnFactor A X Y k)ᵀ` used in Step 2 of Theorem 1
(`accepted_paper.tex` line 356). -/
theorem smlnModeProj_transpose (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    (smlnModeProj A X Y k)ᵀ = Y k * (smlnFactor A X Y k)ᵀ := by
  rw [smlnModeProj_eq_mul_transpose, transpose_mul, transpose_transpose]

/-- The SMLN mode-`k` operator `P_k` is an idempotent oblique projection (`P_k * P_k = P_k`)
for every tensor `A` and sketches `X_k, Y_k` by the second Penrose equation
`Ψ_k⁺ * Ψ_k * Ψ_k⁺ = Ψ_k⁺`. -/
theorem smlnModeProj_mul_self (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    smlnModeProj A X Y k * smlnModeProj A X Y k = smlnModeProj A X Y k := by
  dsimp only [smlnModeProj, smlnFactor, smlnPsi]
  set Ω := smlnOmega A X Y k
  set Ψ := (Y k)ᵀ * Ω
  calc (Ω * Ψ.pinv * (Y k)ᵀ) * (Ω * Ψ.pinv * (Y k)ᵀ)
      = Ω * (Ψ.pinv * ((Y k)ᵀ * Ω) * Ψ.pinv) * (Y k)ᵀ := by simp only [Matrix.mul_assoc]
    _ = Ω * Ψ.pinv * (Y k)ᵀ := by rw [pinv_mul_self_mul_pinv]

/-- Applying `smlnModeProj A X Y k` to `A_k (I ⊗ Y_{⊗_{< k}})` yields the Matrix Generalized
Nyström approximation `(M * X_k) * ((Y_k)ᵀ * M * X_k)⁺ * ((Y_k)ᵀ * M)` for
`M = A_k (I ⊗ Y_{⊗_{< k}})`. -/
theorem smlnModeProj_mul_eq_pinv (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) (k : Fin d) :
    smlnModeProj A X Y k * (modeUnfold k A * prefixKronEmbed Y k) =
      ((modeUnfold k A * prefixKronEmbed Y k) * X k) *
        ((Y k)ᵀ * (modeUnfold k A * prefixKronEmbed Y k) * X k).pinv *
          ((Y k)ᵀ * (modeUnfold k A * prefixKronEmbed Y k)) := by
  simp only [smlnModeProj_def, Matrix.mul_assoc]

/-- **Equation (2): SMLN approximant `Â := A ×_{k=1}^d P_k`** (`\label{eq: smln_projection}`,
`accepted_paper.tex` line 267). -/
noncomputable def smlnApprox (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    ((k : Fin d) → Fin (n k)) → ℝ :=
  multilinearContract (smlnModeProj A X Y) A

/-- Definitional expansion of `smlnApprox`: `Â = A ×_{k=1}^d P_k`. -/
theorem smlnApprox_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnApprox A X Y = multilinearContract (smlnModeProj A X Y) A := by rfl

/-- Core sketch tensor `B_d = A ×_{k=1}^d Y_kᵀ` of size `(r_1 + ℓ_1) × ⋯ × (r_d + ℓ_d)`
(`accepted_paper.tex` lines 267, 312, 317). -/
def smlnCoreSketch (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    ((k : Fin d) → Fin (s k)) → ℝ :=
  multilinearContract (fun k ↦ (Y k)ᵀ) A

/-- Definitional expansion of `smlnCoreSketch`: `B_d = A ×_{k=1}^d Y_kᵀ`. -/
theorem smlnCoreSketch_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnCoreSketch A Y = multilinearContract (fun k ↦ (Y k)ᵀ) A := by rfl

/-- Bundled Tucker decomposition `⟨A ×_{k=1}^d Y_kᵀ, fun k ↦ Ω_k Ψ_k⁺⟩` corresponding to the
right-hand side of Equation (2) (`\label{eq: smln_projection}`, `accepted_paper.tex` line 267). -/
noncomputable def smlnCoreTucker (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    TuckerDecomp d n s ℝ :=
  ⟨smlnCoreSketch A Y, smlnFactor A X Y⟩

/-- Definitional expansion of `smlnCoreTucker`. -/
theorem smlnCoreTucker_def (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnCoreTucker A X Y = ⟨smlnCoreSketch A Y, smlnFactor A X Y⟩ := by rfl

/-- Core tensor of `smlnCoreTucker`. -/
@[simp, grind =] theorem smlnCoreTucker_core (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    (smlnCoreTucker A X Y).core = smlnCoreSketch A Y := by rfl

/-- Factor matrices of `smlnCoreTucker`. -/
@[simp, grind =] theorem smlnCoreTucker_factors (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    (smlnCoreTucker A X Y).factors = smlnFactor A X Y := by rfl

/-- **Equation (2) equivalence** (`\label{eq: smln_projection}`, `accepted_paper.tex` line 267):
`Â = A ×_{k=1}^d P_k` equals
`(A ×_{k=1}^d Y_kᵀ) ×_{k=1}^d A_k (I ⊗ Y_{⊗_{< k}}) X_k (Y_kᵀ A_k (I ⊗ Y_{⊗_{< k}}) X_k)⁺`. -/
theorem smlnApprox_eq_core_contract (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnApprox A X Y =
      multilinearContract (smlnFactor A X Y) (multilinearContract (fun k ↦ (Y k)ᵀ) A) := by
  rw [smlnApprox_def, multilinearContract_multilinearContract]
  rfl

/-- Reformulation of Equation (2) via `TuckerDecomp.eval` on `smlnCoreTucker`. -/
theorem smlnApprox_eq_smlnCoreTucker_eval (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ) :
    smlnApprox A X Y = (smlnCoreTucker A X Y).eval :=
  smlnApprox_eq_core_contract A X Y

end SequentialMultilinearNystrom

/-! ### 5. Section 4: Bundled Sketch Output for `SMLN_Sketch` -/

section SketchOutput

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- Bundled outputs `[B_d, {Ω_k}, {Ψ_k}]` of Algorithm 2 (`SMLN_Sketch`,
`accepted_paper.tex` lines 305–317). -/
@[ext]
structure SMLNSketchOutput (d : ℕ) (n r s : Fin d → ℕ) where
  /-- Sketched core tensor `B_d` of size `(r_1 + ℓ_1) × ⋯ × (r_d + ℓ_d)`. -/
  B_d : ((k : Fin d) → Fin (s k)) → ℝ
  /-- Mode-`k` right-sketched matrices `Ω_k` of size `n_k × r_k`. -/
  Omega : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ
  /-- Mode-`k` two-sided sketch matrices `Ψ_k` of size `(r_k + ℓ_k) × r_k`. -/
  Psi : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ

instance : Zero (SMLNSketchOutput d n r s) := ⟨⟨0, 0, 0⟩⟩

instance : Add (SMLNSketchOutput d n r s) :=
  ⟨fun S₁ S₂ ↦ ⟨S₁.B_d + S₂.B_d, S₁.Omega + S₂.Omega, S₁.Psi + S₂.Psi⟩⟩

instance : Neg (SMLNSketchOutput d n r s) :=
  ⟨fun S ↦ ⟨-S.B_d, -S.Omega, -S.Psi⟩⟩

instance : Sub (SMLNSketchOutput d n r s) :=
  ⟨fun S₁ S₂ ↦ ⟨S₁.B_d - S₂.B_d, S₁.Omega - S₂.Omega, S₁.Psi - S₂.Psi⟩⟩

instance : SMul ℕ (SMLNSketchOutput d n r s) :=
  ⟨fun c S ↦ ⟨c • S.B_d, c • S.Omega, c • S.Psi⟩⟩

instance : SMul ℤ (SMLNSketchOutput d n r s) :=
  ⟨fun c S ↦ ⟨c • S.B_d, c • S.Omega, c • S.Psi⟩⟩

instance : SMul ℝ (SMLNSketchOutput d n r s) :=
  ⟨fun c S ↦ ⟨c • S.B_d, c • S.Omega, c • S.Psi⟩⟩

@[simp, grind =] theorem SMLNSketchOutput.zero_B_d :
    (0 : SMLNSketchOutput d n r s).B_d = 0 := by rfl

@[simp, grind =] theorem SMLNSketchOutput.zero_Omega :
    (0 : SMLNSketchOutput d n r s).Omega = 0 := by rfl

@[simp, grind =] theorem SMLNSketchOutput.zero_Psi :
    (0 : SMLNSketchOutput d n r s).Psi = 0 := by rfl

@[simp, grind =] theorem SMLNSketchOutput.add_B_d (S₁ S₂ : SMLNSketchOutput d n r s) :
    (S₁ + S₂).B_d = S₁.B_d + S₂.B_d := by rfl

@[simp, grind =] theorem SMLNSketchOutput.add_Omega (S₁ S₂ : SMLNSketchOutput d n r s) :
    (S₁ + S₂).Omega = S₁.Omega + S₂.Omega := by rfl

@[simp, grind =] theorem SMLNSketchOutput.add_Psi (S₁ S₂ : SMLNSketchOutput d n r s) :
    (S₁ + S₂).Psi = S₁.Psi + S₂.Psi := by rfl

@[simp, grind =] theorem SMLNSketchOutput.neg_B_d (S : SMLNSketchOutput d n r s) :
    (-S).B_d = -S.B_d := by rfl

@[simp, grind =] theorem SMLNSketchOutput.neg_Omega (S : SMLNSketchOutput d n r s) :
    (-S).Omega = -S.Omega := by rfl

@[simp, grind =] theorem SMLNSketchOutput.neg_Psi (S : SMLNSketchOutput d n r s) :
    (-S).Psi = -S.Psi := by rfl

@[simp, grind =] theorem SMLNSketchOutput.sub_B_d (S₁ S₂ : SMLNSketchOutput d n r s) :
    (S₁ - S₂).B_d = S₁.B_d - S₂.B_d := by rfl

@[simp, grind =] theorem SMLNSketchOutput.sub_Omega (S₁ S₂ : SMLNSketchOutput d n r s) :
    (S₁ - S₂).Omega = S₁.Omega - S₂.Omega := by rfl

@[simp, grind =] theorem SMLNSketchOutput.sub_Psi (S₁ S₂ : SMLNSketchOutput d n r s) :
    (S₁ - S₂).Psi = S₁.Psi - S₂.Psi := by rfl

@[simp, grind =] theorem SMLNSketchOutput.nsmul_B_d (c : ℕ) (S : SMLNSketchOutput d n r s) :
    (c • S).B_d = c • S.B_d := by rfl

@[simp, grind =] theorem SMLNSketchOutput.nsmul_Omega (c : ℕ) (S : SMLNSketchOutput d n r s) :
    (c • S).Omega = c • S.Omega := by rfl

@[simp, grind =] theorem SMLNSketchOutput.nsmul_Psi (c : ℕ) (S : SMLNSketchOutput d n r s) :
    (c • S).Psi = c • S.Psi := by rfl

@[simp, grind =] theorem SMLNSketchOutput.zsmul_B_d (c : ℤ) (S : SMLNSketchOutput d n r s) :
    (c • S).B_d = c • S.B_d := by rfl

@[simp, grind =] theorem SMLNSketchOutput.zsmul_Omega (c : ℤ) (S : SMLNSketchOutput d n r s) :
    (c • S).Omega = c • S.Omega := by rfl

@[simp, grind =] theorem SMLNSketchOutput.zsmul_Psi (c : ℤ) (S : SMLNSketchOutput d n r s) :
    (c • S).Psi = c • S.Psi := by rfl

@[simp, grind =] theorem SMLNSketchOutput.smul_B_d (c : ℝ) (S : SMLNSketchOutput d n r s) :
    (c • S).B_d = c • S.B_d := by rfl

@[simp, grind =] theorem SMLNSketchOutput.smul_Omega (c : ℝ) (S : SMLNSketchOutput d n r s) :
    (c • S).Omega = c • S.Omega := by rfl

@[simp, grind =] theorem SMLNSketchOutput.smul_Psi (c : ℝ) (S : SMLNSketchOutput d n r s) :
    (c • S).Psi = c • S.Psi := by rfl

instance : AddCommGroup (SMLNSketchOutput d n r s) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul c a := c • a
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  zsmul c a := c • a
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp <;> ring
  zsmul_neg' n a := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]

instance : Module ℝ (SMLNSketchOutput d n r s) where
  one_smul a := by ext <;> simp
  mul_smul c₁ c₂ a := by ext <;> simp <;> ring
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp <;> ring
  add_smul c₁ c₂ a := by ext <;> simp <;> ring
  zero_smul a := by ext <;> simp

end SketchOutput

end Papers.arxiv_2407_03849
