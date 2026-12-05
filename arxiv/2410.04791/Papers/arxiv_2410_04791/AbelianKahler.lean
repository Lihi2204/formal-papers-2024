module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04791.AbelianReduction
public import Papers.arxiv_2410_04791.NonAbelianVanishing

import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Kähler Metric Construction in the Abelian Rank-Zero Case and Lie-Algebraic Main Theorem

Formalization under standard Lean axioms of the simultaneous unitary diagonalization of commuting
Hermitian matrices $Y_1$ and $Y_2 + t Y_1$, the $r_0 = 0$ Hermitian-symplectic linear system
solution $v^\beta_\alpha = Y_\alpha \bar{a}_\beta$, the corrected frame perturbation
$\tilde{e}_\alpha = e_\alpha - \sum_{r=3}^n a_{\alpha r} e_r$ yielding a Kähler metric, and the
complete Lie-algebraic Kähler existence theorem for unimodular Hermitian-symplectic Lie algebras
with a codimension-$2$ abelian ideal $\mathfrak{a}$ satisfying $J\mathfrak{a} \neq \mathfrak{a}$,
from Section 4 (lines 479–519) of Kexiang Cao and Fangyang Zheng,
*"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`).

## Main declarations

- `Papers.arxiv_2410_04791.exists_unitary_conj_diagonal_of_commute`: simultaneous unitary
  diagonalization of two commuting complex Hermitian matrices.
- `Papers.arxiv_2410_04791.exists_isKahlerMetric_of_abelian_rank_zero`: construction of a Kähler
  metric in the abelian quotient $r_0 = 0$ case (`main.tex:479–519`).
- `Papers.arxiv_2410_04791.exists_isKahlerMetric_of_isHermitianSymplecticMetric`: full
  Lie-algebraic reduction proving that any finite-dimensional unimodular real Lie algebra with
  codimension-$2$ abelian ideal $\mathfrak{a}$, integrable complex structure $J$ satisfying
  $J\mathfrak{a} \neq \mathfrak{a}$, and a Hermitian-symplectic metric admits a Kähler metric.

## Source correspondence

In `main.tex` (`arXiv:2410.04791v1`, Section 4, lines 479–519):
- Lines 480–482: `exists_unitary_conj_diagonal_of_commute` and tail unitary frame change.
- Lines 485–513: inversion of $I + S^* S$ and range
  membership $v^\beta_\alpha \in \mathrm{Im}(Y_\alpha)$.
- Lines 514–519: Kähler frame perturbation $\tilde{e}$ and direct verification of vanishing
  Chern torsion $\tilde{T} = 0$ (`exists_isKahlerMetric_of_abelian_rank_zero`), combined with
  `NonAbelianVanishing` into `exists_isKahlerMetric_of_isHermitianSymplecticMetric`.

## Formalization Notes

In `main.tex` (`arXiv:2410.04791v1`, Section 4, lines 513–517), the
text defines $a_\beta$ via $v^\beta_\alpha = Y_\alpha \bar{a}_\beta$ and sets
$\tilde{e}_\alpha = e_\alpha + \sum_{i=3}^n a_{\alpha i} e_i$, then claims
$\tilde{v}^\beta_\alpha = v^\beta_\alpha - Y_\alpha \bar{a}_\beta = 0$; under the plus sign one
instead gets $\tilde{v}^\beta_\alpha = v^\beta_\alpha + Y_\alpha \bar{a}_\beta = 2 v^\beta_\alpha$.
Using $\tilde{e}_\alpha = e_\alpha - \sum_{i=3}^n a_{\alpha i} e_i$ yields
$\tilde{v}^\beta_\alpha = 0$ and $\tilde{T} = 0$, giving a Kähler metric.
-/

public section

namespace Papers.arxiv_2410_04791

noncomputable section

open scoped ComplexConjugate Matrix TensorProduct

section AbelianKahlerConstruction

private lemma fin2_eq (α : Fin 2) : α = 0 ∨ α = 1 := by fin_cases α <;> simp

/-! ### 1. Simultaneous Unitary Diagonalization of Commuting Hermitian Matrices -/

/-- Two commuting Hermitian matrices over `ℂ` are simultaneously unitarily diagonalizable: there
exists a unitary matrix `U` (`U * Uᴴ = 1`, `Uᴴ * U = 1`) and real diagonal entries `d₁, d₂` such
that `U * H₁ * Uᴴ = diagonal d₁` and `U * H₂ * Uᴴ = diagonal d₂`. -/
theorem exists_unitary_conj_diagonal_of_commute {m : ℕ}
    {H₁ H₂ : Matrix (Fin m) (Fin m) ℂ} (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian)
    (hcomm : H₁ * H₂ = H₂ * H₁) :
    ∃ (U : Matrix (Fin m) (Fin m) ℂ) (d₁ d₂ : Fin m → ℝ),
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
        U * H₁ * Uᴴ = Matrix.diagonal (fun r ↦ (d₁ r : ℂ)) ∧
        U * H₂ * Uᴴ = Matrix.diagonal (fun r ↦ (d₂ r : ℂ)) := by
  let E := EuclideanSpace ℂ (Fin m)
  let A : E →ₗ[ℂ] E := Matrix.toEuclideanLin H₁
  let B : E →ₗ[ℂ] E := Matrix.toEuclideanLin H₂
  have hA : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr h1
  have hB : B.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr h2
  have hAB : Commute A B := by
    rw [Commute, SemiconjBy]
    ext v i
    have hmul : ∀ M N : Matrix (Fin m) (Fin m) ℂ,
        (Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin N) v =
          Matrix.toEuclideanLin (M * N) v := fun M N ↦ by
      ext j
      simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec_mulVec]
    change (A ∘ₗ B) v i = (B ∘ₗ A) v i
    rw [hmul H₁ H₂, hmul H₂ H₁, hcomm]
  classical
  let ι := Module.End.Eigenvalues A × Module.End.Eigenvalues B
  let _ : Fintype ι := Fintype.ofFinite ι
  let V : ι → Submodule ℂ E := fun p ↦
    Module.End.eigenspace A p.1.val ⊓ Module.End.eigenspace B p.2.val
  have hV_orth : OrthogonalFamily ℂ (fun p : ι ↦ V p) (fun p ↦ (V p).subtypeₗᵢ) :=
    OrthogonalFamily.of_pairwise fun p q hpq v ⟨hv1, hv2⟩ ↦ by
      obtain h₁ | h₂ : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        rwa [Ne.eq_def, Prod.ext_iff, not_and_or] at hpq
      all_goals intro w ⟨hw1, hw2⟩
      · exact hA.orthogonalFamily_eigenspaces.pairwise (Subtype.coe_ne_coe.mpr h₁) hv1 w hw1
      · exact hB.orthogonalFamily_eigenspaces.pairwise (Subtype.coe_ne_coe.mpr h₂) hv2 w hw2
  have hV : DirectSum.IsInternal V := by
    rw [hV_orth.isInternal_iff, Submodule.orthogonal_eq_bot_iff, eq_top_iff,
      ← hA.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hB hAB]
    refine iSup₂_le fun α γ ↦ ?_
    by_cases hα : Module.End.HasEigenvalue A α
    · by_cases hγ : Module.End.HasEigenvalue B γ
      · exact le_iSup V (⟨α, hα⟩, ⟨γ, hγ⟩)
      · rw [Module.End.hasEigenvalue_iff.not_left.mp hγ, inf_bot_eq]
        exact bot_le
    · rw [Module.End.hasEigenvalue_iff.not_left.mp hα, bot_inf_eq]
      exact bot_le
  have hnE : Module.finrank ℂ E = m := finrank_euclideanSpace_fin
  let b := hV.subordinateOrthonormalBasis hnE hV_orth
  let idx : Fin m → ι := fun r ↦ hV.subordinateOrthonormalBasisIndex hnE r hV_orth
  let d₁ : Fin m → ℝ := fun r ↦ (idx r).1.val.re
  let d₂ : Fin m → ℝ := fun r ↦ (idx r).2.val.re
  have hd₁ : ∀ r : Fin m, (d₁ r : ℂ) = (idx r).1.val := fun r ↦
    Complex.conj_eq_iff_re.mp (hA.conj_eigenvalue_eq_self (idx r).1.2)
  have hd₂ : ∀ r : Fin m, (d₂ r : ℂ) = (idx r).2.val := fun r ↦
    Complex.conj_eq_iff_re.mp (hB.conj_eigenvalue_eq_self (idx r).2.2)
  let Q : Matrix (Fin m) (Fin m) ℂ :=
    (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.toMatrix b.toBasis
  have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin m) ℂ :=
    (EuclideanSpace.basisFun (Fin m) ℂ).toMatrix_orthonormalBasis_mem_unitary b
  have hQQH : Q * Qᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hQ_mem)
  have hQHQ : Qᴴ * Q = 1 := (Matrix.mem_unitaryGroup_iff'.mp hQ_mem)
  have hQ_apply : ∀ i j : Fin m, Q i j = (b j) i := fun i j ↦ by
    simp only [Q, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr]
  have hdiag : ∀ (H : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ),
      (∀ s : Fin m, Matrix.toEuclideanLin H (b s) = (d s : ℂ) • b s) →
      Qᴴ * H * Q = Matrix.diagonal (fun r ↦ (d r : ℂ)) := by
    intro H d hH
    have hHQ : ∀ i s : Fin m, (H * Q) i s = (d s : ℂ) * Q i s := fun i s ↦ by
      rw [Matrix.mul_apply]
      have h1 : (∑ k : Fin m, H i k * Q k s) = (H *ᵥ (b s).ofLp) i := by
        simp only [Matrix.mulVec, dotProduct, hQ_apply]
      have h2 : (H *ᵥ (b s).ofLp) i = (Matrix.toEuclideanLin H (b s)) i := by
        simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      rw [h1, h2, hH s]
      rw [PiLp.smul_apply, smul_eq_mul, hQ_apply]
    ext r s
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hHQ]
    have hmul : (∑ i : Fin m, Qᴴ r i * ((d s : ℂ) * Q i s)) = (Qᴴ * Q) r s * (d s : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, hQHQ, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rw [one_mul]
    · rw [zero_mul]
  refine ⟨Qᴴ, d₁, d₂, ?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using hQHQ
  · simpa only [Matrix.conjTranspose_conjTranspose] using hQQH
  · rw [Matrix.conjTranspose_conjTranspose]
    exact hdiag H₁ d₁ fun r ↦ by
      have hm := hV.subordinateOrthonormalBasis_subordinate hnE r hV_orth
      rw [hd₁ r]
      exact Module.End.mem_eigenspace_iff.mp hm.1
  · rw [Matrix.conjTranspose_conjTranspose]
    exact hdiag H₂ d₂ fun r ↦ by
      have hm := hV.subordinateOrthonormalBasis_subordinate hnE r hV_orth
      rw [hd₂ r]
      exact Module.End.mem_eigenspace_iff.mp hm.2

/-! ### 2. Tail Unitary Block Frame Transformation -/

/-- Lift an `(n - 2) × (n - 2)` unitary matrix on the tail block to an `n × n` matrix fixing
the first two head frame vectors. -/
private def blockDiagTail {n : ℕ} (hn : 2 ≤ n)
    (Ut : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 Ut).submatrix
    (headTailEquiv hn).symm (headTailEquiv hn).symm

private lemma blockDiagTail_head_head {n : ℕ} (hn : 2 ≤ n)
    (Ut : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ) (α β : Fin 2) :
    blockDiagTail hn Ut (headIdx hn α) (headIdx hn β) = if α = β then 1 else 0 := by
  change (Matrix.fromBlocks 1 0 0 Ut) ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl α)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl β))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]

private lemma blockDiagTail_head_tail {n : ℕ} (hn : 2 ≤ n)
    (Ut : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ) (α : Fin 2) (r : Fin (n - 2)) :
    blockDiagTail hn Ut (headIdx hn α) (tailIdx hn r) = 0 := by
  change (Matrix.fromBlocks 1 0 0 Ut) ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl α)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr r))) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

private lemma blockDiagTail_tail_head {n : ℕ} (hn : 2 ≤ n)
    (Ut : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ) (r : Fin (n - 2)) (α : Fin 2) :
    blockDiagTail hn Ut (tailIdx hn r) (headIdx hn α) = 0 := by
  change (Matrix.fromBlocks 1 0 0 Ut) ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr r)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl α))) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

private lemma blockDiagTail_tail_tail {n : ℕ} (hn : 2 ≤ n)
    (Ut : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ) (r s : Fin (n - 2)) :
    blockDiagTail hn Ut (tailIdx hn r) (tailIdx hn s) = Ut r s := by
  change (Matrix.fromBlocks 1 0 0 Ut) ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr r)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr s))) = Ut r s
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]

private lemma blockDiagTail_mul_conjTranspose {n : ℕ} (hn : 2 ≤ n)
    {Ut : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ} (hUt : Ut * Utᴴ = 1) :
    blockDiagTail hn Ut * (blockDiagTail hn Ut)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
  rcases eq_headIdx_or_tailIdx hn i with ⟨α, rfl⟩ | ⟨r, rfl⟩ <;>
  rcases eq_headIdx_or_tailIdx hn j with ⟨β, rfl⟩ | ⟨s, rfl⟩
  · simp only [Matrix.conjTranspose_apply, blockDiagTail_head_head, blockDiagTail_head_tail,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply, headIdx_inj hn]
    by_cases hab : α = β
    · subst hab; simp
    · simp [hab]
  · simp only [Matrix.conjTranspose_apply, blockDiagTail_head_head, blockDiagTail_head_tail,
      blockDiagTail_tail_head, blockDiagTail_tail_tail, star_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, headIdx_ne_tailIdx hn, ↓reduceIte]
  · simp only [Matrix.conjTranspose_apply, blockDiagTail_tail_head, blockDiagTail_head_head,
      blockDiagTail_tail_tail, blockDiagTail_head_tail, star_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, tailIdx_ne_headIdx hn, ↓reduceIte]
  · simp only [Matrix.conjTranspose_apply, blockDiagTail_tail_head, star_zero, mul_zero,
      Finset.sum_const_zero, zero_add, blockDiagTail_tail_tail, Matrix.one_apply, tailIdx_inj hn]
    have h := congrFun (congrFun hUt r) s
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

private lemma conjTranspose_mul_blockDiagTail {n : ℕ} (hn : 2 ≤ n)
    {Ut : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ} (hUt' : Utᴴ * Ut = 1) :
    (blockDiagTail hn Ut)ᴴ * blockDiagTail hn Ut = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
  rcases eq_headIdx_or_tailIdx hn i with ⟨α, rfl⟩ | ⟨r, rfl⟩ <;>
  rcases eq_headIdx_or_tailIdx hn j with ⟨β, rfl⟩ | ⟨s, rfl⟩
  · simp only [Matrix.conjTranspose_apply, blockDiagTail_head_head, blockDiagTail_tail_head,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply, headIdx_inj hn]
    by_cases hab : α = β
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · simp only [Matrix.conjTranspose_apply, blockDiagTail_head_head, blockDiagTail_head_tail,
      blockDiagTail_tail_head, blockDiagTail_tail_tail, star_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, headIdx_ne_tailIdx hn, ↓reduceIte]
  · simp only [Matrix.conjTranspose_apply, blockDiagTail_head_tail, blockDiagTail_tail_head,
      blockDiagTail_tail_tail, star_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.one_apply, tailIdx_ne_headIdx hn, ↓reduceIte]
  · simp only [Matrix.conjTranspose_apply, blockDiagTail_head_tail, star_zero, zero_mul,
      Finset.sum_const_zero, zero_add, blockDiagTail_tail_tail, Matrix.one_apply, tailIdx_inj hn]
    have h := congrFun (congrFun hUt' r) s
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

private lemma realPart_smul_mem_idealAJ {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id) {𝔞 : LieIdeal ℝ L}
    {z : ℂ ⊗[ℝ] L} (hz10 : z ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I)
    (hzre : TauCeti.realPart L z ∈ idealAJ J 𝔞) (c : ℂ) :
    TauCeti.realPart L (c • z) ∈ idealAJ J 𝔞 := by
  have hz_eq : z = iotaOneZero J (TauCeti.realPart L z) :=
    (eq_iotaOneZero_realPart hJ2 hz10).symm
  have hcz : c • z = iotaOneZero J (c.re • TauCeti.realPart L z +
      c.im • J (TauCeti.realPart L z)) := by
    rw [map_add, map_smul, map_smul, iotaOneZero_apply_J hJ2, ← hz_eq]
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    rfl
  rw [hcz, realPart_iotaOneZero]
  exact (idealAJ J 𝔞).add_mem ((idealAJ J 𝔞).smul_mem _ hzre)
    ((idealAJ J 𝔞).smul_mem _ (apply_J_mem_idealAJ hJ2 hzre))

private lemma isAdmissibleFrame_transformFrame_blockDiagTail {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} {𝔞 : LieIdeal ℝ L} {hn : 2 ≤ n}
    {e : Fin n → ℂ ⊗[ℝ] L} {x y : L} (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {Ut : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ} (hUt : Ut * Utᴴ = 1) (hUt' : Utᴴ * Ut = 1) :
    IsAdmissibleFrame J g 𝔞 hn (transformFrame (blockDiagTail hn Ut) e) x y := by
  have hU : blockDiagTail hn Ut * (blockDiagTail hn Ut)ᴴ = 1 :=
    blockDiagTail_mul_conjTranspose hn hUt
  have hU' : (blockDiagTail hn Ut)ᴴ * blockDiagTail hn Ut = 1 :=
    conjTranspose_mul_blockDiagTail hn hUt'
  have hhead : ∀ α : Fin 2, transformFrame (blockDiagTail hn Ut) e (headIdx hn α) =
      e (headIdx hn α) := fun α ↦ by
    rw [transformFrame_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn, Fin.sum_univ_two]
    have htail : ∑ r : Fin (n - 2),
        blockDiagTail hn Ut (headIdx hn α) (tailIdx hn r) • e (tailIdx hn r) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [blockDiagTail_head_tail, zero_smul]
    rcases fin2_eq α with rfl | rfl <;>
      simp [blockDiagTail_head_head, htail]
  refine ⟨isUnitaryFrame_transformFrame hadm.isUnitaryFrame hU hU', hadm.x_mem, hadm.y_mem,
    hadm.x_orth, hadm.y_orth, hadm.x_norm, hadm.y_norm, hadm.xy_orth, fun r ↦ ?_, ?_, ?_⟩
  · rw [transformFrame_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    have hhead_zero : ∑ α : Fin 2,
        blockDiagTail hn Ut (tailIdx hn r) (headIdx hn α) • e (headIdx hn α) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by rw [blockDiagTail_tail_head, zero_smul]
    rw [hhead_zero, zero_add, map_sum]
    exact (idealAJ J 𝔞).sum_mem fun s _ ↦
      realPart_smul_mem_idealAJ hJ2 (hadm.isFrame.mem_oneZero _) (hadm.tail_realPart_mem s) _
  · rw [hhead 0, hadm.head_zero]
  · rw [hhead 0, hhead 1, hadm.iotaOneZero_y_eq]

private lemma blockY_transformFrame_blockDiagTail {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {n : ℕ} {J : Module.End ℝ L} (hJ2 : J ∘ₗ J = -LinearMap.id)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g) {𝔞 : LieIdeal ℝ L}
    {hn : 2 ≤ n} {e : Fin n → ℂ ⊗[ℝ] L} {x y : L} (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {Ut : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ} (hUt : Ut * Utᴴ = 1) (hUt' : Utᴴ * Ut = 1)
    (α : Fin 2) :
    blockY hn hJ2
        (isUnitaryFrame_transformFrame hadm.isUnitaryFrame
          (blockDiagTail_mul_conjTranspose hn hUt)
          (conjTranspose_mul_blockDiagTail hn hUt')).isFrame α =
      Ut * blockY hn hJ2 hadm.isFrame α * Utᴴ := by
  let U := blockDiagTail hn Ut
  have hU := blockDiagTail_mul_conjTranspose hn hUt
  have hU' := conjTranspose_mul_blockDiagTail hn hUt'
  ext r s
  rw [blockY_apply, structD_transformFrame_unitary hJ2 hg hadm.isUnitaryFrame hU hU']
  rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
  have hhead_a : ∑ γ : Fin 2, ∑ b : Fin n, ∑ c : Fin n,
      star (U (tailIdx hn s) (headIdx hn γ)) * U (tailIdx hn r) b * U (headIdx hn α) c *
        structD hJ2 hadm.isFrame (headIdx hn γ) b c = 0 :=
    Finset.sum_eq_zero fun γ _ ↦ by
      simp only [U, blockDiagTail_tail_head, star_zero, zero_mul, Finset.sum_const_zero]
  rw [hhead_a, zero_add]
  have htail_a :
      ∑ a : Fin (n - 2), ∑ b : Fin n, ∑ c : Fin n,
        star (U (tailIdx hn s) (tailIdx hn a)) * U (tailIdx hn r) b * U (headIdx hn α) c *
          structD hJ2 hadm.isFrame (tailIdx hn a) b c =
      ∑ a : Fin (n - 2), ∑ b : Fin (n - 2),
        star (Ut s a) * Ut r b * blockY hn hJ2 hadm.isFrame α b a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    have hhead_b : ∑ γ : Fin 2, ∑ c : Fin n,
        star (U (tailIdx hn s) (tailIdx hn a)) * U (tailIdx hn r) (headIdx hn γ) *
          U (headIdx hn α) c * structD hJ2 hadm.isFrame (tailIdx hn a) (headIdx hn γ) c = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by
        simp only [U, blockDiagTail_tail_head, mul_zero, zero_mul, Finset.sum_const_zero]
    rw [hhead_b, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    have htail_c : ∑ k : Fin (n - 2),
        star (U (tailIdx hn s) (tailIdx hn a)) * U (tailIdx hn r) (tailIdx hn b) *
          U (headIdx hn α) (tailIdx hn k) *
          structD hJ2 hadm.isFrame (tailIdx hn a) (tailIdx hn b) (tailIdx hn k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp only [U, blockDiagTail_head_tail, mul_zero, zero_mul]
    rw [htail_c, add_zero]
    have hhead_c : ∑ γ : Fin 2,
        star (U (tailIdx hn s) (tailIdx hn a)) * U (tailIdx hn r) (tailIdx hn b) *
          U (headIdx hn α) (headIdx hn γ) *
          structD hJ2 hadm.isFrame (tailIdx hn a) (tailIdx hn b) (headIdx hn γ) =
        star (Ut s a) * Ut r b * blockY hn hJ2 hadm.isFrame α b a := by
      rw [Finset.sum_eq_single α]
      · simp only [U, blockDiagTail_tail_tail, blockDiagTail_head_head, ↓reduceIte, mul_one,
          blockY_apply]
      · intro γ _ hγα
        simp only [U, blockDiagTail_head_head, hγα.symm, ↓reduceIte, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ α) h
    exact hhead_c
  rw [htail_a, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-! ### 3. Solving `(L2)`–`(L6)` and `(Jacobi2)` in the Diagonalized `r₀ = 0` Frame -/

private lemma exists_aVec_of_abelian_rank_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    {hn : 2 ≤ n} {e : Fin n → ℂ ⊗[ℝ] L} {x y : L}
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    (hbc : HasBracketConstants J 𝔞 x y 0 0 0 0 0 0)
    (hHS : IsHermitianSymplecticMetric J g)
    (d₁ d₂ : Fin (n - 2) → ℝ)
    (hY₀_diag : blockY hn hJ.1 hadm.isFrame 0 = Matrix.diagonal (fun r ↦ (d₁ r : ℂ)))
    (hY₁_diag : blockY hn hJ.1 hadm.isFrame 1 =
      Matrix.diagonal (fun r ↦ (d₂ r : ℂ) - paramT J g x y * (d₁ r : ℂ))) :
    ∃ aVec : Fin 2 → Fin (n - 2) → ℂ,
      ∀ (α β : Fin 2) (r : Fin (n - 2)),
        colV hn hJ.1 hadm.isFrame α β r =
          blockY hn hJ.1 hadm.isFrame α r r * star (aVec β r) := by
  obtain ⟨p, u, S, hS_skew, ⟨_, _⟩, hL2, hL3, hL4, _, hL6⟩ :=
    hadm.exists_skewBlock_of_isHermitianSymplectic hJ hg hcodim hJ𝔞 hHS
  let Y₀ := blockY hn hJ.1 hadm.isFrame 0
  let Y₁ := blockY hn hJ.1 hadm.isFrame 1
  let v := colV hn hJ.1 hadm.isFrame
  let t := paramT J g x y
  have ht_star : star t = -t := star_paramT J g x y
  have hY₀_herm : Y₀ᴴ = Y₀ := by
    change (blockY hn hJ.1 hadm.isFrame 0)ᴴ = blockY hn hJ.1 hadm.isFrame 0
    rw [hY₀_diag]
    ext r s
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs]
  have hY₀_map : Y₀.map star = Y₀ := by
    change (blockY hn hJ.1 hadm.isFrame 0).map star = blockY hn hJ.1 hadm.isFrame 0
    rw [hY₀_diag]
    ext r s
    simp only [Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]
  have hY₁_herm_eq : Y₁ᴴ = Matrix.diagonal (fun r ↦ (d₂ r : ℂ) + t * (d₁ r : ℂ)) := by
    change (blockY hn hJ.1 hadm.isFrame 1)ᴴ = _
    rw [hY₁_diag]
    ext r s
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; simp [t, ht_star]
    · simp [hrs, Ne.symm hrs]
  have hY₁_map : Y₁.map star = Y₁ᴴ := by
    change (blockY hn hJ.1 hadm.isFrame 1).map star = Y₁ᴴ
    rw [hY₁_herm_eq, hY₁_diag]
    ext r s
    simp only [Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; simp [t, ht_star]
    · simp [hrs]
  have hY₁H_map : (Y₁ᴴ).map star = Y₁ := by
    change (Y₁ᴴ).map star = blockY hn hJ.1 hadm.isFrame 1
    rw [hY₁_herm_eq, hY₁_diag]
    ext r s
    simp only [Matrix.map_apply, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; simp [t, ht_star]; ring
    · simp [hrs]
  have hY₁H_lin : Y₁ᴴ = Y₁ + (2 * t) • Y₀ := by
    change Y₁ᴴ = blockY hn hJ.1 hadm.isFrame 1 + (2 * t) • blockY hn hJ.1 hadm.isFrame 0
    rw [hY₁_herm_eq, hY₁_diag, hY₀_diag]
    ext r s
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hrs : r = s
    · subst hrs; simp; ring
    · simp [hrs]
  have hY₀_S : Y₀ * S = -S * Y₀ := by
    have h0 := hL3 0
    change Y₀ᴴ * S + S * Y₀.map star = 0 at h0
    rw [hY₀_herm, hY₀_map] at h0
    have h0' := eq_neg_of_add_eq_zero_left h0
    simpa [Matrix.neg_mul] using h0'
  have hSH_Y₀ : Sᴴ * Y₀ = -Y₀ * Sᴴ := by
    have hc := congrArg Matrix.conjTranspose hY₀_S
    rw [Matrix.conjTranspose_mul, Matrix.neg_mul, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_mul, hY₀_herm, (Matrix.neg_mul Y₀ Sᴴ).symm] at hc
    exact hc
  have hY₁H_S : Y₁ᴴ * S = -S * Y₁ᴴ := by
    have h1 := hL3 1
    change Y₁ᴴ * S + S * Y₁.map star = 0 at h1
    rw [hY₁_map] at h1
    have h1' := eq_neg_of_add_eq_zero_left h1
    simpa [Matrix.neg_mul] using h1'
  have hSH_Y₁ : Sᴴ * Y₁ = -Y₁ * Sᴴ := by
    have hc := congrArg Matrix.conjTranspose hY₁H_S
    rw [Matrix.conjTranspose_mul, Matrix.neg_mul, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (Matrix.neg_mul Y₁ Sᴴ).symm] at hc
    exact hc
  have hY₁_S : Y₁ * S = -S * Y₁ := by
    have hsub : Y₁ = Y₁ᴴ - (2 * t) • Y₀ := eq_sub_of_add_eq hY₁H_lin.symm
    rw [hsub, Matrix.sub_mul, Matrix.smul_mul, hY₁H_S, hY₀_S, Matrix.mul_sub,
      Matrix.mul_smul]
  have hSH_Y₁H : Sᴴ * Y₁ᴴ = -Y₁ᴴ * Sᴴ := by
    rw [hY₁H_lin, Matrix.mul_add, Matrix.mul_smul, hSH_Y₁, hSH_Y₀]
    simp only [Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul, neg_add, smul_neg]
  have hcomm_SHS : ∀ D : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ,
      (D * S = -S * D) → (Sᴴ * D = -D * Sᴴ) → (Sᴴ * S) * D = D * (Sᴴ * S) := by
    intro D hDS hSHD
    calc
      (Sᴴ * S) * D = Sᴴ * (S * D) := Matrix.mul_assoc Sᴴ S D
      _ = Sᴴ * (-D * S) := by rw [show S * D = -D * S by
          calc S * D = -(-S * D) := by simp
          _ = -(D * S) := by rw [hDS]
          _ = -D * S := (Matrix.neg_mul D S).symm]
      _ = -(Sᴴ * D) * S := by simp [Matrix.mul_assoc]
      _ = -(-D * Sᴴ) * S := by rw [hSHD]
      _ = D * (Sᴴ * S) := by simp [Matrix.mul_assoc]
  have hSHS_Y₀ : (Sᴴ * S) * Y₀ = Y₀ * (Sᴴ * S) := hcomm_SHS Y₀ hY₀_S hSH_Y₀
  have hSHS_Y₁ : (Sᴴ * S) * Y₁ = Y₁ * (Sᴴ * S) := hcomm_SHS Y₁ hY₁_S hSH_Y₁
  have hSHS_Y₁H : (Sᴴ * S) * Y₁ᴴ = Y₁ᴴ * (Sᴴ * S) := by
    rw [hY₁H_lin, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, hSHS_Y₁,
      hSHS_Y₀]
  let M : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ := 1 + Sᴴ * S
  have hM_inj : Function.Injective M.mulVec := by
    have hM_zero : ∀ w : Fin (n - 2) → ℂ, M *ᵥ w = 0 → w = 0 := by
      intro w hw
      have hdot := congrArg (dotProduct (star w)) hw
      rw [dotProduct_zero] at hdot
      have hexp : dotProduct (star w) (M *ᵥ w) =
          ∑ r : Fin (n - 2), ((‖w r‖ ^ 2 + ‖(S *ᵥ w) r‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [M]
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        have h1 : dotProduct (star w) w = ∑ r : Fin (n - 2), ((‖w r‖ ^ 2 : ℝ) : ℂ) := by
          simp [dotProduct, Complex.conj_mul']
        have h2 : dotProduct (star (S *ᵥ w)) (S *ᵥ w) =
            ∑ r : Fin (n - 2), ((‖(S *ᵥ w) r‖ ^ 2 : ℝ) : ℂ) := by
          simp [dotProduct, Complex.conj_mul']
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        push_cast; ring
      rw [hexp] at hdot
      have hre := congrArg Complex.re hdot
      simp only [← Complex.ofReal_sum, Complex.ofReal_re, Complex.zero_re] at hre
      ext r
      have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ by positivity)).mp
        hre r (Finset.mem_univ r)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        (by linarith [sq_nonneg ‖w r‖, sq_nonneg ‖(S *ᵥ w) r‖]))
    intro x y hxy
    exact sub_eq_zero.mp (hM_zero (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  have hM_det : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hM_inj)
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_det
  have hcomm_Minv : ∀ D : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ,
      (Sᴴ * S) * D = D * (Sᴴ * S) → M⁻¹ * D = D * M⁻¹ := by
    intro D hD
    have hMD : M * D = D * M := by
      simp only [M, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hD]
    calc
      M⁻¹ * D = M⁻¹ * (D * 1) := by rw [Matrix.mul_one]
      _ = M⁻¹ * (D * (M * M⁻¹)) := by rw [hM_mul_inv]
      _ = M⁻¹ * ((D * M) * M⁻¹) := by rw [Matrix.mul_assoc]
      _ = M⁻¹ * ((M * D) * M⁻¹) := by rw [hMD]
      _ = (M⁻¹ * M) * (D * M⁻¹) := by simp only [Matrix.mul_assoc]
      _ = D * M⁻¹ := by rw [hM_inv_mul, Matrix.one_mul]
  have hMinv_Y₀ : M⁻¹ * Y₀ = Y₀ * M⁻¹ := hcomm_Minv Y₀ hSHS_Y₀
  have hMinv_Y₁ : M⁻¹ * Y₁ = Y₁ * M⁻¹ := hcomm_Minv Y₁ hSHS_Y₁
  have hMinv_Y₁H : M⁻¹ * Y₁ᴴ = Y₁ᴴ * M⁻¹ := hcomm_Minv Y₁ᴴ hSHS_Y₁H
  have hE_zero : ∀ α γ β : Fin 2, blockE hn hJ.1 hadm.isFrame α γ β = 0 := by
    intro α γ β
    rw [blockE_apply]
    rcases fin2_eq α with rfl | rfl <;>
    rcases fin2_eq β with rfl | rfl <;>
    rcases fin2_eq γ with rfl | rfl
    · rw [hadm.structD_head0_head0_head0 hJ hg hbc]; simp
    · rw [hadm.structD_head0_head1_head0 hJ hg hbc]; simp
    · rw [hadm.structD_head1_head0_head0 hJ hg hbc]; simp
    · rw [hadm.structD_head1_head1_head0 hJ hg hbc]; simp
    · rw [hadm.structD_head0_head0_head1 hJ hg hbc]; simp
    · rw [hadm.structD_head0_head1_head1 hJ hg hbc]; simp
    · rw [hadm.structD_head1_head0_head1 hJ hg hbc]; simp
    · rw [hadm.structD_head1_head1_head1 hJ hg hbc]; simp
  have hL4' : ∀ α β : Fin 2,
      S *ᵥ star (v α β) + (blockY hn hJ.1 hadm.isFrame α)ᴴ *ᵥ u β = Complex.I • v β α := by
    intro α β
    have h4 := hL4 α β
    simp only [hE_zero, star_zero, zero_smul, Finset.sum_const_zero, zero_add] at h4
    exact h4
  have hSH_map : S.map star = -Sᴴ := by
    ext r s
    have hskew : S s r = -S r s := by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hS_skew r) s
    simp [Matrix.conjTranspose_apply, Matrix.map_apply, hskew]
  have hY_map_H : ∀ α : Fin 2, (blockY hn hJ.1 hadm.isFrame α)ᴴ.map star =
      blockY hn hJ.1 hadm.isFrame α := fun α ↦ by
    rcases fin2_eq α with rfl | rfl
    · change (Y₀ᴴ).map star = Y₀; rw [hY₀_herm, hY₀_map]
    · exact hY₁H_map
  have hSH_YH : ∀ α : Fin 2, Sᴴ * (blockY hn hJ.1 hadm.isFrame α)ᴴ =
      -(blockY hn hJ.1 hadm.isFrame α)ᴴ * Sᴴ := fun α ↦ by
    rcases fin2_eq α with rfl | rfl
    · change Sᴴ * Y₀ᴴ = -Y₀ᴴ * Sᴴ; rw [hY₀_herm, hSH_Y₀]
    · exact hSH_Y₁H
  have hMinv_Y : ∀ α : Fin 2, M⁻¹ * blockY hn hJ.1 hadm.isFrame α =
      blockY hn hJ.1 hadm.isFrame α * M⁻¹ := fun α ↦ by
    rcases fin2_eq α with rfl | rfl <;> [exact hMinv_Y₀; exact hMinv_Y₁]
  have hMinv_YH : ∀ α : Fin 2, M⁻¹ * (blockY hn hJ.1 hadm.isFrame α)ᴴ =
      (blockY hn hJ.1 hadm.isFrame α)ᴴ * M⁻¹ := fun α ↦ by
    rcases fin2_eq α with rfl | rfl
    · change M⁻¹ * Y₀ᴴ = Y₀ᴴ * M⁻¹; rw [hY₀_herm, hMinv_Y₀]
    · exact hMinv_Y₁H
  have hstar_mulVec : ∀ (X : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ) (w : Fin (n - 2) → ℂ),
      star (X *ᵥ w) = X.map star *ᵥ star w := fun X w ↦ by
    ext i
    simp [Matrix.mulVec, dotProduct]
  have hexpress_v : ∀ α β : Fin 2,
      star (v α β) =
        blockY hn hJ.1 hadm.isFrame β *ᵥ (Complex.I • (M⁻¹ *ᵥ star (u α))) +
          (blockY hn hJ.1 hadm.isFrame α)ᴴ *ᵥ (M⁻¹ *ᵥ (Sᴴ *ᵥ u β)) := by
    intro α β
    have hstar : -Sᴴ *ᵥ v β α + blockY hn hJ.1 hadm.isFrame β *ᵥ star (u α) =
        (-Complex.I) • star (v α β) := by
      have h := congrArg star (hL4' β α)
      rw [star_add, star_smul, hstar_mulVec, hstar_mulVec, hSH_map, hY_map_H, star_star,
        Complex.star_def, Complex.conj_I] at h
      exact h
    have h1 := congrArg (Sᴴ *ᵥ ·) (hL4' α β)
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSH_YH α,
      Matrix.neg_mul, Matrix.mulVec_smul, Matrix.neg_mulVec] at h1
    have h2 : Complex.I • (Sᴴ *ᵥ v β α) =
        Complex.I • (blockY hn hJ.1 hadm.isFrame β *ᵥ star (u α)) - star (v α β) := by
      have hsub : Sᴴ *ᵥ v β α =
          blockY hn hJ.1 hadm.isFrame β *ᵥ star (u α) + Complex.I • star (v α β) := by
        ext r
        have hr := congrFun hstar r
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.neg_mulVec, Pi.neg_apply,
          smul_eq_mul] at hr ⊢
        linear_combination -hr
      rw [hsub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
    rw [h2] at h1
    have hM_v : M *ᵥ star (v α β) =
        Complex.I • (blockY hn hJ.1 hadm.isFrame β *ᵥ star (u α)) +
          (blockY hn hJ.1 hadm.isFrame α)ᴴ *ᵥ (Sᴴ *ᵥ u β) := by
      ext r
      have hr := congrFun h1 r
      simp only [M, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, Pi.neg_apply, Matrix.mulVec_mulVec, smul_eq_mul] at hr ⊢
      linear_combination hr
    have hmul := congrArg (M⁻¹ *ᵥ ·) hM_v
    rw [Matrix.mulVec_mulVec, hM_inv_mul, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMinv_Y β, hMinv_YH α,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul] at hmul
    exact hmul
  have hC12_0 : structC hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) = 0 := by
    rw [hadm.structC_head0_head0_head1 hJ hg hbc]; simp
  have hC12_1 : structC hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 0) (headIdx hn 1) = 0 :=
    hadm.structC_head1_head0_head1 hJ hg hbc
  have hL6' : Y₁ᴴ *ᵥ u 0 = Y₀ᴴ *ᵥ (u 1 + (2 * t) • u 0) := by
    have h6 := hL6
    rw [hC12_0, hC12_1, zero_smul, zero_smul, add_zero, zero_sub] at h6
    change -((Y₁ᴴ - (2 * t) • Y₀ᴴ) *ᵥ u 0) + Y₀ᴴ *ᵥ u 1 = 0 at h6
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec] at h6
    ext r
    have hr := congrFun h6 r
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at hr ⊢
    linear_combination -hr
  have hL6_star : Y₁ *ᵥ star (u 0) = Y₀ *ᵥ (star (u 1) - (2 * t) • star (u 0)) := by
    have h := congrArg star hL6'
    rw [hstar_mulVec, hstar_mulVec, hY₁H_map, show Y₀ᴴ.map star = Y₀ from
      by rw [hY₀_herm, hY₀_map]] at h
    rw [h]
    congr 1
    ext r
    simp only [Pi.star_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      star_add, star_mul', star_ofNat, ht_star]
    ring
  have hv_zero_of_diag_zero : ∀ α β : Fin 2, ∀ r : Fin (n - 2),
      blockY hn hJ.1 hadm.isFrame α r r = 0 → v α β r = 0 := by
    intro α β r hYrr
    have hstar_v : ∀ (α₀ β₀ : Fin 2) (w₁ w₂ : Fin (n - 2) → ℂ),
        star (v α₀ β₀) = Y₀ *ᵥ w₁ + Y₀ᴴ *ᵥ w₂ → Y₀ r r = 0 → v α₀ β₀ r = 0 := by
      intro α₀ β₀ w₁ w₂ heq h0
      have hr := congrFun heq r
      have hr0 : (d₁ r : ℂ) = 0 := by
        change blockY hn hJ.1 hadm.isFrame 0 r r = 0 at h0
        rw [hY₀_diag, Matrix.diagonal_apply_eq] at h0
        exact h0
      have hY₀w : (Y₀ *ᵥ w₁) r = 0 := by
        change (blockY hn hJ.1 hadm.isFrame 0 *ᵥ w₁) r = 0
        rw [hY₀_diag, Matrix.mulVec_diagonal, hr0, zero_mul]
      have hY₀Hw : (Y₀ᴴ *ᵥ w₂) r = 0 := by
        rw [hY₀_herm]
        change (blockY hn hJ.1 hadm.isFrame 0 *ᵥ w₂) r = 0
        rw [hY₀_diag, Matrix.mulVec_diagonal, hr0, zero_mul]
      simp only [Pi.star_apply, Pi.add_apply, hY₀w, hY₀Hw, add_zero] at hr
      exact star_eq_zero.mp hr
    have hstar_v1 : ∀ (β₀ : Fin 2) (w₁ w₂ : Fin (n - 2) → ℂ),
        star (v 1 β₀) = Y₁ *ᵥ w₁ + Y₁ᴴ *ᵥ w₂ → Y₁ r r = 0 → v 1 β₀ r = 0 := by
      intro β₀ w₁ w₂ heq h0
      have hr := congrFun heq r
      have h1_val : (d₂ r : ℂ) - t * (d₁ r : ℂ) = 0 := by
        change blockY hn hJ.1 hadm.isFrame 1 r r = 0 at h0
        rw [hY₁_diag, Matrix.diagonal_apply_eq] at h0
        exact h0
      have hstar_val : star ((d₂ r : ℂ) - t * (d₁ r : ℂ)) = 0 := by rw [h1_val, star_zero]
      simp only [star_sub, Complex.star_def, Complex.conj_ofReal, star_mul',
        show (starRingEnd ℂ) t = -t from ht_star, neg_mul, sub_neg_eq_add] at hstar_val
      have hY₁w : (Y₁ *ᵥ w₁) r = 0 := by
        change (blockY hn hJ.1 hadm.isFrame 1 *ᵥ w₁) r = 0
        rw [hY₁_diag, Matrix.mulVec_diagonal, h1_val, zero_mul]
      have hY₁Hw : (Y₁ᴴ *ᵥ w₂) r = 0 := by
        rw [hY₁_herm_eq, Matrix.mulVec_diagonal, hstar_val, zero_mul]
      simp only [Pi.star_apply, Pi.add_apply, hY₁w, hY₁Hw, add_zero] at hr
      exact star_eq_zero.mp hr
    rcases fin2_eq α with rfl | rfl <;> rcases fin2_eq β with rfl | rfl
    · exact hstar_v 0 0 _ _ (hexpress_v 0 0) hYrr
    · have hex01 := hexpress_v 0 1
      have hcomm_term : blockY hn hJ.1 hadm.isFrame 1 *ᵥ (Complex.I • (M⁻¹ *ᵥ star (u 0))) =
          Y₀ *ᵥ (Complex.I • (M⁻¹ *ᵥ (star (u 1) - (2 * t) • star (u 0)))) := by
        calc
          Y₁ *ᵥ (Complex.I • (M⁻¹ *ᵥ star (u 0)))
              = Complex.I • ((Y₁ * M⁻¹) *ᵥ star (u 0)) := by
                  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          _ = Complex.I • ((M⁻¹ * Y₁) *ᵥ star (u 0)) := by rw [hMinv_Y₁]
          _ = Complex.I • (M⁻¹ *ᵥ (Y₁ *ᵥ star (u 0))) := by rw [Matrix.mulVec_mulVec]
          _ = Complex.I • (M⁻¹ *ᵥ (Y₀ *ᵥ (star (u 1) - (2 * t) • star (u 0)))) := by
              rw [hL6_star]
          _ = Complex.I • ((M⁻¹ * Y₀) *ᵥ (star (u 1) - (2 * t) • star (u 0))) := by
              rw [Matrix.mulVec_mulVec]
          _ = Complex.I • ((Y₀ * M⁻¹) *ᵥ (star (u 1) - (2 * t) • star (u 0))) := by
              rw [hMinv_Y₀]
          _ = Y₀ *ᵥ (Complex.I • (M⁻¹ *ᵥ (star (u 1) - (2 * t) • star (u 0)))) := by
              rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
      rw [hcomm_term] at hex01
      exact hstar_v 0 1 _ _ hex01 hYrr
    · have h1_val : (d₂ r : ℂ) - t * (d₁ r : ℂ) = 0 := by
        rw [hY₁_diag, Matrix.diagonal_apply_eq] at hYrr
        exact hYrr
      have hδ'_pos : 0 < paramDeltaPrime J g x y := hadm.paramDeltaPrime_pos hJ.1 hg
      have him := congrArg Complex.im h1_val
      have ht_eq : t = Complex.I * ((paramDelta J g x y / paramDeltaPrime J g x y : ℝ) : ℂ) := by
        dsimp only [t]; rw [paramT_def]; push_cast; ring
      rw [ht_eq] at him
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, mul_zero, zero_add, zero_sub, Complex.zero_im,
        neg_eq_zero] at him
      by_cases hδ : paramDelta J g x y = 0
      · have ht0 : t = 0 := by rw [ht_eq, hδ, zero_div, Complex.ofReal_zero, mul_zero]
        have hL6_t0 : Y₀ *ᵥ star (u 1) = Y₁ *ᵥ star (u 0) := by
          have h := hL6_star
          rw [ht0, mul_zero, zero_smul, sub_zero] at h
          exact h.symm
        have hex10 := hexpress_v 1 0
        have hcomm_term : blockY hn hJ.1 hadm.isFrame 0 *ᵥ (Complex.I • (M⁻¹ *ᵥ star (u 1))) =
            Y₁ *ᵥ (Complex.I • (M⁻¹ *ᵥ star (u 0))) := by
          calc
            Y₀ *ᵥ (Complex.I • (M⁻¹ *ᵥ star (u 1)))
                = Complex.I • ((Y₀ * M⁻¹) *ᵥ star (u 1)) := by
                    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
            _ = Complex.I • ((M⁻¹ * Y₀) *ᵥ star (u 1)) := by rw [hMinv_Y₀]
            _ = Complex.I • (M⁻¹ *ᵥ (Y₀ *ᵥ star (u 1))) := by rw [Matrix.mulVec_mulVec]
            _ = Complex.I • (M⁻¹ *ᵥ (Y₁ *ᵥ star (u 0))) := by rw [hL6_t0]
            _ = Complex.I • ((M⁻¹ * Y₁) *ᵥ star (u 0)) := by rw [Matrix.mulVec_mulVec]
            _ = Complex.I • ((Y₁ * M⁻¹) *ᵥ star (u 0)) := by rw [hMinv_Y₁]
            _ = Y₁ *ᵥ (Complex.I • (M⁻¹ *ᵥ star (u 0))) := by
                rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
        rw [hcomm_term] at hex10
        exact hstar_v1 0 _ _ hex10 hYrr
      · have hd1_0 : d₁ r = 0 :=
          (mul_eq_zero.mp him).resolve_left (div_ne_zero hδ hδ'_pos.ne')
        have hY₀rr : blockY hn hJ.1 hadm.isFrame 0 r r = 0 := by
          rw [hY₀_diag, Matrix.diagonal_apply_eq, hd1_0, Complex.ofReal_zero]
        have hv00 : v 0 0 r = 0 := hstar_v 0 0 _ _ (hexpress_v 0 0) hY₀rr
        have hv01 : v 0 1 r = 0 := by
          have hex01 := hexpress_v 0 1
          have hcomm_term : blockY hn hJ.1 hadm.isFrame 1 *ᵥ (Complex.I • (M⁻¹ *ᵥ star (u 0))) =
              Y₀ *ᵥ (Complex.I • (M⁻¹ *ᵥ (star (u 1) - (2 * t) • star (u 0)))) := by
            calc
              Y₁ *ᵥ (Complex.I • (M⁻¹ *ᵥ star (u 0)))
                  = Complex.I • ((Y₁ * M⁻¹) *ᵥ star (u 0)) := by
                      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
              _ = Complex.I • ((M⁻¹ * Y₁) *ᵥ star (u 0)) := by rw [hMinv_Y₁]
              _ = Complex.I • (M⁻¹ *ᵥ (Y₁ *ᵥ star (u 0))) := by rw [Matrix.mulVec_mulVec]
              _ = Complex.I • (M⁻¹ *ᵥ (Y₀ *ᵥ (star (u 1) - (2 * t) • star (u 0)))) := by
                  rw [hL6_star]
              _ = Complex.I • ((M⁻¹ * Y₀) *ᵥ (star (u 1) - (2 * t) • star (u 0))) := by
                  rw [Matrix.mulVec_mulVec]
              _ = Complex.I • ((Y₀ * M⁻¹) *ᵥ (star (u 1) - (2 * t) • star (u 0))) := by
                  rw [hMinv_Y₀]
              _ = Y₀ *ᵥ (Complex.I • (M⁻¹ *ᵥ (star (u 1) - (2 * t) • star (u 0)))) := by
                  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
          rw [hcomm_term] at hex01
          exact hstar_v 0 1 _ _ hex01 hY₀rr
        have h2r := congrFun hL2 r
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h2r
        change v 0 1 r - v 1 0 r - 2 * t * v 0 0 r = 0 at h2r
        rw [hv01, hv00] at h2r
        linear_combination -h2r
    · exact hstar_v1 1 _ _ (hexpress_v 1 1) hYrr
  have hjacV : ∀ β : Fin 2, ∀ r : Fin (n - 2), Y₀ r r * v 1 β r = Y₁ r r * v 0 β r := by
    have hjac := hadm.jacobi_blockV hJ hg hcodim hJ𝔞 hbc
    intro β r
    have hrc := congrFun (congrFun hjac r) β
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      hE_zero, mul_zero, Finset.sum_const_zero, zero_add, Complex.ofReal_zero, zero_div,
      sub_zero, zero_mul] at hrc
    have hY₀V₁ : (∑ x : Fin (n - 2), Y₀ r x * blockV hn hJ.1 hadm.isFrame 1 x β) =
        Y₀ r r * v 1 β r := by
      dsimp only [Y₀, v]
      rw [hY₀_diag]
      simp [Matrix.diagonal_apply, blockV_apply, colV_apply]
    have hY₁V₀ : (∑ x : Fin (n - 2), Y₁ r x * blockV hn hJ.1 hadm.isFrame 0 x β) =
        Y₁ r r * v 0 β r := by
      dsimp only [Y₁, v]
      rw [hY₁_diag]
      simp [Matrix.diagonal_apply, blockV_apply, colV_apply]
    change (∑ x : Fin (n - 2), Y₀ r x * blockV hn hJ.1 hadm.isFrame 1 x β) -
        (∑ x : Fin (n - 2), Y₁ r x * blockV hn hJ.1 hadm.isFrame 0 x β) = 0 at hrc
    rw [hY₀V₁, hY₁V₀] at hrc
    exact sub_eq_zero.mp hrc
  let aVec : Fin 2 → Fin (n - 2) → ℂ := fun β r ↦
    if Y₀ r r ≠ 0 then star (v 0 β r / Y₀ r r)
    else if Y₁ r r ≠ 0 then star (v 1 β r / Y₁ r r)
    else 0
  refine ⟨aVec, fun α β r ↦ ?_⟩
  by_cases h0 : Y₀ r r ≠ 0
  · rcases fin2_eq α with rfl | rfl
    · change v 0 β r = Y₀ r r * star (aVec β r)
      dsimp only [aVec]
      split_ifs
      rw [star_star]
      field_simp [h0]
    · change v 1 β r = Y₁ r r * star (aVec β r)
      dsimp only [aVec]
      split_ifs
      rw [star_star]
      have hj := hjacV β r
      field_simp [h0]
      linear_combination hj
  · have h0' : Y₀ r r = 0 := not_not.mp h0
    by_cases h1 : Y₁ r r ≠ 0
    · rcases fin2_eq α with rfl | rfl
      · change v 0 β r = Y₀ r r * star (aVec β r)
        dsimp only [aVec]
        split_ifs
        rw [hv_zero_of_diag_zero 0 β r h0', h0', zero_mul]
      · change v 1 β r = Y₁ r r * star (aVec β r)
        dsimp only [aVec]
        split_ifs
        rw [star_star]
        field_simp [h1]
    · have h1' : Y₁ r r = 0 := not_not.mp h1
      rcases fin2_eq α with rfl | rfl
      · change v 0 β r = Y₀ r r * star (aVec β r)
        dsimp only [aVec]
        split_ifs
        rw [star_zero, mul_zero]
        exact hv_zero_of_diag_zero 0 β r h0'
      · change v 1 β r = Y₁ r r * star (aVec β r)
        dsimp only [aVec]
        split_ifs
        rw [star_zero, mul_zero]
        exact hv_zero_of_diag_zero 1 β r h1'

/-! ### 4. Kähler Frame Perturbation and Vanishing of Chern Torsion -/

/-- Upper-triangular frame-perturbation matrix sending $e_\alpha \mapsto e_\alpha - \sum_r
a_{\alpha r} e_r$ ($\alpha \in \{0, 1\}$) and fixing $e_r$ ($r \ge 2$). -/
private def upperHeadTailPerturb {n : ℕ} (hn : 2 ≤ n) (c : Fin 2 → Fin (n - 2) → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.of c) 0
    (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ)).submatrix
    (headTailEquiv hn).symm (headTailEquiv hn).symm

private lemma upperHeadTailPerturb_head_head {n : ℕ} (hn : 2 ≤ n) (c : Fin 2 → Fin (n - 2) → ℂ)
    (α β : Fin 2) :
    upperHeadTailPerturb hn c (headIdx hn α) (headIdx hn β) = if α = β then 1 else 0 := by
  change (Matrix.fromBlocks 1 (Matrix.of c) 0 1)
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl α)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl β))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]

private lemma upperHeadTailPerturb_head_tail {n : ℕ} (hn : 2 ≤ n) (c : Fin 2 → Fin (n - 2) → ℂ)
    (α : Fin 2) (r : Fin (n - 2)) :
    upperHeadTailPerturb hn c (headIdx hn α) (tailIdx hn r) = c α r := by
  change (Matrix.fromBlocks 1 (Matrix.of c) 0 1)
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl α)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr r))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]

private lemma upperHeadTailPerturb_tail_head {n : ℕ} (hn : 2 ≤ n) (c : Fin 2 → Fin (n - 2) → ℂ)
    (r : Fin (n - 2)) (α : Fin 2) :
    upperHeadTailPerturb hn c (tailIdx hn r) (headIdx hn α) = 0 := by
  change (Matrix.fromBlocks 1 (Matrix.of c) 0 1)
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr r)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl α))) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

private lemma upperHeadTailPerturb_tail_tail {n : ℕ} (hn : 2 ≤ n) (c : Fin 2 → Fin (n - 2) → ℂ)
    (r s : Fin (n - 2)) :
    upperHeadTailPerturb hn c (tailIdx hn r) (tailIdx hn s) = if r = s then 1 else 0 := by
  change (Matrix.fromBlocks 1 (Matrix.of c) 0 1)
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr r)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr s))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

private lemma isFrame_transformFrame_upperHeadTailPerturb {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {n : ℕ} {J : Module.End ℝ L} {hn : 2 ≤ n} {e : Fin n → ℂ ⊗[ℝ] L} (he : IsFrame J e)
    (c : Fin 2 → Fin (n - 2) → ℂ) :
    IsFrame J (transformFrame (upperHeadTailPerturb hn c) e) := by
  let A := upperHeadTailPerturb hn c
  let B := upperHeadTailPerturb hn (fun α r ↦ -c α r)
  let e' := transformFrame A e
  have hBA : B * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    rcases eq_headIdx_or_tailIdx hn i with ⟨α, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases eq_headIdx_or_tailIdx hn j with ⟨β, rfl⟩ | ⟨s, rfl⟩
    · simp only [B, A, upperHeadTailPerturb_head_head, upperHeadTailPerturb_head_tail,
        upperHeadTailPerturb_tail_head, mul_zero, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, headIdx_inj hn]
      by_cases hab : α = β
      · subst hab; simp
      · simp [hab]
    · simp only [B, A, upperHeadTailPerturb_head_head, upperHeadTailPerturb_head_tail,
        upperHeadTailPerturb_tail_tail, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', Matrix.one_apply,
        headIdx_ne_tailIdx hn, add_neg_cancel]
    · simp only [B, A, upperHeadTailPerturb_tail_head, upperHeadTailPerturb_head_head,
        upperHeadTailPerturb_tail_tail, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, tailIdx_ne_headIdx hn, ↓reduceIte]
    · simp only [B, A, upperHeadTailPerturb_tail_head, upperHeadTailPerturb_head_tail,
        upperHeadTailPerturb_tail_tail, zero_mul, Finset.sum_const_zero, zero_add, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply,
        tailIdx_inj hn]
  have hAB : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    rcases eq_headIdx_or_tailIdx hn i with ⟨α, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases eq_headIdx_or_tailIdx hn j with ⟨β, rfl⟩ | ⟨s, rfl⟩
    · simp only [A, B, upperHeadTailPerturb_head_head, upperHeadTailPerturb_head_tail,
        upperHeadTailPerturb_tail_head, mul_zero, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, headIdx_inj hn]
      by_cases hab : α = β
      · subst hab; simp
      · simp [hab]
    · simp only [A, B, upperHeadTailPerturb_head_head, upperHeadTailPerturb_head_tail,
        upperHeadTailPerturb_tail_tail, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', Matrix.one_apply,
        headIdx_ne_tailIdx hn, neg_add_cancel]
    · simp only [A, B, upperHeadTailPerturb_tail_head, upperHeadTailPerturb_head_head,
        upperHeadTailPerturb_tail_tail, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
        Matrix.one_apply, tailIdx_ne_headIdx hn, ↓reduceIte]
    · simp only [A, B, upperHeadTailPerturb_tail_head, upperHeadTailPerturb_head_tail,
        upperHeadTailPerturb_tail_tail, zero_mul, Finset.sum_const_zero, zero_add, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply,
        tailIdx_inj hn]
  have hmem : ∀ i : Fin n, e' i ∈ Module.End.eigenspace (J.baseChange ℂ) Complex.I := fun i ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (he.mem_oneZero j)
  have hback : ∀ k : Fin n, e k = ∑ i : Fin n, B k i • e' i := fun k ↦ by
    simp only [e', transformFrame_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hsum : (∑ x : Fin n, ∑ i : Fin n, (B k i * A i x) • e x) =
        ∑ x : Fin n, (B * A) k x • e x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_smul, Matrix.mul_apply]
    rw [hsum, hBA]
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hli : LinearIndependent ℂ e' := by
    rw [Fintype.linearIndependent_iff]
    intro d hd j
    have hd_e : ∑ k : Fin n, (∑ i : Fin n, d i * A i k) • e k = 0 := by
      have hd' : ∑ i : Fin n, ∑ k : Fin n, (d i * A i k) • e k = 0 := by
        simpa only [e', transformFrame_apply, Finset.smul_sum, smul_smul] using hd
      rw [Finset.sum_comm] at hd'
      simpa only [Finset.sum_smul] using hd'
    have hzero : ∀ k : Fin n, ∑ i : Fin n, d i * A i k = 0 :=
      Fintype.linearIndependent_iff.mp he.linearIndependent _ hd_e
    have hsum : ∑ k : Fin n, (∑ i : Fin n, d i * A i k) * B k j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hzero k, zero_mul]
    have hswap : (∑ k : Fin n, (∑ i : Fin n, d i * A i k) * B k j) =
        ∑ i : Fin n, d i * (A * B) i j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hswap, hAB] at hsum
    simpa only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hsum
  have hspan : Module.End.eigenspace (J.baseChange ℂ) Complex.I ≤
      Submodule.span ℂ (Set.range e') := by
    intro v hv
    have hv_e : v ∈ Submodule.span ℂ (Set.range e) := he.2.2 hv
    refine Submodule.span_le.mpr ?_ hv_e
    rintro _ ⟨k, rfl⟩
    rw [hback k]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨hmem, hli, hspan⟩

/-- **Existence of a Kähler metric in the $r_0 = 0$ abelian quotient case (`main.tex:479–519`)**:
in Case 2 (`L ⧸ 𝔞` abelian), if $(L, J, g)$ is unimodular and Hermitian-symplectic, then
$(L, J)$ admits a Kähler metric. -/
theorem exists_isKahlerMetric_of_abelian_rank_zero
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    [IsLieAbelian (L ⧸ 𝔞)]
    {g : LinearMap.BilinForm ℝ L} (hHS : IsHermitianSymplecticMetric J g) :
    ∃ g' : LinearMap.BilinForm ℝ L, IsKahlerMetric J g' := by
  have hg : IsHermitianMetric J g := hHS.2.1
  let n := Module.finrank ℂ (Module.End.eigenspace (J.baseChange ℂ) Complex.I)
  have hdim : 2 * n = Module.finrank ℝ L := finrank_oneZero_mul_two hJ.1
  have hn : 2 ≤ n := two_le_of_two_mul_eq_finrank hJ.1 hcodim hJ𝔞 hdim
  have hr0 : rankAbelianCase J 𝔞 = 0 :=
    rankAbelianCase_eq_zero_of_isHermitianSymplecticMetric hJ hg hcodim hJ𝔞 hHS
  obtain ⟨e₀, x, y, a, b, c, c', d', hadm₀, hbc₀⟩ :=
    exists_admissibleFrame_abelian hJ hg hcodim hJ𝔞 hdim hn
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    (rankAbelianCase_eq_zero_iff hJ hg hcodim hJ𝔞 hadm₀ hbc₀).mp hr0
  obtain ⟨_, _, _, _, ⟨hL1_0, hL1_1⟩, _, _, _, _, _⟩ :=
    hadm₀.exists_skewBlock_of_isHermitianSymplectic hJ hg hcodim hJ𝔞 hHS
  let t : ℂ := paramT J g x y
  have ht_star : star t = -t := star_paramT J g x y
  let H₁ : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ := blockY hn hJ.1 hadm₀.isFrame 0
  let H₂ : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ := blockY hn hJ.1 hadm₀.isFrame 1 + t • H₁
  have hH₁_herm : H₁.IsHermitian := (sub_eq_zero.mp hL1_0).symm
  have hH₂_herm : H₂.IsHermitian := by
    change (blockY hn hJ.1 hadm₀.isFrame 1 + t • H₁)ᴴ = blockY hn hJ.1 hadm₀.isFrame 1 + t • H₁
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH₁_herm, ht_star]
    have hL1' : (blockY hn hJ.1 hadm₀.isFrame 1)ᴴ =
        blockY hn hJ.1 hadm₀.isFrame 1 + (2 * t) • H₁ := by
      have h1 := hL1_1
      change blockY hn hJ.1 hadm₀.isFrame 1 - (blockY hn hJ.1 hadm₀.isFrame 1)ᴴ +
          (2 * t) • H₁ᴴ = 0 at h1
      rw [hH₁_herm] at h1
      ext r s
      have hrs := congrFun (congrFun h1 r) s
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hrs ⊢
      linear_combination -hrs
    rw [hL1', neg_smul, ← sub_eq_add_neg]
    ext r s
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm_H : H₁ * H₂ = H₂ * H₁ := by
    have hY := hadm₀.commutator_blockY hJ hg hcodim hJ𝔞 hbc₀
    simp only [Complex.ofReal_zero, mul_zero, zero_div, zero_smul] at hY
    have hY_comm : H₁ * blockY hn hJ.1 hadm₀.isFrame 1 =
        blockY hn hJ.1 hadm₀.isFrame 1 * H₁ := sub_eq_zero.mp hY
    dsimp only [H₂]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hY_comm]
  obtain ⟨Ut, d₁, d₂, hUt, hUt', hUt_H₁, hUt_H₂⟩ :=
    exists_unitary_conj_diagonal_of_commute hH₁_herm hH₂_herm hcomm_H
  let U := blockDiagTail hn Ut
  let e₁ := transformFrame U e₀
  have hadm₁ : IsAdmissibleFrame J g 𝔞 hn e₁ x y :=
    isAdmissibleFrame_transformFrame_blockDiagTail hJ.1 hadm₀ hUt hUt'
  have hY₀_diag : blockY hn hJ.1 hadm₁.isFrame 0 = Matrix.diagonal (fun r ↦ (d₁ r : ℂ)) := by
    change blockY hn hJ.1 (isUnitaryFrame_transformFrame hadm₀.isUnitaryFrame
        (blockDiagTail_mul_conjTranspose hn hUt)
        (conjTranspose_mul_blockDiagTail hn hUt')).isFrame 0 = _
    rw [blockY_transformFrame_blockDiagTail hJ.1 hg hadm₀ hUt hUt' 0]
    exact hUt_H₁
  have hY₁_diag : blockY hn hJ.1 hadm₁.isFrame 1 =
      Matrix.diagonal (fun r ↦ (d₂ r : ℂ) - t * (d₁ r : ℂ)) := by
    change blockY hn hJ.1 (isUnitaryFrame_transformFrame hadm₀.isUnitaryFrame
        (blockDiagTail_mul_conjTranspose hn hUt)
        (conjTranspose_mul_blockDiagTail hn hUt')).isFrame 1 = _
    rw [blockY_transformFrame_blockDiagTail hJ.1 hg hadm₀ hUt hUt' 1]
    have hY1_eq : blockY hn hJ.1 hadm₀.isFrame 1 = H₂ - t • H₁ := (add_sub_cancel_right _ _).symm
    rw [hY1_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hUt_H₂, hUt_H₁]
    ext r s
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  obtain ⟨aVec, haVec⟩ := exists_aVec_of_abelian_rank_zero hJ hg hcodim hJ𝔞 hadm₁ hbc₀ hHS
    d₁ d₂ hY₀_diag hY₁_diag
  let e_tilde := transformFrame (upperHeadTailPerturb hn (fun α r ↦ -aVec α r)) e₁
  have he_tilde : IsFrame J e_tilde :=
    isFrame_transformFrame_upperHeadTailPerturb hadm₁.isFrame (fun α r ↦ -aVec α r)
  have he_tilde_head : ∀ α : Fin 2, e_tilde (headIdx hn α) =
      e₁ (headIdx hn α) - ∑ r : Fin (n - 2), aVec α r • e₁ (tailIdx hn r) := fun α ↦ by
    dsimp only [e_tilde]
    rw [transformFrame_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn, Fin.sum_univ_two]
    have hhead :
        upperHeadTailPerturb hn (fun α r ↦ -aVec α r) (headIdx hn α) (headIdx hn 0) •
            e₁ (headIdx hn 0) +
          upperHeadTailPerturb hn (fun α r ↦ -aVec α r) (headIdx hn α) (headIdx hn 1) •
            e₁ (headIdx hn 1) = e₁ (headIdx hn α) := by
      rcases fin2_eq α with rfl | rfl <;>
        simp [upperHeadTailPerturb_head_head]
    have htail :
        (∑ r : Fin (n - 2),
          upperHeadTailPerturb hn (fun α r ↦ -aVec α r) (headIdx hn α) (tailIdx hn r) •
            e₁ (tailIdx hn r)) = -∑ r : Fin (n - 2), aVec α r • e₁ (tailIdx hn r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [upperHeadTailPerturb_head_tail, neg_smul]
    rw [hhead, htail, sub_eq_add_neg]
  have he_tilde_tail : ∀ r : Fin (n - 2), e_tilde (tailIdx hn r) = e₁ (tailIdx hn r) := fun r ↦ by
    dsimp only [e_tilde]
    rw [transformFrame_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    have hhead : ∑ α : Fin 2,
        upperHeadTailPerturb hn (fun α r ↦ -aVec α r) (tailIdx hn r) (headIdx hn α) •
          e₁ (headIdx hn α) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by rw [upperHeadTailPerturb_tail_head, zero_smul]
    have htail :
        (∑ s : Fin (n - 2),
          upperHeadTailPerturb hn (fun α r ↦ -aVec α r) (tailIdx hn r) (tailIdx hn s) •
            e₁ (tailIdx hn s)) = e₁ (tailIdx hn r) := by
      simp only [upperHeadTailPerturb_tail_tail, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hhead, zero_add, htail]
  have htail_real : ∀ r : Fin (n - 2),
      TauCeti.realPart L (e_tilde (tailIdx hn r)) ∈ idealAJ J 𝔞 := fun r ↦ by
    rw [he_tilde_tail r]
    exact hadm₁.tail_realPart_mem r
  have hco_head : ∀ α : Fin 2, ∀ u : ℂ ⊗[ℝ] L,
      coframe hJ.1 he_tilde (headIdx hn α) u = coframe hJ.1 hadm₁.isFrame (headIdx hn α) u := by
    intro α u
    have heq : coframe hJ.1 he_tilde (headIdx hn α) =
        coframe hJ.1 hadm₁.isFrame (headIdx hn α) := by
      refine (he_tilde.fullBasis hJ.1).ext fun i ↦ ?_
      rcases i with k | k
      · rw [IsFrame.fullBasis_inl, coframe_apply_frame]
        rcases eq_headIdx_or_tailIdx hn k with ⟨β, rfl⟩ | ⟨r, rfl⟩
        · rw [he_tilde_head, map_sub, map_sum]
          have hzero : ∑ s : Fin (n - 2),
              coframe hJ.1 hadm₁.isFrame (headIdx hn α) (aVec β s • e₁ (tailIdx hn s)) = 0 :=
            Finset.sum_eq_zero fun s _ ↦ by
              rw [map_smul, coframe_apply_frame, ite_eq_right (headIdx_ne_tailIdx hn α s),
                smul_zero]
          rw [hzero, sub_zero, coframe_apply_frame]
        · rw [he_tilde_tail, coframe_apply_frame, ite_eq_right (headIdx_ne_tailIdx hn α r)]
      · rw [IsFrame.fullBasis_inr, coframe_apply_conjFrame]
        rcases eq_headIdx_or_tailIdx hn k with ⟨β, rfl⟩ | ⟨r, rfl⟩
        · rw [he_tilde_head, map_sub, map_sum, map_sub, map_sum]
          have h0 : coframe hJ.1 hadm₁.isFrame (headIdx hn α)
              (TauCeti.tmulConj L (e₁ (headIdx hn β))) = 0 := coframe_apply_conjFrame _ _ _ _
          have hsum : ∑ s : Fin (n - 2), coframe hJ.1 hadm₁.isFrame (headIdx hn α)
              (TauCeti.tmulConj L (aVec β s • e₁ (tailIdx hn s))) = 0 :=
            Finset.sum_eq_zero fun s _ ↦ by
              rw [map_smulₛₗ, map_smul, coframe_apply_conjFrame, smul_zero]
          rw [h0, hsum, sub_zero]
        · rw [he_tilde_tail, coframe_apply_conjFrame]
    exact LinearMap.congr_fun heq u
  have hco_tail : ∀ r : Fin (n - 2), ∀ u : ℂ ⊗[ℝ] L,
      coframe hJ.1 he_tilde (tailIdx hn r) u =
        coframe hJ.1 hadm₁.isFrame (tailIdx hn r) u +
          ∑ α : Fin 2, aVec α r * coframe hJ.1 hadm₁.isFrame (headIdx hn α) u := by
    intro r u
    let ψ : ℂ ⊗[ℝ] L →ₗ[ℂ] ℂ :=
      coframe hJ.1 hadm₁.isFrame (tailIdx hn r) +
        ∑ α : Fin 2, aVec α r • coframe hJ.1 hadm₁.isFrame (headIdx hn α)
    have heq : coframe hJ.1 he_tilde (tailIdx hn r) = ψ := by
      refine (he_tilde.fullBasis hJ.1).ext fun i ↦ ?_
      rcases i with k | k
      · rw [IsFrame.fullBasis_inl, coframe_apply_frame]
        rcases eq_headIdx_or_tailIdx hn k with ⟨β, rfl⟩ | ⟨s, rfl⟩
        · rw [ite_eq_right (tailIdx_ne_headIdx hn r β), he_tilde_head]
          simp only [ψ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            map_sub, map_sum, map_smul]
          simp only [coframe_apply_frame, ite_eq_right (tailIdx_ne_headIdx hn r β),
            headIdx_ne_tailIdx hn, headIdx_inj hn, tailIdx_inj hn, ↓reduceIte,
            Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, zero_add, sub_self]
        · rw [he_tilde_tail]
          simp only [ψ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            coframe_apply_frame]
          have h0 : ∑ α : Fin 2,
              aVec α r * (if headIdx hn α = tailIdx hn s then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun α _ ↦ by
              rw [ite_eq_right (headIdx_ne_tailIdx hn α s), mul_zero]
          rw [h0, add_zero]
      · rw [IsFrame.fullBasis_inr, coframe_apply_conjFrame]
        rcases eq_headIdx_or_tailIdx hn k with ⟨β, rfl⟩ | ⟨s, rfl⟩
        · rw [he_tilde_head, map_sub, map_sum]
          simp only [ψ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            map_sub, map_sum, map_smulₛₗ, coframe_apply_conjFrame,
            Finset.sum_const_zero, sub_zero, mul_zero, add_zero]
        · rw [he_tilde_tail]
          simp only [ψ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            coframe_apply_conjFrame, mul_zero, Finset.sum_const_zero, add_zero]
    have hu := LinearMap.congr_fun heq u
    simpa only [ψ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      using hu
  have hconj_head : ∀ α : Fin 2, ∀ u : ℂ ⊗[ℝ] L,
      conjCoframe hJ.1 he_tilde (headIdx hn α) u =
        conjCoframe hJ.1 hadm₁.isFrame (headIdx hn α) u := fun α u ↦ by
    rw [conjCoframe_apply, hco_head, ← conjCoframe_apply]
  have hconj_tail : ∀ r : Fin (n - 2), ∀ u : ℂ ⊗[ℝ] L,
      conjCoframe hJ.1 he_tilde (tailIdx hn r) u =
        conjCoframe hJ.1 hadm₁.isFrame (tailIdx hn r) u +
          ∑ α : Fin 2, star (aVec α r) * conjCoframe hJ.1 hadm₁.isFrame (headIdx hn α) u := by
    intro r u
    rw [conjCoframe_apply, hco_tail, star_add, star_sum, ← conjCoframe_apply]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [star_mul', ← conjCoframe_apply]
  have hconj_tilde_head : ∀ β : Fin 2,
      TauCeti.tmulConj L (e_tilde (headIdx hn β)) =
        TauCeti.tmulConj L (e₁ (headIdx hn β)) -
          ∑ r : Fin (n - 2), star (aVec β r) • TauCeti.tmulConj L (e₁ (tailIdx hn r)) := fun β ↦ by
    rw [he_tilde_head, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smulₛₗ]; rfl
  have hconj_tilde_tail : ∀ r : Fin (n - 2),
      TauCeti.tmulConj L (e_tilde (tailIdx hn r)) = TauCeti.tmulConj L (e₁ (tailIdx hn r)) :=
    fun r ↦ by rw [he_tilde_tail]
  -- Structure-constant calculations for `e₁`:
  have hD₁_head : ∀ γ α β : Fin 2,
      structD hJ.1 hadm₁.isFrame (headIdx hn γ) (headIdx hn α) (headIdx hn β) = 0 := by
    intro γ α β
    rcases fin2_eq γ with rfl | rfl <;>
    rcases fin2_eq α with rfl | rfl <;>
    rcases fin2_eq β with rfl | rfl
    · rw [hadm₁.structD_head0_head0_head0 hJ hg hbc₀]; simp
    · rw [hadm₁.structD_head0_head0_head1 hJ hg hbc₀]; simp
    · rw [hadm₁.structD_head0_head1_head0 hJ hg hbc₀]; simp
    · rw [hadm₁.structD_head0_head1_head1 hJ hg hbc₀]; simp
    · rw [hadm₁.structD_head1_head0_head0 hJ hg hbc₀]; simp
    · rw [hadm₁.structD_head1_head0_head1 hJ hg hbc₀]; simp
    · rw [hadm₁.structD_head1_head1_head0 hJ hg hbc₀]; simp
    · rw [hadm₁.structD_head1_head1_head1 hJ hg hbc₀]; simp
  have hC₁_head : ∀ γ α β : Fin 2,
      structC hJ.1 hadm₁.isFrame (headIdx hn γ) (headIdx hn α) (headIdx hn β) = 0 := by
    intro γ α β
    rcases fin2_eq α with rfl | rfl <;>
    rcases fin2_eq β with rfl | rfl
    · exact structC_self _ _ _ _
    · rcases fin2_eq γ with rfl | rfl
      · rw [hadm₁.structC_head0_head0_head1 hJ hg hbc₀]; simp
      · exact hadm₁.structC_head1_head0_head1 hJ hg hbc₀
    · rw [structC_skew]
      rcases fin2_eq γ with rfl | rfl
      · rw [hadm₁.structC_head0_head0_head1 hJ hg hbc₀]; simp
      · rw [hadm₁.structC_head1_head0_head1 hJ hg hbc₀, neg_zero]
    · exact structC_self _ _ _ _
  -- Structure-constant calculations for `e_tilde`:
  have hDtilde_head : ∀ γ α β : Fin 2,
      structD hJ.1 he_tilde (headIdx hn γ) (headIdx hn α) (headIdx hn β) = 0 := by
    intro γ α β
    rw [structD_def, hconj_head, hconj_tilde_head, he_tilde_head]
    simp only [sub_lie, lie_sub, sum_lie, lie_sum, smul_lie, lie_smul, map_sub, map_sum, map_smul,
      smul_eq_mul]
    simp only [← structD_def, hD₁_head, hadm₁.structD_tail_eq_zero hJ hcodim hJ𝔞,
      hadm₁.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞, mul_zero, Finset.sum_const_zero,
      sub_zero]
  have hCtilde_head : ∀ γ α β : Fin 2,
      structC hJ.1 he_tilde (headIdx hn γ) (headIdx hn α) (headIdx hn β) = 0 := by
    intro γ α β
    rw [structC_def, hco_head, he_tilde_head, he_tilde_head]
    have h1 : ∀ s : Fin (n - 2),
        structC hJ.1 hadm₁.isFrame (headIdx hn γ) (tailIdx hn s) (headIdx hn β) = 0 := fun s ↦ by
      rw [structC_skew, hadm₁.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞 γ β s, neg_zero]
    simp only [sub_lie, lie_sub, sum_lie, lie_sum, smul_lie, lie_smul, map_sub, map_sum, map_smul,
      smul_eq_mul]
    simp only [← structC_def, hC₁_head, hadm₁.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞,
      h1, hadm₁.structC_tail_tail_eq_zero hJ.1, mul_zero, Finset.sum_const_zero, sub_zero]
  have hDtilde_V : ∀ α β : Fin 2, ∀ r : Fin (n - 2),
      structD hJ.1 he_tilde (headIdx hn β) (tailIdx hn r) (headIdx hn α) = 0 := by
    intro α β r
    rw [structD_def, hconj_tail, hconj_tilde_head, he_tilde_head]
    have hhead_part : ∀ δ : Fin 2,
        conjCoframe hJ.1 hadm₁.isFrame (headIdx hn δ)
          ⁅TauCeti.tmulConj L (e₁ (headIdx hn β)) -
              ∑ s : Fin (n - 2), star (aVec β s) • TauCeti.tmulConj L (e₁ (tailIdx hn s)),
            e₁ (headIdx hn α) - ∑ k : Fin (n - 2), aVec α k • e₁ (tailIdx hn k)⁆ = 0 := fun δ ↦ by
      simp only [sub_lie, lie_sub, sum_lie, lie_sum, smul_lie, lie_smul, map_sub, map_sum, map_smul,
        smul_eq_mul]
      simp only [← structD_def, hD₁_head, hadm₁.structD_tail_eq_zero hJ hcodim hJ𝔞,
        hadm₁.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞, mul_zero, Finset.sum_const_zero,
        sub_zero]
    have htail_part :
        conjCoframe hJ.1 hadm₁.isFrame (tailIdx hn r)
          ⁅TauCeti.tmulConj L (e₁ (headIdx hn β)) -
              ∑ s : Fin (n - 2), star (aVec β s) • TauCeti.tmulConj L (e₁ (tailIdx hn s)),
            e₁ (headIdx hn α) - ∑ k : Fin (n - 2), aVec α k • e₁ (tailIdx hn k)⁆ = 0 := by
      simp only [sub_lie, lie_sub, sum_lie, lie_sum, smul_lie, lie_smul, map_sub, map_sum, map_smul,
        smul_eq_mul]
      simp only [← structD_def, hadm₁.structD_tail_eq_zero hJ hcodim hJ𝔞, mul_zero,
        Finset.sum_const_zero, sub_zero]
      have hdiag : ∀ s : Fin (n - 2),
          star (aVec β s) *
              structD hJ.1 hadm₁.isFrame (tailIdx hn s) (tailIdx hn r) (headIdx hn α) =
            if s = r then blockY hn hJ.1 hadm₁.isFrame α r r * star (aVec β r) else 0 := by
        intro s
        rw [← blockY_apply hn hJ.1 hadm₁.isFrame α r s]
        by_cases hsr : s = r
        · subst hsr; simp [mul_comm]
        · have h0 : blockY hn hJ.1 hadm₁.isFrame α r s = 0 := by
            rcases fin2_eq α with rfl | rfl
            · rw [hY₀_diag, Matrix.diagonal_apply_ne _ (Ne.symm hsr)]
            · rw [hY₁_diag, Matrix.diagonal_apply_ne _ (Ne.symm hsr)]
          rw [h0, mul_zero, ite_eq_right hsr]
      simp only [hdiag, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← colV_apply, haVec α β r, sub_self]
    simp only [htail_part, hhead_part, mul_zero, Finset.sum_const_zero, add_zero]
  have hDtilde_Y : ∀ α : Fin 2, ∀ r s : Fin (n - 2),
      structD hJ.1 he_tilde (tailIdx hn s) (tailIdx hn r) (headIdx hn α) =
        blockY hn hJ.1 hadm₁.isFrame α r s := by
    intro α r s
    rw [structD_def, hconj_tail, hconj_tilde_tail, he_tilde_head]
    have hhead_part : ∀ δ : Fin 2,
        conjCoframe hJ.1 hadm₁.isFrame (headIdx hn δ)
          ⁅TauCeti.tmulConj L (e₁ (tailIdx hn s)),
            e₁ (headIdx hn α) - ∑ k : Fin (n - 2), aVec α k • e₁ (tailIdx hn k)⁆ = 0 := fun δ ↦ by
      simp only [lie_sub, lie_sum, lie_smul, map_sub, map_sum, map_smul, smul_eq_mul]
      simp only [← structD_def, hadm₁.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞,
        hadm₁.structD_tail_eq_zero hJ hcodim hJ𝔞, mul_zero, Finset.sum_const_zero, sub_zero]
    have hsum_δ : ∑ δ : Fin 2, star (aVec δ r) * conjCoframe hJ.1 hadm₁.isFrame (headIdx hn δ)
        ⁅TauCeti.tmulConj L (e₁ (tailIdx hn s)),
          e₁ (headIdx hn α) - ∑ k : Fin (n - 2), aVec α k • e₁ (tailIdx hn k)⁆ = 0 :=
      Finset.sum_eq_zero fun δ _ ↦ by rw [hhead_part δ, mul_zero]
    rw [hsum_δ, add_zero]
    simp only [lie_sub, lie_sum, lie_smul, map_sub, map_sum, map_smul, smul_eq_mul]
    simp only [← structD_def, hadm₁.structD_tail_eq_zero hJ hcodim hJ𝔞, mul_zero,
      Finset.sum_const_zero, sub_zero, blockY_apply]
  have hCtilde_tail_head_tail : ∀ α : Fin 2, ∀ r s : Fin (n - 2),
      structC hJ.1 he_tilde (tailIdx hn r) (headIdx hn α) (tailIdx hn s) =
        structC hJ.1 hadm₁.isFrame (tailIdx hn r) (headIdx hn α) (tailIdx hn s) := by
    intro α r s
    rw [structC_def, hco_tail, he_tilde_head, he_tilde_tail]
    have hhead_part : ∀ δ : Fin 2,
        coframe hJ.1 hadm₁.isFrame (headIdx hn δ)
          ⁅e₁ (headIdx hn α) - ∑ k : Fin (n - 2), aVec α k • e₁ (tailIdx hn k),
            e₁ (tailIdx hn s)⁆ = 0 := fun δ ↦ by
      simp only [sub_lie, sum_lie, smul_lie, map_sub, map_sum, map_smul, smul_eq_mul]
      simp only [← structC_def, hadm₁.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞,
        hadm₁.structC_tail_tail_eq_zero hJ.1, mul_zero, Finset.sum_const_zero, sub_zero]
    have hsum_δ : ∑ δ : Fin 2, aVec δ r * coframe hJ.1 hadm₁.isFrame (headIdx hn δ)
        ⁅e₁ (headIdx hn α) - ∑ k : Fin (n - 2), aVec α k • e₁ (tailIdx hn k),
          e₁ (tailIdx hn s)⁆ = 0 :=
      Finset.sum_eq_zero fun δ _ ↦ by rw [hhead_part δ, mul_zero]
    rw [hsum_δ, add_zero]
    simp only [sub_lie, sum_lie, smul_lie, map_sub, map_sum, map_smul, smul_eq_mul]
    simp only [← structC_def, hadm₁.structC_tail_tail_eq_zero hJ.1, mul_zero,
      Finset.sum_const_zero, sub_zero]
  have hCtilde_tail_head01 : ∀ r : Fin (n - 2),
      structC hJ.1 he_tilde (tailIdx hn r) (headIdx hn 0) (headIdx hn 1) = 0 := by
    intro r
    rw [structC_def, hco_tail, he_tilde_head, he_tilde_head]
    have hhead_part : ∀ δ : Fin 2,
        coframe hJ.1 hadm₁.isFrame (headIdx hn δ)
          ⁅e₁ (headIdx hn 0) - ∑ s : Fin (n - 2), aVec 0 s • e₁ (tailIdx hn s),
            e₁ (headIdx hn 1) - ∑ k : Fin (n - 2), aVec 1 k • e₁ (tailIdx hn k)⁆ = 0 := fun δ ↦ by
      have hC1 : ∀ k : Fin (n - 2),
          structC hJ.1 hadm₁.isFrame (headIdx hn δ) (tailIdx hn k) (headIdx hn 1) = 0 := fun k ↦ by
        rw [structC_skew, hadm₁.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞 δ 1 k, neg_zero]
      simp only [sub_lie, lie_sub, sum_lie, lie_sum, smul_lie, lie_smul, map_sub, map_sum, map_smul,
        smul_eq_mul]
      simp only [← structC_def, hC₁_head, hadm₁.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞,
        hC1, hadm₁.structC_tail_tail_eq_zero hJ.1, mul_zero, Finset.sum_const_zero, sub_zero]
    simp only [hhead_part, mul_zero, Finset.sum_const_zero, add_zero]
    have hC₁_tail01 := hadm₁.structC_tail_head0_head1_eq_zero hJ hg hcodim hJ𝔞 hHS r
    have hsum0 : ∀ k : Fin (n - 2),
        aVec 1 k * structC hJ.1 hadm₁.isFrame (tailIdx hn r) (headIdx hn 0) (tailIdx hn k) =
          if k = r then aVec 1 r * star (blockY hn hJ.1 hadm₁.isFrame 0 r r) else 0 := fun k ↦ by
      rw [hadm₁.structC_head0_tail hJ.1 hg, ← blockY_apply]
      by_cases hkr : k = r
      · subst hkr; simp
      · have h0 : blockY hn hJ.1 hadm₁.isFrame 0 r k = 0 := by
          rw [hY₀_diag, Matrix.diagonal_apply_ne _ (Ne.symm hkr)]
        rw [h0, star_zero, mul_zero, ite_eq_right hkr]
    have hsum1 : ∀ s : Fin (n - 2),
        aVec 0 s * structC hJ.1 hadm₁.isFrame (tailIdx hn r) (tailIdx hn s) (headIdx hn 1) =
          if s = r then -aVec 0 r * (star (blockY hn hJ.1 hadm₁.isFrame 1 r r) -
            2 * t * star (blockY hn hJ.1 hadm₁.isFrame 0 r r)) else 0 := fun s ↦ by
      rw [structC_skew, hadm₁.structC_head1_tail hJ.1 hg, ← blockY_apply, ← blockY_apply]
      by_cases hsr : s = r
      · subst hsr; simp [t]; ring
      · have h00 : blockY hn hJ.1 hadm₁.isFrame 0 r s = 0 := by
          rw [hY₀_diag, Matrix.diagonal_apply_ne _ (Ne.symm hsr)]
        have h10 : blockY hn hJ.1 hadm₁.isFrame 1 r s = 0 := by
          rw [hY₁_diag, Matrix.diagonal_apply_ne _ (Ne.symm hsr)]
        rw [h00, h10, star_zero, mul_zero, sub_zero, neg_zero, mul_zero, ite_eq_right hsr]
    simp only [sub_lie, lie_sub, sum_lie, lie_sum, smul_lie, lie_smul, map_sub, map_sum, map_smul,
      smul_eq_mul]
    simp only [← structC_def, hC₁_tail01, zero_sub, hadm₁.structC_tail_tail_eq_zero hJ.1,
      mul_zero, Finset.sum_const_zero, sub_zero, hsum0, hsum1, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    obtain ⟨_, _, _, _, _, hL2, _, _, _, _⟩ :=
      hadm₁.exists_skewBlock_of_isHermitianSymplectic hJ hg hcodim hJ𝔞 hHS
    have hL2r := congrArg star (congrFun hL2 r)
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, star_zero, star_sub,
      star_mul', star_ofNat, haVec, star_star, star_paramT] at hL2r
    linear_combination -hL2r
  have hT_zero : ∀ j i k : Fin n, chernTorsion hJ.1 he_tilde j i k = 0 := by
    intro j i k
    have hTailHead : ∀ (r s : Fin (n - 2)) (α : Fin 2),
        chernTorsion hJ.1 he_tilde (tailIdx hn r) (headIdx hn α) (tailIdx hn s) = 0 := by
      intro r s α
      rw [chernTorsion_def, hCtilde_tail_head_tail,
        structD_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real, hDtilde_Y]
      rcases fin2_eq α with rfl | rfl
      · rw [hadm₁.structC_head0_tail hJ.1 hg, ← blockY_apply]
        by_cases hrs : r = s
        · subst hrs
          rw [hY₀_diag, Matrix.diagonal_apply_eq]
          simp
        · rw [hY₀_diag, Matrix.diagonal_apply_ne _ hrs, Matrix.diagonal_apply_ne _ (Ne.symm hrs)]
          simp
      · rw [hadm₁.structC_head1_tail hJ.1 hg, ← blockY_apply, ← blockY_apply]
        by_cases hrs : r = s
        · subst hrs
          rw [hY₀_diag, hY₁_diag, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
          change -(star ((d₂ r : ℂ) - t * (d₁ r : ℂ)) - 2 * t * star (d₁ r : ℂ)) - 0 +
              ((d₂ r : ℂ) - t * (d₁ r : ℂ)) = 0
          simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [show (starRingEnd ℂ) t = star t from rfl, ht_star]
          ring
        · rw [hY₀_diag, hY₁_diag, Matrix.diagonal_apply_ne _ hrs, Matrix.diagonal_apply_ne _ hrs,
            Matrix.diagonal_apply_ne _ (Ne.symm hrs)]
          simp
    rcases eq_headIdx_or_tailIdx hn j with ⟨γ, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases eq_headIdx_or_tailIdx hn i with ⟨α, rfl⟩ | ⟨s, rfl⟩ <;>
    rcases eq_headIdx_or_tailIdx hn k with ⟨β, rfl⟩ | ⟨k', rfl⟩
    · rw [chernTorsion_def, hCtilde_head, hDtilde_head, hDtilde_head]; ring
    · rw [chernTorsion_def,
        structC_head_head_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real,
        structD_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real, hDtilde_V]; ring
    · rw [chernTorsion_skew, chernTorsion_def,
        structC_head_head_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real,
        structD_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real, hDtilde_V]; ring
    · rw [chernTorsion_def, structC_tail_tail_eq_zero_of_tail hn hJ.1 he_tilde htail_real,
        structD_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real,
        structD_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real]; ring
    · rcases fin2_eq α with rfl | rfl <;>
      rcases fin2_eq β with rfl | rfl
      · exact chernTorsion_self _ _ _ _
      · rw [chernTorsion_def, hCtilde_tail_head01,
          structD_tail_head_head_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real,
          structD_tail_head_head_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real]; ring
      · rw [chernTorsion_skew, chernTorsion_def, hCtilde_tail_head01,
          structD_tail_head_head_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real,
          structD_tail_head_head_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real]; ring
      · exact chernTorsion_self _ _ _ _
    · exact hTailHead r k' α
    · rw [chernTorsion_skew, hTailHead r s β, neg_zero]
    · rw [chernTorsion_def, structC_tail_tail_eq_zero_of_tail hn hJ.1 he_tilde htail_real,
        structD_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real,
        structD_tail_eq_zero_of_tail hn hJ hcodim hJ𝔞 he_tilde htail_real]; ring
  obtain ⟨hg_tilde, hu_tilde⟩ := isHermitianMetric_metricOfFrame hJ.1 he_tilde
  exact ⟨metricOfFrame hJ.1 he_tilde,
    (isKahlerMetric_iff_chernTorsion_eq_zero hJ hg_tilde hu_tilde).mpr hT_zero⟩

/-- **Lie-algebraic Streets–Tian theorem (`arXiv:2410.04791v1`)**:
every finite-dimensional unimodular real Lie algebra $L$ containing a codimension-$2$ abelian ideal
$\mathfrak{a}$ with integrable complex structure $J$ satisfying $J\mathfrak{a} \neq \mathfrak{a}$
that admits a Hermitian-symplectic metric also admits a Kähler metric. -/
theorem exists_isKahlerMetric_of_isHermitianSymplecticMetric
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsUnimodular ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hHS : ∃ g : LinearMap.BilinForm ℝ L, IsHermitianSymplecticMetric J g) :
    ∃ g' : LinearMap.BilinForm ℝ L, IsKahlerMetric J g' := by
  by_cases hAb : IsLieAbelian (L ⧸ 𝔞)
  · obtain ⟨g, hg⟩ := hHS
    exact exists_isKahlerMetric_of_abelian_rank_zero hJ hcodim hJ𝔞 hg
  · obtain ⟨g, hg⟩ := hHS
    exact absurd hg (not_isHermitianSymplecticMetric_of_nonabelian hJ hg.2.1 hcodim hJ𝔞 hAb)

end AbelianKahlerConstruction

end

end Papers.arxiv_2410_04791
