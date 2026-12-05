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

public import Papers.arxiv_2410_04791.AdaptedFrames
public import Papers.arxiv_2410_04791.HermitianSymplecticSystem
public import Papers.arxiv_2410_04791.UnimodularVanishing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Rank Reduction to $r_0 = 0$ in the Abelian Quotient Case

Proof that if $L$ is a finite-dimensional unimodular real Lie algebra containing a codimension-$2$
abelian ideal $\mathfrak{a}$ with $J\mathfrak{a} \neq \mathfrak{a}$ and abelian quotient
$L / \mathfrak{a}$, and $(L, J)$ admits a Hermitian-symplectic metric, then the rank
$r_0 = \dim_{\mathbb{R}}(([L, L] + \mathfrak{a}_J) / \mathfrak{a}_J)$ must vanish, formalizing
Section 4 Subcases 1–3 (`main.tex:433–478`) of Kexiang Cao and Fangyang Zheng,
*"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_04791.rankAbelianCase_eq_zero_of_isHermitianSymplecticMetric`: in the
  abelian quotient case, the presence of a Hermitian-symplectic metric forces $r_0 = 0$.

## Source correspondence

In `main.tex` (`arXiv:2410.04791v1`, Section 4, lines 433–478):
- Lines 433–436: unimodularity and Jacobi reduction $d' = -c$, $bc' = -ac$, $a^2 + bc = 0$,
  $ac' = c^2$.
- Lines 441–444: Subcase 1 ($c' = b = 0$), yielding $r_0 = 0$.
- Lines 447–472: Subcase 2 ($c' = 0$, $b \neq 0$), ruled out via the unitary head frame change
  $U = \delta' \begin{bmatrix} 1 & t \\ t & 1 \end{bmatrix}$ and `UnimodularVanishing`.
- Lines 457–462 and 473–478: Subcase 3 ($c' \neq 0$), ruled out via the unitary head frame
  change $U = \lambda^{-1} \begin{bmatrix} ic\delta' & \mu \\ -\bar\mu & -ic\delta' \end{bmatrix}$
  and `UnimodularVanishing`.

## Formalization Notes

In `main.tex` (`arXiv:2410.04791v1`, Section 4, line 468), Subcase 2
writes $\tilde{E}_1 = \frac{\kappa}{\delta'^4}\begin{bmatrix}0&0\\1&0\end{bmatrix}$, whereas the
exact coefficient is $\frac{\kappa}{\delta'^3}$; the proof only uses $\tilde{D}^1_{21} \neq 0$,
which holds verbatim.
-/

public section

namespace Papers.arxiv_2410_04791

noncomputable section

open scoped ComplexConjugate Matrix TensorProduct

section AbelianRankReduction

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Lift a $2 \times 2$ unitary head matrix to a block-diagonal $n \times n$ matrix via
`headTailEquiv`. -/
private def blockDiagHead {n : ℕ} (hn : 2 ≤ n) (U₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.fromBlocks U₂ 0 0 (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ)).submatrix
    (headTailEquiv hn).symm (headTailEquiv hn).symm

private lemma blockDiagHead_head_head {n : ℕ} (hn : 2 ≤ n) (U₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (α β : Fin 2) :
    blockDiagHead hn U₂ (headIdx hn α) (headIdx hn β) = U₂ α β := by
  change (Matrix.fromBlocks U₂ 0 0 1) ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl α)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl β))) = U₂ α β
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁]

private lemma blockDiagHead_head_tail {n : ℕ} (hn : 2 ≤ n) (U₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (α : Fin 2) (r : Fin (n - 2)) :
    blockDiagHead hn U₂ (headIdx hn α) (tailIdx hn r) = 0 := by
  change (Matrix.fromBlocks U₂ 0 0 1) ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl α)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr r))) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

private lemma blockDiagHead_tail_head {n : ℕ} (hn : 2 ≤ n) (U₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (r : Fin (n - 2)) (α : Fin 2) :
    blockDiagHead hn U₂ (tailIdx hn r) (headIdx hn α) = 0 := by
  change (Matrix.fromBlocks U₂ 0 0 1) ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr r)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inl α))) = 0
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

private lemma blockDiagHead_tail_tail {n : ℕ} (hn : 2 ≤ n) (U₂ : Matrix (Fin 2) (Fin 2) ℂ)
    (r s : Fin (n - 2)) :
    blockDiagHead hn U₂ (tailIdx hn r) (tailIdx hn s) = if r = s then 1 else 0 := by
  change (Matrix.fromBlocks U₂ 0 0 1) ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr r)))
      ((headTailEquiv hn).symm (headTailEquiv hn (Sum.inr s))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

private lemma blockDiagHead_mul_conjTranspose {n : ℕ} (hn : 2 ≤ n)
    {U₂ : Matrix (Fin 2) (Fin 2) ℂ} (hU : U₂ * U₂ᴴ = 1) :
    blockDiagHead hn U₂ * (blockDiagHead hn U₂)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
  rcases eq_headIdx_or_tailIdx hn i with ⟨α, rfl⟩ | ⟨r, rfl⟩ <;>
  rcases eq_headIdx_or_tailIdx hn j with ⟨β, rfl⟩ | ⟨s, rfl⟩
  · simp only [Matrix.conjTranspose_apply, blockDiagHead_head_head, blockDiagHead_head_tail,
      star_zero, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply, headIdx_inj hn]
    have h := congrFun (congrFun hU α) β
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  · simp only [Matrix.conjTranspose_apply, blockDiagHead_head_head, blockDiagHead_head_tail,
      blockDiagHead_tail_head, blockDiagHead_tail_tail, star_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, headIdx_ne_tailIdx hn, ↓reduceIte]
  · simp only [Matrix.conjTranspose_apply, blockDiagHead_tail_head, blockDiagHead_head_head,
      blockDiagHead_tail_tail, blockDiagHead_head_tail, star_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, tailIdx_ne_headIdx hn, ↓reduceIte]
  · simp only [Matrix.conjTranspose_apply, blockDiagHead_tail_head,
      Finset.sum_const_zero, zero_add, blockDiagHead_tail_tail, apply_ite star, star_one,
      star_zero, mul_ite, mul_one, mul_zero, Matrix.one_apply, tailIdx_inj hn]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs]

private lemma conjTranspose_mul_blockDiagHead {n : ℕ} (hn : 2 ≤ n)
    {U₂ : Matrix (Fin 2) (Fin 2) ℂ} (hU' : U₂ᴴ * U₂ = 1) :
    (blockDiagHead hn U₂)ᴴ * blockDiagHead hn U₂ = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
  rcases eq_headIdx_or_tailIdx hn i with ⟨α, rfl⟩ | ⟨r, rfl⟩ <;>
  rcases eq_headIdx_or_tailIdx hn j with ⟨β, rfl⟩ | ⟨s, rfl⟩
  · simp only [Matrix.conjTranspose_apply, blockDiagHead_head_head, blockDiagHead_tail_head,
      star_zero, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply, headIdx_inj hn]
    have h := congrFun (congrFun hU' α) β
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  · simp only [Matrix.conjTranspose_apply, blockDiagHead_head_head, blockDiagHead_head_tail,
      blockDiagHead_tail_head, blockDiagHead_tail_tail, star_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, headIdx_ne_tailIdx hn, ↓reduceIte]
  · simp only [Matrix.conjTranspose_apply, blockDiagHead_head_tail, blockDiagHead_tail_head,
      blockDiagHead_tail_tail, star_zero, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.one_apply, tailIdx_ne_headIdx hn, ↓reduceIte]
  · simp only [Matrix.conjTranspose_apply, blockDiagHead_head_tail, star_zero,
      Finset.sum_const_zero, zero_add, blockDiagHead_tail_tail, apply_ite star, star_one,
      star_zero, mul_ite, mul_one, mul_zero, Matrix.one_apply, tailIdx_inj hn]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [hrs, Ne.symm hrs]

private lemma blockDiagHead_contradiction [FiniteDimensional ℝ L] [LieAlgebra.IsUnimodular ℝ L]
    {n : ℕ} {hn : 2 ≤ n} {J : Module.End ℝ L}
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    {e : Fin n → ℂ ⊗[ℝ] L} {x y : L}
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    {a b c c' d' : ℝ} (hbc : HasBracketConstants J 𝔞 x y a b c c' d' 0)
    (hHS : IsHermitianSymplecticMetric J g)
    {U₂ : Matrix (Fin 2) (Fin 2) ℂ} (hU₂ : U₂ * U₂ᴴ = 1) (hU₂' : U₂ᴴ * U₂ = 1)
    (hE' :
      let E' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun γ' ↦
        ∑ γ : Fin 2, U₂ γ' γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ)
      E' 0 1 0 ≠ 0 ∧ E' 0 1 1 = 0 ∧ E' 1 1 0 = 0 ∧ E' 1 1 1 = 0) :
    False := by
  let U := blockDiagHead hn U₂
  have hU : U * Uᴴ = 1 := blockDiagHead_mul_conjTranspose hn hU₂
  have hU' : Uᴴ * U = 1 := conjTranspose_mul_blockDiagHead hn hU₂'
  let e' := transformFrame U e
  have he' : IsUnitaryFrame J g e' := isUnitaryFrame_transformFrame hadm.isUnitaryFrame hU hU'
  have hC0 : ∀ j k : Fin n, structC hJ.1 he'.isFrame (headIdx hn 1) j k = 0 := by
    intro j k
    rw [structC_transformFrame_unitary hJ.1 hg hadm.isUnitaryFrame hU hU']
    rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    have htail_a :
        ∑ r : Fin (n - 2), ∑ b : Fin n, ∑ c : Fin n,
          star (U (headIdx hn 1) (tailIdx hn r)) * U j b * U k c *
            structC hJ.1 hadm.isFrame (tailIdx hn r) b c = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        simp only [U, blockDiagHead_head_tail, star_zero, zero_mul, Finset.sum_const_zero]
    rw [htail_a, add_zero]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    have hbt : ∑ r : Fin (n - 2), ∑ m : Fin n,
        star (U (headIdx hn 1) (headIdx hn α)) * U j (tailIdx hn r) * U k m *
          structC hJ.1 hadm.isFrame (headIdx hn α) (tailIdx hn r) m = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
      have h1 :
          ∑ γ : Fin 2, star (U (headIdx hn 1) (headIdx hn α)) * U j (tailIdx hn r) *
            U k (headIdx hn γ) *
            structC hJ.1 hadm.isFrame (headIdx hn α) (tailIdx hn r) (headIdx hn γ) = 0 :=
        Finset.sum_eq_zero fun γ _ ↦ by
          rw [structC_skew, hadm.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞 α γ r, neg_zero,
            mul_zero]
      have h2 :
          ∑ s : Fin (n - 2), star (U (headIdx hn 1) (headIdx hn α)) * U j (tailIdx hn r) *
            U k (tailIdx hn s) *
            structC hJ.1 hadm.isFrame (headIdx hn α) (tailIdx hn r) (tailIdx hn s) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by
          rw [hadm.structC_tail_tail_eq_zero hJ.1 (headIdx hn α) r s, mul_zero]
      rw [h1, h2, add_zero]
    rw [hbt, add_zero]
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    have h1 :
        ∑ γ : Fin 2, star (U (headIdx hn 1) (headIdx hn α)) * U j (headIdx hn β) *
          U k (headIdx hn γ) *
          structC hJ.1 hadm.isFrame (headIdx hn α) (headIdx hn β) (headIdx hn γ) = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by
        have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
        rcases hfin2 β with rfl | rfl <;> rcases hfin2 γ with rfl | rfl
        · rw [structC_self, mul_zero]
        · rcases hfin2 α with rfl | rfl
          · rw [hadm.structC_head0_head0_head1 hJ hg hbc]; simp
          · rw [hadm.structC_head1_head0_head1 hJ hg hbc, mul_zero]
        · rcases hfin2 α with rfl | rfl
          · rw [structC_skew, hadm.structC_head0_head0_head1 hJ hg hbc]; simp
          · rw [structC_skew, hadm.structC_head1_head0_head1 hJ hg hbc]; simp
        · rw [structC_self, mul_zero]
    have h2 :
        ∑ s : Fin (n - 2), star (U (headIdx hn 1) (headIdx hn α)) * U j (headIdx hn β) *
          U k (tailIdx hn s) *
          structC hJ.1 hadm.isFrame (headIdx hn α) (headIdx hn β) (tailIdx hn s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        rw [hadm.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞 α β s, mul_zero]
    rw [h1, h2, add_zero]
  have hD_eval : ∀ (col' γ' : Fin 2),
      structD hJ.1 he'.isFrame (headIdx hn col') (headIdx hn 1) (headIdx hn γ') =
        (∑ γ : Fin 2, U₂ γ' γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ)) 1 col' := by
    intro col' γ'
    rw [structD_transformFrame_unitary hJ.1 hg hadm.isUnitaryFrame hU hU']
    rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
    have htail_a :
        ∑ r : Fin (n - 2), ∑ b : Fin n, ∑ c : Fin n,
          star (U (headIdx hn col') (tailIdx hn r)) * U (headIdx hn 1) b *
            U (headIdx hn γ') c * structD hJ.1 hadm.isFrame (tailIdx hn r) b c = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        simp only [U, blockDiagHead_head_tail, star_zero, zero_mul, Finset.sum_const_zero]
    rw [htail_a, add_zero]
    have hsplit : ∀ col : Fin 2,
        ∑ b : Fin n, ∑ c_idx : Fin n,
          star (U (headIdx hn col') (headIdx hn col)) * U (headIdx hn 1) b *
            U (headIdx hn γ') c_idx * structD hJ.1 hadm.isFrame (headIdx hn col) b c_idx =
        ∑ row : Fin 2, ∑ γ : Fin 2,
          star (U₂ col' col) * U₂ 1 row * U₂ γ' γ * blockE hn hJ.1 hadm.isFrame γ row col := by
      intro col
      rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
      have htail_b :
          ∑ r : Fin (n - 2), ∑ c_idx : Fin n,
            star (U (headIdx hn col') (headIdx hn col)) * U (headIdx hn 1) (tailIdx hn r) *
              U (headIdx hn γ') c_idx *
              structD hJ.1 hadm.isFrame (headIdx hn col) (tailIdx hn r) c_idx = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          simp only [U, blockDiagHead_head_tail, mul_zero, zero_mul, Finset.sum_const_zero]
      rw [htail_b, add_zero]
      refine Finset.sum_congr rfl fun row _ ↦ ?_
      rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
      have htail_c :
          ∑ r : Fin (n - 2),
            star (U (headIdx hn col') (headIdx hn col)) * U (headIdx hn 1) (headIdx hn row) *
              U (headIdx hn γ') (tailIdx hn r) *
              structD hJ.1 hadm.isFrame (headIdx hn col) (headIdx hn row) (tailIdx hn r) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          simp only [U, blockDiagHead_head_tail, mul_zero, zero_mul]
      rw [htail_c, add_zero]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      simp only [U, blockDiagHead_head_head, blockE_apply]
    simp_rw [hsplit]
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, Fin.isValue]
    ring
  have hD_tail : ∀ j k : Fin n,
      (∃ r : Fin (n - 2), j = tailIdx hn r) ∨ (∃ s : Fin (n - 2), k = tailIdx hn s) →
        structD hJ.1 he'.isFrame j (headIdx hn 1) k = 0 := by
    intro j k hjk
    rw [structD_transformFrame_unitary hJ.1 hg hadm.isUnitaryFrame hU hU']
    rcases hjk with ⟨r', rfl⟩ | ⟨s', rfl⟩
    · rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
      have hhead_a :
          ∑ α : Fin 2, ∑ b : Fin n, ∑ c : Fin n,
            star (U (tailIdx hn r') (headIdx hn α)) * U (headIdx hn 1) b * U k c *
              structD hJ.1 hadm.isFrame (headIdx hn α) b c = 0 :=
        Finset.sum_eq_zero fun α _ ↦ by
          simp only [U, blockDiagHead_tail_head, star_zero, zero_mul, Finset.sum_const_zero]
      have htail_a :
          ∑ r : Fin (n - 2), ∑ b : Fin n, ∑ c : Fin n,
            star (U (tailIdx hn r') (tailIdx hn r)) * U (headIdx hn 1) b * U k c *
              structD hJ.1 hadm.isFrame (tailIdx hn r) b c = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
        have htail_b :
            ∑ s : Fin (n - 2), ∑ c : Fin n,
              star (U (tailIdx hn r') (tailIdx hn r)) * U (headIdx hn 1) (tailIdx hn s) *
                U k c * structD hJ.1 hadm.isFrame (tailIdx hn r) (tailIdx hn s) c = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by
            simp only [U, blockDiagHead_head_tail, mul_zero, zero_mul, Finset.sum_const_zero]
        have hhead_b :
            ∑ β : Fin 2, ∑ c : Fin n,
              star (U (tailIdx hn r') (tailIdx hn r)) * U (headIdx hn 1) (headIdx hn β) *
                U k c * structD hJ.1 hadm.isFrame (tailIdx hn r) (headIdx hn β) c = 0 := by
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
          have hhc :
              ∑ γ : Fin 2,
                star (U (tailIdx hn r') (tailIdx hn r)) * U (headIdx hn 1) (headIdx hn β) *
                  U k (headIdx hn γ) *
                  structD hJ.1 hadm.isFrame (tailIdx hn r) (headIdx hn β) (headIdx hn γ) = 0 :=
            Finset.sum_eq_zero fun γ _ ↦ by
              rw [hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 r β γ, mul_zero]
          have htc :
              ∑ t : Fin (n - 2),
                star (U (tailIdx hn r') (tailIdx hn r)) * U (headIdx hn 1) (headIdx hn β) *
                  U k (tailIdx hn t) *
                  structD hJ.1 hadm.isFrame (tailIdx hn r) (headIdx hn β) (tailIdx hn t) = 0 :=
            Finset.sum_eq_zero fun t _ ↦ by
              rw [hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 _ _ t, mul_zero]
          rw [hhc, htc, add_zero]
        rw [hhead_b, htail_b, add_zero]
      rw [hhead_a, htail_a, add_zero]
    · refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn]
      have hhc :
          ∑ γ : Fin 2,
            star (U j a) * U (headIdx hn 1) b * U (tailIdx hn s') (headIdx hn γ) *
              structD hJ.1 hadm.isFrame a b (headIdx hn γ) = 0 :=
        Finset.sum_eq_zero fun γ _ ↦ by
          simp only [U, blockDiagHead_tail_head, mul_zero, zero_mul]
      have htc :
          ∑ t : Fin (n - 2),
            star (U j a) * U (headIdx hn 1) b * U (tailIdx hn s') (tailIdx hn t) *
              structD hJ.1 hadm.isFrame a b (tailIdx hn t) = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          rw [hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 a b t, mul_zero]
      rw [hhc, htc, add_zero]
  dsimp only at hE'
  have hD_zero : ∀ j k : Fin n, (j ≠ headIdx hn 0 ∨ k ≠ headIdx hn 0) →
      structD hJ.1 he'.isFrame j (headIdx hn 1) k = 0 := by
    intro j k hne
    rcases eq_headIdx_or_tailIdx hn j with ⟨col', rfl⟩ | ⟨r', rfl⟩
    · rcases eq_headIdx_or_tailIdx hn k with ⟨γ', rfl⟩ | ⟨s', rfl⟩
      · rw [hD_eval]
        fin_cases col' <;> fin_cases γ'
        · exfalso; rcases hne with h | h <;> exact h rfl
        · exact hE'.2.2.1
        · exact hE'.2.1
        · exact hE'.2.2.2
      · exact hD_tail _ _ (Or.inr ⟨s', rfl⟩)
    · exact hD_tail _ _ (Or.inl ⟨r', rfl⟩)
  have hD_ne : structD hJ.1 he'.isFrame (headIdx hn 0) (headIdx hn 1) (headIdx hn 0) ≠ 0 := by
    rw [hD_eval]; exact hE'.1
  exact not_exact_diag_oneOne_of_isUnimodular_isHermitianSymplectic hJ hg hHS he' hC0 hD_zero hD_ne

/-- **Abelian quotient rank reduction (Section 4, Case 2)**: if $L$ is a finite-dimensional
unimodular real Lie algebra with integrable complex structure $J$, Hermitian metric $g$, and
codimension-$2$ abelian ideal $\mathfrak{a}$ such that $J\mathfrak{a} \neq \mathfrak{a}$ and
$L / \mathfrak{a}$ is abelian, then any Hermitian-symplectic metric forces the rank $r_0$ to
vanish (`rankAbelianCase J 𝔞 = 0`). -/
theorem rankAbelianCase_eq_zero_of_isHermitianSymplecticMetric
    [FiniteDimensional ℝ L] [LieAlgebra.IsUnimodular ℝ L]
    {J : Module.End ℝ L} (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    {g : LinearMap.BilinForm ℝ L} (hg : IsHermitianMetric J g)
    {𝔞 : LieIdeal ℝ L} [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    [IsLieAbelian (L ⧸ 𝔞)]
    (hHS : IsHermitianSymplecticMetric J g) :
    rankAbelianCase J 𝔞 = 0 := by
  let n := Module.finrank ℂ (Module.End.eigenspace (J.baseChange ℂ) Complex.I)
  have hdim : 2 * n = Module.finrank ℝ L := finrank_oneZero_mul_two hJ.1
  have hn : 2 ≤ n := two_le_of_two_mul_eq_finrank hJ.1 hcodim hJ𝔞 hdim
  obtain ⟨e, x, y, a, b, c, c', d', hadm, hbc⟩ :=
    exists_admissibleFrame_abelian hJ hg hcodim hJ𝔞 hdim hn
  obtain ⟨_, _, _, _, ⟨hL1_0, hL1_1⟩, _, _, _, _, _⟩ :=
    hadm.exists_skewBlock_of_isHermitianSymplectic hJ hg hcodim hJ𝔞 hHS
  have hδ'_pos : 0 < paramDeltaPrime J g x y := hadm.paramDeltaPrime_pos hJ.1 hg
  have hδ'_ne : (paramDeltaPrime J g x y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hδ'_pos)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  let Y₀ := blockY hn hJ.1 hadm.isFrame 0
  let Y₁ := blockY hn hJ.1 hadm.isFrame 1
  have hY₀_herm : Y₀ᴴ = Y₀ := (sub_eq_zero.mp hL1_0).symm
  have hd' : d' = -c := by
    have hunim := hadm.trace_blockY_unimodular hJ hg hbc
    have hL1_tr : Matrix.trace Y₁ - star (Matrix.trace Y₁) +
        2 * paramT J g x y * star (Matrix.trace Y₀) = 0 := by
      have htr := congrArg Matrix.trace hL1_1
      rw [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_zero, Matrix.trace_conjTranspose, Matrix.trace_conjTranspose] at htr
      exact htr
    change Matrix.trace Y₁ - star (Matrix.trace Y₁) +
        2 * paramT J g x y * star (Matrix.trace Y₀) = _ at hunim
    rw [hL1_tr] at hunim
    have hcoeff : Complex.I / ((Real.sqrt 2 : ℂ) * (paramDeltaPrime J g x y : ℂ)) ≠ 0 :=
      div_ne_zero Complex.I_ne_zero (mul_ne_zero hsqrt2_ne hδ'_ne)
    have hC : 2 * ((0 : ℝ) : ℂ) - (d' : ℂ) - (c : ℂ) = 0 :=
      (mul_eq_zero.mp hunim.symm).resolve_left hcoeff
    have hR : -d' - c = 0 := by
      simp only [Complex.ofReal_zero, mul_zero, zero_sub] at hC
      have hC' : ((-d' - c : ℝ) : ℂ) = 0 := by push_cast; exact hC
      exact Complex.ofReal_injective (hC'.trans Complex.ofReal_zero.symm)
    linarith
  obtain ⟨hbc', hbd', h2ac'⟩ := hadm.abcd_relations hJ hg hcodim hJ𝔞 hbc
  have hsq : a ^ 2 + b * c = 0 := by rw [hd'] at hbd'; linarith
  have hac' : a * c' = c ^ 2 := by rw [hd'] at h2ac'; linarith
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hite00 : (if (0 : Fin 2) = 0 then (1 : ℂ) else 0) = 1 := by simp
  have hite01 : (if (0 : Fin 2) = 1 then (1 : ℂ) else 0) = 0 := by simp
  have hite10 : (if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = 0 := by simp
  have hite11 : (if (1 : Fin 2) = 1 then (1 : ℂ) else 0) = 1 := by simp
  by_cases hc' : c' = 0
  · have hc0 : c = 0 := by rw [hc', mul_zero] at hac'; exact sq_eq_zero_iff.mp hac'.symm
    have ha0 : a = 0 := by rw [hc0, mul_zero, add_zero] at hsq; exact sq_eq_zero_iff.mp hsq
    have hd'0 : d' = 0 := by rw [hd', hc0, neg_zero]
    by_cases hb : b = 0
    · exact (rankAbelianCase_eq_zero_iff hJ hg hcodim hJ𝔞 hadm hbc).mpr
        ⟨ha0, hb, hc0, hc', hd'0⟩
    · -- Subcase 2: c' = 0, b ≠ 0 (contradiction).
      exfalso
      let δC : ℂ := (paramDelta J g x y : ℂ)
      let δ'C : ℂ := (paramDeltaPrime J g x y : ℂ)
      have hδ'C_ne : δ'C ≠ 0 := hδ'_ne
      have hδC_eq : (paramDelta J g x y : ℂ) = δC := rfl
      have hδ'C_eq : (paramDeltaPrime J g x y : ℂ) = δ'C := rfl
      let t : ℂ := paramT J g x y
      have ht_eq : t = Complex.I * δC / δ'C := paramT_def J g x y
      have hδsq : δ'C ^ 2 = 1 - δC ^ 2 := by
        dsimp only [δC, δ'C]
        exact_mod_cast hadm.sq_paramDeltaPrime hJ.1 hg
      have ht_star : star t = -t := star_paramT J g x y
      have hδ'C_star : star δ'C = δ'C := Complex.conj_ofReal _
      let U₂ : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun i j ↦ if i = j then δ'C else δ'C * t
      have hU00 : U₂ 0 0 = δ'C := by simp [U₂]
      have hU01 : U₂ 0 1 = δ'C * t := by simp [U₂]
      have hU10 : U₂ 1 0 = δ'C * t := by simp [U₂]
      have hU11 : U₂ 1 1 = δ'C := by simp [U₂]
      have hU₂ : U₂ * U₂ᴴ = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
        rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
        · rw [hU00, hU01, hite00, star_mul', hδ'C_star, ht_star, ht_eq]
          field_simp [hδ'C_ne]; ring_nf; rw [Complex.I_sq, hδsq]; ring
        · rw [hU00, hU01, hU10, hU11, hite01, star_mul', hδ'C_star, ht_star]; ring
        · rw [hU10, hU11, hU00, hU01, hite10, star_mul', hδ'C_star, ht_star]; ring
        · rw [hU10, hU11, hite11, star_mul', hδ'C_star, ht_star, ht_eq]
          field_simp [hδ'C_ne]; ring_nf; rw [Complex.I_sq, hδsq]; ring
      have hU₂' : U₂ᴴ * U₂ = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
          Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
        rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
        · rw [hU00, hU10, hite00, star_mul', hδ'C_star, ht_star, ht_eq]
          field_simp [hδ'C_ne]; ring_nf; rw [Complex.I_sq, hδsq]; ring
        · rw [hU00, hU10, hU01, hU11, hite01, star_mul', hδ'C_star, ht_star]; ring
        · rw [hU01, hU11, hU00, hU10, hite10, star_mul', hδ'C_star, ht_star]; ring
        · rw [hU01, hU11, hite11, star_mul', hδ'C_star, ht_star, ht_eq]
          field_simp [hδ'C_ne]; ring_nf; rw [Complex.I_sq, hδsq]; ring
      have hE0_00 : blockE hn hJ.1 hadm.isFrame 0 0 0 = (b : ℂ) * δC / (Real.sqrt 2 : ℂ) := by
        rw [blockE_apply, hadm.structD_head0_head0_head0 hJ hg hbc, ha0, hδC_eq]; simp
      have hE0_10 : blockE hn hJ.1 hadm.isFrame 0 1 0 =
          Complex.I * (b : ℂ) * δ'C / (Real.sqrt 2 : ℂ) := by
        rw [blockE_apply, hadm.structD_head0_head1_head0 hJ hg hbc]
      have hE0_01 : blockE hn hJ.1 hadm.isFrame 0 0 1 =
          Complex.I * (b : ℂ) * δC ^ 2 / ((Real.sqrt 2 : ℂ) * δ'C) := by
        rw [blockE_apply, hadm.structD_head1_head0_head0 hJ hg hbc, ha0, hc0, hδC_eq, hδ'C_eq]
        simp
      have hE0_11 : blockE hn hJ.1 hadm.isFrame 0 1 1 = -(b : ℂ) * δC / (Real.sqrt 2 : ℂ) := by
        rw [blockE_apply, hadm.structD_head1_head1_head0 hJ hg hbc, ha0, hδC_eq]; simp
      have hE1_00 : blockE hn hJ.1 hadm.isFrame 1 0 0 =
          -(Complex.I * (b : ℂ) * δC ^ 2) / ((Real.sqrt 2 : ℂ) * δ'C) := by
        rw [blockE_apply, hadm.structD_head0_head0_head1 hJ hg hbc, hc0, hδC_eq, hδ'C_eq]
        simp; ring
      have hE1_10 : blockE hn hJ.1 hadm.isFrame 1 1 0 = (b : ℂ) * δC / (Real.sqrt 2 : ℂ) := by
        rw [blockE_apply, hadm.structD_head0_head1_head1 hJ hg hbc, ha0, hδC_eq]; simp
      have hE1_01 : blockE hn hJ.1 hadm.isFrame 1 0 1 =
          (b : ℂ) * δC ^ 3 / ((Real.sqrt 2 : ℂ) * δ'C ^ 2) := by
        rw [blockE_apply, hadm.structD_head1_head0_head1 hJ hg hbc, hc', ha0, hd'0, hδC_eq,
          hδ'C_eq]
        simp; ring
      have hE1_11 : blockE hn hJ.1 hadm.isFrame 1 1 1 =
          Complex.I * (b : ℂ) * δC ^ 2 / ((Real.sqrt 2 : ℂ) * δ'C) := by
        rw [blockE_apply, hadm.structD_head1_head1_head1 hJ hg hbc, hd'0, hδC_eq, hδ'C_eq]
        simp; ring
      let P : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.of fun row col ↦ if row = 1 ∧ col = 0 then 1 else 0
      have hP00 : P 0 0 = 0 := by simp [P]
      have hP01 : P 0 1 = 0 := by simp [P]
      have hP10 : P 1 0 = 1 := by simp [P]
      have hP11 : P 1 1 = 0 := by simp [P]
      let κ : ℂ := Complex.I * (b : ℂ) * δ'C / (Real.sqrt 2 : ℂ)
      have hκ_ne : κ ≠ 0 := div_ne_zero
        (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb)) hδ'C_ne)
        hsqrt2_ne
      have hE₀_00 : blockE hn hJ.1 hadm.isFrame 0 0 0 = -κ * t := by
        rw [hE0_00, ht_eq]; dsimp only [κ]; field_simp [hsqrt2_ne, hδ'C_ne]
        rw [Complex.I_sq]; ring
      have hE₀_01 : blockE hn hJ.1 hadm.isFrame 0 0 1 = -κ * t ^ 2 := by
        rw [hE0_01, ht_eq]; dsimp only [κ]; field_simp [hsqrt2_ne, hδ'C_ne]
        ring_nf; rw [Complex.I_sq]; ring
      have hE₀_10 : blockE hn hJ.1 hadm.isFrame 0 1 0 = κ := hE0_10
      have hE₀_11 : blockE hn hJ.1 hadm.isFrame 0 1 1 = κ * t := by
        rw [hE0_11, ht_eq]; dsimp only [κ]; field_simp [hsqrt2_ne, hδ'C_ne]
        rw [Complex.I_sq]; ring
      have hE₁_eq : blockE hn hJ.1 hadm.isFrame 1 = (-t) • blockE hn hJ.1 hadm.isFrame 0 := by
        ext row col
        rw [Matrix.smul_apply, smul_eq_mul]
        rcases hfin2 row with rfl | rfl <;> rcases hfin2 col with rfl | rfl
        · rw [hE1_00, hE₀_00, ht_eq]; dsimp only [κ]
          field_simp [hsqrt2_ne, hδ'C_ne]; rw [Complex.I_sq]; ring
        · rw [hE1_01, hE₀_01, ht_eq]; dsimp only [κ]; field_simp [hsqrt2_ne, hδ'C_ne]
          ring_nf; rw [show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; ring
        · rw [hE1_10, hE₀_10, ht_eq]; dsimp only [κ]; field_simp [hsqrt2_ne, hδ'C_ne]
          rw [Complex.I_sq]; ring
        · rw [hE1_11, hE₀_11, ht_eq]; dsimp only [κ]
          field_simp [hsqrt2_ne, hδ'C_ne]; ring_nf; rw [Complex.I_sq]; ring
      have hU₂E₀ : U₂ * blockE hn hJ.1 hadm.isFrame 0 * U₂ᴴ = (κ / δ'C ^ 2) • P := by
        have h1mt2 : δ'C ^ 2 * (1 - t ^ 2) = 1 := by
          rw [ht_eq]; field_simp [hδ'C_ne]; ring_nf; rw [Complex.I_sq, hδsq]; ring
        ext row col
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        rw [Matrix.smul_apply, smul_eq_mul]
        rcases hfin2 row with rfl | rfl <;> rcases hfin2 col with rfl | rfl
        · rw [hU00, hU01, hE₀_00, hE₀_01, hE₀_10, hE₀_11, star_mul', hδ'C_star, ht_star,
            hP00, mul_zero]; ring
        · rw [hU00, hU01, hU10, hU11, hE₀_00, hE₀_01, hE₀_10, hE₀_11, star_mul', hδ'C_star,
            ht_star, hP01, mul_zero]; ring
        · rw [hU10, hU11, hU00, hU01, hE₀_00, hE₀_01, hE₀_10, hE₀_11, star_mul', hδ'C_star,
            ht_star, hP10, mul_one]
          have hid :
              (δ'C * t * (-κ * t) + δ'C * κ) * δ'C +
                (δ'C * t * (-κ * t ^ 2) + δ'C * (κ * t)) * (δ'C * -t) =
              κ * (δ'C ^ 2 * (1 - t ^ 2)) ^ 2 / δ'C ^ 2 := by
            field_simp [hδ'C_ne]; ring
          rw [hid, h1mt2, one_pow, mul_one]
        · rw [hU10, hU11, hE₀_00, hE₀_01, hE₀_10, hE₀_11, star_mul', hδ'C_star, ht_star,
            hP11, mul_zero]; ring
      have hE'_eq : ∀ γ' : Fin 2,
          (∑ γ : Fin 2, U₂ γ' γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ)) =
            (U₂ γ' 0 + U₂ γ' 1 * (-t)) • ((κ / δ'C ^ 2) • P) := fun γ' ↦ by
        rw [Fin.sum_univ_two, hE₁_eq, Matrix.mul_smul, Matrix.smul_mul, hU₂E₀,
          smul_smul (U₂ γ' 1) (-t), ← add_smul]
      have h1mt2 : δ'C * (1 - t ^ 2) = δ'C⁻¹ := by
        have h : δ'C ^ 2 * (1 - t ^ 2) = 1 := by
          rw [ht_eq]; field_simp [hδ'C_ne]; ring_nf; rw [Complex.I_sq, hδsq]; ring
        field_simp [hδ'C_ne]; exact h
      refine blockDiagHead_contradiction hJ hg hcodim hJ𝔞 hadm hbc hHS hU₂ hU₂' ?_
      dsimp only
      rw [hE'_eq 0, hE'_eq 1]
      have hc0 : U₂ 0 0 + U₂ 0 1 * (-t) = δ'C⁻¹ := by
        rw [hU00, hU01]; linear_combination h1mt2
      have hc1 : U₂ 1 0 + U₂ 1 1 * (-t) = 0 := by
        rw [hU10, hU11]; ring
      rw [hc0, hc1, zero_smul]
      refine ⟨?_, ?_, by simp, by simp⟩
      · simp only [Matrix.smul_apply, smul_eq_mul, hP10, mul_one]
        exact mul_ne_zero (inv_ne_zero hδ'C_ne) (div_ne_zero hκ_ne (pow_ne_zero 2 hδ'C_ne))
      · simp only [Matrix.smul_apply, smul_eq_mul, hP11, mul_zero]
  · -- Subcase 3: c' ≠ 0 (contradiction).
    exfalso
    have ha_eq : a = c ^ 2 / c' := by field_simp [hc']; linarith
    have hb_eq : b = -(c ^ 3) / c' ^ 2 := by
      have hb1 : b * c' = -(c ^ 2 / c') * c := by rw [← ha_eq]; linarith
      field_simp [hc'] at hb1 ⊢
      linarith
    have hc'C : (c' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc'
    let δC : ℂ := (paramDelta J g x y : ℂ)
    let δ'C : ℂ := (paramDeltaPrime J g x y : ℂ)
    have hδ'C_ne : δ'C ≠ 0 := hδ'_ne
    have hδC_eq : (paramDelta J g x y : ℂ) = δC := rfl
    have hδ'C_eq : (paramDeltaPrime J g x y : ℂ) = δ'C := rfl
    have hδsq : δ'C ^ 2 = 1 - δC ^ 2 := by
      dsimp only [δC, δ'C]
      exact_mod_cast hadm.sq_paramDeltaPrime hJ.1 hg
    let μ : ℂ := Complex.I * (c' : ℂ) - (c : ℂ) * δC
    have hμ_ne : μ ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [μ, δC, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, zero_mul, one_mul, mul_zero,
        add_zero, zero_add, sub_zero] at him
      exact hc' him
    have hμ_star_ne : star μ ≠ 0 := star_ne_zero.mpr hμ_ne
    have hδC_star : star δC = δC := Complex.conj_ofReal _
    have hconj_μ : star μ = -Complex.I * (c' : ℂ) - (c : ℂ) * δC := by
      simp only [μ, Complex.star_def, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [← Complex.star_def, hδC_star]
    have hμ_sq_re : μ * star μ = (c' : ℂ) ^ 2 + (c : ℂ) ^ 2 * δC ^ 2 := by
      rw [hconj_μ]; dsimp only [μ]; ring_nf; rw [Complex.I_sq]; ring
    have hμ_star_mul : star μ * μ = (c' : ℂ) ^ 2 + (c : ℂ) ^ 2 * δC ^ 2 := by
      rw [mul_comm, hμ_sq_re]
    let lam2 : ℝ := c' ^ 2 + c ^ 2
    have hlam2_pos : 0 < lam2 := by positivity
    let lam : ℝ := Real.sqrt lam2
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hlam2_pos
    let lamC : ℂ := (lam : ℂ)
    have hlam_ne : lamC ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    have hlam_sq : lamC ^ 2 = (c' : ℂ) ^ 2 + (c : ℂ) ^ 2 := by
      dsimp only [lamC, lam, lam2]
      exact_mod_cast Real.sq_sqrt (le_of_lt hlam2_pos)
    have hnorm_sum : (c : ℂ) ^ 2 * δ'C ^ 2 + μ * star μ = lamC ^ 2 := by
      rw [hlam_sq, hμ_sq_re, hδsq]; ring
    have hlam_star : star lamC = lamC := Complex.conj_ofReal _
    have hc_star : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal _
    have hδ'C_star : star δ'C = δ'C := Complex.conj_ofReal _
    have hI_star : star Complex.I = -Complex.I := Complex.conj_I
    let U₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => lamC⁻¹ * (Complex.I * (c : ℂ) * δ'C)
      | 0, 1 => lamC⁻¹ * μ
      | 1, 0 => lamC⁻¹ * (-star μ)
      | 1, 1 => lamC⁻¹ * (-Complex.I * (c : ℂ) * δ'C)
    have hU00 : U₂ 0 0 = lamC⁻¹ * (Complex.I * (c : ℂ) * δ'C) := rfl
    have hU01 : U₂ 0 1 = lamC⁻¹ * μ := rfl
    have hU10 : U₂ 1 0 = lamC⁻¹ * (-star μ) := rfl
    have hU11 : U₂ 1 1 = lamC⁻¹ * (-Complex.I * (c : ℂ) * δ'C) := rfl
    have hU00_s : star (U₂ 0 0) = lamC⁻¹ * (-Complex.I * (c : ℂ) * δ'C) := by
      rw [hU00, star_mul', star_mul', star_mul', star_inv₀, hlam_star, hδ'C_star, hc_star,
        hI_star]
    have hU01_s : star (U₂ 0 1) = lamC⁻¹ * star μ := by
      rw [hU01, star_mul', star_inv₀, hlam_star]
    have hU10_s : star (U₂ 1 0) = lamC⁻¹ * (-μ) := by
      rw [hU10, star_mul', star_neg, star_star, star_inv₀, hlam_star]
    have hU11_s : star (U₂ 1 1) = lamC⁻¹ * (Complex.I * (c : ℂ) * δ'C) := by
      rw [hU11, star_mul', star_mul', star_mul', star_neg, star_inv₀, hlam_star, hδ'C_star,
        hc_star, hI_star]; ring
    have hU₂ : U₂ * U₂ᴴ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · rw [hU00_s, hU01_s, hU00, hU01, hite00]
        field_simp [hlam_ne]; ring_nf; rw [Complex.I_sq]; linear_combination hnorm_sum
      · rw [hU10_s, hU11_s, hU00, hU01, hite01]
        field_simp [hlam_ne]; ring
      · rw [hU00_s, hU01_s, hU10, hU11, hite10]
        field_simp [hlam_ne]; ring
      · rw [hU10_s, hU11_s, hU10, hU11, hite11]
        field_simp [hlam_ne]; ring_nf; rw [Complex.I_sq]; linear_combination hnorm_sum
    have hU₂' : U₂ᴴ * U₂ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · rw [hU00_s, hU10_s, hU00, hU10, hite00]
        field_simp [hlam_ne]; ring_nf; rw [Complex.I_sq]; linear_combination hnorm_sum
      · rw [hU00_s, hU10_s, hU01, hU11, hite01]
        field_simp [hlam_ne]; ring
      · rw [hU01_s, hU11_s, hU00, hU10, hite10]
        field_simp [hlam_ne]; ring
      · rw [hU01_s, hU11_s, hU01, hU11, hite11]
        field_simp [hlam_ne]; ring_nf; rw [Complex.I_sq]; linear_combination hnorm_sum
    let s : ℂ := star μ / ((Real.sqrt 2 : ℂ) * (c' : ℂ) ^ 2 * δ'C ^ 2)
    have hs_ne : s ≠ 0 := div_ne_zero hμ_star_ne
      (mul_ne_zero (mul_ne_zero hsqrt2_ne (pow_ne_zero 2 hc'C)) (pow_ne_zero 2 hδ'C_ne))
    have haC : (a : ℂ) = (c : ℂ) ^ 2 / (c' : ℂ) := by exact_mod_cast ha_eq
    have hbC : (b : ℂ) = -((c : ℂ) ^ 3) / (c' : ℂ) ^ 2 := by exact_mod_cast hb_eq
    have hd'C : (d' : ℂ) = -(c : ℂ) := by exact_mod_cast hd'
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hE1_00 : blockE hn hJ.1 hadm.isFrame 1 0 0 = s * (Complex.I * (c : ℂ) * δ'C * μ) := by
      rw [blockE_apply, hadm.structD_head0_head0_head1 hJ hg hbc, hbC, hδC_eq, hδ'C_eq]
      dsimp only [s]; field_simp [hsqrt2_ne, hc'C, hδ'C_ne]
      rw [mul_assoc (c : ℂ) (star μ) μ, hμ_star_mul, Complex.ofReal_zero]; ring
    have hE1_01 : blockE hn hJ.1 hadm.isFrame 1 0 1 = s * (μ ^ 2) := by
      rw [blockE_apply, hadm.structD_head1_head0_head1 hJ hg hbc, haC, hbC, hd'C, hδC_eq, hδ'C_eq]
      dsimp only [s]; field_simp [hsqrt2_ne, hc'C, hδ'C_ne]
      rw [show star μ * μ ^ 2 = (μ * star μ) * μ by ring, hμ_sq_re, Complex.ofReal_zero]
      dsimp only [μ]; ring
    have hE1_10 : blockE hn hJ.1 hadm.isFrame 1 1 0 = s * ((c : ℂ) ^ 2 * δ'C ^ 2) := by
      rw [blockE_apply, hadm.structD_head0_head1_head1 hJ hg hbc, haC, hbC, hδC_eq]
      dsimp only [s]; field_simp [hsqrt2_ne, hc'C, hδ'C_ne]
      rw [hconj_μ]; ring
    have hE1_11 : blockE hn hJ.1 hadm.isFrame 1 1 1 = s * (-Complex.I * (c : ℂ) * δ'C * μ) := by
      rw [blockE_apply, hadm.structD_head1_head1_head1 hJ hg hbc, hbC, hd'C, hδC_eq, hδ'C_eq]
      dsimp only [s]; field_simp [hsqrt2_ne, hc'C, hδ'C_ne]
      rw [mul_assoc (c : ℂ) (star μ) μ, hμ_star_mul]; ring
    let q₀ : ℂ := -(Complex.I * (c : ℂ) * δ'C / star μ)
    have hE₀_eq : blockE hn hJ.1 hadm.isFrame 0 = q₀ • blockE hn hJ.1 hadm.isFrame 1 := by
      ext row col
      rw [Matrix.smul_apply, smul_eq_mul]
      rcases hfin2 row with rfl | rfl <;> rcases hfin2 col with rfl | rfl
      · rw [blockE_apply, hadm.structD_head0_head0_head0 hJ hg hbc, haC, hbC, hδC_eq, hE1_00]
        dsimp only [q₀, s]; field_simp [hsqrt2_ne, hc'C, hδ'C_ne, hμ_star_ne]
        dsimp only [μ]; ring_nf; simp only [Complex.I_sq, hI3]; ring
      · rw [blockE_apply, hadm.structD_head1_head0_head0 hJ hg hbc, haC, hbC, hδC_eq, hδ'C_eq,
          hE1_01]
        dsimp only [q₀, s]; field_simp [hsqrt2_ne, hc'C, hδ'C_ne, hμ_star_ne]
        dsimp only [μ]; ring_nf; simp only [Complex.I_sq, hI3]; ring
      · rw [blockE_apply, hadm.structD_head0_head1_head0 hJ hg hbc, hbC, hδ'C_eq, hE1_10]
        dsimp only [q₀, s]; field_simp [hsqrt2_ne, hc'C, hδ'C_ne, hμ_star_ne]
      · rw [blockE_apply, hadm.structD_head1_head1_head0 hJ hg hbc, haC, hbC, hδC_eq, hE1_11]
        dsimp only [q₀, s]; field_simp [hsqrt2_ne, hc'C, hδ'C_ne, hμ_star_ne]
        dsimp only [μ]; ring_nf; simp only [Complex.I_sq, hI3]; ring
    let P : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun row col ↦ if row = 1 ∧ col = 0 then 1 else 0
    have hP00 : P 0 0 = 0 := by simp [P]
    have hP01 : P 0 1 = 0 := by simp [P]
    have hP10 : P 1 0 = 1 := by simp [P]
    have hP11 : P 1 1 = 0 := by simp [P]
    have hU₂E₁ : U₂ * blockE hn hJ.1 hadm.isFrame 1 * U₂ᴴ = (-(lamC ^ 2 * s)) • P := by
      ext row col
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      rw [Matrix.smul_apply, smul_eq_mul]
      rcases hfin2 row with rfl | rfl <;> rcases hfin2 col with rfl | rfl
      · rw [hU00_s, hU01_s, hU00, hU01, hE1_00, hE1_01, hE1_10, hE1_11, hP00, mul_zero]
        field_simp [hlam_ne]; ring_nf; rw [hI3]; ring
      · rw [hU10_s, hU11_s, hU00, hU01, hE1_00, hE1_01, hE1_10, hE1_11, hP01, mul_zero]
        field_simp [hlam_ne]; ring_nf; rw [Complex.I_sq]; ring
      · rw [hU00_s, hU01_s, hU10, hU11, hE1_00, hE1_01, hE1_10, hE1_11, hP10, mul_one]
        field_simp [hlam_ne]
        rw [show -lamC ^ 4 = -(lamC ^ 2) ^ 2 by ring, ← hnorm_sum, Complex.I_sq]; ring
      · rw [hU10_s, hU11_s, hU10, hU11, hE1_00, hE1_01, hE1_10, hE1_11, hP11, mul_zero]
        field_simp [hlam_ne]; ring_nf; rw [hI3]; ring
    have hE'_eq : ∀ γ' : Fin 2,
        (∑ γ : Fin 2, U₂ γ' γ • (U₂ * blockE hn hJ.1 hadm.isFrame γ * U₂ᴴ)) =
          (U₂ γ' 0 * q₀ + U₂ γ' 1) • ((-(lamC ^ 2 * s)) • P) := fun γ' ↦ by
      rw [Fin.sum_univ_two, hE₀_eq, Matrix.mul_smul, Matrix.smul_mul, hU₂E₁,
        smul_smul (U₂ γ' 0) q₀, ← add_smul]
    refine blockDiagHead_contradiction hJ hg hcodim hJ𝔞 hadm hbc hHS hU₂ hU₂' ?_
    dsimp only
    rw [hE'_eq 0, hE'_eq 1]
    have hc0 : U₂ 0 0 * q₀ + U₂ 0 1 = lamC / star μ := by
      rw [hU00, hU01]; dsimp only [q₀]
      field_simp [hlam_ne, hμ_star_ne]
      ring_nf; rw [Complex.I_sq]; linear_combination hnorm_sum
    have hc1 : U₂ 1 0 * q₀ + U₂ 1 1 = 0 := by
      rw [hU10, hU11]; dsimp only [q₀]
      field_simp [hlam_ne, hμ_star_ne]; ring
    rw [hc0, hc1, zero_smul]
    refine ⟨?_, ?_, by simp, by simp⟩
    · simp only [Matrix.smul_apply, smul_eq_mul, hP10, mul_one]
      exact mul_ne_zero (div_ne_zero hlam_ne hμ_star_ne)
        (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hlam_ne) hs_ne))
    · simp only [Matrix.smul_apply, smul_eq_mul, hP11, mul_zero]

end AbelianRankReduction

end

end Papers.arxiv_2410_04791
