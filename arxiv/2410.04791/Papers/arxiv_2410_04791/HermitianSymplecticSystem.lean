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

public import Papers.arxiv_2410_04791.BracketConstants

import Mathlib.Tactic.LinearCombination

/-!
# Block Hermitian-Symplectic Equations under Admissible Frames

Block decomposition of the Hermitian-symplectic matrix system under an admissible
frame of a Hermitian Lie algebra containing a codimension-$2$ abelian ideal $\mathfrak{a}$ with
$J\mathfrak{a} \neq \mathfrak{a}$, formalizing Lemma 4 (`\label{lemma3}`, equations
`\label{L1}`–`\label{L6}`) of Kexiang Cao and Fangyang Zheng,
*"Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals"*
(`arXiv:2410.04791v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_04791.IsAdmissibleFrame.chernTorsion_tail_eq_zero`: vanishing of the tail
  Chern torsion components $T^s_{ab} = 0$ ($s \ge 3$) for a Hermitian-symplectic metric.
- `Papers.arxiv_2410_04791.IsAdmissibleFrame.structC_tail_head0_head1_eq_zero`: vanishing of
  $C^s_{12} = 0$ ($s \ge 3$) for a Hermitian-symplectic metric.
- `Papers.arxiv_2410_04791.IsAdmissibleFrame.exists_skewBlock_of_isHermitianSymplectic`:
  Lemma 4, yielding `p : ℂ`, `u : Fin 2 → Fin (n - 2) → ℂ`, and a skew-symmetric
  `(n - 2) × (n - 2)` matrix `S` satisfying equations–.

## Source correspondence

In `main.tex` (`arXiv:2410.04791v1`, Section 4, lines 384–403):
- `\label{lemma3}` and `\label{L1}`–`\label{L6}`:
  `IsAdmissibleFrame.exists_skewBlock_of_isHermitianSymplectic` (generalized by dropping the unused
  unimodularity hypothesis from the statement of Lemma 4).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix TensorProduct

namespace Papers.arxiv_2410_04791

section HermitianSymplecticBlockSystem

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

namespace IsAdmissibleFrame

variable {n : ℕ} {J : Module.End ℝ L} {g : LinearMap.BilinForm ℝ L} {𝔞 : LieIdeal ℝ L}
  {hn : 2 ≤ n} {e : Fin n → ℂ ⊗[ℝ] L} {x y : L}

/-- Under an admissible frame of a Hermitian-symplectic Lie algebra with codimension-$2$ abelian
ideal $\mathfrak{a}$ ($J\mathfrak{a} \neq \mathfrak{a}$), every tail component $T^s_{ab}$
($s \ge 3$) of the Chern torsion vanishes. -/
theorem chernTorsion_tail_eq_zero [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    (hHS : IsHermitianSymplecticMetric J g) (s : Fin (n - 2)) (a b : Fin n) :
    chernTorsion hJ.1 hadm.isFrame (tailIdx hn s) a b = 0 := by
  obtain ⟨S_full, _, _, hHS2⟩ :=
    (isHermitianSymplecticMetric_iff_exists_skewMatrix hJ hg hadm.isUnitaryFrame).mp hHS
  have h0 := hHS2 a (tailIdx hn s) b
  have hsum : ∑ r : Fin n,
      (S_full r b * star (structD hJ.1 hadm.isFrame a r (tailIdx hn s)) -
        S_full r a * star (structD hJ.1 hadm.isFrame b r (tailIdx hn s))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 a r s,
        hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 b r s, star_zero, mul_zero, mul_zero, sub_self]
  rw [hsum] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

/-- Under an admissible frame of a Hermitian-symplectic Lie algebra, the tail structure constants
$C^s_{12}$ ($s \ge 3$) vanish. -/
theorem structC_tail_head0_head1_eq_zero [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    (hHS : IsHermitianSymplecticMetric J g) (s : Fin (n - 2)) :
    structC hJ.1 hadm.isFrame (tailIdx hn s) (headIdx hn 0) (headIdx hn 1) = 0 := by
  have hT := hadm.chernTorsion_tail_eq_zero hJ hg hcodim hJ𝔞 hHS s (headIdx hn 0) (headIdx hn 1)
  rw [chernTorsion_def, hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 s 0 1,
    hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 s 1 0] at hT
  linear_combination -hT

/-- **Lemma 4** (`\label{lemma3}`, `\label{L1}`–`\label{L6}`): under an admissible frame `e` of a
Hermitian-symplectic Lie algebra with codimension-$2$ abelian ideal $\mathfrak{a}$ and
$J\mathfrak{a} \neq \mathfrak{a}$, there exist a scalar $p \in \mathbb{C}$, two vectors
$u_0, u_1 \in \mathbb{C}^{n-2}$, and a skew-symmetric $(n-2)\times(n-2)$ matrix $S$ satisfying
the six block equations–. -/
theorem exists_skewBlock_of_isHermitianSymplectic [FiniteDimensional ℝ L]
    (hJ : LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ L) J)
    (hg : IsHermitianMetric J g) [IsLieAbelian 𝔞]
    (hcodim : Module.finrank ℝ (L ⧸ 𝔞) = 2)
    (hJ𝔞 : Submodule.map J 𝔞.toSubmodule ≠ 𝔞.toSubmodule)
    (hadm : IsAdmissibleFrame J g 𝔞 hn e x y)
    (hHS : IsHermitianSymplecticMetric J g) :
    ∃ (p : ℂ) (u : Fin 2 → Fin (n - 2) → ℂ) (S : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ),
      Sᵀ = -S ∧
      (blockY hn hJ.1 hadm.isFrame 0 - (blockY hn hJ.1 hadm.isFrame 0)ᴴ = 0 ∧
        blockY hn hJ.1 hadm.isFrame 1 - (blockY hn hJ.1 hadm.isFrame 1)ᴴ +
          (2 * paramT J g x y) • (blockY hn hJ.1 hadm.isFrame 0)ᴴ = 0) ∧
      (colV hn hJ.1 hadm.isFrame 0 1 - colV hn hJ.1 hadm.isFrame 1 0 -
        (2 * paramT J g x y) • colV hn hJ.1 hadm.isFrame 0 0 = 0) ∧
      (∀ α : Fin 2,
        (blockY hn hJ.1 hadm.isFrame α)ᴴ * S +
          S * (blockY hn hJ.1 hadm.isFrame α).map star = 0) ∧
      (∀ α β : Fin 2,
        (∑ γ : Fin 2, star (blockE hn hJ.1 hadm.isFrame α γ β) • u γ) +
          S *ᵥ star (colV hn hJ.1 hadm.isFrame α β) +
          (blockY hn hJ.1 hadm.isFrame α)ᴴ *ᵥ u β =
          Complex.I • colV hn hJ.1 hadm.isFrame β α) ∧
      (∀ α : Fin 2,
        -p * star (Matrix.trace (blockE hn hJ.1 hadm.isFrame α)) +
          dotProduct (u 1) (star (colV hn hJ.1 hadm.isFrame α 0)) -
          dotProduct (u 0) (star (colV hn hJ.1 hadm.isFrame α 1)) =
          -Complex.I * chernTorsion hJ.1 hadm.isFrame
            (headIdx hn α) (headIdx hn 0) (headIdx hn 1)) ∧
      (structC hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) • u 0 +
        structC hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 0) (headIdx hn 1) • u 1 -
        ((blockY hn hJ.1 hadm.isFrame 1)ᴴ -
          (2 * paramT J g x y) • (blockY hn hJ.1 hadm.isFrame 0)ᴴ) *ᵥ u 0 +
        (blockY hn hJ.1 hadm.isFrame 0)ᴴ *ᵥ u 1 = 0) := by
  obtain ⟨S_full, hS_full_skew, hHS1, hHS2⟩ :=
    (isHermitianSymplecticMetric_iff_exists_skewMatrix hJ hg hadm.isUnitaryFrame).mp hHS
  have hskew : ∀ a b : Fin n, S_full a b = -S_full b a := fun a b ↦ by
    have h := congrFun (congrFun hS_full_skew b) a
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ a : Fin n, S_full a a = 0 := fun a ↦ by
    have h := hskew a a
    linear_combination (2 : ℂ)⁻¹ * h
  let p : ℂ := S_full (headIdx hn 1) (headIdx hn 0)
  let u : Fin 2 → Fin (n - 2) → ℂ := fun α r ↦ S_full (tailIdx hn r) (headIdx hn α)
  let S : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ :=
    Matrix.of fun r s ↦ S_full (tailIdx hn r) (tailIdx hn s)
  have hS_skew : Sᵀ = -S := by
    ext r s; exact hskew (tailIdx hn s) (tailIdx hn r)
  -- (L1): Hermitian symmetry of Y₁ and Y₂ - Y₂* + 2 t Y₁* = 0.
  have hL1_0 : blockY hn hJ.1 hadm.isFrame 0 - (blockY hn hJ.1 hadm.isFrame 0)ᴴ = 0 := by
    ext r s
    have hT := hadm.chernTorsion_tail_eq_zero hJ hg hcodim hJ𝔞 hHS s (tailIdx hn r) (headIdx hn 0)
    rw [chernTorsion_def, structC_skew, hadm.structC_head0_tail hJ.1 hg,
      hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 (tailIdx hn s) (headIdx hn 0) r] at hT
    simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.conjTranspose_apply, blockY_apply]
    linear_combination -hT
  have hL1_1 : blockY hn hJ.1 hadm.isFrame 1 - (blockY hn hJ.1 hadm.isFrame 1)ᴴ +
      (2 * paramT J g x y) • (blockY hn hJ.1 hadm.isFrame 0)ᴴ = 0 := by
    ext r s
    have hT := hadm.chernTorsion_tail_eq_zero hJ hg hcodim hJ𝔞 hHS s (tailIdx hn r) (headIdx hn 1)
    rw [chernTorsion_def, structC_skew, hadm.structC_head1_tail hJ.1 hg,
      hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 (tailIdx hn s) (headIdx hn 1) r] at hT
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, blockY_apply]
    linear_combination -hT
  -- (L2): v²₁ - v¹₂ - 2 t v¹₁ = 0.
  have hL2 : colV hn hJ.1 hadm.isFrame 0 1 - colV hn hJ.1 hadm.isFrame 1 0 -
      (2 * paramT J g x y) • colV hn hJ.1 hadm.isFrame 0 0 = 0 := by
    ext s
    have hC := hadm.structC_tail_head0_head1_eq_zero hJ hg hcodim hJ𝔞 hHS s
    rw [hadm.structC_head0_head1 hJ hg] at hC
    have hstar := congrArg star hC
    simp only [star_zero, star_add, star_sub, star_mul', star_ofNat, star_star,
      star_paramT] at hstar
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, colV_apply]
    linear_combination hstar
  -- (L3): Y_α* S + S \bar{Y}_α = 0.
  have hL3 : ∀ α : Fin 2,
      (blockY hn hJ.1 hadm.isFrame α)ᴴ * S +
        S * (blockY hn hJ.1 hadm.isFrame α).map star = 0 := fun α ↦ by
    ext a b
    have h2 := hHS2 (tailIdx hn a) (headIdx hn α) (tailIdx hn b)
    have hT : chernTorsion hJ.1 hadm.isFrame (headIdx hn α) (tailIdx hn a) (tailIdx hn b) = 0 := by
      rw [chernTorsion_def, hadm.structC_tail_tail_eq_zero hJ.1,
        hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 (headIdx hn α) (tailIdx hn a) b,
        hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 (headIdx hn α) (tailIdx hn b) a]
      ring
    rw [hT, mul_zero, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn] at h2
    have hhead : ∑ γ : Fin 2,
        (S_full (headIdx hn γ) (tailIdx hn b) *
            star (structD hJ.1 hadm.isFrame (tailIdx hn a) (headIdx hn γ) (headIdx hn α)) -
          S_full (headIdx hn γ) (tailIdx hn a) *
            star (structD hJ.1 hadm.isFrame (tailIdx hn b) (headIdx hn γ) (headIdx hn α))) = 0 :=
      Finset.sum_eq_zero fun γ _ ↦ by
        rw [hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 a γ α,
          hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 b γ α, star_zero, mul_zero,
          mul_zero, sub_self]
    rw [hhead, zero_add] at h2
    change (∑ c : Fin (n - 2),
        (blockY hn hJ.1 hadm.isFrame α)ᴴ a c * S_full (tailIdx hn c) (tailIdx hn b)) +
      (∑ c : Fin (n - 2),
        S_full (tailIdx hn a) (tailIdx hn c) *
          star (blockY hn hJ.1 hadm.isFrame α c b)) = 0
    simp only [Matrix.conjTranspose_apply, blockY_apply]
    rw [← Finset.sum_add_distrib, ← h2]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hskew (tailIdx hn c) (tailIdx hn a)]; ring
  -- (L4): ∑_γ conj(D^β_{γ α}) u_γ + S conj(v^β_α) + Y_α* u_β = i v^α_β.
  have hL4 : ∀ α β : Fin 2,
      (∑ γ : Fin 2, star (blockE hn hJ.1 hadm.isFrame α γ β) • u γ) +
        S *ᵥ star (colV hn hJ.1 hadm.isFrame α β) +
        (blockY hn hJ.1 hadm.isFrame α)ᴴ *ᵥ u β =
        Complex.I • colV hn hJ.1 hadm.isFrame β α := fun α β ↦ by
    ext a
    have h2 := hHS2 (tailIdx hn a) (headIdx hn α) (headIdx hn β)
    have hT : chernTorsion hJ.1 hadm.isFrame (headIdx hn α) (tailIdx hn a) (headIdx hn β) =
        -colV hn hJ.1 hadm.isFrame β α a := by
      rw [chernTorsion_def, structC_skew, hadm.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞 α β a,
        hadm.structD_tail_eq_zero hJ hcodim hJ𝔞 (headIdx hn α) (headIdx hn β) a, colV_apply]
      ring
    rw [hT, sum_fin_eq_sum_headIdx_add_sum_tailIdx hn] at h2
    have hhead : ∑ γ : Fin 2,
        (S_full (headIdx hn γ) (headIdx hn β) *
            star (structD hJ.1 hadm.isFrame (tailIdx hn a) (headIdx hn γ) (headIdx hn α)) -
          S_full (headIdx hn γ) (tailIdx hn a) *
            star (structD hJ.1 hadm.isFrame (headIdx hn β) (headIdx hn γ) (headIdx hn α))) =
        ∑ γ : Fin 2, star (blockE hn hJ.1 hadm.isFrame α γ β) * u γ a :=
      Finset.sum_congr rfl fun γ _ ↦ by
        rw [hadm.structD_tail_head_head_eq_zero hJ hcodim hJ𝔞 a γ α, star_zero, mul_zero,
          zero_sub, hskew (headIdx hn γ) (tailIdx hn a), blockE_apply]
        dsimp only [u]; ring
    have htail : ∑ c : Fin (n - 2),
        (S_full (tailIdx hn c) (headIdx hn β) *
            star (structD hJ.1 hadm.isFrame (tailIdx hn a) (tailIdx hn c) (headIdx hn α)) -
          S_full (tailIdx hn c) (tailIdx hn a) *
            star (structD hJ.1 hadm.isFrame (headIdx hn β) (tailIdx hn c) (headIdx hn α))) =
        (S *ᵥ star (colV hn hJ.1 hadm.isFrame α β)) a +
          ((blockY hn hJ.1 hadm.isFrame α)ᴴ *ᵥ u β) a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
        blockY_apply, colV_apply, S, u, Matrix.of_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hskew (tailIdx hn c) (tailIdx hn a)]; ring
    rw [hhead, htail] at h2
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h2
  -- (L5): -p conj(tr E_α) + ⟨u₂, conj(v¹_α)⟩ - ⟨u₁, conj(v²_α)⟩ = -i T^α_{12}.
  have hL5 : ∀ α : Fin 2,
      -p * star (Matrix.trace (blockE hn hJ.1 hadm.isFrame α)) +
        dotProduct (u 1) (star (colV hn hJ.1 hadm.isFrame α 0)) -
        dotProduct (u 0) (star (colV hn hJ.1 hadm.isFrame α 1)) =
        -Complex.I * chernTorsion hJ.1 hadm.isFrame
          (headIdx hn α) (headIdx hn 0) (headIdx hn 1) := fun α ↦ by
    have h2 := hHS2 (headIdx hn 0) (headIdx hn α) (headIdx hn 1)
    rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn, Fin.sum_univ_two] at h2
    have h01 : S_full (headIdx hn 0) (headIdx hn 1) = -p := hskew (headIdx hn 0) (headIdx hn 1)
    rw [hdiag (headIdx hn 0), hdiag (headIdx hn 1), h01] at h2
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, star_add, blockE_apply,
      dotProduct, Pi.star_apply, colV_apply, u]
    simp only [Finset.sum_sub_distrib] at h2
    linear_combination h2
  -- (L6): C¹_{12} u₁ + C²_{12} u₂ - (Y₂* - 2 t Y₁*) u₁ + Y₁* u₂ = 0.
  have hL6 :
      structC hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) • u 0 +
        structC hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 0) (headIdx hn 1) • u 1 -
        ((blockY hn hJ.1 hadm.isFrame 1)ᴴ -
          (2 * paramT J g x y) • (blockY hn hJ.1 hadm.isFrame 0)ᴴ) *ᵥ u 0 +
        (blockY hn hJ.1 hadm.isFrame 0)ᴴ *ᵥ u 1 = 0 := by
    ext a
    have h1 := hHS1 (tailIdx hn a) (headIdx hn 0) (headIdx hn 1)
    rw [sum_fin_eq_sum_headIdx_add_sum_tailIdx hn, Fin.sum_univ_two] at h1
    have hhead :
        (S_full (headIdx hn 0) (tailIdx hn a) *
            structC hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) +
          S_full (headIdx hn 0) (headIdx hn 0) *
            structC hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 1) (tailIdx hn a) +
          S_full (headIdx hn 0) (headIdx hn 1) *
            structC hJ.1 hadm.isFrame (headIdx hn 0) (tailIdx hn a) (headIdx hn 0)) +
        (S_full (headIdx hn 1) (tailIdx hn a) *
            structC hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 0) (headIdx hn 1) +
          S_full (headIdx hn 1) (headIdx hn 0) *
            structC hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 1) (tailIdx hn a) +
          S_full (headIdx hn 1) (headIdx hn 1) *
            structC hJ.1 hadm.isFrame (headIdx hn 1) (tailIdx hn a) (headIdx hn 0)) =
        -(structC hJ.1 hadm.isFrame (headIdx hn 0) (headIdx hn 0) (headIdx hn 1) * u 0 a +
          structC hJ.1 hadm.isFrame (headIdx hn 1) (headIdx hn 0) (headIdx hn 1) * u 1 a) := by
      have h00a : structC hJ.1 hadm.isFrame (headIdx hn 0) (tailIdx hn a) (headIdx hn 0) = 0 := by
        rw [structC_skew, hadm.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞 0 0 a, neg_zero]
      rw [hdiag (headIdx hn 0), hdiag (headIdx hn 1), h00a,
        hadm.structC_head_head_tail_eq_zero hJ hcodim hJ𝔞 1 1 a,
        hskew (headIdx hn 0) (tailIdx hn a), hskew (headIdx hn 1) (tailIdx hn a)]
      dsimp only [u]; ring
    have htail :
        ∑ c : Fin (n - 2),
          (S_full (tailIdx hn c) (tailIdx hn a) *
              structC hJ.1 hadm.isFrame (tailIdx hn c) (headIdx hn 0) (headIdx hn 1) +
            S_full (tailIdx hn c) (headIdx hn 0) *
              structC hJ.1 hadm.isFrame (tailIdx hn c) (headIdx hn 1) (tailIdx hn a) +
            S_full (tailIdx hn c) (headIdx hn 1) *
              structC hJ.1 hadm.isFrame (tailIdx hn c) (tailIdx hn a) (headIdx hn 0)) =
        (((blockY hn hJ.1 hadm.isFrame 1)ᴴ -
            (2 * paramT J g x y) • (blockY hn hJ.1 hadm.isFrame 0)ᴴ) *ᵥ u 0) a -
          ((blockY hn hJ.1 hadm.isFrame 0)ᴴ *ᵥ u 1) a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.conjTranspose_apply, smul_eq_mul, blockY_apply, u]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hca0 : structC hJ.1 hadm.isFrame (tailIdx hn c) (tailIdx hn a) (headIdx hn 0) =
          -star (structD hJ.1 hadm.isFrame (tailIdx hn a) (tailIdx hn c) (headIdx hn 0)) := by
        rw [structC_skew, hadm.structC_head0_tail hJ.1 hg]
      rw [hadm.structC_tail_head0_head1_eq_zero hJ hg hcodim hJ𝔞 hHS c,
        hadm.structC_head1_tail hJ.1 hg, hca0]
      ring
    rw [hhead, htail] at h1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    linear_combination -h1
  exact ⟨p, u, S, hS_skew, ⟨hL1_0, hL1_1⟩, hL2, hL3, hL4, hL5, hL6⟩

end IsAdmissibleFrame

end HermitianSymplecticBlockSystem

end Papers.arxiv_2410_04791

end
