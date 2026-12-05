module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BilinearScheme
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Batch
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Integer-Weighted Fast Matrix Multiplication Scheme with Exponent `< 8/3`

To formalize Theorem 2 (`thm:3dringmult`) of Quentin F. Stout (`arXiv:2412.14441`) unconditionally
over an *arbitrary* (possibly noncommutative) ring `R` under standard Lean axioms, we construct an
exact integer-weighted bilinear matrix multiplication scheme
`S : Matrix.BilinearMulScheme (Fin B) (Fin B) (Fin B) A` (`PaperLib.LinearAlgebra.Matrix`)
with `B = β ^ 3`, `2 ∣ β`, `2 ≤ β`, `S.IsExact`, and wave ratio `2 * ⌈8 * A / B^2⌉ < β ^ 2`
(in particular `log_B A < 8 / 3`).

The construction builds directly on the upstream Schönhage rank-10 tensor
`⟨3, 1, 3⟩ ⊕ ⟨1, 4, 1⟩` formalized in `CslibFrontier.Algorithms.MatrixMultiplication.Schonhage`:
1. Extract a `BatchBilinearScheme` for `K = L.choose m` disjoint `(3^(L-m), 4^m, 3^(L-m))`
   products of rank `10^L` from `Schonhage.bilinearProduct_arrays_eq_mul`.
2. Symmetrize via 3 cyclic tensor rotations to obtain `K^3` disjoint square `S × S` products
   (`S = 9^(L-m) * 4^m`) of rank `10^(3*L)`.
3. Apply recursive batching (Schönhage's asymptotic sum inequality) to obtain a single exact
   square `Matrix.BilinearMulScheme` over `ℤ` with exponent `< 8/3`, using only elementary
   binomial-theorem counting (`9^8 > 7^9`, `4^8 > 3^9`).

## Main results

* `Papers.arxiv_2412_14441.exists_sub83_ring_scheme`: unconditional existence of an exact
  integer-weighted `Matrix.BilinearMulScheme (Fin (β ^ 3)) (Fin (β ^ 3)) (Fin (β ^ 3)) A`
  with `2 ≤ β`, `2 ∣ β`, and `2 * ((8 * A + β ^ 6 - 1) / β ^ 6) < β ^ 2`.
-/

public section

namespace Papers.arxiv_2412_14441

open Finset
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-! ### Disjoint-Batch Bilinear Schemes and Brent Equations -/

/-- An integer-weighted rank-`R` bilinear scheme simultaneously computing `K` disjoint
`(p × q) × (q × s)` matrix products over any associative ring, certified by the Brent trilinear
Kronecker-delta equations. -/
private structure BatchBilinearScheme (K p q s R : ℕ) where
  leftW : Fin R → Fin K → Matrix (Fin p) (Fin q) ℤ
  rightW : Fin R → Fin K → Matrix (Fin q) (Fin s) ℤ
  outW : Fin R → Fin K → Matrix (Fin p) (Fin s) ℤ
  brent : ∀ (c₁ c₂ c₃ : Fin K) (i₁ i₃ : Fin p) (j₁ i₂ : Fin q) (j₂ j₃ : Fin s),
    (∑ r : Fin R, outW r c₃ i₃ j₃ * leftW r c₁ i₁ j₁ * rightW r c₂ i₂ j₂) =
      if c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃ then 1 else 0

/-- Trivial 1-by-1 batch scheme for `M` independent scalar products in rank `M`. -/
private def BatchBilinearScheme.scalar (M : ℕ) : BatchBilinearScheme M 1 1 1 M where
  leftW r c _ _ := if r = c then 1 else 0
  rightW r c _ _ := if r = c then 1 else 0
  outW r c _ _ := if r = c then 1 else 0
  brent c₁ c₂ c₃ i₁ i₃ j₁ i₂ j₂ j₃ := by
    fin_cases i₁; fin_cases i₃; fin_cases j₁; fin_cases i₂; fin_cases j₂; fin_cases j₃
    rw [Finset.sum_eq_single c₃]
    · by_cases h1 : c₃ = c₁ <;> by_cases h2 : c₃ = c₂ <;> simp_all [eq_comm]
    · intro r _ hr
      simp [hr]
    · intro h
      exact False.elim (h (Finset.mem_univ c₃))

/-- Cyclic rotation of a batch bilinear scheme from `(p, q, s)` to `(q, s, p)`. -/
private def BatchBilinearScheme.rotate {K p q s R : ℕ}
    (S : BatchBilinearScheme K p q s R) : BatchBilinearScheme K q s p R where
  leftW r c i j := S.rightW r c i j
  rightW r c i j := S.outW r c j i
  outW r c i j := S.leftW r c j i
  brent c₁ c₂ c₃ i₁ i₃ j₁ i₂ j₂ j₃ := by
    have hb := S.brent c₃ c₁ c₂ j₃ j₂ i₃ i₁ j₁ i₂
    have hsum :
        (∑ r : Fin R, S.leftW r c₃ j₃ i₃ * S.rightW r c₁ i₁ j₁ * S.outW r c₂ j₂ i₂) =
        (∑ r : Fin R, S.outW r c₂ j₂ i₂ * S.leftW r c₃ j₃ i₃ * S.rightW r c₁ i₁ j₁) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hsum, hb]
    congr 1
    exact propext
      ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h2, h2.symm.trans h1.symm, h4.symm, h5, h3.symm⟩,
       fun ⟨h1, h2, h3, h4, h5⟩ => ⟨(h1.trans h2).symm, h1, h5.symm, h3.symm, h4⟩⟩

/-- Tensor product of two batch bilinear schemes. -/
private def BatchBilinearScheme.tprod {K₁ p₁ q₁ s₁ R₁ K₂ p₂ q₂ s₂ R₂ : ℕ}
    (S₁ : BatchBilinearScheme K₁ p₁ q₁ s₁ R₁)
    (S₂ : BatchBilinearScheme K₂ p₂ q₂ s₂ R₂) :
    BatchBilinearScheme (K₁ * K₂) (p₁ * p₂) (q₁ * q₂) (s₁ * s₂) (R₁ * R₂) where
  leftW r c i j :=
    let r' := finProdFinEquiv.symm r
    let c' := finProdFinEquiv.symm c
    let i' := finProdFinEquiv.symm i
    let j' := finProdFinEquiv.symm j
    S₁.leftW r'.1 c'.1 i'.1 j'.1 * S₂.leftW r'.2 c'.2 i'.2 j'.2
  rightW r c i j :=
    let r' := finProdFinEquiv.symm r
    let c' := finProdFinEquiv.symm c
    let i' := finProdFinEquiv.symm i
    let j' := finProdFinEquiv.symm j
    S₁.rightW r'.1 c'.1 i'.1 j'.1 * S₂.rightW r'.2 c'.2 i'.2 j'.2
  outW r c i j :=
    let r' := finProdFinEquiv.symm r
    let c' := finProdFinEquiv.symm c
    let i' := finProdFinEquiv.symm i
    let j' := finProdFinEquiv.symm j
    S₁.outW r'.1 c'.1 i'.1 j'.1 * S₂.outW r'.2 c'.2 i'.2 j'.2
  brent c₁ c₂ c₃ i₁ i₃ j₁ i₂ j₂ j₃ := by
    let eR := finProdFinEquiv (m := R₁) (n := R₂)
    rw [← Equiv.sum_comp eR]
    simp only [eR, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    set c₁' := finProdFinEquiv.symm c₁
    set c₂' := finProdFinEquiv.symm c₂
    set c₃' := finProdFinEquiv.symm c₃
    set i₁' := finProdFinEquiv.symm i₁
    set i₃' := finProdFinEquiv.symm i₃
    set j₁' := finProdFinEquiv.symm j₁
    set i₂' := finProdFinEquiv.symm i₂
    set j₂' := finProdFinEquiv.symm j₂
    set j₃' := finProdFinEquiv.symm j₃
    have hfac :
        (∑ r₁ : Fin R₁, ∑ r₂ : Fin R₂,
          (S₁.outW r₁ c₃'.1 i₃'.1 j₃'.1 * S₂.outW r₂ c₃'.2 i₃'.2 j₃'.2) *
          (S₁.leftW r₁ c₁'.1 i₁'.1 j₁'.1 * S₂.leftW r₂ c₁'.2 i₁'.2 j₁'.2) *
          (S₁.rightW r₁ c₂'.1 i₂'.1 j₂'.1 * S₂.rightW r₂ c₂'.2 i₂'.2 j₂'.2)) =
        (∑ r₁ : Fin R₁,
          S₁.outW r₁ c₃'.1 i₃'.1 j₃'.1 * S₁.leftW r₁ c₁'.1 i₁'.1 j₁'.1 *
          S₁.rightW r₁ c₂'.1 i₂'.1 j₂'.1) *
        (∑ r₂ : Fin R₂,
          S₂.outW r₂ c₃'.2 i₃'.2 j₃'.2 * S₂.leftW r₂ c₁'.2 i₁'.2 j₁'.2 *
          S₂.rightW r₂ c₂'.2 i₂'.2 j₂'.2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      ring
    rw [hfac, S₁.brent, S₂.brent]
    have hEq : (c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃) ↔
        (c₁'.1 = c₂'.1 ∧ c₂'.1 = c₃'.1 ∧ i₁'.1 = i₃'.1 ∧ j₁'.1 = i₂'.1 ∧ j₂'.1 = j₃'.1) ∧
        (c₁'.2 = c₂'.2 ∧ c₂'.2 = c₃'.2 ∧ i₁'.2 = i₃'.2 ∧ j₁'.2 = i₂'.2 ∧ j₂'.2 = j₃'.2) := by
      have hc12 : c₁ = c₂ ↔ c₁'.1 = c₂'.1 ∧ c₁'.2 = c₂'.2 := by
        rw [← (finProdFinEquiv.symm).injective.eq_iff, Prod.ext_iff]
      have hc23 : c₂ = c₃ ↔ c₂'.1 = c₃'.1 ∧ c₂'.2 = c₃'.2 := by
        rw [← (finProdFinEquiv.symm).injective.eq_iff, Prod.ext_iff]
      have hi : i₁ = i₃ ↔ i₁'.1 = i₃'.1 ∧ i₁'.2 = i₃'.2 := by
        rw [← (finProdFinEquiv.symm).injective.eq_iff, Prod.ext_iff]
      have hj : j₁ = i₂ ↔ j₁'.1 = i₂'.1 ∧ j₁'.2 = i₂'.2 := by
        rw [← (finProdFinEquiv.symm).injective.eq_iff, Prod.ext_iff]
      have hk : j₂ = j₃ ↔ j₂'.1 = j₃'.1 ∧ j₂'.2 = j₃'.2 := by
        rw [← (finProdFinEquiv.symm).injective.eq_iff, Prod.ext_iff]
      rw [hc12, hc23, hi, hj, hk]
      constructor
      · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩⟩
        exact ⟨⟨a1, b1, c1, d1, e1⟩, ⟨a2, b2, c2, d2, e2⟩⟩
      · rintro ⟨⟨a1, b1, c1, d1, e1⟩, ⟨a2, b2, c2, d2, e2⟩⟩
        exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩⟩
    by_cases h1 : c₁'.1 = c₂'.1 ∧ c₂'.1 = c₃'.1 ∧ i₁'.1 = i₃'.1 ∧ j₁'.1 = i₂'.1 ∧ j₂'.1 = j₃'.1
    · by_cases h2 : c₁'.2 = c₂'.2 ∧ c₂'.2 = c₃'.2 ∧ i₁'.2 = i₃'.2 ∧ j₁'.2 = i₂'.2 ∧ j₂'.2 = j₃'.2
      · have htot : c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃ := hEq.mpr ⟨h1, h2⟩
        simp only [h1, h2, htot, and_self, ite_true, mul_one]
      · have htot : ¬ (c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃) := fun h =>
          h2 (hEq.mp h).2
        simp only [h1, h2, htot, and_self, ite_true, ite_false, mul_zero]
    · have htot : ¬ (c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃) := fun h =>
        h1 (hEq.mp h).1
      simp only [h1, htot, ite_false, zero_mul]

/-- Extract the batch bilinear scheme from `CslibFrontier`'s Schönhage tensor `⟨3,1,3⟩ ⊕ ⟨1,4,1⟩`
at tensor power `L` with `m ≤ L` inner levels: `K L m` disjoint `(N0 L m, D m, N0 L m)` products
in rank `10 ^ L`. -/
private noncomputable def schonhageBatchScheme (L m : ℕ) :
    BatchBilinearScheme (K L m) (N0 L m) (D m) (N0 L m) (10 ^ L) := by
  let eK : Fin (K L m) ≃ {Q : Finset (Fin L) // Q.card = m} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype, card_subsets_eq_K])).symm
  let eN : Fin (N0 L m) ≃ OuterStr L m :=
    (Fintype.equivFinOfCardEq (card_outerStr L m)).symm
  let eD : Fin (D m) ≃ InnerStr m :=
    (Fintype.equivFinOfCardEq (card_innerStr m)).symm
  let eR : Fin (10 ^ L) ≃ Leaf L :=
    (Fintype.equivFinOfCardEq (card_vertex L)).symm
  refine
    { leftW := fun r c i j =>
        ∏ ℓ : Fin L, phi (eR r ℓ) (leftStrOf (eK c).1 (eK c).2 (eN i) (eD j) ℓ)
      rightW := fun r c i j =>
        ∏ ℓ : Fin L, psi (eR r ℓ) (rightStrOf (eK c).1 (eK c).2 (eD i) (eN j) ℓ)
      outW := fun r c i j =>
        ∏ ℓ : Fin L, chi (eR r ℓ) (outStrOf (eK c).1 (eK c).2 (eN i) (eN j) ℓ)
      brent := ?_ }
  intro c₁ c₂ c₃ i₁ i₃ j₁ i₂ j₂ j₃
  set Q₁ := (eK c₁).1
  set hQ₁ := (eK c₁).2
  set Q₂ := (eK c₂).1
  set hQ₂ := (eK c₂).2
  set Q₃ := (eK c₃).1
  set hQ₃ := (eK c₃).2
  set u := leftStrOf Q₁ hQ₁ (eN i₁) (eD j₁)
  set v := rightStrOf Q₂ hQ₂ (eD i₂) (eN j₂)
  set w := outStrOf Q₃ hQ₃ (eN i₃) (eN j₃)
  -- Step 1: Collapse the sum over `Fin (10 ^ L)` to `∏ ℓ, coefficient (u ℓ) (v ℓ) (w ℓ)`.
  have hchi : ∀ τ : Leaf L,
      (∏ ℓ : Fin L, chi (τ ℓ) (w ℓ)) = if Leaf.Contributes τ w then 1 else 0 := by
    intro τ
    by_cases hc : Leaf.Contributes τ w
    · simp only [hc, ite_true]
      refine Finset.prod_eq_one fun ℓ _ => ?_
      simp only [chi_eq_ite, hc ℓ, ite_true]
    · simp only [hc, ite_false]
      have hex : ∃ ℓ : Fin L, ¬ (τ ℓ).Contributes (w ℓ) := by
        by_contra hall
        push Not at hall
        exact hc hall
      obtain ⟨ℓ, hℓ⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp only [chi_eq_ite, hℓ, ite_false])
  have hsum :
      (∑ r : Fin (10 ^ L),
        (∏ ℓ : Fin L, chi (eR r ℓ) (w ℓ)) * (∏ ℓ : Fin L, phi (eR r ℓ) (u ℓ)) *
        (∏ ℓ : Fin L, psi (eR r ℓ) (v ℓ))) =
      ∏ ℓ : Fin L, coefficient (u ℓ) (v ℓ) (w ℓ) := by
    rw [Equiv.sum_comp eR (fun τ : Leaf L =>
      (∏ ℓ : Fin L, chi (τ ℓ) (w ℓ)) * (∏ ℓ : Fin L, phi (τ ℓ) (u ℓ)) *
      (∏ ℓ : Fin L, psi (τ ℓ) (v ℓ)))]
    rw [prod_gamma_eq_sum_contributes u v w, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hchi τ]
    split_ifs <;> ring
  rw [hsum]
  -- Step 2: Evaluate `bilinearProduct_arrays_eq_mul` on basis matrix families.
  let X : Finset (Fin L) → LeftMat L m := fun Q r π =>
    if Q = Q₁ ∧ r = eN i₁ ∧ π = eD j₁ then 1 else 0
  let Y : Finset (Fin L) → RightMat L m := fun Q π c =>
    if Q = Q₂ ∧ π = eD i₂ ∧ c = eN j₂ then 1 else 0
  have haL : ∀ u' : LeftStr L, arrayL m X u' = if u' = u then 1 else 0 := by
    intro u'
    unfold arrayL
    by_cases heq : u' = u
    · subst heq
      have hcard : (innerSetL u).card = m := by rw [innerSetL_leftStrOf, hQ₁]
      simp only [hcard, dite_true, ite_true]
      have h1 : innerSetL u = Q₁ := innerSetL_leftStrOf Q₁ hQ₁ (eN i₁) (eD j₁)
      have h2 : outerPartL u hcard = eN i₁ := outerPartL_leftStrOf Q₁ hQ₁ (eN i₁) (eD j₁) hcard
      have h3 : innerPartL u hcard = eD j₁ := innerPartL_leftStrOf Q₁ hQ₁ (eN i₁) (eD j₁) hcard
      simp [X, h1, h2, h3]
    · simp only [heq, ite_false]
      split_ifs with hcard
      · simp only [X]
        rw [ite_eq_right]
        rintro ⟨h1, h2, h3⟩
        apply heq
        have hrec := leftStr_eq_leftStrOf hcard rfl hcard
        rw [hrec]
        generalize_proofs hp at h2 h3 ⊢
        simp only [h2, h3]
        have hcongr : ∀ {Q Q' : Finset (Fin L)} (h : Q = Q') (hQ : Q.card = m) (hQ' : Q'.card = m),
            leftStrOf Q hQ (eN i₁) (eD j₁) = leftStrOf Q' hQ' (eN i₁) (eD j₁) := by
          intro Q Q' h _ _; subst h; rfl
        exact hcongr h1 hcard hQ₁
      · rfl
  have haR : ∀ v' : RightStr L, arrayR m Y v' = if v' = v then 1 else 0 := by
    intro v'
    unfold arrayR
    by_cases heq : v' = v
    · subst heq
      have hcard : (innerSetR v).card = m := by rw [innerSetR_rightStrOf, hQ₂]
      simp only [hcard, dite_true, ite_true]
      have h1 : innerSetR v = Q₂ := innerSetR_rightStrOf Q₂ hQ₂ (eD i₂) (eN j₂)
      have h2 : innerPartR v hcard = eD i₂ := innerPartR_rightStrOf Q₂ hQ₂ (eD i₂) (eN j₂) hcard
      have h3 : outerPartR v hcard = eN j₂ := outerPartR_rightStrOf Q₂ hQ₂ (eD i₂) (eN j₂) hcard
      simp [Y, h1, h2, h3]
    · simp only [heq, ite_false]
      split_ifs with hcard
      · simp only [Y]
        rw [ite_eq_right]
        rintro ⟨h1, h2, h3⟩
        apply heq
        have hrec := rightStr_eq_rightStrOf hcard rfl hcard
        rw [hrec]
        generalize_proofs hp at h2 h3 ⊢
        simp only [h2, h3]
        have hcongr : ∀ {Q Q' : Finset (Fin L)} (h : Q = Q') (hQ : Q.card = m) (hQ' : Q'.card = m),
            rightStrOf Q hQ (eD i₂) (eN j₂) = rightStrOf Q' hQ' (eD i₂) (eN j₂) := by
          intro Q Q' h _ _; subst h; rfl
        exact hcongr h1 hcard hQ₂
      · rfl
  have hbil := bilinearProduct_arrays_eq_mul X Y Q₃ hQ₃ (eN i₃) (eN j₃)
  rw [tensor_expansion] at hbil
  have hbilL :
      (∑ u' : LeftStr L, ∑ v' : RightStr L,
        (∏ ℓ : Fin L, coefficient (u' ℓ) (v' ℓ) (w ℓ)) * arrayL m X u' * arrayR m Y v') =
      ∏ ℓ : Fin L, coefficient (u ℓ) (v ℓ) (w ℓ) := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single v]
      · simp [haL, haR]
      · intro v' _ hv'; simp [haR, hv']
      · intro hv; exact False.elim (hv (Finset.mem_univ v))
    · intro u' _ hu'
      refine Finset.sum_eq_zero fun v' _ => ?_
      simp [haL, hu']
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  have hbilR : (X Q₃ * Y Q₃) (eN i₃) (eN j₃) =
      if c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃ then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (eD j₁)]
    · simp only [X, Y]
      have hQ13 : Q₃ = Q₁ ↔ c₁ = c₃ := by
        constructor
        · intro h; exact eK.injective (Subtype.ext h.symm)
        · intro h; subst h; rfl
      have hQ23 : Q₃ = Q₂ ↔ c₂ = c₃ := by
        constructor
        · intro h; exact eK.injective (Subtype.ext h.symm)
        · intro h; subst h; rfl
      have hi13 : eN i₃ = eN i₁ ↔ i₁ = i₃ := by rw [eN.injective.eq_iff, eq_comm]
      have hj12 : eD j₁ = eD i₂ ↔ j₁ = i₂ := eD.injective.eq_iff
      have hj23 : eN j₃ = eN j₂ ↔ j₂ = j₃ := by rw [eN.injective.eq_iff, eq_comm]
      by_cases hc12 : c₁ = c₂ <;> by_cases hc23 : c₂ = c₃ <;> by_cases hi : i₁ = i₃ <;>
        by_cases hj : j₁ = i₂ <;> by_cases hk : j₂ = j₃ <;>
        simp [hQ13, hQ23, hi13, hj12, hj23, hc12, hc23, hi, hj, hk] at *
    · intro π _ hπ
      simp [X, hπ]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [← hbilL, hbil, hbilR]

/-- Recursive batch composition: given a `K`-batch `S × S` scheme of rank `R₀` and an inner
`g * R₀`-batch `P × P` scheme of rank `R_tot` with `M ≤ g * K`, produce an `M`-batch
`(S * P) × (S * P)` scheme of rank `R_tot`. -/
private def BatchBilinearScheme.composeBatch {K S R₀ g P R_tot M : ℕ} (hK : 0 < K)
    (hM : M ≤ g * K)
    (base : BatchBilinearScheme K S S S R₀)
    (inner : BatchBilinearScheme (g * R₀) P P P R_tot) :
    BatchBilinearScheme M (S * P) (S * P) (S * P) R_tot where
  leftW ρ c i j :=
    let gIdx : Fin g := ⟨c.val / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
    let kIdx : Fin K := ⟨c.val % K, Nat.mod_lt _ hK⟩
    let i' := finProdFinEquiv.symm i
    let j' := finProdFinEquiv.symm j
    ∑ r : Fin R₀, inner.leftW ρ (finProdFinEquiv (gIdx, r)) i'.2 j'.2 *
      base.leftW r kIdx i'.1 j'.1
  rightW ρ c i j :=
    let gIdx : Fin g := ⟨c.val / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
    let kIdx : Fin K := ⟨c.val % K, Nat.mod_lt _ hK⟩
    let i' := finProdFinEquiv.symm i
    let j' := finProdFinEquiv.symm j
    ∑ r : Fin R₀, inner.rightW ρ (finProdFinEquiv (gIdx, r)) i'.2 j'.2 *
      base.rightW r kIdx i'.1 j'.1
  outW ρ c i j :=
    let gIdx : Fin g := ⟨c.val / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
    let kIdx : Fin K := ⟨c.val % K, Nat.mod_lt _ hK⟩
    let i' := finProdFinEquiv.symm i
    let j' := finProdFinEquiv.symm j
    ∑ r : Fin R₀, inner.outW ρ (finProdFinEquiv (gIdx, r)) i'.2 j'.2 *
      base.outW r kIdx i'.1 j'.1
  brent c₁ c₂ c₃ i₁ i₃ j₁ i₂ j₂ j₃ := by
    let g₁ : Fin g := ⟨c₁.val / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
    let g₂ : Fin g := ⟨c₂.val / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
    let g₃ : Fin g := ⟨c₃.val / K, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
    let k₁ : Fin K := ⟨c₁.val % K, Nat.mod_lt _ hK⟩
    let k₂ : Fin K := ⟨c₂.val % K, Nat.mod_lt _ hK⟩
    let k₃ : Fin K := ⟨c₃.val % K, Nat.mod_lt _ hK⟩
    set i₁' := finProdFinEquiv.symm i₁
    set i₃' := finProdFinEquiv.symm i₃
    set j₁' := finProdFinEquiv.symm j₁
    set i₂' := finProdFinEquiv.symm i₂
    set j₂' := finProdFinEquiv.symm j₂
    set j₃' := finProdFinEquiv.symm j₃
    -- Expand triple product of sums and pull inner Brent sum inside.
    have hexp :
        (∑ ρ : Fin R_tot,
          (∑ r₃ : Fin R₀, inner.outW ρ (finProdFinEquiv (g₃, r₃)) i₃'.2 j₃'.2 *
            base.outW r₃ k₃ i₃'.1 j₃'.1) *
          (∑ r₁ : Fin R₀, inner.leftW ρ (finProdFinEquiv (g₁, r₁)) i₁'.2 j₁'.2 *
            base.leftW r₁ k₁ i₁'.1 j₁'.1) *
          (∑ r₂ : Fin R₀, inner.rightW ρ (finProdFinEquiv (g₂, r₂)) i₂'.2 j₂'.2 *
            base.rightW r₂ k₂ i₂'.1 j₂'.1)) =
        ∑ r₃ : Fin R₀, ∑ r₁ : Fin R₀, ∑ r₂ : Fin R₀,
          (∑ ρ : Fin R_tot,
            inner.outW ρ (finProdFinEquiv (g₃, r₃)) i₃'.2 j₃'.2 *
            inner.leftW ρ (finProdFinEquiv (g₁, r₁)) i₁'.2 j₁'.2 *
            inner.rightW ρ (finProdFinEquiv (g₂, r₂)) i₂'.2 j₂'.2) *
          (base.outW r₃ k₃ i₃'.1 j₃'.1 * base.leftW r₁ k₁ i₁'.1 j₁'.1 *
            base.rightW r₂ k₂ i₂'.1 j₂'.1) := by
      have hstep : ∀ ρ : Fin R_tot,
          (∑ r₃ : Fin R₀, inner.outW ρ (finProdFinEquiv (g₃, r₃)) i₃'.2 j₃'.2 *
            base.outW r₃ k₃ i₃'.1 j₃'.1) *
          (∑ r₁ : Fin R₀, inner.leftW ρ (finProdFinEquiv (g₁, r₁)) i₁'.2 j₁'.2 *
            base.leftW r₁ k₁ i₁'.1 j₁'.1) *
          (∑ r₂ : Fin R₀, inner.rightW ρ (finProdFinEquiv (g₂, r₂)) i₂'.2 j₂'.2 *
            base.rightW r₂ k₂ i₂'.1 j₂'.1) =
          ∑ r₃ : Fin R₀, ∑ r₁ : Fin R₀, ∑ r₂ : Fin R₀,
            (inner.outW ρ (finProdFinEquiv (g₃, r₃)) i₃'.2 j₃'.2 *
             inner.leftW ρ (finProdFinEquiv (g₁, r₁)) i₁'.2 j₁'.2 *
             inner.rightW ρ (finProdFinEquiv (g₂, r₂)) i₂'.2 j₂'.2) *
            (base.outW r₃ k₃ i₃'.1 j₃'.1 * base.leftW r₁ k₁ i₁'.1 j₁'.1 *
             base.rightW r₂ k₂ i₂'.1 j₂'.1) := by
        intro ρ
        have hmid : ∀ a b : ℤ,
            a * (∑ r₁ : Fin R₀, inner.leftW ρ (finProdFinEquiv (g₁, r₁)) i₁'.2 j₁'.2 *
              base.leftW r₁ k₁ i₁'.1 j₁'.1) * b =
            ∑ r₁ : Fin R₀, a * (inner.leftW ρ (finProdFinEquiv (g₁, r₁)) i₁'.2 j₁'.2 *
              base.leftW r₁ k₁ i₁'.1 j₁'.1) * b := by
          intro a b
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₃ _ => ?_
        rw [hmid]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ => by ring
      simp only [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Finset.sum_mul]
    change (∑ ρ : Fin R_tot,
      (∑ r₃ : Fin R₀, inner.outW ρ (finProdFinEquiv (g₃, r₃)) i₃'.2 j₃'.2 *
        base.outW r₃ k₃ i₃'.1 j₃'.1) *
      (∑ r₁ : Fin R₀, inner.leftW ρ (finProdFinEquiv (g₁, r₁)) i₁'.2 j₁'.2 *
        base.leftW r₁ k₁ i₁'.1 j₁'.1) *
      (∑ r₂ : Fin R₀, inner.rightW ρ (finProdFinEquiv (g₂, r₂)) i₂'.2 j₂'.2 *
        base.rightW r₂ k₂ i₂'.1 j₂'.1)) = _
    rw [hexp]
    have hcollapse :
        (∑ r₃ : Fin R₀, ∑ r₁ : Fin R₀, ∑ r₂ : Fin R₀,
          (∑ ρ : Fin R_tot,
            inner.outW ρ (finProdFinEquiv (g₃, r₃)) i₃'.2 j₃'.2 *
            inner.leftW ρ (finProdFinEquiv (g₁, r₁)) i₁'.2 j₁'.2 *
            inner.rightW ρ (finProdFinEquiv (g₂, r₂)) i₂'.2 j₂'.2) *
          (base.outW r₃ k₃ i₃'.1 j₃'.1 * base.leftW r₁ k₁ i₁'.1 j₁'.1 *
            base.rightW r₂ k₂ i₂'.1 j₂'.1)) =
        (if g₁ = g₂ ∧ g₂ = g₃ ∧ i₁'.2 = i₃'.2 ∧ j₁'.2 = i₂'.2 ∧ j₂'.2 = j₃'.2 then 1 else 0) *
        (∑ r : Fin R₀,
          base.outW r k₃ i₃'.1 j₃'.1 * base.leftW r k₁ i₁'.1 j₁'.1 *
            base.rightW r k₂ i₂'.1 j₂'.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₃ _ => ?_
      rw [Finset.sum_eq_single r₃]
      · rw [Finset.sum_eq_single r₃]
        · rw [inner.brent]
          have heq12 : finProdFinEquiv (g₁, r₃) = finProdFinEquiv (g₂, r₃) ↔ g₁ = g₂ := by
            simp only [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, and_true]
          have heq23 : finProdFinEquiv (g₂, r₃) = finProdFinEquiv (g₃, r₃) ↔ g₂ = g₃ := by
            simp only [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, and_true]
          simp only [heq12, heq23]
        · intro r₂ _ hr₂
          rw [inner.brent]
          have hne : finProdFinEquiv (g₂, r₂) ≠ finProdFinEquiv (g₃, r₃) := by
            intro h
            exact hr₂ (congrArg Prod.snd (finProdFinEquiv.injective h))
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ r₃))
      · intro r₁ _ hr₁
        refine Finset.sum_eq_zero fun r₂ _ => ?_
        rw [inner.brent]
        have hne : ¬ (finProdFinEquiv (g₁, r₁) = finProdFinEquiv (g₂, r₂) ∧
            finProdFinEquiv (g₂, r₂) = finProdFinEquiv (g₃, r₃) ∧
            i₁'.2 = i₃'.2 ∧ j₁'.2 = i₂'.2 ∧ j₂'.2 = j₃'.2) := by
          rintro ⟨h1, h2, _, _, _⟩
          exact hr₁ (congrArg Prod.snd (finProdFinEquiv.injective (h1.trans h2)))
        simp only [hne, ite_false, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ r₃))
    rw [hcollapse, base.brent]
    have hdivmod : ∀ (a b : Fin M), a = b ↔ a.val / K = b.val / K ∧ a.val % K = b.val % K := by
      intro a b
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hd, hm⟩
        apply Fin.ext
        rw [← Nat.div_add_mod a.val K, ← Nat.div_add_mod b.val K, hd, hm]
    have hc12 : c₁ = c₂ ↔ g₁ = g₂ ∧ k₁ = k₂ := by
      rw [hdivmod c₁ c₂, Fin.ext_iff, Fin.ext_iff]
    have hc23 : c₂ = c₃ ↔ g₂ = g₃ ∧ k₂ = k₃ := by
      rw [hdivmod c₂ c₃, Fin.ext_iff, Fin.ext_iff]
    have hi : i₁ = i₃ ↔ i₁'.1 = i₃'.1 ∧ i₁'.2 = i₃'.2 := by
      rw [← (finProdFinEquiv.symm).injective.eq_iff, Prod.ext_iff]
    have hj : j₁ = i₂ ↔ j₁'.1 = i₂'.1 ∧ j₁'.2 = i₂'.2 := by
      rw [← (finProdFinEquiv.symm).injective.eq_iff, Prod.ext_iff]
    have hk : j₂ = j₃ ↔ j₂'.1 = j₃'.1 ∧ j₂'.2 = j₃'.2 := by
      rw [← (finProdFinEquiv.symm).injective.eq_iff, Prod.ext_iff]
    have hall :
        (c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃) ↔
        ((g₁ = g₂ ∧ g₂ = g₃ ∧ i₁'.2 = i₃'.2 ∧ j₁'.2 = i₂'.2 ∧ j₂'.2 = j₃'.2) ∧
         (k₁ = k₂ ∧ k₂ = k₃ ∧ i₁'.1 = i₃'.1 ∧ j₁'.1 = i₂'.1 ∧ j₂'.1 = j₃'.1)) := by
      rw [hc12, hc23, hi, hj, hk]
      constructor
      · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩⟩
        exact ⟨⟨a1, b1, c2, d2, e2⟩, ⟨a2, b2, c1, d1, e1⟩⟩
      · rintro ⟨⟨a1, b1, c2, d2, e2⟩, ⟨a2, b2, c1, d1, e1⟩⟩
        exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩⟩
    by_cases h2 : g₁ = g₂ ∧ g₂ = g₃ ∧ i₁'.2 = i₃'.2 ∧ j₁'.2 = i₂'.2 ∧ j₂'.2 = j₃'.2
    · by_cases h1 : k₁ = k₂ ∧ k₂ = k₃ ∧ i₁'.1 = i₃'.1 ∧ j₁'.1 = i₂'.1 ∧ j₂'.1 = j₃'.1
      · have htot : c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃ := hall.mpr ⟨h2, h1⟩
        simp only [h2, h1, htot, and_self, ite_true, mul_one]
      · have htot : ¬ (c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃) := fun h =>
          h1 (hall.mp h).2
        simp only [h2, h1, htot, and_self, ite_true, ite_false, mul_zero]
    · have htot : ¬ (c₁ = c₂ ∧ c₂ = c₃ ∧ i₁ = i₃ ∧ j₁ = i₂ ∧ j₂ = j₃) := fun h =>
        h2 (hall.mp h).1
      simp only [h2, htot, ite_false, zero_mul]

/-- Cast the dimension parameters of a `BatchBilinearScheme` along equalities. -/
private def BatchBilinearScheme.castDims {K p q s R K' p' q' s' R' : ℕ}
    (hK : K = K') (hp : p = p') (hq : q = q') (hs : s = s') (hR : R = R')
    (S : BatchBilinearScheme K p q s R) : BatchBilinearScheme K' p' q' s' R' where
  leftW r c i j := S.leftW (finCongr hR.symm r) (finCongr hK.symm c)
    (finCongr hp.symm i) (finCongr hq.symm j)
  rightW r c i j := S.rightW (finCongr hR.symm r) (finCongr hK.symm c)
    (finCongr hq.symm i) (finCongr hs.symm j)
  outW r c i j := S.outW (finCongr hR.symm r) (finCongr hK.symm c)
    (finCongr hp.symm i) (finCongr hs.symm j)
  brent c₁ c₂ c₃ i₁ i₃ j₁ i₂ j₂ j₃ := by
    have hsum :
        (∑ r : Fin R',
          S.outW (finCongr hR.symm r) (finCongr hK.symm c₃)
            (finCongr hp.symm i₃) (finCongr hs.symm j₃) *
          S.leftW (finCongr hR.symm r) (finCongr hK.symm c₁)
            (finCongr hp.symm i₁) (finCongr hq.symm j₁) *
          S.rightW (finCongr hR.symm r) (finCongr hK.symm c₂)
            (finCongr hq.symm i₂) (finCongr hs.symm j₂)) =
        ∑ r : Fin R,
          S.outW r (finCongr hK.symm c₃) (finCongr hp.symm i₃) (finCongr hs.symm j₃) *
          S.leftW r (finCongr hK.symm c₁) (finCongr hp.symm i₁) (finCongr hq.symm j₁) *
          S.rightW r (finCongr hK.symm c₂) (finCongr hq.symm i₂) (finCongr hs.symm j₂) :=
      Fintype.sum_equiv (finCongr hR.symm) _ _ (fun _ => rfl)
    rw [hsum, S.brent]
    simp only [Equiv.apply_eq_iff_eq]

/-- Rank recurrence for recursive batching of depth `d`: starting from `M` tasks of size `S^d`,
each level batches into `⌈M / K⌉` groups of `K`, producing `⌈M / K⌉ * R₀` tasks of size
`S^(d-1)`. -/
private def batchRank (K R₀ : ℕ) : ℕ → ℕ → ℕ
  | 0, M => M
  | d + 1, M => batchRank K R₀ d (((M + K - 1) / K) * R₀)

/-- Recursive batching builds a `BatchBilinearScheme M (S^d) (S^d) (S^d) (batchRank K R₀ d M)`. -/
private def BatchBilinearScheme.iterBatch {K S R₀ : ℕ} (hK : 0 < K)
    (base : BatchBilinearScheme K S S S R₀) :
    ∀ (d M : ℕ), BatchBilinearScheme M (S ^ d) (S ^ d) (S ^ d) (batchRank K R₀ d M)
  | 0, M => BatchBilinearScheme.scalar M
  | d + 1, M =>
    let g := (M + K - 1) / K
    have hM : M ≤ g * K := by
      have h := Nat.lt_div_mul_add (a := M + K - 1) hK
      dsimp only [g]
      omega
    have hpow : S * S ^ d = S ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]
    (base.composeBatch hK hM (base.iterBatch hK d (g * R₀))).castDims
      rfl hpow hpow hpow rfl

/-- Convert a `1`-batch square `BatchBilinearScheme` to `PaperLib`'s `Matrix.BilinearMulScheme`. -/
private def BatchBilinearScheme.toBilinearMulScheme {B A : ℕ}
    (S : BatchBilinearScheme 1 B B B A) : Matrix.BilinearMulScheme (Fin B) (Fin B) (Fin B) A where
  leftWeight r := S.leftW r 0
  rightWeight r := S.rightW r 0
  outWeight r := S.outW r 0

private theorem BatchBilinearScheme.isExact_toBilinearMulScheme {B A : ℕ}
    (S : BatchBilinearScheme 1 B B B A) : S.toBilinearMulScheme.IsExact := by
  apply Matrix.BilinearMulScheme.isExact_of_satisfiesBrent
  intro i a b c j d
  classical
  have hb := S.brent 0 0 0 a i b c d j
  simpa [BatchBilinearScheme.toBilinearMulScheme, eq_comm] using hb

/-! ### Elementary Parameter Bounds (`9^8 > 7^9`, `4^8 > 3^9`) -/

/-- Elementary quadratic Bernoulli bound: `(1 + ε)^n ≥ 1 + n * ε + n * (n - 1) / 2 * ε^2`. -/
private theorem bernoulli_quad {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ n : ℕ, 1 + (n : ℝ) * ε + ((n : ℝ) * ((n : ℝ) - 1) / 2) * ε ^ 2 ≤ (1 + ε) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_quad hε n
    have h1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * ε ^ 3 := by
      cases n with
      | zero => simp
      | succ k =>
        have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        positivity
    have h2 : (1 + ε) ^ (n + 1) = (1 + ε) * (1 + ε) ^ n := by rw [pow_succ']
    rw [h2]
    have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + ε)
    push_cast
    nlinarith

/-- For any `r > 1` and `C : ℝ`, there exists `n ≥ 1` with `C * (n + 1) < r ^ n`. -/
private theorem exists_mul_succ_lt_pow {r : ℝ} (hr : 1 < r) (C : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ C * ((n : ℝ) + 1) < r ^ n := by
  set ε := r - 1
  have hε : 0 < ε := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max (2 * |C| / ε ^ 2) 0 + 3)
  let n := k + 2
  have hn1 : 1 ≤ n := by omega
  have hC : C ≤ |C| := le_abs_self C
  have hge : 2 * |C| / ε ^ 2 + 3 < (k : ℝ) := lt_of_le_of_lt (by
    have := le_max_left (2 * |C| / ε ^ 2) 0; linarith) hk
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hkey : 2 * |C| < ((k : ℝ) - 3) * ε ^ 2 := by
    have := (div_lt_iff₀ hε2).mp (by linarith : 2 * |C| / ε ^ 2 < (k : ℝ) - 3)
    linarith
  have hbern := bernoulli_quad hε.le n
  have hrEq : 1 + ε = r := by ring
  rw [hrEq] at hbern
  have hkn : (n : ℝ) = (k : ℝ) + 2 := by dsimp [n]; push_cast; ring
  have hkpos : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have habs : 0 ≤ |C| := abs_nonneg C
  refine ⟨n, hn1, ?_⟩
  rw [hkn] at hbern ⊢
  nlinarith

/-- There exist `L` and `m` (`1 ≤ m < L`) such that `10 ^ (9 * L) < (L.choose m) ^ 9 *
9 ^ (8 * (L - m)) * 4 ^ (8 * m)`, yielding a Schönhage batch scheme with exponent `< 8 / 3`. -/
private theorem exists_schonhage_params :
    ∃ L m : ℕ, 1 ≤ m ∧ m < L ∧
      10 ^ (9 * L) < (L.choose m) ^ 9 * 9 ^ (8 * (L - m)) * 4 ^ (8 * m) := by
  set a : ℝ := (9 : ℝ) ^ ((8 : ℝ) / 9)
  set b : ℝ := (4 : ℝ) ^ ((8 : ℝ) / 9)
  have ha7 : 7 < a := by
    have hpow : (7 : ℝ) ^ (9 : ℕ) < (9 : ℝ) ^ (8 : ℕ) := by norm_num
    have h1 : ((7 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) < ((9 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 9) :=
      Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    have hL : ((7 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) = 7 := by
      rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num)]; norm_num
    have hR : ((9 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 9) = a := by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)]; dsimp [a]; norm_num
    linarith
  have hb3 : 3 < b := by
    have hpow : (3 : ℝ) ^ (9 : ℕ) < (4 : ℝ) ^ (8 : ℕ) := by norm_num
    have h1 : ((3 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) < ((4 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 9) :=
      Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    have hL : ((3 : ℝ) ^ (9 : ℕ)) ^ ((1 : ℝ) / 9) = 3 := by
      rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num)]; norm_num
    have hR : ((4 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 9) = b := by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)]; dsimp [b]; norm_num
    linarith
  have hr : 1 < (a + b) / 10 := by linarith
  obtain ⟨L, hL1, hL⟩ := exists_mul_succ_lt_pow hr 1
  rw [one_mul, div_pow, lt_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ L)] at hL
  -- By the binomial theorem, some term `m ∈ range (L + 1)` exceeds `10 ^ L`.
  have hbinom : (a + b) ^ L =
      ∑ m ∈ Finset.range (L + 1), ((L.choose m : ℝ) * b ^ m * a ^ (L - m)) := by
    rw [add_comm a b, add_pow]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hex : ∃ m ∈ Finset.range (L + 1),
      (10 : ℝ) ^ L < (L.choose m : ℝ) * b ^ m * a ^ (L - m) := by
    by_contra hall
    push Not at hall
    have hle : (a + b) ^ L ≤ ((L : ℝ) + 1) * (10 : ℝ) ^ L := by
      rw [hbinom]
      calc
        ∑ m ∈ Finset.range (L + 1), ((L.choose m : ℝ) * b ^ m * a ^ (L - m))
            ≤ ∑ _m ∈ Finset.range (L + 1), (10 : ℝ) ^ L :=
              Finset.sum_le_sum fun m hm => hall m hm
        _ = ((L : ℝ) + 1) * (10 : ℝ) ^ L := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring
    linarith
  obtain ⟨m, hmRange, hm⟩ := hex
  have hmLe : m ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmRange)
  have ha10 : a < 10 := by
    have h1 : a ≤ (9 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simp only [Real.rpow_one] at h1
    linarith
  have hb10 : b < 10 := by
    have h1 : b ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simp only [Real.rpow_one] at h1
    linarith
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero] at hm
    have := pow_lt_pow_left₀ ha10 (by positivity) (by omega : L ≠ 0)
    linarith
  have hmLt : m < L := by
    by_contra hge
    have hmL : m = L := by omega
    subst hmL
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hm
    have := pow_lt_pow_left₀ hb10 (by positivity) (by omega : m ≠ 0)
    linarith
  refine ⟨L, m, hm1, hmLt, ?_⟩
  have hpow9 := pow_lt_pow_left₀ hm (by positivity) (by norm_num : 9 ≠ 0)
  have ha9 : (a ^ (L - m)) ^ (9 : ℕ) = (9 : ℝ) ^ (8 * (L - m)) := by
    rw [← pow_mul, mul_comm, pow_mul]
    have h1 : a ^ (9 : ℕ) = (9 : ℝ) ^ (8 : ℕ) := by
      dsimp [a]
      rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1, ← pow_mul]
  have hb9 : (b ^ m) ^ (9 : ℕ) = (4 : ℝ) ^ (8 * m) := by
    rw [← pow_mul, mul_comm, pow_mul]
    have h1 : b ^ (9 : ℕ) = (4 : ℝ) ^ (8 : ℕ) := by
      dsimp [b]
      rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1, ← pow_mul]
  have hR : ((10 : ℝ) ^ (9 * L)) <
      ((L.choose m : ℝ) ^ 9 * (9 : ℝ) ^ (8 * (L - m)) * (4 : ℝ) ^ (8 * m)) := by
    calc
      (10 : ℝ) ^ (9 * L) = ((10 : ℝ) ^ L) ^ 9 := by rw [← pow_mul, Nat.mul_comm]
      _ < ((L.choose m : ℝ) * b ^ m * a ^ (L - m)) ^ 9 := hpow9
      _ = (L.choose m : ℝ) ^ 9 * (a ^ (L - m)) ^ 9 * (b ^ m) ^ 9 := by ring
      _ = (L.choose m : ℝ) ^ 9 * (9 : ℝ) ^ (8 * (L - m)) * (4 : ℝ) ^ (8 * m) := by rw [ha9, hb9]
  exact_mod_cast hR

/-- Upper bound on the recursive batch rank `batchRank K R₀ d M`. -/
private theorem batchRank_le {K R₀ : ℕ} (hK : 0 < K) (hKR : K < R₀) :
    ∀ (d M : ℕ),
      (batchRank K R₀ d M : ℝ) ≤
        ((M : ℝ) + (K : ℝ) * (R₀ : ℝ) / ((R₀ : ℝ) - (K : ℝ))) *
          ((R₀ : ℝ) / (K : ℝ)) ^ d
  | 0, M => by
    simp only [batchRank, pow_zero, mul_one]
    have hdiff : (0 : ℝ) < (R₀ : ℝ) - (K : ℝ) := by
      have : (K : ℝ) < (R₀ : ℝ) := by exact_mod_cast hKR
      linarith
    have : (0 : ℝ) ≤ (K : ℝ) * (R₀ : ℝ) / ((R₀ : ℝ) - (K : ℝ)) := by positivity
    linarith
  | d + 1, M => by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hKR' : (K : ℝ) < (R₀ : ℝ) := by exact_mod_cast hKR
    have hdiff : (0 : ℝ) < (R₀ : ℝ) - (K : ℝ) := by linarith
    have hceil : (((M + K - 1) / K : ℕ) : ℝ) ≤ (M : ℝ) / (K : ℝ) + 1 := by
      have h1 : ((M + K - 1) / K) * K ≤ M + K - 1 := Nat.div_mul_le_self _ _
      have h2 : (((M + K - 1) / K : ℕ) : ℝ) * (K : ℝ) ≤ (M : ℝ) + (K : ℝ) := by
        have h3 : ((M + K - 1) / K) * K ≤ M + K := h1.trans (Nat.sub_le _ _)
        exact_mod_cast h3
      have := (le_div_iff₀ hK').mpr h2
      have hdiv : ((M : ℝ) + (K : ℝ)) / (K : ℝ) = (M : ℝ) / (K : ℝ) + 1 := by
        field_simp
      linarith
    have hstep : (((((M + K - 1) / K) * R₀ : ℕ) : ℝ)) ≤
        (M : ℝ) * ((R₀ : ℝ) / (K : ℝ)) + (R₀ : ℝ) := by
      push_cast
      calc
        (((M + K - 1) / K : ℕ) : ℝ) * (R₀ : ℝ)
            ≤ ((M : ℝ) / (K : ℝ) + 1) * (R₀ : ℝ) :=
              mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg R₀)
        _ = (M : ℝ) * ((R₀ : ℝ) / (K : ℝ)) + (R₀ : ℝ) := by ring
    have ih := batchRank_le hK hKR d (((M + K - 1) / K) * R₀)
    have hC : (R₀ : ℝ) + (K : ℝ) * (R₀ : ℝ) / ((R₀ : ℝ) - (K : ℝ)) =
        ((K : ℝ) * (R₀ : ℝ) / ((R₀ : ℝ) - (K : ℝ))) * ((R₀ : ℝ) / (K : ℝ)) := by
      field_simp [hK'.ne', hdiff.ne']
      ring
    calc
      (batchRank K R₀ (d + 1) M : ℝ)
          = (batchRank K R₀ d (((M + K - 1) / K) * R₀) : ℝ) := rfl
      _ ≤ ((((M + K - 1) / K) * R₀ : ℕ) + (K : ℝ) * (R₀ : ℝ) / ((R₀ : ℝ) - (K : ℝ))) *
            ((R₀ : ℝ) / (K : ℝ)) ^ d := ih
      _ ≤ ((M : ℝ) * ((R₀ : ℝ) / (K : ℝ)) + (R₀ : ℝ) +
            (K : ℝ) * (R₀ : ℝ) / ((R₀ : ℝ) - (K : ℝ))) * ((R₀ : ℝ) / (K : ℝ)) ^ d := by
          gcongr
      _ = ((M : ℝ) + (K : ℝ) * (R₀ : ℝ) / ((R₀ : ℝ) - (K : ℝ))) *
            ((R₀ : ℝ) / (K : ℝ)) ^ (d + 1) := by
          rw [pow_succ']
          have : (M : ℝ) * ((R₀ : ℝ) / (K : ℝ)) + (R₀ : ℝ) +
              (K : ℝ) * (R₀ : ℝ) / ((R₀ : ℝ) - (K : ℝ)) =
              ((M : ℝ) + (K : ℝ) * (R₀ : ℝ) / ((R₀ : ℝ) - (K : ℝ))) * ((R₀ : ℝ) / (K : ℝ)) := by
            linarith [hC]
          rw [this]
          ring

/-- **Unconditional Sub-`8/3` Exact Ring Matrix Multiplication Scheme**:
there exist an even base `β ≥ 2` (`B = β ^ 3`), a rank `A`, and an exact integer-weighted
bilinear matrix multiplication scheme `S : Matrix.BilinearMulScheme (Fin (β ^ 3)) (Fin (β ^ 3))
(Fin (β ^ 3)) A` satisfying Brent's trilinear equations (`S.SatisfiesBrent`, hence `S.IsExact` over
every associative ring `R` in any universe via `Matrix.BilinearMulScheme.isExact_of_satisfiesBrent`)
such that the sequential wave count `W = ⌈8 * A / β ^ 6⌉ = (8 * A + β ^ 6 - 1) / β ^ 6` satisfies
`2 * W < β ^ 2` (hence `A < B ^ (8 / 3)` with strict geometric contraction ratio `2 * W / β ^ 2 < 1`
for Algorithm B in Theorem 2). -/
theorem exists_sub83_ring_scheme :
    ∃ (β A : ℕ) (S : Matrix.BilinearMulScheme (Fin (β ^ 3)) (Fin (β ^ 3)) (Fin (β ^ 3)) A),
      2 ≤ β ∧ 2 ∣ β ∧ 1 ≤ A ∧ S.SatisfiesBrent ∧
      2 * ((8 * A + β ^ 6 - 1) / β ^ 6) < β ^ 2 := by
  obtain ⟨L, m, hm1, hmLt, hstrict⟩ := exists_schonhage_params
  have hmL : m ≤ L := hmLt.le
  set K₀ := K L m
  set N₀ := N0 L m
  set D₀ := D m
  set K3 := K₀ * (K₀ * K₀)
  set S3 := N₀ * (D₀ * N₀)
  set R3 := 10 ^ L * (10 ^ L * 10 ^ L)
  have hK₀pos : 0 < K₀ := Nat.choose_pos hmL
  have hK3pos : 0 < K3 := Nat.mul_pos hK₀pos (Nat.mul_pos hK₀pos hK₀pos)
  have hS3eq : S3 = 9 ^ (L - m) * 4 ^ m := by
    dsimp [S3, N₀, D₀, N0, D]
    calc
      3 ^ (L - m) * (4 ^ m * 3 ^ (L - m)) = (3 ^ (L - m) * 3 ^ (L - m)) * 4 ^ m := by ring
      _ = (3 * 3) ^ (L - m) * 4 ^ m := by rw [← mul_pow]
      _ = 9 ^ (L - m) * 4 ^ m := by norm_num
  have hS3even : 2 ∣ S3 := by
    rw [hS3eq]
    have h4 : 2 ∣ 4 ^ m := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega))
    exact dvd_mul_of_dvd_right h4 _
  have hS3ge2 : 2 ≤ S3 := by
    rw [hS3eq]
    have h1 : 1 ≤ 9 ^ (L - m) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 4 ≤ 4 ^ m := by
      calc 4 = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    nlinarith
  have hK3eq : K3 = (L.choose m) ^ 3 := by dsimp [K3, K₀, K]; ring
  have hR3eq : R3 = 10 ^ (3 * L) := by dsimp [R3]; rw [← pow_add, ← pow_add]; congr 1; omega
  have hKR3 : K3 < R3 := by
    have hch : L.choose m ≤ 2 ^ L := Nat.choose_le_two_pow L m
    have hchlt : L.choose m < 10 ^ L :=
      lt_of_le_of_lt hch (Nat.pow_lt_pow_left (by norm_num) (by omega))
    rw [hK3eq, hR3eq]
    calc (L.choose m) ^ 3 < (10 ^ L) ^ 3 := Nat.pow_lt_pow_left hchlt (by norm_num)
      _ = 10 ^ (3 * L) := by rw [← pow_mul, Nat.mul_comm]
  -- Cube of the strict inequality: `R3 ^ 3 < K3 ^ 3 * S3 ^ 8`.
  have hratio_nat : R3 ^ 3 < K3 ^ 3 * S3 ^ 8 := by
    rw [hR3eq, hK3eq, hS3eq]
    calc
      (10 ^ (3 * L)) ^ 3 = 10 ^ (9 * L) := by rw [← pow_mul]; congr 1; ring
      _ < (L.choose m) ^ 9 * 9 ^ (8 * (L - m)) * 4 ^ (8 * m) := hstrict
      _ = ((L.choose m) ^ 3) ^ 3 * (9 ^ (L - m) * 4 ^ m) ^ 8 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          ring
  -- Construct the symmetrized square batch scheme of size `S3`, batch `K3`, rank `R3`.
  let base0 := schonhageBatchScheme L m
  let baseSq : BatchBilinearScheme K3 S3 S3 S3 R3 :=
    (base0.tprod (base0.rotate.tprod base0.rotate.rotate)).castDims
      rfl rfl (by dsimp [S3, N₀, D₀]; ring) (by dsimp [S3, N₀, D₀]; ring) rfl
  -- Real contraction ratio `q = (S3 ^ 8) / ((R3 / K3) ^ 3) > 1`.
  have hK3R : (0 : ℝ) < K3 := by exact_mod_cast hK3pos
  have hR3R : (0 : ℝ) < R3 := by
    have : 0 < R3 := lt_trans hK3pos hKR3
    exact_mod_cast this
  have hS3R : (0 : ℝ) < S3 := by exact_mod_cast (by omega : 0 < S3)
  have hR3K3 : (R3 : ℝ) ^ 3 < (K3 : ℝ) ^ 3 * (S3 : ℝ) ^ 8 := by exact_mod_cast hratio_nat
  have hbase_lt : ((R3 : ℝ) / (K3 : ℝ)) ^ 3 < (S3 : ℝ) ^ 8 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    linarith
  set r : ℝ := (S3 : ℝ) ^ 8 / ((R3 : ℝ) / (K3 : ℝ)) ^ 3
  have hr1 : 1 < r := (one_lt_div (by positivity)).mpr hbase_lt
  set C : ℝ := 1 + (K3 : ℝ) * (R3 : ℝ) / ((R3 : ℝ) - (K3 : ℝ))
  have hCpos : 0 < C := by
    have hdiff : (0 : ℝ) < (R3 : ℝ) - (K3 : ℝ) := by
      have : (K3 : ℝ) < (R3 : ℝ) := by exact_mod_cast hKR3
      linarith
    positivity
  -- Pick `t ≥ 1` so that `32 * C < r ^ t`.
  obtain ⟨t, ht1, ht⟩ := exists_mul_succ_lt_pow hr1 (32 * C)
  have h32 : 32 * C < r ^ t := by
    have ht' : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 32 * C)
    linarith
  -- Run recursive batching to depth `d = 3 * t`, giving square size `S3 ^ (3 * t) = (S3 ^ t) ^ 3`.
  set β := S3 ^ t
  set A := batchRank K3 R3 (3 * t) 1
  have hβ2 : 2 ≤ β := by
    calc 2 ≤ S3 := hS3ge2
      _ = S3 ^ 1 := (pow_one S3).symm
      _ ≤ S3 ^ t := Nat.pow_le_pow_right (by omega) ht1
  have hβeven : 2 ∣ β := dvd_trans hS3even (dvd_pow_self S3 (by omega))
  have hpowEq : S3 ^ (3 * t) = β ^ 3 := by
    dsimp [β]
    rw [← pow_mul, Nat.mul_comm]
  let rawBatch := baseSq.iterBatch hK3pos (3 * t) 1
  let rawScheme : Matrix.BilinearMulScheme (Fin (S3 ^ (3 * t))) (Fin (S3 ^ (3 * t)))
      (Fin (S3 ^ (3 * t))) A := rawBatch.toBilinearMulScheme
  let S : Matrix.BilinearMulScheme (Fin (β ^ 3)) (Fin (β ^ 3)) (Fin (β ^ 3)) A :=
    { leftWeight := fun r => (rawScheme.leftWeight r).submatrix (finCongr hpowEq.symm)
        (finCongr hpowEq.symm)
      rightWeight := fun r => (rawScheme.rightWeight r).submatrix (finCongr hpowEq.symm)
        (finCongr hpowEq.symm)
      outWeight := fun r => (rawScheme.outWeight r).submatrix (finCongr hpowEq.symm)
        (finCongr hpowEq.symm) }
  have hSbrent : S.SatisfiesBrent := by
    intro i a b c j d
    have hb := rawBatch.brent 0 0 0 (finCongr hpowEq.symm a) (finCongr hpowEq.symm i)
      (finCongr hpowEq.symm b) (finCongr hpowEq.symm c) (finCongr hpowEq.symm d)
      (finCongr hpowEq.symm j)
    have heq : (i = a ∧ b = c ∧ d = j) ↔
        ((0 : Fin 1) = 0 ∧ (0 : Fin 1) = 0 ∧ finCongr hpowEq.symm a = finCongr hpowEq.symm i ∧
          finCongr hpowEq.symm b = finCongr hpowEq.symm c ∧
          finCongr hpowEq.symm d = finCongr hpowEq.symm j) := by
      simp only [Equiv.apply_eq_iff_eq, true_and]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2, h3⟩,
             fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h2, h3⟩⟩
    have hsum : (∑ l : Fin A, S.outWeight l i j * S.leftWeight l a b * S.rightWeight l c d) =
        ∑ l : Fin A, rawBatch.outW l 0 (finCongr hpowEq.symm i) (finCongr hpowEq.symm j) *
          rawBatch.leftW l 0 (finCongr hpowEq.symm a) (finCongr hpowEq.symm b) *
          rawBatch.rightW l 0 (finCongr hpowEq.symm c) (finCongr hpowEq.symm d) := rfl
    rw [hsum, hb]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (heq.mpr h1))
    · exact False.elim (h1 (heq.mp h2))
    · rfl
  have hSexact : Matrix.BilinearMulScheme.IsExact.{0, 0, 0, 0} S :=
    Matrix.BilinearMulScheme.isExact_of_satisfiesBrent hSbrent
  have hApos : 1 ≤ A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    have hβ3pos : 0 < β ^ 3 := Nat.pow_pos (by omega)
    have hmul := hSexact ℤ 1 1
    have h00 := congrFun (congrFun hmul ⟨0, hβ3pos⟩) ⟨0, hβ3pos⟩
    rw [Matrix.BilinearMulScheme.eval_apply, Matrix.one_mul, Matrix.one_apply_eq] at h00
    have hempty : (∑ l : Fin A, S.outWeight l ⟨0, hβ3pos⟩ ⟨0, hβ3pos⟩ •
        (S.evalLeft (1 : Matrix (Fin (β ^ 3)) (Fin (β ^ 3)) ℤ) l *
         S.evalRight (1 : Matrix (Fin (β ^ 3)) (Fin (β ^ 3)) ℤ) l)) = 0 :=
      Finset.sum_eq_zero fun l _ => Fin.elim0 (hA0 ▸ l)
    rw [hempty] at h00
    exact zero_ne_one h00
  -- Bound `A` using `batchRank_le` and deduce `2 * ((8 * A + β^6 - 1) / β^6) < β^2`.
  have hAle : (A : ℝ) ≤ C * ((R3 : ℝ) / (K3 : ℝ)) ^ (3 * t) := by
    simpa [A, C] using batchRank_le hK3pos hKR3 (3 * t) 1
  have hAstrict : 32 * (A : ℝ) < (β : ℝ) ^ 8 := by
    have hβ8 : (β : ℝ) ^ 8 = ((S3 : ℝ) ^ 8) ^ t := by
      dsimp [β]
      push_cast
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hR3t : ((R3 : ℝ) / (K3 : ℝ)) ^ (3 * t) = (((R3 : ℝ) / (K3 : ℝ)) ^ 3) ^ t := by
      rw [← pow_mul]
    have hrt : 32 * C * (((R3 : ℝ) / (K3 : ℝ)) ^ 3) ^ t < ((S3 : ℝ) ^ 8) ^ t := by
      have hpos : (0 : ℝ) < (((R3 : ℝ) / (K3 : ℝ)) ^ 3) ^ t := by positivity
      have := (lt_div_iff₀ hpos).mp (by simpa [r, div_pow] using h32)
      linarith
    rw [hβ8]
    calc
      32 * (A : ℝ) ≤ 32 * (C * ((R3 : ℝ) / (K3 : ℝ)) ^ (3 * t)) := by linarith
      _ = 32 * C * (((R3 : ℝ) / (K3 : ℝ)) ^ 3) ^ t := by rw [hR3t]; ring
      _ < ((S3 : ℝ) ^ 8) ^ t := hrt
  have hAstrictNat : 32 * A < β ^ 8 := by exact_mod_cast hAstrict
  have hwave : 2 * ((8 * A + β ^ 6 - 1) / β ^ 6) < β ^ 2 := by
    have hβ6pos : 0 < β ^ 6 := by positivity
    have hβ2ge4 : 4 ≤ β ^ 2 := by nlinarith
    -- It suffices to show `(8 * A + β^6 - 1) / β^6 < β^2 / 2`, or directly:
    -- `2 * q ≤ β^2 - 1` whenever `8 * A + β^6 - 1 < (β^2 / 2) * β^6`.
    have hq : (8 * A + β ^ 6 - 1) / β ^ 6 < β ^ 2 / 2 := by
      rw [Nat.div_lt_iff_lt_mul hβ6pos]
      have hdiv2 : β ^ 2 = 2 * (β ^ 2 / 2) := by
        obtain ⟨k, hk⟩ := hβeven
        rw [hk]
        have : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      have hmul : (β ^ 2 / 2) * β ^ 6 * 2 = β ^ 8 := by
        calc
          (β ^ 2 / 2) * β ^ 6 * 2 = (2 * (β ^ 2 / 2)) * β ^ 6 := by ring
          _ = β ^ 2 * β ^ 6 := by rw [← hdiv2]
          _ = β ^ 8 := by ring
      have hβ8ge : 4 * β ^ 6 ≤ β ^ 8 := by
        calc 4 * β ^ 6 ≤ β ^ 2 * β ^ 6 := Nat.mul_le_mul_right _ hβ2ge4
          _ = β ^ 8 := by ring
      omega
    omega
  exact ⟨β, A, S, hβ2, hβeven, hApos, hSbrent, hwave⟩

end Papers.arxiv_2412_14441
