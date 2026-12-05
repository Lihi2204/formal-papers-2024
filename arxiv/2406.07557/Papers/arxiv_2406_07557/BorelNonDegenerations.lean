module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.MatrixBridge
public import Papers.arxiv_2406_07557.Models
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Borel-Invariant Non-Degeneration Obstructions for Five-Dimensional Heisenberg Algebras

This module formalizes the lower-triangular Borel-invariant Zariski-closed subsets $\mathcal{R}$
and Grunewald–O'Halloran non-degeneration arguments from Theorem 4 of Ivan Kaygorodov and Yury
Volkov, *Degenerations of noncommutative Heisenberg algebras*, Communications in Algebra (2023)
(`arXiv:2406.07557v1`). Every theorem is proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_07557.pencilPairSet`,
  `Papers.arxiv_2406_07557.isZariskiClosed_pencilPairSet`,
  `Papers.arxiv_2406_07557.lowerBorelStable_pencilPairSet`,
  `Papers.arxiv_2406_07557.eq_pair_of_congruenceDegeneratesTo_of_pencilPair`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_matH13_of_pencilPair`: parameterized
  Borel-stable family unifying the $\mathfrak{H}_{08}$, $\mathfrak{H}_{09}^\lambda$,
  $\mathfrak{H}_{11}$, generic $\mathfrak{H}_{13}^{\lambda;\mu}$, $\mathfrak{H}_{14}^\lambda$,
  and $\mathfrak{H}_{15}$ non-degenerations.
* `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_h08_h13_neg_one`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_h08_h13_diag`,
  `Papers.arxiv_2406_07557.eq_of_congruenceDegeneratesTo_h09_h13`,
  `Papers.arxiv_2406_07557.eq_one_of_congruenceDegeneratesTo_h11_h13`,
  `Papers.arxiv_2406_07557.not_congruenceDegeneratesTo_h13_generic_h13`,
  `Papers.arxiv_2406_07557.eq_of_congruenceDegeneratesTo_h14_h13`,
  `Papers.arxiv_2406_07557.eq_zero_of_congruenceDegeneratesTo_h15_h13`: Borel primary
  non-degeneration rows and rank-$4$ pencil exclusions.
* `Papers.arxiv_2406_07557.erratum_nd4_printed_basis_fails`: compiling counterexample and
  corrected basis witnessing the typo in the printed basis for $\mathfrak{H}_{11} \not\to
  \mathfrak{H}_{13}^{\lambda;-1}, \mathfrak{H}_{13}^{\lambda;\lambda\neq 1}$.
* `Papers.arxiv_2406_07557.nd3Set`,
  `Papers.arxiv_2406_07557.isZariskiClosed_nd3Set`,
  `Papers.arxiv_2406_07557.lowerBorelStable_nd3Set`,
  `Papers.arxiv_2406_07557.h07BorelSet`,
  `Papers.arxiv_2406_07557.isZariskiClosed_h07BorelSet`,
  `Papers.arxiv_2406_07557.lowerBorelStable_h07BorelSet`: Borel-stable Zariski-closed sets
  used for $\mathfrak{H}_{09}^1$ (**ND3**) and $\mathfrak{H}_{07}$ block non-degenerations.

## Source correspondence

* `main.tex`, lines 910–943, 957–965, 970–986 (Borel rows in
  the proof of Theorem 4) and lines 517–633 (Figure 1 non-edges).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Local Matrix, Permutation, and Zariski-Closed Kernel Utilities -/

section Helpers

private lemma isZariskiClosed_linearMap_ker {K : Type*} [Field K] {n : ℕ} {τ : Type*}
    (u : AlgStruct K n →ₗ[K] (τ → K)) :
    IsZariskiClosed (LinearMap.ker u : Set (AlgStruct K n)) :=
  isZariskiClosed_iff_exists_ideal.mpr
    (MvPolynomial.zariskiClosure_isClosed_iff.mp (MvPolynomial.zariskiClosure_isClosed_ker u))

private lemma isZariskiClosed_inter {K : Type*} [Field K] {n : ℕ}
    {S₁ S₂ : Set (AlgStruct K n)} (h₁ : IsZariskiClosed S₁) (h₂ : IsZariskiClosed S₂) :
    IsZariskiClosed (S₁ ∩ S₂) := by
  rw [← Set.sInter_pair]
  exact isZariskiClosed_sInter fun S hS ↦ by rcases hS with rfl | rfl <;> assumption

private lemma isZariskiClosed_coord_eq_mul (p q : Fin 5 × Fin 5 × Fin 5) (a : ℂ) :
    IsZariskiClosed {c : AlgStruct ℂ 5 | c p = a * c q} := by
  let u : AlgStruct ℂ 5 →ₗ[ℂ] (Unit → ℂ) :=
    { toFun := fun c _ ↦ c p - a * c q
      map_add' := fun c₁ c₂ ↦ by ext; simp; ring
      map_smul' := fun r c ↦ by ext; simp; ring }
  have hker : {c : AlgStruct ℂ 5 | c p = a * c q} = (LinearMap.ker u : Set (AlgStruct ℂ 5)) := by
    ext c; simp [u, LinearMap.mem_ker, funext_iff, sub_eq_zero]
  rw [hker]; exact isZariskiClosed_linearMap_ker u

private noncomputable def glOfDetNeZero {K : Type*} [Field K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (hdet : P.det ≠ 0) : GL (Fin n) K :=
  Matrix.nonsingInvUnit P (isUnit_iff_ne_zero.mpr hdet)

private lemma glOfDetNeZero_val {K : Type*} [Field K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (hdet : P.det ≠ 0) : (glOfDetNeZero P hdet).val = P := rfl

/-- Permutation matrix in $\mathrm{GL}_4(\mathbb{C})$ attached to `σ : Equiv.Perm (Fin 4)`. -/
def borelPermGL (σ : Equiv.Perm (Fin 4)) : GL (Fin 4) ℂ where
  val := Matrix.of fun i j ↦ if j = σ i then 1 else 0
  inv := (Matrix.of fun i j ↦ if j = σ i then 1 else 0)ᵀ
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      σ.injective.eq_iff]
  inv_val := by
    have hiff (a k : Fin 4) : (a = σ k) ↔ (k = σ.symm a) := by
      rw [← σ.symm_apply_eq, eq_comm]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      σ.symm.injective.eq_iff]

lemma borelPermGL_conj_apply (σ : Equiv.Perm (Fin 4)) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (i j : Fin 4) : ((borelPermGL σ).val * M * (borelPermGL σ).valᵀ) i j = M (σ i) (σ j) := by
  simp only [borelPermGL, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Explicit $4 \times 4$ Laplace expansion over any commutative ring. -/
lemma borel_det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [show ((3 : Fin 4) : ℕ) = 3 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

/-- Vanishing of border structure constants for `heisenbergStructOfMatrix M`. -/
lemma heisenberg_vanish (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∀ i j k : Fin 5, i = 4 ∨ j = 4 ∨ k ≠ 4 → heisenbergStructOfMatrix M (i, j, k) = 0 := by
  rintro i j k (rfl | rfl | hk)
  · exact heisenbergStructOfMatrix_last_left _ _ _
  · exact heisenbergStructOfMatrix_last_right _ _ _
  · exact heisenbergStructOfMatrix_of_ne_last _ _ _ hk

/-- Reconstruct a $5$-dimensional tensor with border vanishing as `heisenbergStructOfMatrix`. -/
lemma algStruct_eq_heisenbergStruct_of_vanish {c : AlgStruct ℂ 5}
    (hc0 : ∀ i j k : Fin 5, i = 4 ∨ j = 4 ∨ k ≠ 4 → c (i, j, k) = 0) :
    c = heisenbergStructOfMatrix (Matrix.of fun i j : Fin 4 ↦ c (i.castSucc, j.castSucc, 4)) := by
  ext ⟨i, j, k⟩
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · rw [hc0 (Fin.last 4) j k (Or.inl rfl), heisenbergStructOfMatrix_last_left]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [hc0 i'.castSucc (Fin.last 4) k (Or.inr (Or.inl rfl)),
        heisenbergStructOfMatrix_last_right]
    · refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · rw [heisenbergStructOfMatrix_castSucc_castSucc_last]; rfl
      · rw [hc0 i'.castSucc j'.castSucc k'.castSucc (Or.inr (Or.inr (Fin.castSucc_ne_last k'))),
          heisenbergStructOfMatrix_of_ne_last _ _ _ (Fin.castSucc_ne_last k')]

end Helpers

/-! ### Parameterized Borel-Stable Pencil Family `pencilPairSet` -/

section PencilPairSet

/-- The Borel-stable Zariski-closed subset $\mathcal{R}(\alpha, \beta)$ of $5$-dimensional
Heisenberg tensors whose upper-left $4 \times 4$ matrix has zeros below the anti-diagonal and
anti-diagonal ratios $\alpha$ on $(3,0)/(0,3)$ and $\beta$ on $(2,1)/(1,2)$. -/
def pencilPairSet (α β : ℂ) : Set (AlgStruct ℂ 5) :=
  {c : AlgStruct ℂ 5 |
    (∀ i j k : Fin 5, i = 4 ∨ j = 4 ∨ k ≠ 4 → c (i, j, k) = 0) ∧
    c (1, 3, 4) = 0 ∧ c (2, 2, 4) = 0 ∧ c (2, 3, 4) = 0 ∧
    c (3, 1, 4) = 0 ∧ c (3, 2, 4) = 0 ∧ c (3, 3, 4) = 0 ∧
    c (3, 0, 4) = α * c (0, 3, 4) ∧ c (2, 1, 4) = β * c (1, 2, 4)}

lemma pencilPairSet_def (α β : ℂ) :
    pencilPairSet α β =
      {c : AlgStruct ℂ 5 |
        (∀ i j k : Fin 5, i = 4 ∨ j = 4 ∨ k ≠ 4 → c (i, j, k) = 0) ∧
        c (1, 3, 4) = 0 ∧ c (2, 2, 4) = 0 ∧ c (2, 3, 4) = 0 ∧
        c (3, 1, 4) = 0 ∧ c (3, 2, 4) = 0 ∧ c (3, 3, 4) = 0 ∧
        c (3, 0, 4) = α * c (0, 3, 4) ∧ c (2, 1, 4) = β * c (1, 2, 4)} := rfl

@[simp, grind =] lemma mem_pencilPairSet_iff {α β : ℂ} {c : AlgStruct ℂ 5} :
    c ∈ pencilPairSet α β ↔
      (∀ i j k : Fin 5, i = 4 ∨ j = 4 ∨ k ≠ 4 → c (i, j, k) = 0) ∧
      c (1, 3, 4) = 0 ∧ c (2, 2, 4) = 0 ∧ c (2, 3, 4) = 0 ∧
      c (3, 1, 4) = 0 ∧ c (3, 2, 4) = 0 ∧ c (3, 3, 4) = 0 ∧
      c (3, 0, 4) = α * c (0, 3, 4) ∧ c (2, 1, 4) = β * c (1, 2, 4) := Iff.rfl

private def pencilPairLinearMap (α β : ℂ) :
    AlgStruct ℂ 5 →ₗ[ℂ] (((Fin 5 × Fin 5 × Fin 5) ⊕ Fin 8) → ℂ) where
  toFun c := Sum.elim
    (fun p ↦ if p.1 = 4 ∨ p.2.1 = 4 ∨ p.2.2 ≠ 4 then c p else 0)
    (![c (1, 3, 4), c (2, 2, 4), c (2, 3, 4), c (3, 1, 4), c (3, 2, 4), c (3, 3, 4),
      c (3, 0, 4) - α * c (0, 3, 4), c (2, 1, 4) - β * c (1, 2, 4)])
  map_add' c₁ c₂ := by
    ext x; rcases x with p | m
    · simp only [Pi.add_apply, Sum.elim_inl]; split_ifs <;> simp
    · fin_cases m <;> simp <;> ring
  map_smul' r c := by
    ext x; rcases x with p | m
    · simp only [Pi.smul_apply, Sum.elim_inl, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp
    · fin_cases m <;> simp <;> ring

/-- For any $\alpha, \beta \in \mathbb{C}$, `pencilPairSet α β` is Zariski-closed. -/
theorem isZariskiClosed_pencilPairSet (α β : ℂ) : IsZariskiClosed (pencilPairSet α β) := by
  have hker :
      pencilPairSet α β = (LinearMap.ker (pencilPairLinearMap α β) : Set (AlgStruct ℂ 5)) := by
    ext c
    rw [mem_pencilPairSet_iff, SetLike.mem_coe, LinearMap.mem_ker, funext_iff]
    constructor
    · rintro ⟨hc0, h13, h22, h23, h31, h32, h33, h30, h21⟩ x
      rcases x with ⟨i, j, k⟩ | m
      · dsimp only [pencilPairLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl,
          Pi.zero_apply]
        split_ifs with h
        · exact hc0 i j k h
        · rfl
      · fin_cases m <;> simp [pencilPairLinearMap, h13, h22, h23, h31, h32, h33, h30, h21]
    · intro hx
      refine ⟨fun i j k h ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [pencilPairLinearMap, h] using hx (Sum.inl (i, j, k))
      · simpa [pencilPairLinearMap] using hx (Sum.inr 0)
      · simpa [pencilPairLinearMap] using hx (Sum.inr 1)
      · simpa [pencilPairLinearMap] using hx (Sum.inr 2)
      · simpa [pencilPairLinearMap] using hx (Sum.inr 3)
      · simpa [pencilPairLinearMap] using hx (Sum.inr 4)
      · simpa [pencilPairLinearMap] using hx (Sum.inr 5)
      · exact sub_eq_zero.mp (by simpa [pencilPairLinearMap] using hx (Sum.inr 6))
      · exact sub_eq_zero.mp (by simpa [pencilPairLinearMap] using hx (Sum.inr 7))
  rw [hker]
  exact isZariskiClosed_linearMap_ker (pencilPairLinearMap α β)

private lemma conjAction_heisenberg_vanish {b : GL (Fin 5) ℂ} (hb : b ∈ lowerBorelGL ℂ 5)
    {c : AlgStruct ℂ 5} (hc0 : ∀ i j k : Fin 5, i = 4 ∨ j = 4 ∨ k ≠ 4 → c (i, j, k) = 0)
    (i j k : Fin 5) (h : i = 4 ∨ j = 4 ∨ k ≠ 4) : conjAction b c (i, j, k) = 0 := by
  have hbi : b⁻¹ ∈ lowerBorelGL ℂ 5 := (lowerBorelGL ℂ 5).inv_mem hb
  rw [conjAction_apply]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun d _ ↦
    Finset.sum_eq_zero fun r _ ↦ ?_
  by_cases hc : a = 4 ∨ d = 4 ∨ r ≠ 4
  · rw [hc0 a d r hc, mul_zero]
  · push Not at hc
    rcases hc with ⟨ha4, hd4, rfl⟩
    rcases h with rfl | rfl | hk4
    · have hai : a < 4 := Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.2)
        (Fin.val_ne_of_ne ha4))
      rw [hbi a 4 hai, mul_zero, zero_mul, zero_mul]
    · have hdj : d < 4 := Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp d.2)
        (Fin.val_ne_of_ne hd4))
      rw [hbi d 4 hdj, mul_zero, zero_mul]
    · have hkr : k < 4 := Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2)
        (Fin.val_ne_of_ne hk4))
      rw [hb k 4 hkr, zero_mul, zero_mul, zero_mul]

private lemma conjAction_lowerBorel_eq_sum4 {c : AlgStruct ℂ 5}
    (hc0 : ∀ i j k : Fin 5, i = 4 ∨ j = 4 ∨ k ≠ 4 → c (i, j, k) = 0)
    (b : GL (Fin 5) ℂ) (i j : Fin 4) :
    conjAction b c (i.castSucc, j.castSucc, 4) =
      b.val 4 4 * ∑ a : Fin 4, ∑ d : Fin 4,
        (b⁻¹).val a.castSucc i.castSucc * (b⁻¹).val d.castSucc j.castSucc *
          c (a.castSucc, d.castSucc, 4) := by
  rw [conjAction_apply, Fin.sum_univ_castSucc]
  have hlast_a : (∑ d : Fin 5, ∑ r : Fin 5,
      b.val 4 r * (b⁻¹).val (Fin.last 4) i.castSucc * (b⁻¹).val d j.castSucc *
        c (Fin.last 4, d, r)) = 0 :=
    Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [hc0 (Fin.last 4) d r (Or.inl rfl), mul_zero]
  rw [hlast_a, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  have hlast_d : (∑ r : Fin 5,
      b.val 4 r * (b⁻¹).val a.castSucc i.castSucc * (b⁻¹).val (Fin.last 4) j.castSucc *
        c (a.castSucc, Fin.last 4, r)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [hc0 a.castSucc (Fin.last 4) r (Or.inr (Or.inl rfl)), mul_zero]
  rw [hlast_d, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  have hcast_r : (∑ r : Fin 4,
      b.val 4 r.castSucc * (b⁻¹).val a.castSucc i.castSucc * (b⁻¹).val d.castSucc j.castSucc *
        c (a.castSucc, d.castSucc, r.castSucc)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [hc0 a.castSucc d.castSucc r.castSucc (Or.inr (Or.inr (Fin.castSucc_ne_last r))),
        mul_zero]
  rw [hcast_r, zero_add, show (Fin.last 4 : Fin 5) = 4 from rfl]
  ring

private lemma conjAction_lowerBorel_pencilPair_entries {α β : ℂ} {b : GL (Fin 5) ℂ}
    (hb : b ∈ lowerBorelGL ℂ 5) {c : AlgStruct ℂ 5} (hc : c ∈ pencilPairSet α β) :
    conjAction b c (1, 3, 4) = 0 ∧ conjAction b c (2, 2, 4) = 0 ∧
    conjAction b c (2, 3, 4) = 0 ∧ conjAction b c (3, 1, 4) = 0 ∧
    conjAction b c (3, 2, 4) = 0 ∧ conjAction b c (3, 3, 4) = 0 ∧
    conjAction b c (3, 0, 4) = α * conjAction b c (0, 3, 4) ∧
    conjAction b c (2, 1, 4) = β * conjAction b c (1, 2, 4) ∧
    conjAction b c (0, 3, 4) =
      b.val 4 4 * (b⁻¹).val 0 0 * (b⁻¹).val 3 3 * c (0, 3, 4) ∧
    conjAction b c (1, 2, 4) =
      b.val 4 4 * (b⁻¹).val 1 1 * (b⁻¹).val 2 2 * c (1, 2, 4) ∧
    (α = 1 → β = 1 → c (2, 0, 4) = c (0, 2, 4) →
      conjAction b c (2, 0, 4) = conjAction b c (0, 2, 4)) := by
  rcases mem_pencilPairSet_iff.mp hc with
    ⟨hc0, h13, h22, h23, h31, h32, h33, h30, h21⟩
  have hbi : b⁻¹ ∈ lowerBorelGL ℂ 5 := (lowerBorelGL ℂ 5).inv_mem hb
  have h01 : (b⁻¹).val 0 1 = 0 := hbi 0 1 (by decide)
  have h02 : (b⁻¹).val 0 2 = 0 := hbi 0 2 (by decide)
  have h03 : (b⁻¹).val 0 3 = 0 := hbi 0 3 (by decide)
  have h12 : (b⁻¹).val 1 2 = 0 := hbi 1 2 (by decide)
  have h13_b : (b⁻¹).val 1 3 = 0 := hbi 1 3 (by decide)
  have h23_b : (b⁻¹).val 2 3 = 0 := hbi 2 3 (by decide)
  have hval (i j : Fin 4) := conjAction_lowerBorel_eq_sum4 hc0 b i j
  have e13 := hval 1 3; have e22 := hval 2 2; have e23 := hval 2 3
  have e31 := hval 3 1; have e32 := hval 3 2; have e33 := hval 3 3
  have e30 := hval 3 0; have e03 := hval 0 3; have e21 := hval 2 1; have e12 := hval 1 2
  have e20 := hval 2 0; have e02 := hval 0 2
  have hc0s : (0 : Fin 4).castSucc = (0 : Fin 5) := rfl
  have hc1s : (1 : Fin 4).castSucc = (1 : Fin 5) := rfl
  have hc2s : (2 : Fin 4).castSucc = (2 : Fin 5) := rfl
  have hc3s : (3 : Fin 4).castSucc = (3 : Fin 5) := rfl
  simp only [Fin.sum_univ_four, hc0s, hc1s, hc2s, hc3s, h01, h02, h03, h12, h13_b, h23_b,
    h13, h22, h23, h31, h32, h33, zero_mul, mul_zero, add_zero, zero_add]
    at e13 e22 e23 e31 e32 e33 e30 e03 e21 e12 e20 e02
  refine ⟨e13, e22, e23, e31, e32, e33, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e30, e03, h30]; ring
  · rw [e21, e12, h21]; ring
  · rw [e03]; ring
  · rw [e12]; ring
  · rintro rfl rfl h20_eq; rw [e20, e02, h30, h21, h20_eq, one_mul, one_mul]; ring

/-- For any $\alpha, \beta \in \mathbb{C}$, `pencilPairSet α β` is stable under the lower Borel
subgroup `lowerBorelGL ℂ 5`. -/
theorem lowerBorelStable_pencilPairSet (α β : ℂ) :
    ∀ b ∈ lowerBorelGL ℂ 5, ∀ c ∈ pencilPairSet α β, conjAction b c ∈ pencilPairSet α β := by
  intro b hb c hc
  have hvan : ∀ i j k : Fin 5, i = 4 ∨ j = 4 ∨ k ≠ 4 → conjAction b c (i, j, k) = 0 :=
    conjAction_heisenberg_vanish hb (mem_pencilPairSet_iff.mp hc).1
  have hent := conjAction_lowerBorel_pencilPair_entries hb hc
  exact mem_pencilPairSet_iff.mpr ⟨hvan, hent.1, hent.2.1, hent.2.2.1, hent.2.2.2.1,
    hent.2.2.2.2.1, hent.2.2.2.2.2.1, hent.2.2.2.2.2.2.1, hent.2.2.2.2.2.2.2.1⟩

/-- Every matrix whose Heisenberg tensor lies in `pencilPairSet α β` has pencil polynomial
equal to $(N_{0,3} N_{1,2})^2 P_\alpha(X) P_\beta(X)$. -/
theorem matrixPencilPoly_of_mem_pencilPairSet {α β : ℂ} {N : Matrix (Fin 4) (Fin 4) ℂ}
    (hN : heisenbergStructOfMatrix N ∈ pencilPairSet α β) :
    matrixPencilPoly N =
      Polynomial.C ((N 0 3 * N 1 2) ^ 2) * (pencilQuadFactor α * pencilQuadFactor β) := by
  rcases mem_pencilPairSet_iff.mp hN with
    ⟨-, h13, h22, h23, h31, h32, h33, h30, h21⟩
  change N 1 3 = 0 at h13; change N 2 2 = 0 at h22; change N 2 3 = 0 at h23
  change N 3 1 = 0 at h31; change N 3 2 = 0 at h32; change N 3 3 = 0 at h33
  change N 3 0 = α * N 0 3 at h30; change N 2 1 = β * N 1 2 at h21
  rw [matrixPencilPoly_def, borel_det_fin_four, pencilQuadFactor_def, pencilQuadFactor_def]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, h13, h22, h23, h31, h32, h33, h30, h21, map_zero, map_mul, map_pow]
  ring

/-- Master Borel pencil theorem: if $M_1$ is congruent to an element of `pencilPairSet α β` and
congruence-degenerates to $M_2$ whose pencil polynomial equals $P_{\tau_1}(X) P_{\tau_2}(X)$ with
$\alpha, \beta, \tau_1, \tau_2 \in \mathbb{C}_{|\cdot| \le 1}$, then
$\{\tau_1, \tau_2\} = \{\alpha, \beta\}$. -/
theorem eq_pair_of_congruenceDegeneratesTo_of_pencilPair {α β : ℂ}
    (hα : inClosedUnitHalfDisk α) (hβ : inClosedUnitHalfDisk β)
    {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℂ}
    (hM₁ : ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ pencilPairSet α β)
    {tau₁ tau₂ : ℂ} (ht1 : inClosedUnitHalfDisk tau₁) (ht2 : inClosedUnitHalfDisk tau₂)
    (hpoly : matrixPencilPoly M₂ = pencilQuadFactor tau₁ * pencilQuadFactor tau₂)
    (hdeg : Matrix.CongruenceDegeneratesTo M₁ M₂) :
    (tau₁ = α ∧ tau₂ = β) ∨ (tau₁ = β ∧ tau₂ = α) := by
  rcases hM₁ with ⟨P, hP⟩
  have hdeg_alg := (degeneratesTo_heisenbergStructOfMatrix_iff M₁ M₂).mpr hdeg
  have hc₁ : ∃ g : GL (Fin 5) ℂ, conjAction g (heisenbergStructOfMatrix M₁) ∈ pencilPairSet α β :=
    ⟨embedTopLeftGL (transposeGL P)⁻¹, by rwa [conjAction_embedTopLeftGL_transpose_inv]⟩
  rcases hc₁ with ⟨g₁, hg₁⟩
  obtain ⟨c₂, hc₂, hiso⟩ := exists_isomorphic_mem_of_degeneratesTo_of_lowerBorelStable
    (isZariskiClosed_pencilPairSet α β) (lowerBorelStable_pencilPairSet α β)
    ⟨conjAction g₁ (heisenbergStructOfMatrix M₁), hg₁, g₁, rfl⟩ hdeg_alg
  let N : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ c₂ (i.castSucc, j.castSucc, 4)
  have hc₂_eq : c₂ = heisenbergStructOfMatrix N :=
    algStruct_eq_heisenbergStruct_of_vanish (mem_pencilPairSet_iff.mp hc₂).1
  rw [hc₂_eq] at hc₂ hiso
  obtain ⟨Q, hQ⟩ := (isomorphic_heisenbergStructOfMatrix_iff M₂ N).mp hiso
  have hNpoly1 : matrixPencilPoly N =
      Polynomial.C (Q.val.det ^ 2) * (pencilQuadFactor tau₁ * pencilQuadFactor tau₂) := by
    rw [← hQ, matrixPencilPoly_congr, hpoly]
  have hNpoly2 : matrixPencilPoly N =
      Polynomial.C ((N 0 3 * N 1 2) ^ 2) * (pencilQuadFactor α * pencilQuadFactor β) :=
    matrixPencilPoly_of_mem_pencilPairSet hc₂
  have hdetQ : Q.val.det ^ 2 ≠ 0 :=
    pow_ne_zero 2 ((Matrix.isUnit_iff_isUnit_det Q.val).mp Q.isUnit).ne_zero
  have hNpoly_ne : matrixPencilPoly N ≠ 0 := by
    rw [hNpoly1]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hdetQ)
      (mul_ne_zero (pencilQuadFactor_ne_zero tau₁) (pencilQuadFactor_ne_zero tau₂))
  have hcoef_ne : (N 0 3 * N 1 2) ^ 2 ≠ 0 := fun hz ↦ by
    rw [hz, map_zero, zero_mul] at hNpoly2; exact hNpoly_ne hNpoly2
  have heq : pencilQuadFactor tau₁ * pencilQuadFactor tau₂ =
      Polynomial.C ((N 0 3 * N 1 2) ^ 2 / Q.val.det ^ 2) *
        (pencilQuadFactor α * pencilQuadFactor β) := by
    have hinv := congrArg (Polynomial.C ((Q.val.det ^ 2)⁻¹) * ·) (hNpoly1.symm.trans hNpoly2)
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdetQ, map_one, one_mul,
      div_eq_mul_inv, mul_comm ((Q.val.det ^ 2)⁻¹) ((N 0 3 * N 1 2) ^ 2)] using hinv
  exact multiset_eq_of_pencilQuadFactor_mul_eq hα hβ ht1 ht2 (div_ne_zero hcoef_ne hdetQ) heq

/-- Master Borel non-degeneration theorem for targets $\mathfrak{H}_{13}^{\tau_1;\tau_2}$. -/
theorem not_congruenceDegeneratesTo_matH13_of_pencilPair {α β : ℂ}
    (hα : inClosedUnitHalfDisk α) (hβ : inClosedUnitHalfDisk β)
    {M₁ : Matrix (Fin 4) (Fin 4) ℂ}
    (hM₁ : ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * M₁ * P.valᵀ) ∈ pencilPairSet α β)
    {tau₁ tau₂ : ℂ} (ht1 : inClosedUnitHalfDisk tau₁) (ht2 : inClosedUnitHalfDisk tau₂)
    (hne : ¬ ((tau₁ = α ∧ tau₂ = β) ∨ (tau₁ = β ∧ tau₂ = α))) :
    ¬ Matrix.CongruenceDegeneratesTo M₁ (matH13 tau₁ tau₂) := fun hdeg ↦
  hne (eq_pair_of_congruenceDegeneratesTo_of_pencilPair hα hβ hM₁ ht1 ht2
    (matrixPencilPoly_matH13 tau₁ tau₂) hdeg)

end PencilPairSet

/-! ### Borel Basis Witnesses and Primary Rows ND1, ND2, ND4, ND9, ND11, ND12 -/

section BorelPrimaryRows

private lemma mem_pencilPairSet_of_mat_entries {α β : ℂ} (M : Matrix (Fin 4) (Fin 4) ℂ)
    (h13 : M 1 3 = 0) (h22 : M 2 2 = 0) (h23 : M 2 3 = 0)
    (h31 : M 3 1 = 0) (h32 : M 3 2 = 0) (h33 : M 3 3 = 0)
    (h30 : M 3 0 = α * M 0 3) (h21 : M 2 1 = β * M 1 2) :
    heisenbergStructOfMatrix M ∈ pencilPairSet α β := by
  have hc (i j : Fin 4) :
      heisenbergStructOfMatrix M (i.castSucc, j.castSucc, 4) = M i j := by
    change heisenbergStructOfMatrix M (i.castSucc, j.castSucc, Fin.last 4) = M i j
    rw [heisenbergStructOfMatrix_castSucc_castSucc_last]
  refine mem_pencilPairSet_iff.mpr ⟨heisenberg_vanish _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hc 1 3).trans h13
  · exact (hc 2 2).trans h22
  · exact (hc 2 3).trans h23
  · exact (hc 3 1).trans h31
  · exact (hc 3 2).trans h32
  · exact (hc 3 3).trans h33
  · exact (hc 3 0).trans (h30.trans (congrArg (α * ·) (hc 0 3).symm))
  · exact (hc 2 1).trans (h21.trans (congrArg (β * ·) (hc 1 2).symm))

private lemma exists_perm_mem_pencilPairSet (σ : Equiv.Perm (Fin 4)) {α β : ℂ}
    {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h13 : M (σ 1) (σ 3) = 0) (h22 : M (σ 2) (σ 2) = 0) (h23 : M (σ 2) (σ 3) = 0)
    (h31 : M (σ 3) (σ 1) = 0) (h32 : M (σ 3) (σ 2) = 0) (h33 : M (σ 3) (σ 3) = 0)
    (h30 : M (σ 3) (σ 0) = α * M (σ 0) (σ 3))
    (h21 : M (σ 2) (σ 1) = β * M (σ 1) (σ 2)) :
    ∃ P : GL (Fin 4) ℂ, heisenbergStructOfMatrix (P.val * M * P.valᵀ) ∈ pencilPairSet α β := by
  refine ⟨borelPermGL σ, mem_pencilPairSet_of_mat_entries _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    · simp only [borelPermGL_conj_apply]; assumption

private lemma h11_fix_props :
    let P_fix : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 3 => 1 | 1, 0 => 1 | 2, 0 => 1 | 2, 2 => 1 | 3, 1 => 1 | _, _ => 0
    P_fix.det ≠ 0 ∧ heisenbergStructOfMatrix (P_fix * matH11 * P_fixᵀ) ∈ pencilPairSet 1 1 := by
  intro P_fix
  have hdet : P_fix.det ≠ 0 := by rw [borel_det_fin_four]; simp [P_fix]
  refine ⟨hdet, mem_pencilPairSet_of_mat_entries _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, P_fix, matH11_apply]; norm_num)

/-- Congruence witness for $\mathfrak{H}_{08}$ inside `pencilPairSet (-1) (-1)`. -/
theorem exists_gl_matH08_mem_pencilPairSet :
    ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * matH08 * P.valᵀ) ∈ pencilPairSet (-1) (-1) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have hσ : σ 0 = 3 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ σ 3 = 0 := by decide
  refine exists_perm_mem_pencilPairSet σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2, matH08_apply]; norm_num

/-- Congruence witness for $\mathfrak{H}_{09}^\lambda$ inside `pencilPairSet lam lam`. -/
theorem exists_gl_matH09_mem_pencilPairSet (lam : ℂ) :
    ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * matH09 lam * P.valᵀ) ∈ pencilPairSet lam lam := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have hσ : σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2 ∧ σ 3 = 3 := by decide
  refine exists_perm_mem_pencilPairSet σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2, matH09_apply]; norm_num

/-- Congruence witness for $\mathfrak{H}_{13}^{\lambda;\mu}$ inside `pencilPairSet lam mu`. -/
theorem exists_gl_matH13_mem_pencilPairSet (lam mu : ℂ) :
    ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * matH13 lam mu * P.valᵀ) ∈ pencilPairSet lam mu := by
  let σ : Equiv.Perm (Fin 4) :=
    ⟨![2, 0, 1, 3], ![1, 2, 0, 3], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hσ : σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1 ∧ σ 3 = 3 := by decide
  refine exists_perm_mem_pencilPairSet σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2, matH13_apply]; norm_num

/-- Congruence witness for $\mathfrak{H}_{14}^\lambda$ inside `pencilPairSet lam (-1)`. -/
theorem exists_gl_matH14_mem_pencilPairSet (lam : ℂ) :
    ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * matH14 lam * P.valᵀ) ∈ pencilPairSet lam (-1) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  have hσ : σ 0 = 0 ∧ σ 1 = 3 ∧ σ 2 = 2 ∧ σ 3 = 1 := by decide
  refine exists_perm_mem_pencilPairSet σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2, matH14_apply]; norm_num

/-- Congruence witness for $\mathfrak{H}_{15}$ inside `pencilPairSet 0 0`. -/
theorem exists_gl_matH15_mem_pencilPairSet :
    ∃ P : GL (Fin 4) ℂ, heisenbergStructOfMatrix (P.val * matH15 * P.valᵀ) ∈ pencilPairSet 0 0 := by
  let σ : Equiv.Perm (Fin 4) :=
    ⟨![2, 0, 1, 3], ![1, 2, 0, 3], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hσ : σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1 ∧ σ 3 = 3 := by decide
  refine exists_perm_mem_pencilPairSet σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · simp only [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2, matH15_apply]; norm_num

/-- **ND1**: Any canonical $\mathfrak{H}_{13}^{\tau_1;\tau_2}$ in the closure of $\mathfrak{H}_{08}$
must satisfy $\tau_1 = \tau_2 = -1$. -/
theorem eq_neg_one_of_congruenceDegeneratesTo_h08_h13 {tau₁ tau₂ : ℂ}
    (ht1 : inClosedUnitHalfDisk tau₁) (ht2 : inClosedUnitHalfDisk tau₂)
    (hdeg : Matrix.CongruenceDegeneratesTo matH08 (matH13 tau₁ tau₂)) :
    tau₁ = -1 ∧ tau₂ = -1 := by
  rcases eq_pair_of_congruenceDegeneratesTo_of_pencilPair
    inClosedUnitHalfDisk_neg_one inClosedUnitHalfDisk_neg_one
    exists_gl_matH08_mem_pencilPairSet ht1 ht2 (matrixPencilPoly_matH13 tau₁ tau₂) hdeg with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **ND1 (off-diagonal)**: $\mathfrak{H}_{08} \not\to \mathfrak{H}_{13}^{\lambda;-1}$ for
$\lambda \neq -1$. -/
theorem not_congruenceDegeneratesTo_h08_h13_neg_one {lam : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hne : lam ≠ -1) :
    ¬ Matrix.CongruenceDegeneratesTo matH08 (matH13 lam (-1)) := fun hdeg ↦
  hne (eq_neg_one_of_congruenceDegeneratesTo_h08_h13 hlam inClosedUnitHalfDisk_neg_one hdeg).1

/-- **ND1 (diagonal)**: $\mathfrak{H}_{08} \not\to \mathfrak{H}_{13}^{\lambda;\lambda}$ for
$\lambda \neq -1$. -/
theorem not_congruenceDegeneratesTo_h08_h13_diag {lam : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hne : lam ≠ -1) :
    ¬ Matrix.CongruenceDegeneratesTo matH08 (matH13 lam lam) := fun hdeg ↦
  hne (eq_neg_one_of_congruenceDegeneratesTo_h08_h13 hlam hlam hdeg).1

/-- **ND2**: Any canonical $\mathfrak{H}_{13}^{\tau_1;\tau_2}$ in the closure of
$\mathfrak{H}_{09}^\lambda$ must satisfy $\tau_1 = \tau_2 = \lambda$. -/
theorem eq_of_congruenceDegeneratesTo_h09_h13 {lam tau₁ tau₂ : ℂ}
    (hlam : inClosedUnitHalfDisk lam)
    (ht1 : inClosedUnitHalfDisk tau₁) (ht2 : inClosedUnitHalfDisk tau₂)
    (hdeg : Matrix.CongruenceDegeneratesTo (matH09 lam) (matH13 tau₁ tau₂)) :
    tau₁ = lam ∧ tau₂ = lam := by
  rcases eq_pair_of_congruenceDegeneratesTo_of_pencilPair
    hlam hlam (exists_gl_matH09_mem_pencilPairSet lam) ht1 ht2
    (matrixPencilPoly_matH13 tau₁ tau₂) hdeg with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **ND2 (boundary)**: $\mathfrak{H}_{09}^\lambda \not\to \mathfrak{H}_{13}^{\mu;-1}$ for
$\lambda \neq -1$. -/
theorem not_congruenceDegeneratesTo_h09_h13_neg_one {lam mu : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hmu : inClosedUnitHalfDisk mu) (hne : lam ≠ -1) :
    ¬ Matrix.CongruenceDegeneratesTo (matH09 lam) (matH13 mu (-1)) := fun hdeg ↦
  hne (eq_of_congruenceDegeneratesTo_h09_h13 hlam hmu inClosedUnitHalfDisk_neg_one hdeg).2.symm

/-- **ND2 (diagonal)**: $\mathfrak{H}_{09}^\lambda \not\to \mathfrak{H}_{13}^{\mu;\mu}$ for
$\mu \neq \lambda$. -/
theorem not_congruenceDegeneratesTo_h09_h13_diag {lam mu : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hmu : inClosedUnitHalfDisk mu) (hne : mu ≠ lam) :
    ¬ Matrix.CongruenceDegeneratesTo (matH09 lam) (matH13 mu mu) := fun hdeg ↦
  hne (eq_of_congruenceDegeneratesTo_h09_h13 hlam hmu hmu hdeg).1

/-- **ND4**: Any canonical $\mathfrak{H}_{13}^{\tau_1;\tau_2}$ in the closure of $\mathfrak{H}_{11}$
must satisfy $\tau_1 = \tau_2 = 1$. -/
theorem eq_one_of_congruenceDegeneratesTo_h11_h13 {tau₁ tau₂ : ℂ}
    (ht1 : inClosedUnitHalfDisk tau₁) (ht2 : inClosedUnitHalfDisk tau₂)
    (hdeg : Matrix.CongruenceDegeneratesTo matH11 (matH13 tau₁ tau₂)) :
    tau₁ = 1 ∧ tau₂ = 1 := by
  have h11 : ∃ P : GL (Fin 4) ℂ,
      heisenbergStructOfMatrix (P.val * matH11 * P.valᵀ) ∈ pencilPairSet 1 1 :=
    ⟨glOfDetNeZero _ h11_fix_props.1, h11_fix_props.2⟩
  rcases eq_pair_of_congruenceDegeneratesTo_of_pencilPair
    inClosedUnitHalfDisk_one inClosedUnitHalfDisk_one
    h11 ht1 ht2 (matrixPencilPoly_matH13 tau₁ tau₂) hdeg with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **ND4 (boundary)**: $\mathfrak{H}_{11} \not\to \mathfrak{H}_{13}^{\lambda;-1}$. -/
theorem not_congruenceDegeneratesTo_h11_h13_neg_one {lam : ℂ} (hlam : inClosedUnitHalfDisk lam) :
    ¬ Matrix.CongruenceDegeneratesTo matH11 (matH13 lam (-1)) := fun hdeg ↦
  (by norm_num : (-1 : ℂ) ≠ 1)
    (eq_one_of_congruenceDegeneratesTo_h11_h13 hlam inClosedUnitHalfDisk_neg_one hdeg).2

/-- **ND4 (diagonal)**: $\mathfrak{H}_{11} \not\to \mathfrak{H}_{13}^{\lambda;\lambda}$ for
$\lambda \neq 1$. -/
theorem not_congruenceDegeneratesTo_h11_h13_diag {lam : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hne : lam ≠ 1) :
    ¬ Matrix.CongruenceDegeneratesTo matH11 (matH13 lam lam) := fun hdeg ↦
  hne (eq_one_of_congruenceDegeneratesTo_h11_h13 hlam hlam hdeg).1

/-- Source erratum witness (`main.tex`, line 942, `arXiv:2406.07557v1`): the printed basis
`e_4, e_1, e_1 + i e_3, e_2, e_5` for $\mathfrak{H}_{11}$ yields $c^5_{3,3} = 2 \neq 0$,
violating `c (2, 2, 4) = 0` in `pencilPairSet 1 1`, whereas the corrected basis
`e_4, e_1, e_1 + e_3, e_2, e_5` belongs to `pencilPairSet 1 1`. -/
theorem erratum_nd4_printed_basis_fails :
    let P_err : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 3 => 1 | 1, 0 => 1 | 2, 0 => 1 | 2, 2 => Complex.I | 3, 1 => 1 | _, _ => 0
    let P_fix : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ match i, j with
      | 0, 3 => 1 | 1, 0 => 1 | 2, 0 => 1 | 2, 2 => 1 | 3, 1 => 1 | _, _ => 0
    P_err.det ≠ 0 ∧
      heisenbergStructOfMatrix (P_err * matH11 * P_errᵀ) (2, 2, 4) = 2 ∧
      heisenbergStructOfMatrix (P_err * matH11 * P_errᵀ) ∉ pencilPairSet 1 1 ∧
      P_fix.det ≠ 0 ∧
      heisenbergStructOfMatrix (P_fix * matH11 * P_fixᵀ) ∈ pencilPairSet 1 1 := by
  intro P_err P_fix
  have herr_det : P_err.det ≠ 0 := by rw [borel_det_fin_four]; simp [P_err]
  have herr_entry : heisenbergStructOfMatrix (P_err * matH11 * P_errᵀ) (2, 2, 4) = 2 := by
    change heisenbergStructOfMatrix (P_err * matH11 * P_errᵀ)
      ((2 : Fin 4).castSucc, (2 : Fin 4).castSucc, Fin.last 4) = 2
    rw [heisenbergStructOfMatrix_castSucc_castSucc_last]
    simp only [P_err, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, matH11_apply]
    ring_nf; simp only [Complex.I_sq]; norm_num
  refine ⟨herr_det, herr_entry, fun hmem ↦ ?_, h11_fix_props.1, h11_fix_props.2⟩
  have h0 := (mem_pencilPairSet_iff.mp hmem).2.2.1
  rw [herr_entry] at h0; norm_num at h0

/-- **ND9**: For generic $\mathfrak{H}_{13}^{\lambda;\mu}$ ($\lambda, \mu \neq -1$,
$\mu \neq \lambda$), any canonical $\mathfrak{H}_{13}^{\tau_1;\tau_2}$ in its closure has
$\{\tau_1, \tau_2\} = \{\lambda, \mu\}$, hence excludes $\mathfrak{H}_{13}^{\tau;-1}$ and
$\mathfrak{H}_{13}^{\tau;\tau}$. -/
theorem not_congruenceDegeneratesTo_h13_generic_h13 {lam mu tau₁ tau₂ : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hmu : inClosedUnitHalfDisk mu)
    (ht1 : inClosedUnitHalfDisk tau₁) (ht2 : inClosedUnitHalfDisk tau₂)
    (hdeg : Matrix.CongruenceDegeneratesTo (matH13 lam mu) (matH13 tau₁ tau₂)) :
    (tau₁ = lam ∧ tau₂ = mu) ∨ (tau₁ = mu ∧ tau₂ = lam) :=
  eq_pair_of_congruenceDegeneratesTo_of_pencilPair hlam hmu
    (exists_gl_matH13_mem_pencilPairSet lam mu) ht1 ht2 (matrixPencilPoly_matH13 tau₁ tau₂) hdeg

/-- **ND9 (boundary)**: $\mathfrak{H}_{13}^{\lambda;\mu} \not\to \mathfrak{H}_{13}^{\tau;-1}$
when $\lambda, \mu \neq -1$. -/
theorem not_congruenceDegeneratesTo_h13_generic_h13_neg_one {lam mu tau : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hmu : inClosedUnitHalfDisk mu)
    (htau : inClosedUnitHalfDisk tau) (hl : lam ≠ -1) (hm : mu ≠ -1) :
    ¬ Matrix.CongruenceDegeneratesTo (matH13 lam mu) (matH13 tau (-1)) := fun hdeg ↦ by
  rcases not_congruenceDegeneratesTo_h13_generic_h13 hlam hmu htau
    inClosedUnitHalfDisk_neg_one hdeg with ⟨_, h⟩ | ⟨_, h⟩
  · exact hm h.symm
  · exact hl h.symm

/-- **ND9 (diagonal)**: $\mathfrak{H}_{13}^{\lambda;\mu} \not\to \mathfrak{H}_{13}^{\tau;\tau}$
when $\mu \neq \lambda$. -/
theorem not_congruenceDegeneratesTo_h13_generic_h13_diag {lam mu tau : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hmu : inClosedUnitHalfDisk mu)
    (htau : inClosedUnitHalfDisk tau) (hne : mu ≠ lam) :
    ¬ Matrix.CongruenceDegeneratesTo (matH13 lam mu) (matH13 tau tau) := fun hdeg ↦ by
  rcases not_congruenceDegeneratesTo_h13_generic_h13 hlam hmu htau htau hdeg with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne (h2.symm.trans h1)
  · exact hne (h1.symm.trans h2)

/-- **ND11**: Any canonical $\mathfrak{H}_{13}^{\tau_1;\tau_2}$ in the closure of
$\mathfrak{H}_{14}^\lambda$ satisfies $\{\tau_1, \tau_2\} = \{\lambda, -1\}$. -/
theorem eq_of_congruenceDegeneratesTo_h14_h13 {lam tau₁ tau₂ : ℂ}
    (hlam : inClosedUnitHalfDisk lam)
    (ht1 : inClosedUnitHalfDisk tau₁) (ht2 : inClosedUnitHalfDisk tau₂)
    (hdeg : Matrix.CongruenceDegeneratesTo (matH14 lam) (matH13 tau₁ tau₂)) :
    (tau₁ = lam ∧ tau₂ = -1) ∨ (tau₁ = -1 ∧ tau₂ = lam) :=
  eq_pair_of_congruenceDegeneratesTo_of_pencilPair hlam inClosedUnitHalfDisk_neg_one
    (exists_gl_matH14_mem_pencilPairSet lam) ht1 ht2 (matrixPencilPoly_matH13 tau₁ tau₂) hdeg

/-- **ND11 (canonical order)**: With $\tau_1 - \tau_2 \in \mathbb{C}_{\ge 0}$ and
$\lambda \neq -1$, $\mathfrak{H}_{14}^\lambda \to \mathfrak{H}_{13}^{\tau_1;\tau_2}$ forces
$\tau_1 = \lambda$ and $\tau_2 = -1$. -/
theorem eq_of_congruenceDegeneratesTo_h14_h13_canonical {lam tau₁ tau₂ : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hl : lam ≠ -1)
    (ht1 : inClosedUnitHalfDisk tau₁) (ht2 : inClosedUnitHalfDisk tau₂)
    (hord : inRightHalfPlane (tau₁ - tau₂))
    (hdeg : Matrix.CongruenceDegeneratesTo (matH14 lam) (matH13 tau₁ tau₂)) :
    tau₁ = lam ∧ tau₂ = -1 := by
  rcases eq_of_congruenceDegeneratesTo_h14_h13 hlam ht1 ht2 hdeg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd (eq_neg_one_of_neg_one_sub_inRightHalfPlane hlam hord) hl

/-- **ND11 (boundary)**: $\mathfrak{H}_{14}^\lambda \not\to \mathfrak{H}_{13}^{\mu;-1}$ for
$\lambda \neq -1$ and $\mu \neq \lambda$. -/
theorem not_congruenceDegeneratesTo_h14_h13_neg_one {lam mu : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hl : lam ≠ -1)
    (hmu : inClosedUnitHalfDisk mu) (hne : mu ≠ lam) :
    ¬ Matrix.CongruenceDegeneratesTo (matH14 lam) (matH13 mu (-1)) := fun hdeg ↦ by
  rcases eq_of_congruenceDegeneratesTo_h14_h13 hlam hmu inClosedUnitHalfDisk_neg_one hdeg with
    ⟨h1, -⟩ | ⟨-, h2⟩
  · exact hne h1
  · exact hl h2.symm

/-- **ND11 (diagonal)**: $\mathfrak{H}_{14}^\lambda \not\to \mathfrak{H}_{13}^{\mu;\mu}$ for
$\lambda \neq -1$. -/
theorem not_congruenceDegeneratesTo_h14_h13_diag {lam mu : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hl : lam ≠ -1) (hmu : inClosedUnitHalfDisk mu) :
    ¬ Matrix.CongruenceDegeneratesTo (matH14 lam) (matH13 mu mu) := fun hdeg ↦ by
  rcases eq_of_congruenceDegeneratesTo_h14_h13 hlam hmu hmu hdeg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hl (h1.symm.trans h2)
  · exact hl (h2.symm.trans h1)

/-- **ND12**: Any canonical $\mathfrak{H}_{13}^{\tau_1;\tau_2}$ in the closure of
$\mathfrak{H}_{15}$ satisfies $\tau_1 = \tau_2 = 0$. -/
theorem eq_zero_of_congruenceDegeneratesTo_h15_h13 {tau₁ tau₂ : ℂ}
    (ht1 : inClosedUnitHalfDisk tau₁) (ht2 : inClosedUnitHalfDisk tau₂)
    (hdeg : Matrix.CongruenceDegeneratesTo matH15 (matH13 tau₁ tau₂)) :
    tau₁ = 0 ∧ tau₂ = 0 := by
  rcases eq_pair_of_congruenceDegeneratesTo_of_pencilPair
    inClosedUnitHalfDisk_zero inClosedUnitHalfDisk_zero
    exists_gl_matH15_mem_pencilPairSet ht1 ht2 (matrixPencilPoly_matH13 tau₁ tau₂) hdeg with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **ND12 (boundary)**: $\mathfrak{H}_{15} \not\to \mathfrak{H}_{13}^{\lambda;-1}$. -/
theorem not_congruenceDegeneratesTo_h15_h13_neg_one {lam : ℂ} (hlam : inClosedUnitHalfDisk lam) :
    ¬ Matrix.CongruenceDegeneratesTo matH15 (matH13 lam (-1)) := fun hdeg ↦
  (by norm_num : (-1 : ℂ) ≠ 0)
    (eq_zero_of_congruenceDegeneratesTo_h15_h13 hlam inClosedUnitHalfDisk_neg_one hdeg).2

/-- **ND12 (diagonal)**: $\mathfrak{H}_{15} \not\to \mathfrak{H}_{13}^{\lambda;\lambda}$ for
$\lambda \neq 0$. -/
theorem not_congruenceDegeneratesTo_h15_h13_diag {lam : ℂ}
    (hlam : inClosedUnitHalfDisk lam) (hne : lam ≠ 0) :
    ¬ Matrix.CongruenceDegeneratesTo matH15 (matH13 lam lam) := fun hdeg ↦
  hne (eq_zero_of_congruenceDegeneratesTo_h15_h13 hlam hlam hdeg).1

end BorelPrimaryRows

/-! ### ND3 (`h09 1` $\not\to$ `h05 (lam ≠ 1), h04`) and `h07` Borel Obstructions -/

section ND3AndH07Borel

/-- The Borel-stable Zariski-closed subset `pencilPairSet 1 1 ∩ {c | c (2, 0, 4) = c (0, 2, 4)}`
used for **ND3** ($\mathfrak{H}_{09}^1 \not\to \mathfrak{H}_{05}^{\lambda \neq 1}$) and
$\mathfrak{H}_{09}^1 \not\to \mathfrak{H}_{04}$. -/
def nd3Set : Set (AlgStruct ℂ 5) :=
  {c ∈ pencilPairSet 1 1 | c (2, 0, 4) = c (0, 2, 4)}

lemma nd3Set_def : nd3Set = {c ∈ pencilPairSet 1 1 | c (2, 0, 4) = c (0, 2, 4)} := rfl

@[simp, grind =] lemma mem_nd3Set_iff {c : AlgStruct ℂ 5} :
    c ∈ nd3Set ↔ c ∈ pencilPairSet 1 1 ∧ c (2, 0, 4) = c (0, 2, 4) := Iff.rfl

/-- `nd3Set` is Zariski-closed in `AlgStruct ℂ 5`. -/
theorem isZariskiClosed_nd3Set : IsZariskiClosed nd3Set := by
  have heq :
      nd3Set = pencilPairSet 1 1 ∩ {c : AlgStruct ℂ 5 | c (2, 0, 4) = 1 * c (0, 2, 4)} := by
    ext c; simp
  rw [heq]
  exact isZariskiClosed_inter (isZariskiClosed_pencilPairSet 1 1)
    (isZariskiClosed_coord_eq_mul (2, 0, 4) (0, 2, 4) 1)

/-- `nd3Set` is stable under `lowerBorelGL ℂ 5`. -/
theorem lowerBorelStable_nd3Set :
    ∀ b ∈ lowerBorelGL ℂ 5, ∀ c ∈ nd3Set, conjAction b c ∈ nd3Set := by
  intro b hb c ⟨hc, h20⟩
  exact ⟨lowerBorelStable_pencilPairSet 1 1 b hb c hc,
    (conjAction_lowerBorel_pencilPair_entries hb hc).2.2.2.2.2.2.2.2.2.2 rfl rfl h20⟩

/-- The Borel-stable Zariski-closed subset `nd3Set ∩ {c | c (0, 3, 4) = 0 ∧ c (1, 2, 4) = 0}`
separating $\mathfrak{H}_{07}$ from $\mathfrak{H}_{05}^{-1}$ and $\mathfrak{H}_{04}$. -/
def h07BorelSet : Set (AlgStruct ℂ 5) :=
  {c ∈ nd3Set | c (0, 3, 4) = 0 ∧ c (1, 2, 4) = 0}

lemma h07BorelSet_def : h07BorelSet = {c ∈ nd3Set | c (0, 3, 4) = 0 ∧ c (1, 2, 4) = 0} := rfl

@[simp, grind =] lemma mem_h07BorelSet_iff {c : AlgStruct ℂ 5} :
    c ∈ h07BorelSet ↔ c ∈ nd3Set ∧ c (0, 3, 4) = 0 ∧ c (1, 2, 4) = 0 := Iff.rfl

/-- `h07BorelSet` is Zariski-closed in `AlgStruct ℂ 5`. -/
theorem isZariskiClosed_h07BorelSet : IsZariskiClosed h07BorelSet := by
  have heq : h07BorelSet = nd3Set ∩
      ({c : AlgStruct ℂ 5 | c (0, 3, 4) = 0 * c (0, 3, 4)} ∩
        {c : AlgStruct ℂ 5 | c (1, 2, 4) = 0 * c (1, 2, 4)}) := by
    ext c; simp [and_assoc]
  rw [heq]
  exact isZariskiClosed_inter isZariskiClosed_nd3Set
    (isZariskiClosed_inter (isZariskiClosed_coord_eq_mul (0, 3, 4) (0, 3, 4) 0)
      (isZariskiClosed_coord_eq_mul (1, 2, 4) (1, 2, 4) 0))

/-- `h07BorelSet` is stable under `lowerBorelGL ℂ 5`. -/
theorem lowerBorelStable_h07BorelSet :
    ∀ b ∈ lowerBorelGL ℂ 5, ∀ c ∈ h07BorelSet, conjAction b c ∈ h07BorelSet := by
  intro b hb c ⟨hcnd, h03, h12⟩
  have hent := conjAction_lowerBorel_pencilPair_entries hb hcnd.1
  refine ⟨lowerBorelStable_nd3Set b hb c hcnd, ?_, ?_⟩
  · rw [hent.2.2.2.2.2.2.2.2.1, h03, mul_zero]
  · rw [hent.2.2.2.2.2.2.2.2.2.1, h12, mul_zero]

end ND3AndH07Borel

end Papers.arxiv_2406_07557
