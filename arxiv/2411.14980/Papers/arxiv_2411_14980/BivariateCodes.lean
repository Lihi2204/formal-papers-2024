module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Gómez-Vilardebó, Burak Hasırcıoğlu,
   Deniz Gündüz, "Generalized Multivariate Polynomial Codes for Distributed Matrix-Matrix
   Multiplication", arXiv:2411.14980 (v1), https://arxiv.org/abs/2411.14980v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MvPolynomial.CartesianLagrange
public import Papers.arxiv_2411_14980.BlockPartition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Polynomial Codes (Bi0 and Bi2)

This module formalizes Section IV-A ("Bivariate Polynomial Codes") and Rows 2–3 (`Bi0` and `Bi2`)
of Table I from `arXiv:2411.14980v1` under standard Lean axioms. In `Bi0`, `M₀` is encoded
bivariately in `(x, y)` and `M₁` univariately in `y`; `bi0ProdPoly M₀ M₁` has degrees `< p₀` in
`x` and `< p₂ * p₁ + p₁ - 1` in `y`, carrying `blockOfProdMatrix (M₀ * M₁) n₀ n₂` at
`x ^ n₀ * y ^ (p₁ - 1 + n₂ * p₁)`. Cartesian interpolation on `sX ×ˢ sY` recovers `M₀ * M₁` with
`R₁ = sY.card`. Dual `Bi2` swaps `M₀` and `M₁` (`p₀ ↔ p₂`) via transpose duality
`(bi2ProdPoly M₀ M₁)ᵀ = bi0ProdPoly M₁ᵀ M₀ᵀ`.

## Main declarations

- `Bi0` scheme: `bi0EncodePoly₀`, `bi0EncodePoly₁`, `bi0ProdPoly`, `bi0Eval₀`, `bi0Eval₁`,
  `bi0ProdPoly_coeff_target`, `bi0ProdPoly_degreeOf_zero_lt`, `bi0ProdPoly_degreeOf_one_lt`,
  `bi0DecodePoly`, `bi0DecodeMatrix`, `bi0DecodeMatrix_eq_mul` (in `Papers.arxiv_2411_14980`).
- Dual `Bi2` scheme: `bi2EncodePoly₀`, `bi2EncodePoly₁`, `bi2ProdPoly`, `bi2Eval₀`, `bi2Eval₁`,
  `transpose_bi2ProdPoly`, `bi2ProdPoly_coeff_target`, `bi2DecodePoly`, `bi2DecodeMatrix`, and
  `bi2DecodeMatrix_eq_mul`.
- Thresholds & overheads: `bi0RecoveryThreshold`, `bi0UploadCount₀`, `bi0UploadCount₁`,
  `bi2RecoveryThreshold`, `bi2UploadCount₀`, `bi2UploadCount₁`, Table I Rows 2–3 identities, and
  errata witnesses (`erratum_bi0UploadCount₀_ne_triRecoveryThreshold`, `erratum_tableI_bi0_swap`,
  `erratum_tableI_bi2_swap`).

## Source correspondence

- Section IV-A (`Bi0`, lines 543–581) and (`Bi2`, lines 587–590); Table I, Rows 2–3 (lines 274,
  276): `bi0*`, `bi2*`, and errata witnesses.

## Formalization Notes

- Section IV-A, lines 563–564: writes `R₀^{Bi0} = R_{th}^{Tri}` and `R₁^{Bi0} = R_{th}^{Tri} / p₀`
  instead of `R_{th}^{Bi0}` (`10 ≠ 12` and `5 ≠ 6` at `(2, 2, 2)`,
  `erratum_bi0UploadCount₀_ne_triRecoveryThreshold`).
- Table I, Rows 2–3 (lines 274, 276): swaps `(δ, δ_{u,0}, δ_{u,1})` between `Bi0` and `Bi2`,
  contradicting lines 572–575, 587–590, and Eqs. (2), (4), (5) (`erratum_tableI_bi0_swap`,
  `erratum_tableI_bi2_swap` at `(2, 2, 3)`).
-/

public section

namespace Papers.arxiv_2411_14980

open scoped Matrix
open MvPolynomial PaperLib.MvPolynomial

section BivariateHelpers

private lemma c_mul_X0_X1 {R : Type*} [CommSemiring R] (c : R) (a b : ℕ) :
    C c * X (0 : Fin 2) ^ a * X (1 : Fin 2) ^ b =
      monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
  rw [mul_assoc, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
    C_mul_monomial, mul_one]

private lemma c_mul_X1 {R : Type*} [CommSemiring R] (c : R) (b : ℕ) :
    C c * X (1 : Fin 2) ^ b = monomial (Finsupp.single 1 b) c := by
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one]

private lemma degreeOf_monomial_le {σ R : Type*} [CommSemiring R] (s : σ →₀ ℕ) (c : R) (i : σ) :
    (monomial s c).degreeOf i ≤ s i := by
  rw [degreeOf_le_iff]; intro m hm
  simp [Finset.mem_singleton.mp (support_monomial_subset hm)]

private lemma degreeOf_sum₂_le {σ R α β : Type*} [CommSemiring R] (s : Finset α)
    (t : Finset β) (f : α → β → MvPolynomial σ R) (v : σ) (d : ℕ)
    (h : ∀ a ∈ s, ∀ b ∈ t, (f a b).degreeOf v ≤ d) :
    (∑ a ∈ s, ∑ b ∈ t, f a b).degreeOf v ≤ d :=
  (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a ha ↦
    (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b hb ↦ h a ha b hb))

private lemma bi0_exponent_eq_iff {p₁ b₁ b₁' b₂ n₂ : ℕ} (hb₁ : b₁ < p₁) (hb₁' : b₁' < p₁) :
    (p₁ - 1 - b₁) + (b₂ * p₁ + b₁') = p₁ - 1 + n₂ * p₁ ↔ b₂ = n₂ ∧ b₁' = b₁ := by
  constructor
  · intro h
    have hp₁ : 0 < p₁ := lt_of_le_of_lt (Nat.zero_le _) hb₁
    have hmul : p₁ * b₂ + b₁' = p₁ * n₂ + b₁ := by
      have h1 : b₂ * p₁ + b₁' = n₂ * p₁ + b₁ := by omega
      rwa [mul_comm p₁, mul_comm p₁ n₂]
    have hdiv := congrArg (· / p₁) hmul; have hmod := congrArg (· % p₁) hmul
    rw [Nat.mul_add_div hp₁, Nat.mul_add_div hp₁, Nat.div_eq_of_lt hb₁',
      Nat.div_eq_of_lt hb₁] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb₁', Nat.mod_eq_of_lt hb₁] at hmod
    exact ⟨by omega, hmod⟩
  · rintro ⟨rfl, rfl⟩; omega

private lemma blockOfProdMatrix_transpose {p₀ p₂ m₀ m₂ : ℕ} {R : Type*}
    (M : Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) R) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    blockOfProdMatrix Mᵀ n₂ n₀ = (blockOfProdMatrix M n₀ n₂)ᵀ := by ext i j; simp

end BivariateHelpers

/-! ### Bi0 Bivariate Polynomial Code -/

section Bi0

variable {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} {R : Type*} [CommSemiring R]

/-- Bivariate `Bi0` encoding polynomial for `M₀` in `(x, y) = (X 0, X 1)`. -/
noncomputable def bi0EncodePoly₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) :
    Matrix (Fin m₀) (Fin m₁) (MvPolynomial (Fin 2) R) := Matrix.of fun i j ↦ ∑ b₀ : Fin p₀,
  ∑ b₁ : Fin p₁, C (blockOfMatrix₀ M₀ b₀ b₁ i j) * X 0 ^ b₀.1 * X 1 ^ (p₁ - 1 - b₁.1)
@[simp] theorem bi0EncodePoly₀_apply (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (i : Fin m₀) (j : Fin m₁) : bi0EncodePoly₀ M₀ i j = ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      C (blockOfMatrix₀ M₀ b₀ b₁ i j) * X 0 ^ b₀.1 * X 1 ^ (p₁ - 1 - b₁.1) := by rfl
/-- Univariate `Bi0` encoding polynomial for `M₁` in `y = X 1`. -/
noncomputable def bi0EncodePoly₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    Matrix (Fin m₁) (Fin m₂) (MvPolynomial (Fin 2) R) := Matrix.of fun i j ↦
  ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁, C (blockOfMatrix₁ M₁ b₁ b₂ i j) * X 1 ^ (b₂.1 * p₁ + b₁.1)
@[simp] theorem bi0EncodePoly₁_apply (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (i : Fin m₁) (j : Fin m₂) : bi0EncodePoly₁ M₁ i j = ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      C (blockOfMatrix₁ M₁ b₁ b₂ i j) * X 1 ^ (b₂.1 * p₁ + b₁.1) := by rfl
/-- Coded matrix product polynomial `bi0EncodePoly₀ M₀ * bi0EncodePoly₁ M₁`. -/
noncomputable def bi0ProdPoly (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    Matrix (Fin m₀) (Fin m₂) (MvPolynomial (Fin 2) R) := bi0EncodePoly₀ M₀ * bi0EncodePoly₁ M₁
theorem bi0ProdPoly_def (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    bi0ProdPoly M₀ M₁ = bi0EncodePoly₀ M₀ * bi0EncodePoly₁ M₁ := by rfl
theorem bi0ProdPoly_apply (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    bi0ProdPoly M₀ M₁ i j = ∑ k : Fin m₁, bi0EncodePoly₀ M₀ i k * bi0EncodePoly₁ M₁ k j := by
  rw [bi0ProdPoly_def, Matrix.mul_apply]

/-- Worker-side evaluation of `bi0EncodePoly₀ M₀` at `(x, y)`. -/
def bi0Eval₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x y : R) :
    Matrix (Fin m₀) (Fin m₁) R := Matrix.of fun i j ↦ ∑ b₀ : Fin p₀,
  ∑ b₁ : Fin p₁, blockOfMatrix₀ M₀ b₀ b₁ i j * x ^ b₀.1 * y ^ (p₁ - 1 - b₁.1)
@[simp] theorem bi0Eval₀_apply (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (x y : R)
    (i : Fin m₀) (j : Fin m₁) : bi0Eval₀ M₀ x y i j = ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      blockOfMatrix₀ M₀ b₀ b₁ i j * x ^ b₀.1 * y ^ (p₁ - 1 - b₁.1) := by rfl
/-- Worker-side evaluation of `bi0EncodePoly₁ M₁` depending solely on `y`. -/
def bi0Eval₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (y : R) :
    Matrix (Fin m₁) (Fin m₂) R := Matrix.of fun i j ↦
  ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁, blockOfMatrix₁ M₁ b₁ b₂ i j * y ^ (b₂.1 * p₁ + b₁.1)
@[simp] theorem bi0Eval₁_apply (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (y : R)
    (i : Fin m₁) (j : Fin m₂) : bi0Eval₁ M₁ y i j = ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      blockOfMatrix₁ M₁ b₁ b₂ i j * y ^ (b₂.1 * p₁ + b₁.1) := by rfl

/-- Evaluating `bi0EncodePoly₀ M₀` at `![x, y]` recovers `bi0Eval₀ M₀ x y`. -/
@[simp] theorem map_eval_bi0EncodePoly₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (x y : R) : (bi0EncodePoly₀ M₀).map (eval ![x, y]) = bi0Eval₀ M₀ x y := by
  ext i j; simp [map_sum, map_mul, map_pow, eval_C, eval_X]
/-- Evaluating `bi0EncodePoly₁ M₁` at `![x, y]` depends only on `y` and equals `bi0Eval₁ M₁ y`. -/
@[simp] theorem map_eval_bi0EncodePoly₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (x y : R) : (bi0EncodePoly₁ M₁).map (eval ![x, y]) = bi0Eval₁ M₁ y := by
  ext i j; simp [map_sum, map_mul, map_pow, eval_C, eval_X]
/-- Evaluating `bi0ProdPoly M₀ M₁` at `![x, y]` yields `bi0Eval₀ M₀ x y * bi0Eval₁ M₁ y`. -/
theorem map_eval_bi0ProdPoly (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (x y : R) :
    (bi0ProdPoly M₀ M₁).map (eval ![x, y]) = bi0Eval₀ M₀ x y * bi0Eval₁ M₁ y := by
  ext i j; simp [bi0ProdPoly_apply, Matrix.mul_apply, map_sum, map_mul, map_pow, eval_C, eval_X]

private lemma coeff_bi0_term
    (a b : R) (b₀ n₀ : Fin p₀) (b₁ b₁' : Fin p₁) (b₂ n₂ : Fin p₂) :
    ((C a * X (0 : Fin 2) ^ b₀.1 * X (1 : Fin 2) ^ (p₁ - 1 - b₁.1)) *
        (C b * X (1 : Fin 2) ^ (b₂.1 * p₁ + b₁'.1))).coeff
      (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1 + n₂.1 * p₁)) =
    if b₀ = n₀ ∧ b₂ = n₂ ∧ b₁' = b₁ then a * b else 0 := by
  have hprod : (C a * X (0 : Fin 2) ^ b₀.1 * X (1 : Fin 2) ^ (p₁ - 1 - b₁.1)) *
      (C b * X (1 : Fin 2) ^ (b₂.1 * p₁ + b₁'.1)) =
      C (a * b) * X (0 : Fin 2) ^ b₀.1 * X (1 : Fin 2) ^ ((p₁ - 1 - b₁.1) +
        (b₂.1 * p₁ + b₁'.1)) := by rw [map_mul, pow_add]; ring
  have hexp : Finsupp.single (0 : Fin 2) b₀.1 +
      Finsupp.single 1 ((p₁ - 1 - b₁.1) + (b₂.1 * p₁ + b₁'.1)) =
      Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1 + n₂.1 * p₁) ↔
      b₀ = n₀ ∧ b₂ = n₂ ∧ b₁' = b₁ := by
    rw [Finsupp.ext_iff]; constructor
    · intro h; have h0 := h 0; have h1 := h 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, add_zero, zero_add,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0 h1
      have h12 := (bi0_exponent_eq_iff b₁.isLt b₁'.isLt).mp h1
      exact ⟨Fin.ext h0, Fin.ext h12.1, Fin.ext h12.2⟩
    · rintro ⟨rfl, rfl, rfl⟩ t
      fin_cases t <;> simp [(bi0_exponent_eq_iff b₁'.isLt b₁'.isLt).mpr ⟨rfl, rfl⟩]
  rw [hprod, c_mul_X0_X1, coeff_monomial, if_congr hexp rfl rfl]

/-- Coefficient extraction for `Bi0`: the `x ^ n₀ * y ^ (p₁ - 1 + n₂ * p₁)` coefficient of
`bi0ProdPoly M₀ M₁` equals `blockOfProdMatrix (M₀ * M₁) n₀ n₂`. -/
theorem bi0ProdPoly_coeff_target (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (n₀ : Fin p₀) (n₂ : Fin p₂)
    (i : Fin m₀) (j : Fin m₂) : (bi0ProdPoly M₀ M₁ i j).coeff
      (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1 + n₂.1 * p₁)) =
      blockOfProdMatrix (M₀ * M₁) n₀ n₂ i j := by
  rw [bi0ProdPoly_apply, blockOfProdMatrix_mul, Matrix.sum_apply, coeff_sum]
  have hk (k : Fin m₁) : (bi0EncodePoly₀ M₀ i k * bi0EncodePoly₁ M₁ k j).coeff
      (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1 + n₂.1 * p₁)) =
      ∑ n₁ : Fin p₁, blockOfMatrix₀ M₀ n₀ n₁ i k * blockOfMatrix₁ M₁ n₁ n₂ k j := by
    simp only [bi0EncodePoly₀_apply, bi0EncodePoly₁_apply, Finset.sum_mul, Finset.mul_sum,
      coeff_sum, coeff_bi0_term]
    rw [Finset.sum_eq_single n₂]
    · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_; rw [Finset.sum_eq_single n₀] <;> simp +contextual
    · intro b₂ _ hb₂; simp [hb₂]
    · simp
  trans ∑ k : Fin m₁, ∑ n₁ : Fin p₁, blockOfMatrix₀ M₀ n₀ n₁ i k * blockOfMatrix₁ M₁ n₁ n₂ k j
  · exact Finset.sum_congr rfl fun k _ ↦ hk k
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Matrix.mul_apply.symm

/-- Matrix-level version of `bi0ProdPoly_coeff_target`. -/
theorem map_coeff_bi0ProdPoly_target (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    (bi0ProdPoly M₀ M₁).map (fun p ↦ p.coeff
        (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1 + n₂.1 * p₁))) =
      blockOfProdMatrix (M₀ * M₁) n₀ n₂ := by
  ext i j; exact bi0ProdPoly_coeff_target M₀ M₁ n₀ n₂ i j

/-- Each entry of `bi0ProdPoly M₀ M₁` has degree at most `p₀ - 1` in variable `0` (`x`). -/
theorem bi0ProdPoly_degreeOf_zero_le (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (bi0ProdPoly M₀ M₁ i j).degreeOf 0 ≤ p₀ - 1 := by
  rw [bi0ProdPoly_apply]
  refine (degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun k _ ↦ (degreeOf_mul_le 0 _ _).trans ?_)
  have h0 : (bi0EncodePoly₀ M₀ i k).degreeOf 0 ≤ p₀ - 1 := by
    rw [bi0EncodePoly₀_apply]; refine degreeOf_sum₂_le _ _ _ 0 (p₀ - 1) fun b₀ _ b₁ _ ↦ ?_
    rw [c_mul_X0_X1]
    exact (degreeOf_monomial_le _ _ _).trans (by simpa using Nat.le_pred_of_lt b₀.isLt)
  have h1 : (bi0EncodePoly₁ M₁ k j).degreeOf 0 ≤ 0 := by
    rw [bi0EncodePoly₁_apply]; refine degreeOf_sum₂_le _ _ _ 0 0 fun b₂ _ b₁ _ ↦ ?_
    rw [c_mul_X1]; exact (degreeOf_monomial_le _ _ _).trans (by simp)
  exact add_le_add h0 h1
/-- Each entry of `bi0ProdPoly M₀ M₁` has degree `< p₀` in variable `0` (`x`) when `0 < p₀`. -/
theorem bi0ProdPoly_degreeOf_zero_lt (hp₀ : 0 < p₀)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (bi0ProdPoly M₀ M₁ i j).degreeOf 0 < p₀ :=
  lt_of_le_of_lt (bi0ProdPoly_degreeOf_zero_le M₀ M₁ i j) (Nat.sub_lt hp₀ zero_lt_one)

/-- Each entry of `bi0ProdPoly M₀ M₁` has degree `≤ p₂ * p₁ + p₁ - 2` in variable `1` (`y`). -/
theorem bi0ProdPoly_degreeOf_one_le (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (bi0ProdPoly M₀ M₁ i j).degreeOf 1 ≤ p₂ * p₁ + p₁ - 2 := by
  rw [bi0ProdPoly_apply]
  refine (degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun k _ ↦ (degreeOf_mul_le 1 _ _).trans ?_)
  have h0 : (bi0EncodePoly₀ M₀ i k).degreeOf 1 ≤ p₁ - 1 := by
    rw [bi0EncodePoly₀_apply]; refine degreeOf_sum₂_le _ _ _ 1 (p₁ - 1) fun b₀ _ b₁ _ ↦ ?_
    rw [c_mul_X0_X1]; exact (degreeOf_monomial_le _ _ _).trans (by simp)
  have h1 : (bi0EncodePoly₁ M₁ k j).degreeOf 1 ≤ p₂ * p₁ - 1 := by
    rw [bi0EncodePoly₁_apply]; refine degreeOf_sum₂_le _ _ _ 1 (p₂ * p₁ - 1) fun b₂ _ b₁ _ ↦ ?_
    rw [c_mul_X1]; refine (degreeOf_monomial_le _ _ _).trans ?_
    simp only [Finsupp.single_eq_same]
    have hmul : b₂.1 * p₁ ≤ (p₂ - 1) * p₁ := Nat.mul_le_mul_right p₁ (Nat.le_pred_of_lt b₂.isLt)
    rw [Nat.sub_one_mul] at hmul
    have hmul_pos : p₁ ≤ p₂ * p₁ := Nat.le_mul_of_pos_left p₁ hp₂
    have hb₁ : b₁.1 ≤ p₁ - 1 := Nat.le_pred_of_lt b₁.isLt; omega
  have hpos : 1 ≤ p₂ * p₁ := Nat.mul_pos hp₂ hp₁; exact (add_le_add h0 h1).trans (by omega)
/-- Each entry of `bi0ProdPoly M₀ M₁` has degree `< p₂ * p₁ + p₁ - 1` in variable `1` (`y`). -/
theorem bi0ProdPoly_degreeOf_one_lt (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (bi0ProdPoly M₀ M₁ i j).degreeOf 1 < p₂ * p₁ + p₁ - 1 :=
  lt_of_le_of_lt (bi0ProdPoly_degreeOf_one_le hp₁ hp₂ M₀ M₁ i j)
    (Nat.sub_lt_sub_left (by nlinarith) one_lt_two)

end Bi0

section Bi0Decode

variable {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} {K ι₀ ι₁ : Type*} [Field K] [DecidableEq ι₀] [DecidableEq ι₁]

/-- Interpolate the entrywise bivariate polynomial matrix over `K` on `sX ×ˢ sY`. -/
noncomputable def bi0DecodePoly (sX : Finset ι₀) (sY : Finset ι₁) (vX : ι₀ → K) (vY : ι₁ → K)
    (evals : ι₀ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) :
    Matrix (Fin m₀) (Fin m₂) (MvPolynomial (Fin 2) K) :=
  Matrix.of fun i j ↦ bivariateLagrange sX sY vX vY fun x y ↦ evals x y i j
theorem bi0DecodePoly_def (sX : Finset ι₀) (sY : Finset ι₁) (vX : ι₀ → K) (vY : ι₁ → K)
    (evals : ι₀ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) : bi0DecodePoly sX sY vX vY evals =
      Matrix.of fun i j ↦ bivariateLagrange sX sY vX vY fun x y ↦ evals x y i j := by rfl
@[simp] theorem bi0DecodePoly_apply (sX : Finset ι₀) (sY : Finset ι₁) (vX : ι₀ → K)
    (vY : ι₁ → K) (evals : ι₀ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) (i : Fin m₀) (j : Fin m₂) :
    bi0DecodePoly sX sY vX vY evals i j =
      bivariateLagrange sX sY vX vY fun x y ↦ evals x y i j := by rfl

/-- Decode `M₀ * M₁` from `Bi0` Cartesian-grid evaluations `evals` via `bivariateLagrange`. -/
noncomputable def bi0DecodeMatrix (p₀ p₁ p₂ : ℕ) (sX : Finset ι₀) (sY : Finset ι₁)
    (vX : ι₀ → K) (vY : ι₁ → K) (evals : ι₀ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) :
    Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) K := matrixOfProdBlocks fun n₀ n₂ ↦
  (bi0DecodePoly sX sY vX vY evals).map
    (fun p ↦ p.coeff (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1 + n₂.1 * p₁)))
theorem bi0DecodeMatrix_def (p₀ p₁ p₂ : ℕ) (sX : Finset ι₀) (sY : Finset ι₁)
    (vX : ι₀ → K) (vY : ι₁ → K) (evals : ι₀ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) :
    bi0DecodeMatrix p₀ p₁ p₂ sX sY vX vY evals = matrixOfProdBlocks fun n₀ n₂ ↦
      (bi0DecodePoly sX sY vX vY evals).map (fun p ↦
        p.coeff (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1 + n₂.1 * p₁))) := by rfl
@[simp] theorem blockOfProdMatrix_bi0DecodeMatrix (sX : Finset ι₀) (sY : Finset ι₁)
    (vX : ι₀ → K) (vY : ι₁ → K) (evals : ι₀ → ι₁ → Matrix (Fin m₀) (Fin m₂) K)
    (n₀ : Fin p₀) (n₂ : Fin p₂) : blockOfProdMatrix
      (bi0DecodeMatrix p₀ p₁ p₂ sX sY vX vY evals) n₀ n₂ = (bi0DecodePoly sX sY vX vY evals).map
        (fun p ↦ p.coeff (Finsupp.single 0 n₀.1 + Finsupp.single 1 (p₁ - 1 + n₂.1 * p₁))) := by
  rw [bi0DecodeMatrix_def, blockOfProdMatrix_matrixOfProdBlocks]

/-- Bivariate Lagrange interpolation reconstructs `bi0ProdPoly M₀ M₁` on `sX ×ˢ sY`. -/
theorem bi0DecodePoly_eq_bi0ProdPoly (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {sX : Finset ι₀} {sY : Finset ι₁} {vX : ι₀ → K} {vY : ι₁ → K}
    (hsX : p₀ ≤ sX.card) (hsY : p₂ * p₁ + p₁ - 1 ≤ sY.card) (hvX : Set.InjOn vX sX)
    (hvY : Set.InjOn vY sY) (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K)
    {evals : ι₀ → ι₁ → Matrix (Fin m₀) (Fin m₂) K}
    (heval : ∀ x ∈ sX, ∀ y ∈ sY, evals x y = bi0Eval₀ M₀ (vX x) (vY y) * bi0Eval₁ M₁ (vY y)) :
    bi0DecodePoly sX sY vX vY evals = bi0ProdPoly M₀ M₁ := by
  refine Matrix.ext fun i j ↦ ?_; rw [bi0DecodePoly_apply]
  have hsX_ne : sX.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hp₀ hsX)
  have hsY_ne : sY.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.sub_pos_of_lt (by nlinarith)) hsY)
  refine eq_of_degreeOf_lt_of_eval_fin2_eq hvX hvY
    (degreeOf_bivariateLagrange_zero_lt hvX hvY _ hsX_ne)
    (degreeOf_bivariateLagrange_one_lt hvX hvY _ hsY_ne)
    (lt_of_lt_of_le (bi0ProdPoly_degreeOf_zero_lt hp₀ M₀ M₁ i j) hsX)
    (lt_of_lt_of_le (bi0ProdPoly_degreeOf_one_lt hp₁ hp₂ M₀ M₁ i j) hsY) fun x hx y hy ↦ ?_
  rw [eval_bivariateLagrange_at_node hvX hvY _ hx hy, heval x hx y hy]
  exact (congrFun (congrFun (map_eval_bi0ProdPoly M₀ M₁ (vX x) (vY y)) i) j).symm

/-- Exact decoding for `Bi0` from any matching worker evaluations on `sX ×ˢ sY`. -/
theorem bi0DecodeMatrix_eq_mul_of_evals (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {sX : Finset ι₀} {sY : Finset ι₁} {vX : ι₀ → K} {vY : ι₁ → K}
    (hsX : p₀ ≤ sX.card) (hsY : p₂ * p₁ + p₁ - 1 ≤ sY.card) (hvX : Set.InjOn vX sX)
    (hvY : Set.InjOn vY sY) (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K)
    {evals : ι₀ → ι₁ → Matrix (Fin m₀) (Fin m₂) K}
    (heval : ∀ x ∈ sX, ∀ y ∈ sY, evals x y = bi0Eval₀ M₀ (vX x) (vY y) * bi0Eval₁ M₁ (vY y)) :
    bi0DecodeMatrix p₀ p₁ p₂ sX sY vX vY evals = M₀ * M₁ :=
  ext_prodBlocks fun n₀ n₂ ↦ by rw [blockOfProdMatrix_bi0DecodeMatrix,
    bi0DecodePoly_eq_bi0ProdPoly hp₀ hp₁ hp₂ hsX hsY hvX hvY M₀ M₁ heval,
    map_coeff_bi0ProdPoly_target]

/-- Exact decoding theorem for `Bi0` over `sX ×ˢ sY` (`p₀ ≤ sX.card`,
`p₂ * p₁ + p₁ - 1 ≤ sY.card`). -/
theorem bi0DecodeMatrix_eq_mul (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {sX : Finset ι₀} {sY : Finset ι₁} {vX : ι₀ → K} {vY : ι₁ → K}
    (hsX : p₀ ≤ sX.card) (hsY : p₂ * p₁ + p₁ - 1 ≤ sY.card) (hvX : Set.InjOn vX sX)
    (hvY : Set.InjOn vY sY) (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K) :
    bi0DecodeMatrix p₀ p₁ p₂ sX sY vX vY
        (fun x y ↦ bi0Eval₀ M₀ (vX x) (vY y) * bi0Eval₁ M₁ (vY y)) = M₀ * M₁ :=
  bi0DecodeMatrix_eq_mul_of_evals hp₀ hp₁ hp₂ hsX hsY hvX hvY M₀ M₁ fun _ _ _ _ ↦ rfl

end Bi0Decode

/-! ### Dual Bi2 Bivariate Polynomial Code and Transpose Duality -/

section Bi2

variable {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} {R : Type*} [CommSemiring R]

/-- Univariate `Bi2` encoding polynomial for `M₀` in `y = X 1`. -/
noncomputable def bi2EncodePoly₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) :
    Matrix (Fin m₀) (Fin m₁) (MvPolynomial (Fin 2) R) := Matrix.of fun i j ↦
  ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁, C (blockOfMatrix₀ M₀ b₀ b₁ i j) * X 1 ^ (b₀.1 * p₁ + b₁.1)
@[simp] theorem bi2EncodePoly₀_apply (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (i : Fin m₀) (j : Fin m₁) : bi2EncodePoly₀ M₀ i j = ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      C (blockOfMatrix₀ M₀ b₀ b₁ i j) * X 1 ^ (b₀.1 * p₁ + b₁.1) := by rfl
/-- Bivariate `Bi2` encoding polynomial for `M₁` in `(z, y) = (X 0, X 1)`. -/
noncomputable def bi2EncodePoly₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    Matrix (Fin m₁) (Fin m₂) (MvPolynomial (Fin 2) R) := Matrix.of fun i j ↦ ∑ b₂ : Fin p₂,
  ∑ b₁ : Fin p₁, C (blockOfMatrix₁ M₁ b₁ b₂ i j) * X 0 ^ b₂.1 * X 1 ^ (p₁ - 1 - b₁.1)
@[simp] theorem bi2EncodePoly₁_apply (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (i : Fin m₁) (j : Fin m₂) : bi2EncodePoly₁ M₁ i j = ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      C (blockOfMatrix₁ M₁ b₁ b₂ i j) * X 0 ^ b₂.1 * X 1 ^ (p₁ - 1 - b₁.1) := by rfl
/-- Coded matrix product polynomial `bi2EncodePoly₀ M₀ * bi2EncodePoly₁ M₁` for `Bi2`. -/
noncomputable def bi2ProdPoly (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    Matrix (Fin m₀) (Fin m₂) (MvPolynomial (Fin 2) R) := bi2EncodePoly₀ M₀ * bi2EncodePoly₁ M₁
theorem bi2ProdPoly_def (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    bi2ProdPoly M₀ M₁ = bi2EncodePoly₀ M₀ * bi2EncodePoly₁ M₁ := by rfl
theorem bi2ProdPoly_apply (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    bi2ProdPoly M₀ M₁ i j = ∑ k : Fin m₁, bi2EncodePoly₀ M₀ i k * bi2EncodePoly₁ M₁ k j := by
  rw [bi2ProdPoly_def, Matrix.mul_apply]

/-- Worker-side evaluation of `bi2EncodePoly₀ M₀` depending solely on `y`. -/
def bi2Eval₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (y : R) :
    Matrix (Fin m₀) (Fin m₁) R := Matrix.of fun i j ↦
  ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁, blockOfMatrix₀ M₀ b₀ b₁ i j * y ^ (b₀.1 * p₁ + b₁.1)
@[simp] theorem bi2Eval₀_apply (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (y : R)
    (i : Fin m₀) (j : Fin m₁) : bi2Eval₀ M₀ y i j = ∑ b₀ : Fin p₀, ∑ b₁ : Fin p₁,
      blockOfMatrix₀ M₀ b₀ b₁ i j * y ^ (b₀.1 * p₁ + b₁.1) := by rfl
/-- Worker-side evaluation of `bi2EncodePoly₁ M₁` at `(z, y)`. -/
def bi2Eval₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (z y : R) :
    Matrix (Fin m₁) (Fin m₂) R := Matrix.of fun i j ↦ ∑ b₂ : Fin p₂,
  ∑ b₁ : Fin p₁, blockOfMatrix₁ M₁ b₁ b₂ i j * z ^ b₂.1 * y ^ (p₁ - 1 - b₁.1)
@[simp] theorem bi2Eval₁_apply (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (z y : R)
    (i : Fin m₁) (j : Fin m₂) : bi2Eval₁ M₁ z y i j = ∑ b₂ : Fin p₂, ∑ b₁ : Fin p₁,
      blockOfMatrix₁ M₁ b₁ b₂ i j * z ^ b₂.1 * y ^ (p₁ - 1 - b₁.1) := by rfl

/-- Transpose duality: `(bi2EncodePoly₀ M₀)ᵀ = bi0EncodePoly₁ M₀ᵀ`. -/
theorem transpose_bi2EncodePoly₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) :
    (bi2EncodePoly₀ M₀)ᵀ = bi0EncodePoly₁ M₀ᵀ := by ext i j; simp
/-- Transpose duality: `(bi2EncodePoly₁ M₁)ᵀ = bi0EncodePoly₀ M₁ᵀ`. -/
theorem transpose_bi2EncodePoly₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    (bi2EncodePoly₁ M₁)ᵀ = bi0EncodePoly₀ M₁ᵀ := by ext i j; simp
/-- Transpose duality: `(bi2ProdPoly M₀ M₁)ᵀ = bi0ProdPoly M₁ᵀ M₀ᵀ`. -/
theorem transpose_bi2ProdPoly (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) :
    (bi2ProdPoly M₀ M₁)ᵀ = bi0ProdPoly M₁ᵀ M₀ᵀ := by
  rw [bi2ProdPoly_def, Matrix.transpose_mul, transpose_bi2EncodePoly₁, transpose_bi2EncodePoly₀,
    bi0ProdPoly_def]
/-- Transpose duality for `bi2Eval₀`: `(bi2Eval₀ M₀ y)ᵀ = bi0Eval₁ M₀ᵀ y`. -/
theorem transpose_bi2Eval₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R) (y : R) :
    (bi2Eval₀ M₀ y)ᵀ = bi0Eval₁ M₀ᵀ y := by ext i j; simp
/-- Transpose duality for `bi2Eval₁`: `(bi2Eval₁ M₁ z y)ᵀ = bi0Eval₀ M₁ᵀ z y`. -/
theorem transpose_bi2Eval₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (z y : R) :
    (bi2Eval₁ M₁ z y)ᵀ = bi0Eval₀ M₁ᵀ z y := by ext i j; simp

/-- Evaluating `bi2EncodePoly₀ M₀` at `![z, y]` depends only on `y` and equals `bi2Eval₀ M₀ y`. -/
@[simp] theorem map_eval_bi2EncodePoly₀ (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (z y : R) : (bi2EncodePoly₀ M₀).map (eval ![z, y]) = bi2Eval₀ M₀ y := by
  ext i j; simp [map_sum, map_mul, map_pow, eval_C, eval_X]
/-- Evaluating `bi2EncodePoly₁ M₁` at `![z, y]` recovers `bi2Eval₁ M₁ z y`. -/
@[simp] theorem map_eval_bi2EncodePoly₁ (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R)
    (z y : R) : (bi2EncodePoly₁ M₁).map (eval ![z, y]) = bi2Eval₁ M₁ z y := by
  ext i j; simp [map_sum, map_mul, map_pow, eval_C, eval_X]
/-- Evaluating `bi2ProdPoly M₀ M₁` at `![z, y]` yields `bi2Eval₀ M₀ y * bi2Eval₁ M₁ z y`. -/
theorem map_eval_bi2ProdPoly (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (z y : R) :
    (bi2ProdPoly M₀ M₁).map (eval ![z, y]) = bi2Eval₀ M₀ y * bi2Eval₁ M₁ z y := by
  ext i j; simp [bi2ProdPoly_apply, Matrix.mul_apply, map_sum, map_mul, map_pow, eval_C, eval_X]

private lemma bi2ProdPoly_entry
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    bi2ProdPoly M₀ M₁ i j = bi0ProdPoly M₁ᵀ M₀ᵀ j i := by rw [← transpose_bi2ProdPoly]; rfl

/-- Coefficient extraction for `Bi2`: the `z ^ n₂ * y ^ (p₁ - 1 + n₀ * p₁)` coefficient of
`bi2ProdPoly M₀ M₁` equals `blockOfProdMatrix (M₀ * M₁) n₀ n₂`. -/
theorem bi2ProdPoly_coeff_target (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (n₀ : Fin p₀) (n₂ : Fin p₂)
    (i : Fin m₀) (j : Fin m₂) : (bi2ProdPoly M₀ M₁ i j).coeff
      (Finsupp.single 0 n₂.1 + Finsupp.single 1 (p₁ - 1 + n₀.1 * p₁)) =
      blockOfProdMatrix (M₀ * M₁) n₀ n₂ i j := by
  rw [bi2ProdPoly_entry, bi0ProdPoly_coeff_target, ← Matrix.transpose_mul,
    blockOfProdMatrix_transpose]; rfl
/-- Matrix-level version of `bi2ProdPoly_coeff_target`. -/
theorem map_coeff_bi2ProdPoly_target (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (n₀ : Fin p₀) (n₂ : Fin p₂) :
    (bi2ProdPoly M₀ M₁).map (fun p ↦ p.coeff
        (Finsupp.single 0 n₂.1 + Finsupp.single 1 (p₁ - 1 + n₀.1 * p₁))) =
      blockOfProdMatrix (M₀ * M₁) n₀ n₂ := by
  ext i j; exact bi2ProdPoly_coeff_target M₀ M₁ n₀ n₂ i j

/-- Each entry of `bi2ProdPoly M₀ M₁` has degree at most `p₂ - 1` in variable `0` (`z`). -/
theorem bi2ProdPoly_degreeOf_zero_le (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (bi2ProdPoly M₀ M₁ i j).degreeOf 0 ≤ p₂ - 1 := by
  rw [bi2ProdPoly_entry]; exact bi0ProdPoly_degreeOf_zero_le M₁ᵀ M₀ᵀ j i
/-- Each entry of `bi2ProdPoly M₀ M₁` has degree `< p₂` in variable `0` (`z`) when `0 < p₂`. -/
theorem bi2ProdPoly_degreeOf_zero_lt (hp₂ : 0 < p₂)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (bi2ProdPoly M₀ M₁ i j).degreeOf 0 < p₂ :=
  lt_of_le_of_lt (bi2ProdPoly_degreeOf_zero_le M₀ M₁ i j) (Nat.sub_lt hp₂ zero_lt_one)

/-- Each entry of `bi2ProdPoly M₀ M₁` has degree `≤ p₀ * p₁ + p₁ - 2` in variable `1` (`y`). -/
theorem bi2ProdPoly_degreeOf_one_le (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (bi2ProdPoly M₀ M₁ i j).degreeOf 1 ≤ p₀ * p₁ + p₁ - 2 := by
  rw [bi2ProdPoly_entry]; exact bi0ProdPoly_degreeOf_one_le hp₁ hp₀ M₁ᵀ M₀ᵀ j i
/-- Each entry of `bi2ProdPoly M₀ M₁` has degree `< p₀ * p₁ + p₁ - 1` in variable `1` (`y`). -/
theorem bi2ProdPoly_degreeOf_one_lt (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) R)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) R) (i : Fin m₀) (j : Fin m₂) :
    (bi2ProdPoly M₀ M₁ i j).degreeOf 1 < p₀ * p₁ + p₁ - 1 :=
  lt_of_le_of_lt (bi2ProdPoly_degreeOf_one_le hp₀ hp₁ M₀ M₁ i j)
    (Nat.sub_lt_sub_left (by nlinarith) one_lt_two)

end Bi2

section Bi2Decode

variable {p₀ p₁ p₂ m₀ m₁ m₂ : ℕ} {K ι₂ ι₁ : Type*} [Field K] [DecidableEq ι₂] [DecidableEq ι₁]

/-- Interpolate the entrywise bivariate polynomial matrix for `Bi2` on `sZ ×ˢ sY`. -/
noncomputable def bi2DecodePoly (sZ : Finset ι₂) (sY : Finset ι₁) (vZ : ι₂ → K) (vY : ι₁ → K)
    (evals : ι₂ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) :
    Matrix (Fin m₀) (Fin m₂) (MvPolynomial (Fin 2) K) :=
  Matrix.of fun i j ↦ bivariateLagrange sZ sY vZ vY fun z y ↦ evals z y i j
theorem bi2DecodePoly_def (sZ : Finset ι₂) (sY : Finset ι₁) (vZ : ι₂ → K) (vY : ι₁ → K)
    (evals : ι₂ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) : bi2DecodePoly sZ sY vZ vY evals =
      Matrix.of fun i j ↦ bivariateLagrange sZ sY vZ vY fun z y ↦ evals z y i j := by rfl
@[simp] theorem bi2DecodePoly_apply (sZ : Finset ι₂) (sY : Finset ι₁) (vZ : ι₂ → K)
    (vY : ι₁ → K) (evals : ι₂ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) (i : Fin m₀) (j : Fin m₂) :
    bi2DecodePoly sZ sY vZ vY evals i j =
      bivariateLagrange sZ sY vZ vY fun z y ↦ evals z y i j := by rfl

/-- Decode `M₀ * M₁` under `Bi2` from Cartesian-grid evaluations `evals`. -/
noncomputable def bi2DecodeMatrix (p₀ p₁ p₂ : ℕ) (sZ : Finset ι₂) (sY : Finset ι₁)
    (vZ : ι₂ → K) (vY : ι₁ → K) (evals : ι₂ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) :
    Matrix (Fin (p₀ * m₀)) (Fin (p₂ * m₂)) K := matrixOfProdBlocks fun n₀ n₂ ↦
  (bi2DecodePoly sZ sY vZ vY evals).map
    (fun p ↦ p.coeff (Finsupp.single 0 n₂.1 + Finsupp.single 1 (p₁ - 1 + n₀.1 * p₁)))
theorem bi2DecodeMatrix_def (p₀ p₁ p₂ : ℕ) (sZ : Finset ι₂) (sY : Finset ι₁)
    (vZ : ι₂ → K) (vY : ι₁ → K) (evals : ι₂ → ι₁ → Matrix (Fin m₀) (Fin m₂) K) :
    bi2DecodeMatrix p₀ p₁ p₂ sZ sY vZ vY evals = matrixOfProdBlocks fun n₀ n₂ ↦
      (bi2DecodePoly sZ sY vZ vY evals).map (fun p ↦
        p.coeff (Finsupp.single 0 n₂.1 + Finsupp.single 1 (p₁ - 1 + n₀.1 * p₁))) := by rfl
@[simp] theorem blockOfProdMatrix_bi2DecodeMatrix (sZ : Finset ι₂) (sY : Finset ι₁)
    (vZ : ι₂ → K) (vY : ι₁ → K) (evals : ι₂ → ι₁ → Matrix (Fin m₀) (Fin m₂) K)
    (n₀ : Fin p₀) (n₂ : Fin p₂) : blockOfProdMatrix
      (bi2DecodeMatrix p₀ p₁ p₂ sZ sY vZ vY evals) n₀ n₂ = (bi2DecodePoly sZ sY vZ vY evals).map
        (fun p ↦ p.coeff (Finsupp.single 0 n₂.1 + Finsupp.single 1 (p₁ - 1 + n₀.1 * p₁))) := by
  rw [bi2DecodeMatrix_def, blockOfProdMatrix_matrixOfProdBlocks]

/-- Bivariate Lagrange interpolation reconstructs `bi2ProdPoly M₀ M₁` on `sZ ×ˢ sY` via
transpose duality with `Bi0`. -/
theorem bi2DecodePoly_eq_bi2ProdPoly (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {sZ : Finset ι₂} {sY : Finset ι₁} {vZ : ι₂ → K} {vY : ι₁ → K}
    (hsZ : p₂ ≤ sZ.card) (hsY : p₀ * p₁ + p₁ - 1 ≤ sY.card) (hvZ : Set.InjOn vZ sZ)
    (hvY : Set.InjOn vY sY) (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K)
    {evals : ι₂ → ι₁ → Matrix (Fin m₀) (Fin m₂) K}
    (heval : ∀ z ∈ sZ, ∀ y ∈ sY, evals z y = bi2Eval₀ M₀ (vY y) * bi2Eval₁ M₁ (vZ z) (vY y)) :
    bi2DecodePoly sZ sY vZ vY evals = bi2ProdPoly M₀ M₁ := by
  rw [← Matrix.transpose_inj, transpose_bi2ProdPoly]
  have htr : (bi2DecodePoly sZ sY vZ vY evals)ᵀ =
      bi0DecodePoly sZ sY vZ vY (fun z y ↦ (evals z y)ᵀ) := by ext j i; simp
  rw [htr]
  refine bi0DecodePoly_eq_bi0ProdPoly hp₂ hp₁ hp₀ hsZ hsY hvZ hvY M₁ᵀ M₀ᵀ fun z hz y hy ↦ ?_
  rw [heval z hz y hy, Matrix.transpose_mul, transpose_bi2Eval₁, transpose_bi2Eval₀]

/-- Exact decoding for `Bi2` from any matching worker evaluations on `sZ ×ˢ sY`. -/
theorem bi2DecodeMatrix_eq_mul_of_evals (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {sZ : Finset ι₂} {sY : Finset ι₁} {vZ : ι₂ → K} {vY : ι₁ → K}
    (hsZ : p₂ ≤ sZ.card) (hsY : p₀ * p₁ + p₁ - 1 ≤ sY.card) (hvZ : Set.InjOn vZ sZ)
    (hvY : Set.InjOn vY sY) (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K)
    {evals : ι₂ → ι₁ → Matrix (Fin m₀) (Fin m₂) K}
    (heval : ∀ z ∈ sZ, ∀ y ∈ sY, evals z y = bi2Eval₀ M₀ (vY y) * bi2Eval₁ M₁ (vZ z) (vY y)) :
    bi2DecodeMatrix p₀ p₁ p₂ sZ sY vZ vY evals = M₀ * M₁ :=
  ext_prodBlocks fun n₀ n₂ ↦ by rw [blockOfProdMatrix_bi2DecodeMatrix,
    bi2DecodePoly_eq_bi2ProdPoly hp₀ hp₁ hp₂ hsZ hsY hvZ hvY M₀ M₁ heval,
    map_coeff_bi2ProdPoly_target]

/-- Exact decoding theorem for `Bi2` over `sZ ×ˢ sY` (`p₂ ≤ sZ.card`,
`p₀ * p₁ + p₁ - 1 ≤ sY.card`). -/
theorem bi2DecodeMatrix_eq_mul (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {sZ : Finset ι₂} {sY : Finset ι₁} {vZ : ι₂ → K} {vY : ι₁ → K}
    (hsZ : p₂ ≤ sZ.card) (hsY : p₀ * p₁ + p₁ - 1 ≤ sY.card) (hvZ : Set.InjOn vZ sZ)
    (hvY : Set.InjOn vY sY) (M₀ : Matrix (Fin (p₀ * m₀)) (Fin (p₁ * m₁)) K)
    (M₁ : Matrix (Fin (p₁ * m₁)) (Fin (p₂ * m₂)) K) :
    bi2DecodeMatrix p₀ p₁ p₂ sZ sY vZ vY
        (fun z y ↦ bi2Eval₀ M₀ (vY y) * bi2Eval₁ M₁ (vZ z) (vY y)) = M₀ * M₁ :=
  bi2DecodeMatrix_eq_mul_of_evals hp₀ hp₁ hp₂ hsZ hsY hvZ hvY M₀ M₁ fun _ _ _ _ ↦ rfl

end Bi2Decode

/-! ### Recovery Thresholds, Upload Counts, and Overheads (Table I Rows 2–3) -/

section Overheads

/-- Recovery threshold `R_{th}^{Bi0} = p₀ * (p₂ * p₁ + p₁ - 1)` for `Bi0`. -/
def bi0RecoveryThreshold (p₀ p₁ p₂ : ℕ) : ℕ := p₀ * (p₂ * p₁ + p₁ - 1)
theorem bi0RecoveryThreshold_def (p₀ p₁ p₂ : ℕ) :
    bi0RecoveryThreshold p₀ p₁ p₂ = p₀ * (p₂ * p₁ + p₁ - 1) := by rfl
@[simp] theorem bi0RecoveryThreshold_apply (p₀ p₁ p₂ : ℕ) :
    bi0RecoveryThreshold p₀ p₁ p₂ = p₀ * (p₂ * p₁ + p₁ - 1) := by rfl
/-- Coded upload block count `R₀^{Bi0} = (p₂ * p₁ + p₁ - 1) * p₀` for `M₀` under `Bi0`. -/
def bi0UploadCount₀ (p₀ p₁ p₂ : ℕ) : ℕ := (p₂ * p₁ + p₁ - 1) * p₀
@[simp] theorem bi0UploadCount₀_apply (p₀ p₁ p₂ : ℕ) :
    bi0UploadCount₀ p₀ p₁ p₂ = (p₂ * p₁ + p₁ - 1) * p₀ := by rfl
/-- Coded upload block count `R₁^{Bi0} = p₂ * p₁ + p₁ - 1` for `M₁` under `Bi0`. -/
def bi0UploadCount₁ (p₁ p₂ : ℕ) : ℕ := p₂ * p₁ + p₁ - 1
@[simp] theorem bi0UploadCount₁_apply (p₁ p₂ : ℕ) :
    bi0UploadCount₁ p₁ p₂ = p₂ * p₁ + p₁ - 1 := by rfl

/-- Expanded recovery threshold `R_{th}^{Bi0} = p₀ * p₂ * p₁ + p₀ * (p₁ - 1)`. -/
theorem bi0RecoveryThreshold_eq (p₀ p₁ p₂ : ℕ) :
    bi0RecoveryThreshold p₀ p₁ p₂ = p₀ * p₂ * p₁ + p₀ * (p₁ - 1) := by
  cases p₁ with
  | zero => simp
  | succ k => simp [show p₂ * (k + 1) + (k + 1) - 1 = p₂ * (k + 1) + k by omega]; ring
/-- For `Bi0`, `R₀^{Bi0} = R_{th}^{Bi0}`. -/
theorem bi0UploadCount₀_eq_recoveryThreshold (p₀ p₁ p₂ : ℕ) :
    bi0UploadCount₀ p₀ p₁ p₂ = bi0RecoveryThreshold p₀ p₁ p₂ := by simp [Nat.mul_comm]
/-- For `Bi0`, `R_{th}^{Bi0} = p₀ * R₁^{Bi0}`. -/
theorem bi0RecoveryThreshold_eq_p₀_mul_uploadCount₁ (p₀ p₁ p₂ : ℕ) :
    bi0RecoveryThreshold p₀ p₁ p₂ = p₀ * bi0UploadCount₁ p₁ p₂ := by simp

/-- Computation complexity overhead `δ^{Bi0} = (p₁ - 1) / (p₁ * p₂)` for `Bi0`. -/
theorem bi0ComplexityOverhead_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) =
      ((p₁ : ℚ) - 1) / ((p₁ : ℚ) * (p₂ : ℚ)) := by
  simp only [complexityOverhead_apply, bi0RecoveryThreshold_apply]
  rw [Nat.cast_mul, Nat.cast_sub (by nlinarith : 1 ≤ p₂ * p₁ + p₁)]; push_cast
  have ⟨_, _, _⟩ : (p₀ : ℚ) ≠ 0 ∧ (p₁ : ℚ) ≠ 0 ∧ (p₂ : ℚ) ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  field_simp; ring
/-- Upload overhead `δ_{u,0}^{Bi0} = p₂ - 1 + p₂ * δ^{Bi0}` for `M₀` under `Bi0`. -/
theorem bi0UploadOverhead₀_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₀ p₀ p₁ p₂ (bi0UploadCount₀ p₀ p₁ p₂) = ((p₂ : ℚ) - 1) +
      (p₂ : ℚ) * complexityOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) := by
  rw [bi0UploadCount₀_eq_recoveryThreshold]
  have hRth : 0 < bi0RecoveryThreshold p₀ p₁ p₂ := mul_pos hp₀ (Nat.sub_pos_of_lt (by nlinarith))
  rw [uploadOverhead₀_eq hp₀ hp₁ hp₂ hRth, div_self (by positivity)]; ring
/-- Upload overhead `δ_{u,1}^{Bi0} = δ^{Bi0}` for `M₁` under `Bi0`. -/
theorem bi0UploadOverhead₁_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₁ p₀ p₁ p₂ (bi0UploadCount₁ p₁ p₂) =
      complexityOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) := by
  rw [bi0ComplexityOverhead_eq hp₀ hp₁ hp₂, uploadOverhead₁_apply, bi0UploadCount₁_apply]
  rw [Nat.cast_sub (by nlinarith : 1 ≤ p₂ * p₁ + p₁)]; push_cast
  have ⟨_, _⟩ : (p₁ : ℚ) ≠ 0 ∧ (p₂ : ℚ) ≠ 0 := ⟨by positivity, by positivity⟩
  field_simp; ring
/-- Download overhead `δ_d^{Bi0} = p₁ - 1 + p₁ * δ^{Bi0}` for `Bi0`. -/
theorem bi0DownloadOverhead_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    downloadOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) = ((p₁ : ℚ) - 1) +
      (p₁ : ℚ) * complexityOverhead p₀ p₁ p₂ (bi0RecoveryThreshold p₀ p₁ p₂) :=
  downloadOverhead_eq hp₀ hp₁ hp₂

/-- Recovery threshold `R_{th}^{Bi2} = p₂ * (p₀ * p₁ + p₁ - 1)` for `Bi2`. -/
def bi2RecoveryThreshold (p₀ p₁ p₂ : ℕ) : ℕ := p₂ * (p₀ * p₁ + p₁ - 1)
theorem bi2RecoveryThreshold_def (p₀ p₁ p₂ : ℕ) :
    bi2RecoveryThreshold p₀ p₁ p₂ = p₂ * (p₀ * p₁ + p₁ - 1) := by rfl
@[simp] theorem bi2RecoveryThreshold_apply (p₀ p₁ p₂ : ℕ) :
    bi2RecoveryThreshold p₀ p₁ p₂ = p₂ * (p₀ * p₁ + p₁ - 1) := by rfl
/-- Coded upload block count `R₀^{Bi2} = p₀ * p₁ + p₁ - 1` for `M₀` under `Bi2`. -/
def bi2UploadCount₀ (p₀ p₁ : ℕ) : ℕ := p₀ * p₁ + p₁ - 1
@[simp] theorem bi2UploadCount₀_apply (p₀ p₁ : ℕ) :
    bi2UploadCount₀ p₀ p₁ = p₀ * p₁ + p₁ - 1 := by rfl
/-- Coded upload block count `R₁^{Bi2} = (p₀ * p₁ + p₁ - 1) * p₂` for `M₁` under `Bi2`. -/
def bi2UploadCount₁ (p₀ p₁ p₂ : ℕ) : ℕ := (p₀ * p₁ + p₁ - 1) * p₂
@[simp] theorem bi2UploadCount₁_apply (p₀ p₁ p₂ : ℕ) :
    bi2UploadCount₁ p₀ p₁ p₂ = (p₀ * p₁ + p₁ - 1) * p₂ := by rfl

/-- Duality between `Bi2` and `Bi0` recovery thresholds under swapping `p₀` and `p₂`. -/
theorem bi2RecoveryThreshold_eq_bi0_swap (p₀ p₁ p₂ : ℕ) :
    bi2RecoveryThreshold p₀ p₁ p₂ = bi0RecoveryThreshold p₂ p₁ p₀ := by simp
/-- Expanded recovery threshold `R_{th}^{Bi2} = p₀ * p₁ * p₂ + p₂ * (p₁ - 1)`. -/
theorem bi2RecoveryThreshold_eq (p₀ p₁ p₂ : ℕ) :
    bi2RecoveryThreshold p₀ p₁ p₂ = p₀ * p₁ * p₂ + p₂ * (p₁ - 1) := by
  rw [bi2RecoveryThreshold_eq_bi0_swap, bi0RecoveryThreshold_eq]; ring
/-- For `Bi2`, `R₁^{Bi2} = R_{th}^{Bi2}`. -/
theorem bi2UploadCount₁_eq_recoveryThreshold (p₀ p₁ p₂ : ℕ) :
    bi2UploadCount₁ p₀ p₁ p₂ = bi2RecoveryThreshold p₀ p₁ p₂ := by simp [Nat.mul_comm]
/-- For `Bi2`, `R_{th}^{Bi2} = p₂ * R₀^{Bi2}`. -/
theorem bi2RecoveryThreshold_eq_p₂_mul_uploadCount₀ (p₀ p₁ p₂ : ℕ) :
    bi2RecoveryThreshold p₀ p₁ p₂ = p₂ * bi2UploadCount₀ p₀ p₁ := by simp

private lemma complexityOverhead_swap (p₀ p₁ p₂ Rth : ℕ) :
    complexityOverhead p₀ p₁ p₂ Rth = complexityOverhead p₂ p₁ p₀ Rth := by
  simp only [complexityOverhead_apply]; congr 2; push_cast; ring

/-- Computation complexity overhead `δ^{Bi2} = (p₁ - 1) / (p₀ * p₁)` for `Bi2`. -/
theorem bi2ComplexityOverhead_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    complexityOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) =
      ((p₁ : ℚ) - 1) / ((p₀ : ℚ) * (p₁ : ℚ)) := by
  rw [bi2RecoveryThreshold_eq_bi0_swap, complexityOverhead_swap,
    bi0ComplexityOverhead_eq hp₂ hp₁ hp₀, mul_comm (p₀ : ℚ)]
/-- Upload overhead `δ_{u,0}^{Bi2} = δ^{Bi2}` for `M₀` under `Bi2`. -/
theorem bi2UploadOverhead₀_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₀ p₀ p₁ p₂ (bi2UploadCount₀ p₀ p₁) =
      complexityOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) := by
  rw [show uploadOverhead₀ p₀ p₁ p₂ (bi2UploadCount₀ p₀ p₁) =
      uploadOverhead₁ p₂ p₁ p₀ (bi0UploadCount₁ p₁ p₀) by
      simp [uploadOverhead₀_apply, uploadOverhead₁_apply, Nat.mul_comm],
    bi2RecoveryThreshold_eq_bi0_swap, complexityOverhead_swap, bi0UploadOverhead₁_eq hp₂ hp₁ hp₀]
/-- Upload overhead `δ_{u,1}^{Bi2} = p₀ - 1 + p₀ * δ^{Bi2}` for `M₁` under `Bi2`. -/
theorem bi2UploadOverhead₁_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    uploadOverhead₁ p₀ p₁ p₂ (bi2UploadCount₁ p₀ p₁ p₂) = ((p₀ : ℚ) - 1) +
      (p₀ : ℚ) * complexityOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) := by
  rw [show uploadOverhead₁ p₀ p₁ p₂ (bi2UploadCount₁ p₀ p₁ p₂) =
      uploadOverhead₀ p₂ p₁ p₀ (bi0UploadCount₀ p₂ p₁ p₀) by
      simp [uploadOverhead₁_apply, uploadOverhead₀_apply, Nat.mul_comm],
    bi2RecoveryThreshold_eq_bi0_swap, complexityOverhead_swap, bi0UploadOverhead₀_eq hp₂ hp₁ hp₀]
/-- Download overhead `δ_d^{Bi2} = p₁ - 1 + p₁ * δ^{Bi2}` for `Bi2`. -/
theorem bi2DownloadOverhead_eq {p₀ p₁ p₂ : ℕ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    downloadOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) = ((p₁ : ℚ) - 1) +
      (p₁ : ℚ) * complexityOverhead p₀ p₁ p₂ (bi2RecoveryThreshold p₀ p₁ p₂) :=
  downloadOverhead_eq hp₀ hp₁ hp₂

/-! ### Source Discrepancy Witnesses -/

/-- Counterexample showing `R₀^{Bi0} = 10 ≠ 12 = R_{th}^{Tri}` and
`R₁^{Bi0} = 5 ≠ 6 = R_{th}^{Tri} / p₀` at `(p₀, p₁, p₂) = (2, 2, 2)`. -/
theorem erratum_bi0UploadCount₀_ne_triRecoveryThreshold :
    bi0UploadCount₀ 2 2 2 ≠ 2 * 2 * (2 * 2 - 1) ∧
    bi0UploadCount₁ 2 2 ≠ (2 * 2 * (2 * 2 - 1)) / 2 := by decide
/-- Counterexample refuting the swapped `Bi0` overhead formulas at `(p₀, p₁, p₂) = (2, 2, 3)`. -/
theorem erratum_tableI_bi0_swap :
    complexityOverhead 2 2 3 (bi0RecoveryThreshold 2 2 3) ≠ ((2 : ℚ) - 1) / (2 * 2) ∧
    uploadOverhead₀ 2 2 3 (bi0UploadCount₀ 2 2 3) ≠
      complexityOverhead 2 2 3 (bi0RecoveryThreshold 2 2 3) ∧
    uploadOverhead₁ 2 2 3 (bi0UploadCount₁ 2 3) ≠
      ((2 : ℚ) - 1) + 2 * complexityOverhead 2 2 3 (bi0RecoveryThreshold 2 2 3) := by
  norm_num [complexityOverhead_apply, uploadOverhead₀_apply, uploadOverhead₁_apply]
/-- Counterexample refuting the swapped `Bi2` overhead formulas at `(p₀, p₁, p₂) = (2, 2, 3)`. -/
theorem erratum_tableI_bi2_swap :
    complexityOverhead 2 2 3 (bi2RecoveryThreshold 2 2 3) ≠ ((2 : ℚ) - 1) / (2 * 3) ∧
    uploadOverhead₀ 2 2 3 (bi2UploadCount₀ 2 2) ≠
      ((3 : ℚ) - 1) + 3 * complexityOverhead 2 2 3 (bi2RecoveryThreshold 2 2 3) ∧
    uploadOverhead₁ 2 2 3 (bi2UploadCount₁ 2 2 3) ≠
      complexityOverhead 2 2 3 (bi2RecoveryThreshold 2 2 3) := by
  norm_num [complexityOverhead_apply, uploadOverhead₀_apply, uploadOverhead₁_apply]

end Overheads

end Papers.arxiv_2411_14980
