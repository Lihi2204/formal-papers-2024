module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Polynomial Divided Difference
   Operators Satisfying the Braid Relations", arXiv:2404.19395,
   https://arxiv.org/abs/2404.19395, DOI: https://doi.org/10.1007/s10801-026-01552-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19395.CanonicalForms
public import Mathlib.Algebra.MvPolynomial.Variables

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Cubic Braid Relations, Almost Equality, and Vanishing `T`-Polynomial (`CubicAndDegenerateT`)

This module formalizes Section `\ref{CubandDeg}` of *Polynomial Divided Difference Operators
Satisfying the Braid Relations* (`arXiv:2404.19395`), verified under standard Lean axioms:
three-variable strand embeddings, cleared-denominator cubic braid expansions (`\ref{expansions}`),
operator degeneracy (`\ref{degnondeg}`), almost equality (`\ref{almosteq}`) and pure bivariate
irreducibility transfer, consequences when $Q_0$ and $\widetilde{Q}_0$ are nonzero (`\ref{Qneq0}`),
and the classification of vanishing $T$-polynomial families (`\ref{degenT}`).

## Main declarations

* `Papers.arxiv_2404_19395.leftIdx`, `Papers.arxiv_2404_19395.rightIdx`,
  `Papers.arxiv_2404_19395.tripleEmbed`, `Papers.arxiv_2404_19395.embedXY`,
  `Papers.arxiv_2404_19395.embedYX`, `Papers.arxiv_2404_19395.embedYZ`,
  `Papers.arxiv_2404_19395.embedZY`, `Papers.arxiv_2404_19395.embedXZ`,
  `Papers.arxiv_2404_19395.embedZX`, `Papers.arxiv_2404_19395.swap3_01`,
  `Papers.arxiv_2404_19395.swap3_12`.
* `Papers.arxiv_2404_19395.cubicCoeffId`, `Papers.arxiv_2404_19395.cubicCoeffS`,
  `Papers.arxiv_2404_19395.cubicCoeffSigma`, `Papers.arxiv_2404_19395.cubicCoeffSSigma`,
  `Papers.arxiv_2404_19395.cubicCoeffSigmaS`, `Papers.arxiv_2404_19395.cubicCoeffSSigmaS`,
  `Papers.arxiv_2404_19395.cubicBraid_iff_coeffs_eq`.
* `Papers.arxiv_2404_19395.IsNonDegenerateOp`, `Papers.arxiv_2404_19395.IsDegenerateOp`,
  `Papers.arxiv_2404_19395.AlmostEqual`, `Papers.arxiv_2404_19395.IsPureTwoVar`,
  `Papers.arxiv_2404_19395.Qneq0`, `Papers.arxiv_2404_19395.relswithT_of_cubicBraid`,
  `Papers.arxiv_2404_19395.randdQ_of_cubicBraid`, `Papers.arxiv_2404_19395.degenT`.

## Source correspondence (`main.tex`, `\ref{CubandDeg}`)

* `\ref{expansions}`: `mul_cubic_comp_left_eq`, `mul_cubic_comp_right_eq`,
  `cubicBraid_iff_coeffs_eq`.
* `\ref{degnondeg}`: `IsNonDegenerateOp`, `IsDegenerateOp`, `opQ0_eq_zero_iff_forall_eq_mul`,
  `opT_eq_zero_iff_forall_eq_mul_rename`.
* `\ref{almosteq}`: `AlmostEqual`, `almostEqual_iff_exists_mul_eq`, `IsPureTwoVar`.
* `\ref{Qneq0}` & `\ref{degenT}`: `Qneq0`, `cubicTailCoeffs_eq_zero_of_eq_of_almostEqual`,
  `opT_eq_zero_iff_of_cubicBraid`, `degenT`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19395

open MvPolynomial TauCeti.BraidGroup

/-! ### 1. Three-Variable Embeddings, Pair Embeddings, and Univariate Helpers -/

section TripleEmbed

variable {n : ℕ} {R : Type*}

/-- Lower adjacent generator index in `Fin (n - 1)` associated with `i : Fin (n - 2)`. -/
def leftIdx (i : Fin (n - 2)) : Fin (n - 1) := ⟨i, by have := i.isLt; omega⟩

/-- Upper adjacent generator index in `Fin (n - 1)` associated with `i : Fin (n - 2)`. -/
def rightIdx (i : Fin (n - 2)) : Fin (n - 1) := ⟨i + 1, by have := i.isLt; omega⟩

@[simp] theorem val_leftIdx (i : Fin (n - 2)) : (leftIdx i : ℕ) = i := by rfl
@[simp] theorem val_rightIdx (i : Fin (n - 2)) : (rightIdx i : ℕ) = i + 1 := by rfl
theorem leftIdx_add_one_eq_rightIdx (i : Fin (n - 2)) : (leftIdx i : ℕ) + 1 = rightIdx i := by rfl
theorem strand_rightIdx (i : Fin (n - 2)) : strand (rightIdx i) = strandSucc (leftIdx i) :=
  Fin.ext (by simp)

theorem forall_adj_cubicBraid_iff {M : Type*} (f : Fin (n - 1) → M) (P : M → M → Prop) :
    (∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → P (f i) (f j)) ↔
      ∀ k : Fin (n - 2), P (f (leftIdx k)) (f (rightIdx k)) := by
  refine ⟨fun h k ↦ h (leftIdx_add_one_eq_rightIdx k), fun h i j hij ↦ ?_⟩
  let k : Fin (n - 2) := ⟨i, by have := j.isLt; omega⟩
  rw [show i = leftIdx k from Fin.ext rfl, show j = rightIdx k from Fin.ext hij.symm]; exact h k

section CommSemiringEmbed

variable [CommSemiring R]

/-- Embedding of three-variable polynomials into `MvPolynomial (Fin n) R` along the three
consecutive strands `strand (leftIdx i)`, `strandSucc (leftIdx i)`, and
`strandSucc (rightIdx i)`. -/
noncomputable def tripleEmbed (i : Fin (n - 2)) :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.rename ![strand (leftIdx i), strandSucc (leftIdx i), strandSucc (rightIdx i)]

/-- Definitional unfolding of `tripleEmbed`. -/
lemma tripleEmbed_def (i : Fin (n - 2)) :
    (tripleEmbed i (R := R)) =
      MvPolynomial.rename ![strand (leftIdx i), strandSucc (leftIdx i), strandSucc (rightIdx i)] :=
  by rfl

@[simp] theorem tripleEmbed_X_zero (i : Fin (n - 2)) :
    tripleEmbed i (R := R) (X 0) = X (strand (leftIdx i)) := by simp [tripleEmbed_def]
@[simp] theorem tripleEmbed_X_one (i : Fin (n - 2)) :
    tripleEmbed i (R := R) (X 1) = X (strandSucc (leftIdx i)) := by simp [tripleEmbed_def]
theorem tripleEmbed_X_one' (i : Fin (n - 2)) :
    tripleEmbed i (R := R) (X 1) = X (strand (rightIdx i)) := by
  rw [tripleEmbed_X_one, strand_rightIdx]
@[simp] theorem tripleEmbed_X_two (i : Fin (n - 2)) :
    tripleEmbed i (R := R) (X 2) = X (strandSucc (rightIdx i)) := by simp [tripleEmbed_def]

theorem tripleEmbed_injective (i : Fin (n - 2)) :
    Function.Injective (tripleEmbed i (R := R)) := by
  refine MvPolynomial.rename_injective _ fun a b hab ↦ ?_
  have hv := congrArg Fin.val hab
  fin_cases a <;> fin_cases b <;> simp at hv <;> first | rfl | omega

@[simp] theorem tripleEmbed_eq_zero_iff (i : Fin (n - 2)) {p : MvPolynomial (Fin 3) R} :
    tripleEmbed i p = 0 ↔ p = 0 :=
  ⟨fun h ↦ tripleEmbed_injective i (h.trans (map_zero (tripleEmbed i)).symm), fun h ↦ by simp [h]⟩

/-- Embedding `(x, y) ↦ (x, y)` from `MvPolynomial (Fin 2) R` to `MvPolynomial (Fin 3) R`. -/
noncomputable def embedXY : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename ![0, 1]
/-- Embedding `(x, y) ↦ (y, x)` from `MvPolynomial (Fin 2) R` to `MvPolynomial (Fin 3) R`. -/
noncomputable def embedYX : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename ![1, 0]
/-- Embedding `(x, y) ↦ (y, z)` from `MvPolynomial (Fin 2) R` to `MvPolynomial (Fin 3) R`. -/
noncomputable def embedYZ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename ![1, 2]
/-- Embedding `(x, y) ↦ (z, y)` from `MvPolynomial (Fin 2) R` to `MvPolynomial (Fin 3) R`. -/
noncomputable def embedZY : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename ![2, 1]
/-- Embedding `(x, y) ↦ (x, z)` from `MvPolynomial (Fin 2) R` to `MvPolynomial (Fin 3) R`. -/
noncomputable def embedXZ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename ![0, 2]
/-- Embedding `(x, y) ↦ (z, x)` from `MvPolynomial (Fin 2) R` to `MvPolynomial (Fin 3) R`. -/
noncomputable def embedZX : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename ![2, 0]

lemma embedXY_def : (embedXY (R := R)) = MvPolynomial.rename ![0, 1] := by rfl
lemma embedYX_def : (embedYX (R := R)) = MvPolynomial.rename ![1, 0] := by rfl
lemma embedYZ_def : (embedYZ (R := R)) = MvPolynomial.rename ![1, 2] := by rfl
lemma embedZY_def : (embedZY (R := R)) = MvPolynomial.rename ![2, 1] := by rfl
lemma embedXZ_def : (embedXZ (R := R)) = MvPolynomial.rename ![0, 2] := by rfl
lemma embedZX_def : (embedZX (R := R)) = MvPolynomial.rename ![2, 0] := by rfl

@[simp] theorem embedXY_X_zero : embedXY (R := R) (X 0) = X 0 := by simp [embedXY_def]
@[simp] theorem embedXY_X_one : embedXY (R := R) (X 1) = X 1 := by simp [embedXY_def]
@[simp] theorem embedYX_X_zero : embedYX (R := R) (X 0) = X 1 := by simp [embedYX_def]
@[simp] theorem embedYX_X_one : embedYX (R := R) (X 1) = X 0 := by simp [embedYX_def]
@[simp] theorem embedYZ_X_zero : embedYZ (R := R) (X 0) = X 1 := by simp [embedYZ_def]
@[simp] theorem embedYZ_X_one : embedYZ (R := R) (X 1) = X 2 := by simp [embedYZ_def]
@[simp] theorem embedZY_X_zero : embedZY (R := R) (X 0) = X 2 := by simp [embedZY_def]
@[simp] theorem embedZY_X_one : embedZY (R := R) (X 1) = X 1 := by simp [embedZY_def]
@[simp] theorem embedXZ_X_zero : embedXZ (R := R) (X 0) = X 0 := by simp [embedXZ_def]
@[simp] theorem embedXZ_X_one : embedXZ (R := R) (X 1) = X 2 := by simp [embedXZ_def]
@[simp] theorem embedZX_X_zero : embedZX (R := R) (X 0) = X 2 := by simp [embedZX_def]
@[simp] theorem embedZX_X_one : embedZX (R := R) (X 1) = X 0 := by simp [embedZX_def]

theorem embedXY_C (c : R) : embedXY (C c : MvPolynomial (Fin 2) R) = C c := by simp [embedXY_def]
theorem embedXZ_C (c : R) : embedXZ (C c : MvPolynomial (Fin 2) R) = C c := by simp [embedXZ_def]
theorem embedYZ_C (c : R) : embedYZ (C c : MvPolynomial (Fin 2) R) = C c := by simp [embedYZ_def]

theorem embedXY_injective : Function.Injective (embedXY (R := R)) :=
  MvPolynomial.rename_injective _ (by decide)
theorem embedYZ_injective : Function.Injective (embedYZ (R := R)) :=
  MvPolynomial.rename_injective _ (by decide)
theorem embedXZ_injective : Function.Injective (embedXZ (R := R)) :=
  MvPolynomial.rename_injective _ (by decide)

@[simp] theorem embedXY_eq_zero_iff {p : MvPolynomial (Fin 2) R} : embedXY p = 0 ↔ p = 0 :=
  ⟨fun h ↦ embedXY_injective (h.trans (map_zero embedXY).symm), fun h ↦ by simp [h]⟩
@[simp] theorem embedYZ_eq_zero_iff {p : MvPolynomial (Fin 2) R} : embedYZ p = 0 ↔ p = 0 :=
  ⟨fun h ↦ embedYZ_injective (h.trans (map_zero embedYZ).symm), fun h ↦ by simp [h]⟩
@[simp] theorem embedXZ_eq_zero_iff {p : MvPolynomial (Fin 2) R} : embedXZ p = 0 ↔ p = 0 :=
  ⟨fun h ↦ embedXZ_injective (h.trans (map_zero embedXZ).symm), fun h ↦ by simp [h]⟩

private lemma rename_swap2_eq {f g : Fin 2 → Fin 3} (h : f ∘ Equiv.swap 0 1 = g)
    (p : MvPolynomial (Fin 2) R) : MvPolynomial.rename f (swap2 p) = MvPolynomial.rename g p := by
  rw [swap2_def, rename_rename, h]

@[simp] theorem embedXY_swap2 (p : MvPolynomial (Fin 2) R) : embedXY (swap2 p) = embedYX p := by
  rw [embedXY_def, embedYX_def]; exact rename_swap2_eq (funext fun a ↦ by fin_cases a <;> rfl) p
@[simp] theorem embedYX_swap2 (p : MvPolynomial (Fin 2) R) : embedYX (swap2 p) = embedXY p := by
  rw [← embedXY_swap2, swap2_swap2]
@[simp] theorem embedYZ_swap2 (p : MvPolynomial (Fin 2) R) : embedYZ (swap2 p) = embedZY p := by
  rw [embedYZ_def, embedZY_def]; exact rename_swap2_eq (funext fun a ↦ by fin_cases a <;> rfl) p
@[simp] theorem embedZY_swap2 (p : MvPolynomial (Fin 2) R) : embedZY (swap2 p) = embedYZ p := by
  rw [← embedYZ_swap2, swap2_swap2]
@[simp] theorem embedXZ_swap2 (p : MvPolynomial (Fin 2) R) : embedXZ (swap2 p) = embedZX p := by
  rw [embedXZ_def, embedZX_def]; exact rename_swap2_eq (funext fun a ↦ by fin_cases a <;> rfl) p
@[simp] theorem embedZX_swap2 (p : MvPolynomial (Fin 2) R) : embedZX (swap2 p) = embedXZ p := by
  rw [← embedXZ_swap2, swap2_swap2]

theorem tripleEmbed_embedXY (i : Fin (n - 2)) (p : MvPolynomial (Fin 2) R) :
    tripleEmbed i (embedXY p) = pairEmbed (leftIdx i) p := by
  simp only [tripleEmbed_def, embedXY_def, pairEmbed_def, rename_rename]
  refine congrArg (MvPolynomial.rename · p) (funext fun a ↦ ?_); fin_cases a <;> rfl

theorem tripleEmbed_embedYZ (i : Fin (n - 2)) (p : MvPolynomial (Fin 2) R) :
    tripleEmbed i (embedYZ p) = pairEmbed (rightIdx i) p := by
  simp only [tripleEmbed_def, embedYZ_def, pairEmbed_def, rename_rename]
  refine congrArg (MvPolynomial.rename · p) (funext fun a ↦ ?_)
  fin_cases a <;> exact Fin.ext (by simp)

/-- Transposition automorphism $s$ exchanging `X 0` and `X 1` in `MvPolynomial (Fin 3) R`. -/
noncomputable def swap3_01 : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1)
/-- Transposition automorphism $\sigma$ exchanging `X 1` and `X 2` in `MvPolynomial (Fin 3) R`. -/
noncomputable def swap3_12 : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2)

lemma swap3_01_def : (swap3_01 (R := R)) = MvPolynomial.rename (Equiv.swap (0 : Fin 3) 1) := by rfl
lemma swap3_12_def : (swap3_12 (R := R)) = MvPolynomial.rename (Equiv.swap (1 : Fin 3) 2) := by rfl

@[simp] theorem swap3_01_X_zero : swap3_01 (R := R) (X 0) = X 1 := by simp [swap3_01_def]
@[simp] theorem swap3_01_X_one : swap3_01 (R := R) (X 1) = X 0 := by simp [swap3_01_def]
@[simp] theorem swap3_01_X_two : swap3_01 (R := R) (X 2) = X 2 := by
  simp [swap3_01_def, Equiv.swap_apply_of_ne_of_ne]
@[simp] theorem swap3_12_X_zero : swap3_12 (R := R) (X 0) = X 0 := by
  simp [swap3_12_def, Equiv.swap_apply_of_ne_of_ne]
@[simp] theorem swap3_12_X_one : swap3_12 (R := R) (X 1) = X 2 := by simp [swap3_12_def]
@[simp] theorem swap3_12_X_two : swap3_12 (R := R) (X 2) = X 1 := by simp [swap3_12_def]

private lemma rename_comp_eq {σ : Fin 3 → Fin 3} {f g : Fin 2 → Fin 3}
    (h : ∀ a, σ (f a) = g a) (p : MvPolynomial (Fin 2) R) :
    rename σ (rename f p) = rename g p := by
  have hfg : σ ∘ f = g := funext h; rw [rename_rename, hfg]

@[simp] theorem swap3_01_embedXY (p : MvPolynomial (Fin 2) R) : swap3_01 (embedXY p) = embedYX p :=
  by rw [swap3_01_def, embedXY_def, embedYX_def]; exact rename_comp_eq (by decide) p
@[simp] theorem swap3_01_embedYZ (p : MvPolynomial (Fin 2) R) : swap3_01 (embedYZ p) = embedXZ p :=
  by rw [swap3_01_def, embedYZ_def, embedXZ_def]; exact rename_comp_eq (by decide) p
@[simp] theorem swap3_01_embedXZ (p : MvPolynomial (Fin 2) R) : swap3_01 (embedXZ p) = embedYZ p :=
  by rw [swap3_01_def, embedXZ_def, embedYZ_def]; exact rename_comp_eq (by decide) p
@[simp] theorem swap3_12_embedXY (p : MvPolynomial (Fin 2) R) : swap3_12 (embedXY p) = embedXZ p :=
  by rw [swap3_12_def, embedXY_def, embedXZ_def]; exact rename_comp_eq (by decide) p
@[simp] theorem swap3_12_embedXZ (p : MvPolynomial (Fin 2) R) : swap3_12 (embedXZ p) = embedXY p :=
  by rw [swap3_12_def, embedXZ_def, embedXY_def]; exact rename_comp_eq (by decide) p
@[simp] theorem swap3_12_embedYZ (p : MvPolynomial (Fin 2) R) : swap3_12 (embedYZ p) = embedZY p :=
  by rw [swap3_12_def, embedYZ_def, embedZY_def]; exact rename_comp_eq (by decide) p

@[simp] theorem rename_transposition_leftIdx_tripleEmbed (i : Fin (n - 2))
    (p : MvPolynomial (Fin 3) R) :
    rename (transposition (leftIdx i)) (tripleEmbed i p) = tripleEmbed i (swap3_01 p) := by
  simp only [tripleEmbed_def, swap3_01_def, rename_rename]
  have h1 : strandSucc (rightIdx i) ≠ strand (leftIdx i) := Fin.ne_of_val_ne (by simp; omega)
  have h2 : strandSucc (rightIdx i) ≠ strandSucc (leftIdx i) := Fin.ne_of_val_ne (by simp)
  have hsw : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  refine congrArg (MvPolynomial.rename · p) (funext fun a ↦ ?_); fin_cases a
  · simp [transposition_apply_strand]
  · simp [transposition_apply_strandSucc]
  · simp [hsw, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]

@[simp] theorem rename_transposition_rightIdx_tripleEmbed (i : Fin (n - 2))
    (p : MvPolynomial (Fin 3) R) :
    rename (transposition (rightIdx i)) (tripleEmbed i p) = tripleEmbed i (swap3_12 p) := by
  simp only [tripleEmbed_def, swap3_12_def, rename_rename]
  have h1 : strand (leftIdx i) ≠ strand (rightIdx i) := Fin.ne_of_val_ne (by simp)
  have h2 : strand (leftIdx i) ≠ strandSucc (rightIdx i) := Fin.ne_of_val_ne (by simp; omega)
  have hsw : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  refine congrArg (MvPolynomial.rename · p) (funext fun a ↦ ?_); fin_cases a
  · simp [hsw, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · simp [← strand_rightIdx, transposition_apply_strand]
  · simp [transposition_apply_strandSucc, strand_rightIdx]

private lemma rename_aeval_X (f g : Fin 2 → Fin 3) (a b : Fin 2)
    (hab : f a = g b) (q : Polynomial R) :
    MvPolynomial.rename f (Polynomial.aeval (X a : MvPolynomial (Fin 2) R) q) =
      MvPolynomial.rename g (Polynomial.aeval (X b : MvPolynomial (Fin 2) R) q) := by
  induction q using Polynomial.induction_on with
  | C r => simp [Polynomial.C_eq_algebraMap]
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial m r hm =>
    simp only [map_mul, map_pow, Polynomial.aeval_X, rename_X, hab] at hm ⊢
    rw [pow_succ, ← mul_assoc, hm, mul_assoc]

theorem embedXY_univar0 (q : Polynomial R) : embedXY (univar0 q) = embedXZ (univar0 q) := by
  rw [embedXY_def, embedXZ_def, univar0_def]; exact rename_aeval_X ![0, 1] ![0, 2] 0 0 rfl q
theorem embedXY_univar1 (q : Polynomial R) : embedXY (univar1 q) = embedYZ (univar0 q) := by
  rw [embedXY_def, embedYZ_def, univar1_def, univar0_def]
  exact rename_aeval_X ![0, 1] ![1, 2] 1 0 rfl q
theorem embedXZ_univar1 (q : Polynomial R) : embedXZ (univar1 q) = embedYZ (univar1 q) := by
  rw [embedXZ_def, embedYZ_def, univar1_def]; exact rename_aeval_X ![0, 2] ![1, 2] 1 1 rfl q

private noncomputable def retractUnivar0 : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval ![Polynomial.X, 0]

private lemma retractUnivar0_univar0 (p : Polynomial R) : retractUnivar0 (univar0 p) = p := by
  rw [retractUnivar0, univar0_def]
  induction p using Polynomial.induction_on with
  | C r => simp [Polynomial.C_eq_algebraMap]
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial m r hr =>
    simp only [map_mul, map_pow, Polynomial.aeval_X, aeval_X, Matrix.cons_val_zero] at hr ⊢
    rw [pow_succ, ← mul_assoc, hr, mul_assoc]

theorem isUnit_univar0 {q : Polynomial R} : IsUnit (univar0 q) ↔ IsUnit q :=
  ⟨fun h ↦ by simpa [retractUnivar0_univar0] using IsUnit.map retractUnivar0.toMonoidHom h,
    IsUnit.map univar0.toMonoidHom⟩

theorem isUnit_univar1 {q : Polynomial R} : IsUnit (univar1 q) ↔ IsUnit q := by
  rw [← swap2_univar0]
  exact ⟨fun h ↦ isUnit_univar0.mp (by simpa using IsUnit.map swap2.toMonoidHom h),
    fun h ↦ IsUnit.map swap2.toMonoidHom (isUnit_univar0.mpr h)⟩

theorem univar0_dvd_iff {p q : Polynomial R} : univar0 p ∣ univar0 q ↔ p ∣ q :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨retractUnivar0 w, by
    simpa [retractUnivar0_univar0] using congrArg retractUnivar0 hw⟩, map_dvd univar0⟩

theorem univar1_dvd_iff {p q : Polynomial R} : univar1 p ∣ univar1 q ↔ p ∣ q := by
  rw [← swap2_univar0, ← swap2_univar0]
  exact ⟨fun h ↦ univar0_dvd_iff.mp (by simpa using map_dvd swap2 h),
    fun h ↦ map_dvd swap2 (univar0_dvd_iff.mpr h)⟩

@[simp] theorem univar0_eq_zero_iff {q : Polynomial R} : univar0 q = 0 ↔ q = 0 :=
  ⟨fun h ↦ univar0_injective (by simpa using h), fun h ↦ by simp [h]⟩
@[simp] theorem univar1_eq_zero_iff {q : Polynomial R} : univar1 q = 0 ↔ q = 0 :=
  ⟨fun h ↦ univar1_injective (by simpa using h), fun h ↦ by simp [h]⟩

end CommSemiringEmbed

end TripleEmbed

/-! ### 2. Cleared-Denominator Cubic Braid Expansions (`\ref{expansions}`) -/

section Expansions

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A polynomial divided difference operator commutes with multiplication by any
`transposition i`-invariant polynomial. -/
theorem op_mul_of_rename_transposition_eq {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    {g : MvPolynomial (Fin n) R} (hg : rename (transposition i) g = g)
    (f : MvPolynomial (Fin n) R) : π (g * f) = g * π f := by
  rw [polDivDiffMap_opQ0_opR0 hπ]
  simp only [polDivDiffMap_apply, map_zero, zero_mul, zero_add, add_zero]
  rw [mul_comm g f, adjDividedDiff_mul_of_rename_transposition_eq hg]; ring

/-- Action of a polynomial divided difference operator on
`(X (strand i) - X (strandSucc i)) * f`. -/
theorem op_mul_X_sub_X {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (f : MvPolynomial (Fin n) R) :
    π ((X (strand i) - X (strandSucc i)) * f) =
      pairEmbed i (opT hπ) * f + pairEmbed i (opQ0 hπ) * rename (transposition i) f := by
  apply isLeftRegular_X_sub_X (strand_ne_strandSucc i); beta_reduce
  rw [mul_apply_eq_opT_sub_opQ0 hπ, map_mul, map_sub, rename_X, rename_X,
    transposition_apply_strand, transposition_apply_strandSucc]; ring

private lemma rename_transposition_braid (i : Fin (n - 2)) (f : MvPolynomial (Fin n) R) :
    rename (transposition (leftIdx i))
        (rename (transposition (rightIdx i)) (rename (transposition (leftIdx i)) f)) =
      rename (transposition (rightIdx i))
        (rename (transposition (leftIdx i)) (rename (transposition (rightIdx i)) f)) := by
  simp only [rename_rename]
  exact congrArg (rename · f) (funext fun x ↦ congrArg (fun τ : Equiv.Perm (Fin n) ↦ τ x)
    (transposition_braid (n := n) (Or.inl (leftIdx_add_one_eq_rightIdx i))))

private lemma rename_transposition_self (k : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    rename (transposition k) (rename (transposition k) f) = f := by
  rw [rename_rename, show (transposition k : Fin n → Fin n) ∘ transposition k = id from
    funext fun x ↦ congrArg (fun τ : Equiv.Perm (Fin n) ↦ τ x) (transposition_mul_self _),
    rename_id_apply]

private lemma cubic_comp_expand
    {u v w T₁_xy T₁_yx T₁_xz T₁_yz Q₁_xy Q₁_yx Q₁_xz Q₁_yz T₂_yz T₂_xz Q₂_yz Q₂_xz :
      MvPolynomial (Fin n) R} {π₁ π₂ : Module.End R (MvPolynomial (Fin n) R)}
    {s₁ s₂ : MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin n) R}
    (hs₁s₁ : ∀ g, s₁ (s₁ g) = g) (hinv₁ : ∀ {inv g}, s₁ inv = inv → π₁ (inv * g) = inv * π₁ g)
    (hπ₁u : ∀ g, π₁ (u * g) = T₁_xy * g + Q₁_xy * s₁ g)
    (hmul₁ : ∀ g, u * π₁ g = T₁_xy * g - Q₁_xy * s₁ g)
    (hmul₂ : ∀ g, v * π₂ g = T₂_yz * g - Q₂_yz * s₂ g)
    (hs₁u : s₁ u = -u) (hs₁v : s₁ v = w) (hs₁w : s₁ w = v) (hs₂u : s₂ u = w)
    (hs₁T : s₁ T₁_xy = T₁_yx) (hs₁Q : s₁ Q₁_xy = Q₁_yx)
    (hs₂T : s₂ T₁_xy = T₁_xz) (hs₂Q : s₂ Q₁_xy = Q₁_xz)
    (hs₁T₂ : s₁ T₂_yz = T₂_xz) (hs₁Q₂ : s₁ Q₂_yz = Q₂_xz)
    (hs₁T₃ : s₁ T₁_xz = T₁_yz) (hs₁Q₃ : s₁ Q₁_xz = Q₁_yz) (f : MvPolynomial (Fin n) R) :
    (u ^ 2 * w * v) * π₁ (π₂ (π₁ f)) =
      (T₁_xy ^ 2 * T₂_yz * w - T₂_xz * Q₁_xy * Q₁_yx * v) * f -
      Q₁_xy * (T₁_xy * T₂_yz * w - T₁_yx * T₂_xz * v) * s₁ f -
      u * T₁_xy * Q₂_yz * (T₁_xz * s₂ f - Q₁_xz * s₂ (s₁ f)) +
      u * Q₁_xy * Q₂_xz * (T₁_yz * s₁ (s₂ f) - Q₁_yz * s₁ (s₂ (s₁ f))) := by
  have hinvL : s₁ (u ^ 2 * w * v) = u ^ 2 * w * v := by simp [hs₁u, hs₁v, hs₁w]; ring
  have hinvsq : s₁ (u ^ 2) = u ^ 2 := by simp [hs₁u]
  have hs₂πf : w * s₂ (π₁ f) = T₁_xz * s₂ f - Q₁_xz * s₂ (s₁ f) := by
    simpa [hs₂u, hs₂T, hs₂Q] using congrArg s₂ (hmul₁ f)
  let A := w * T₂_yz * (T₁_xy * f - Q₁_xy * s₁ f)
  let B := Q₂_yz * (T₁_xz * s₂ f - Q₁_xz * s₂ (s₁ f))
  have hsplit : (u ^ 2 * w * v) * π₂ (π₁ f) = u * A - u ^ 2 * B := by
    have h2 := hmul₂ (π₁ f); have h1 := hmul₁ f
    linear_combination (u ^ 2 * w) * h2 + (u * w * T₂_yz) * h1 - (u ^ 2 * Q₂_yz) * hs₂πf
  have hsA : s₁ A = v * T₂_xz * (T₁_yx * s₁ f - Q₁_yx * f) := by
    simp [A, hs₁w, hs₁T₂, hs₁T, hs₁Q, hs₁s₁]
  have hsB : s₁ B = Q₂_xz * (T₁_yz * s₁ (s₂ f) - Q₁_yz * s₁ (s₂ (s₁ f))) := by
    simp [B, hs₁Q₂, hs₁T₃, hs₁Q₃]
  rw [← hinv₁ hinvL, hsplit, map_sub, hπ₁u A, hsA, hinv₁ hinvsq,
    show u ^ 2 * π₁ B = u * (u * π₁ B) by ring, hmul₁ B, hsB]; ring

/-- **Lemma (`\ref{expansions}`, left cubic composition)**: cleared-denominator expansion of
`(x - y)^2 (x - z) (y - z) * π (ϖ (π f))`. -/
theorem mul_cubic_comp_left_eq (i : Fin (n - 2))
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ)
    (f : MvPolynomial (Fin n) R) :
    tripleEmbed i ((X 0 - X 1) ^ 2 * (X 0 - X 2) * (X 1 - X 2)) * π (ϖ (π f)) =
      tripleEmbed i (embedXY (opT hπ) ^ 2 * embedYZ (opT hϖ) * (X 0 - X 2) -
        embedXZ (opT hϖ) * embedXY (opQ0 hπ) * embedYX (opQ0 hπ) * (X 1 - X 2)) * f -
      tripleEmbed i (embedXY (opQ0 hπ) *
        (embedXY (opT hπ) * embedYZ (opT hϖ) * (X 0 - X 2) -
          embedYX (opT hπ) * embedXZ (opT hϖ) * (X 1 - X 2))) *
        rename (transposition (leftIdx i)) f -
      tripleEmbed i ((X 0 - X 1) * embedXY (opT hπ) * embedYZ (opQ0 hϖ)) *
        (tripleEmbed i (embedXZ (opT hπ)) * rename (transposition (rightIdx i)) f -
          tripleEmbed i (embedXZ (opQ0 hπ)) *
            rename (transposition (rightIdx i)) (rename (transposition (leftIdx i)) f)) +
      tripleEmbed i ((X 0 - X 1) * embedXY (opQ0 hπ) * embedXZ (opQ0 hϖ)) *
        (tripleEmbed i (embedYZ (opT hπ)) *
            rename (transposition (leftIdx i)) (rename (transposition (rightIdx i)) f) -
          tripleEmbed i (embedYZ (opQ0 hπ)) *
            rename (transposition (leftIdx i))
              (rename (transposition (rightIdx i)) (rename (transposition (leftIdx i)) f))) := by
  let htL := rename_transposition_leftIdx_tripleEmbed (R := R) i
  let htR := rename_transposition_rightIdx_tripleEmbed (R := R) i
  have h := cubic_comp_expand
    (u := tripleEmbed i (X 0 - X 1)) (v := tripleEmbed i (X 1 - X 2))
    (w := tripleEmbed i (X 0 - X 2))
    (T₁_xy := tripleEmbed i (embedXY (opT hπ))) (T₁_yx := tripleEmbed i (embedYX (opT hπ)))
    (T₁_xz := tripleEmbed i (embedXZ (opT hπ))) (T₁_yz := tripleEmbed i (embedYZ (opT hπ)))
    (Q₁_xy := tripleEmbed i (embedXY (opQ0 hπ))) (Q₁_yx := tripleEmbed i (embedYX (opQ0 hπ)))
    (Q₁_xz := tripleEmbed i (embedXZ (opQ0 hπ))) (Q₁_yz := tripleEmbed i (embedYZ (opQ0 hπ)))
    (T₂_yz := tripleEmbed i (embedYZ (opT hϖ))) (T₂_xz := tripleEmbed i (embedXZ (opT hϖ)))
    (Q₂_yz := tripleEmbed i (embedYZ (opQ0 hϖ))) (Q₂_xz := tripleEmbed i (embedXZ (opQ0 hϖ)))
    (s₁ := rename (transposition (leftIdx i))) (s₂ := rename (transposition (rightIdx i)))
    (rename_transposition_self (leftIdx i)) (fun hg ↦ op_mul_of_rename_transposition_eq hπ hg _)
    (fun g ↦ by simpa [tripleEmbed_embedXY] using op_mul_X_sub_X hπ g)
    (fun g ↦ by simpa [tripleEmbed_embedXY] using mul_apply_eq_opT_sub_opQ0 hπ g)
    (fun g ↦ by
      simpa [tripleEmbed_embedYZ, strand_rightIdx] using mul_apply_eq_opT_sub_opQ0 hϖ g)
    (by rw [htL, ← map_neg]; congr 1; simp)
    (by rw [htL]; congr 1; simp) (by rw [htL]; congr 1; simp) (by rw [htR]; congr 1; simp)
    (by rw [htL]; congr 1; simp) (by rw [htL]; congr 1; simp) (by rw [htR]; congr 1; simp)
    (by rw [htR]; congr 1; simp) (by rw [htL]; congr 1; simp) (by rw [htL]; congr 1; simp)
    (by rw [htL]; congr 1; simp) (by rw [htL]; congr 1; simp) f
  simpa only [map_mul, map_pow, map_sub] using h

/-- **Lemma (`\ref{expansions}`, right cubic composition)**: cleared-denominator expansion of
`(x - y) (x - z) (y - z)^2 * ϖ (π (ϖ f))`. -/
theorem mul_cubic_comp_right_eq (i : Fin (n - 2))
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ)
    (f : MvPolynomial (Fin n) R) :
    tripleEmbed i ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) ^ 2) * ϖ (π (ϖ f)) =
      tripleEmbed i (embedXY (opT hπ) * embedYZ (opT hϖ) ^ 2 * (X 0 - X 2) -
        embedXZ (opT hπ) * embedYZ (opQ0 hϖ) * embedZY (opQ0 hϖ) * (X 0 - X 1)) * f -
      tripleEmbed i (embedYZ (opQ0 hϖ) *
        (embedXY (opT hπ) * embedYZ (opT hϖ) * (X 0 - X 2) -
          embedZY (opT hϖ) * embedXZ (opT hπ) * (X 0 - X 1))) *
        rename (transposition (rightIdx i)) f -
      tripleEmbed i ((X 1 - X 2) * embedYZ (opT hϖ) * embedXY (opQ0 hπ)) *
        (tripleEmbed i (embedXZ (opT hϖ)) * rename (transposition (leftIdx i)) f -
          tripleEmbed i (embedXZ (opQ0 hϖ)) *
            rename (transposition (leftIdx i)) (rename (transposition (rightIdx i)) f)) +
      tripleEmbed i ((X 1 - X 2) * embedYZ (opQ0 hϖ) * embedXZ (opQ0 hπ)) *
        (tripleEmbed i (embedXY (opT hϖ)) *
            rename (transposition (rightIdx i)) (rename (transposition (leftIdx i)) f) -
          tripleEmbed i (embedXY (opQ0 hϖ)) *
            rename (transposition (rightIdx i))
              (rename (transposition (leftIdx i)) (rename (transposition (rightIdx i)) f))) := by
  let htL := rename_transposition_leftIdx_tripleEmbed (R := R) i
  let htR := rename_transposition_rightIdx_tripleEmbed (R := R) i
  have h := cubic_comp_expand
    (u := tripleEmbed i (X 1 - X 2)) (v := tripleEmbed i (X 0 - X 1))
    (w := tripleEmbed i (X 0 - X 2))
    (T₁_xy := tripleEmbed i (embedYZ (opT hϖ))) (T₁_yx := tripleEmbed i (embedZY (opT hϖ)))
    (T₁_xz := tripleEmbed i (embedXZ (opT hϖ))) (T₁_yz := tripleEmbed i (embedXY (opT hϖ)))
    (Q₁_xy := tripleEmbed i (embedYZ (opQ0 hϖ))) (Q₁_yx := tripleEmbed i (embedZY (opQ0 hϖ)))
    (Q₁_xz := tripleEmbed i (embedXZ (opQ0 hϖ))) (Q₁_yz := tripleEmbed i (embedXY (opQ0 hϖ)))
    (T₂_yz := tripleEmbed i (embedXY (opT hπ))) (T₂_xz := tripleEmbed i (embedXZ (opT hπ)))
    (Q₂_yz := tripleEmbed i (embedXY (opQ0 hπ))) (Q₂_xz := tripleEmbed i (embedXZ (opQ0 hπ)))
    (s₁ := rename (transposition (rightIdx i))) (s₂ := rename (transposition (leftIdx i)))
    (rename_transposition_self (rightIdx i)) (fun hg ↦ op_mul_of_rename_transposition_eq hϖ hg _)
    (fun g ↦ by simpa [tripleEmbed_embedYZ, strand_rightIdx] using op_mul_X_sub_X hϖ g)
    (fun g ↦ by
      simpa [tripleEmbed_embedYZ, strand_rightIdx] using mul_apply_eq_opT_sub_opQ0 hϖ g)
    (fun g ↦ by simpa [tripleEmbed_embedXY] using mul_apply_eq_opT_sub_opQ0 hπ g)
    (by rw [htR, ← map_neg]; congr 1; simp)
    (by rw [htR]; congr 1; simp) (by rw [htR]; congr 1; simp) (by rw [htL]; congr 1; simp)
    (by rw [htR]; congr 1; simp) (by rw [htR]; congr 1; simp) (by rw [htL]; congr 1; simp)
    (by rw [htL]; congr 1; simp) (by rw [htR]; congr 1; simp) (by rw [htR]; congr 1; simp)
    (by rw [htR]; congr 1; simp) (by rw [htR]; congr 1; simp) f
  simp only [map_mul, map_pow, map_sub] at h ⊢
  linear_combination h

/-- Cleared-denominator difference polynomial for the `f` term in the cubic braid relation. -/
noncomputable def cubicCoeffId (T Q₀ Tt Qt₀ : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 3) R :=
  (embedXY T ^ 2 * embedYZ Tt * (X 0 - X 2) -
    embedXZ Tt * embedXY Q₀ * embedYX Q₀ * (X 1 - X 2)) * (X 1 - X 2) -
  (embedXY T * embedYZ Tt ^ 2 * (X 0 - X 2) -
    embedXZ T * embedYZ Qt₀ * embedZY Qt₀ * (X 0 - X 1)) * (X 0 - X 1)

/-- Cleared-denominator difference polynomial for the `s f` term in the cubic braid relation. -/
noncomputable def cubicCoeffS (T Q₀ Tt : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 3) R :=
  embedXY Q₀ * (embedXY T * embedYZ Tt * (X 0 - X 2) -
    embedYX T * embedXZ Tt * (X 1 - X 2) - embedYZ Tt * embedXZ Tt * (X 0 - X 1))

/-- Cleared-denominator difference polynomial for the `σ f` term in the cubic braid relation. -/
noncomputable def cubicCoeffSigma (T Tt Qt₀ : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 3) R :=
  embedYZ Qt₀ * (embedXY T * embedYZ Tt * (X 0 - X 2) -
    embedZY Tt * embedXZ T * (X 0 - X 1) - embedXY T * embedXZ T * (X 1 - X 2))

/-- Cleared-denominator difference polynomial for `s (σ f)` in the cubic braid relation. -/
noncomputable def cubicCoeffSSigma (T Q₀ Tt Qt₀ : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 3) R := embedXY Q₀ * embedXZ Qt₀ * (embedYZ T - embedYZ Tt)

/-- Cleared-denominator difference polynomial for `σ (s f)` in the cubic braid relation. -/
noncomputable def cubicCoeffSigmaS (T Q₀ Tt Qt₀ : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 3) R := embedYZ Qt₀ * embedXZ Q₀ * (embedXY T - embedXY Tt)

/-- Cleared-denominator difference polynomial for `s (σ (s f))` in the cubic braid relation. -/
noncomputable def cubicCoeffSSigmaS (Q₀ Qt₀ : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 3) R :=
  embedXY Q₀ * embedXZ Qt₀ * embedYZ Q₀ - embedYZ Qt₀ * embedXZ Q₀ * embedXY Qt₀

lemma cubicCoeffId_def (T Q₀ Tt Qt₀ : MvPolynomial (Fin 2) R) :
    cubicCoeffId T Q₀ Tt Qt₀ =
      (embedXY T ^ 2 * embedYZ Tt * (X 0 - X 2) -
        embedXZ Tt * embedXY Q₀ * embedYX Q₀ * (X 1 - X 2)) * (X 1 - X 2) -
      (embedXY T * embedYZ Tt ^ 2 * (X 0 - X 2) -
        embedXZ T * embedYZ Qt₀ * embedZY Qt₀ * (X 0 - X 1)) * (X 0 - X 1) := by rfl
lemma cubicCoeffS_def (T Q₀ Tt : MvPolynomial (Fin 2) R) :
    cubicCoeffS T Q₀ Tt = embedXY Q₀ * (embedXY T * embedYZ Tt * (X 0 - X 2) -
      embedYX T * embedXZ Tt * (X 1 - X 2) - embedYZ Tt * embedXZ Tt * (X 0 - X 1)) := by rfl
lemma cubicCoeffSigma_def (T Tt Qt₀ : MvPolynomial (Fin 2) R) :
    cubicCoeffSigma T Tt Qt₀ = embedYZ Qt₀ * (embedXY T * embedYZ Tt * (X 0 - X 2) -
      embedZY Tt * embedXZ T * (X 0 - X 1) - embedXY T * embedXZ T * (X 1 - X 2)) := by rfl
lemma cubicCoeffSSigma_def (T Q₀ Tt Qt₀ : MvPolynomial (Fin 2) R) :
    cubicCoeffSSigma T Q₀ Tt Qt₀ = embedXY Q₀ * embedXZ Qt₀ * (embedYZ T - embedYZ Tt) := by rfl
lemma cubicCoeffSigmaS_def (T Q₀ Tt Qt₀ : MvPolynomial (Fin 2) R) :
    cubicCoeffSigmaS T Q₀ Tt Qt₀ = embedYZ Qt₀ * embedXZ Q₀ * (embedXY T - embedXY Tt) := by rfl
lemma cubicCoeffSSigmaS_def (Q₀ Qt₀ : MvPolynomial (Fin 2) R) :
    cubicCoeffSSigmaS Q₀ Qt₀ =
      embedXY Q₀ * embedXZ Qt₀ * embedYZ Q₀ - embedYZ Qt₀ * embedXZ Q₀ * embedXY Qt₀ := by rfl

theorem mul_cubic_comp_sub_eq (i : Fin (n - 2))
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ)
    (f : MvPolynomial (Fin n) R) :
    tripleEmbed i ((X 0 - X 1) ^ 2 * (X 0 - X 2) * (X 1 - X 2) ^ 2) *
        (π (ϖ (π f)) - ϖ (π (ϖ f))) =
      tripleEmbed i (cubicCoeffId (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ)) * f -
      tripleEmbed i ((X 1 - X 2) * cubicCoeffS (opT hπ) (opQ0 hπ) (opT hϖ)) *
        rename (transposition (leftIdx i)) f +
      tripleEmbed i ((X 0 - X 1) * cubicCoeffSigma (opT hπ) (opT hϖ) (opQ0 hϖ)) *
        rename (transposition (rightIdx i)) f +
      tripleEmbed i ((X 0 - X 1) * (X 1 - X 2) *
          cubicCoeffSSigma (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ)) *
        rename (transposition (leftIdx i)) (rename (transposition (rightIdx i)) f) +
      tripleEmbed i ((X 0 - X 1) * (X 1 - X 2) *
          cubicCoeffSigmaS (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ)) *
        rename (transposition (rightIdx i)) (rename (transposition (leftIdx i)) f) -
      tripleEmbed i ((X 0 - X 1) * (X 1 - X 2) * cubicCoeffSSigmaS (opQ0 hπ) (opQ0 hϖ)) *
        rename (transposition (leftIdx i))
          (rename (transposition (rightIdx i)) (rename (transposition (leftIdx i)) f)) := by
  have hL := congrArg (tripleEmbed i (X 1 - X 2) * ·) (mul_cubic_comp_left_eq i hπ hϖ f)
  have hR := congrArg (tripleEmbed i (X 0 - X 1) * ·) (mul_cubic_comp_right_eq i hπ hϖ f)
  rw [rename_transposition_braid i f] at hL ⊢
  simp only [cubicCoeffId_def, cubicCoeffS_def, cubicCoeffSigma_def, cubicCoeffSSigma_def,
    cubicCoeffSigmaS_def, cubicCoeffSSigmaS_def, map_mul, map_sub, map_pow] at hL hR ⊢
  linear_combination hL - hR

private lemma not_le_add_single_pair {N : ℕ} {a b a' b' : Fin 3}
    (hab' : a' ≠ b') (hne : (a', b') ≠ (a, b))
    {d₀ : Fin 3 →₀ ℕ} (hd₀ : ∀ v : Fin 3, d₀ v < N) :
    ¬(Finsupp.single a' (2 * N) + Finsupp.single b' N ≤
      d₀ + (Finsupp.single a (2 * N) + Finsupp.single b N)) := by
  intro hle
  by_cases ha : a' = a
  · have hbb' : b' ≠ b := fun h ↦ hne (Prod.ext ha h)
    have hba : b' ≠ a := ha ▸ hab'.symm
    exact absurd (by simpa [hab', hba.symm, hbb'.symm] using hle b' : N ≤ d₀ b')
      (Nat.not_le_of_lt (hd₀ b'))
  · have h1 := hle a'
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hab'.symm, Ne.symm ha,
      ↓reduceIte, add_zero, zero_add] at h1
    have hba : (if b = a' then N else 0) ≤ N := by split_ifs <;> omega
    have := hd₀ a'; omega

private lemma pairMonom_sum_vanish {p : Fin 6 → Fin 3 × Fin 3} (hp_inj : Function.Injective p)
    (hp_ne : ∀ k, (p k).1 ≠ (p k).2) (A : Fin 6 → MvPolynomial (Fin 3) R)
    (hsum : ∀ N : ℕ, ∑ k : Fin 6, A k * (X (p k).1 ^ (2 * N) * X (p k).2 ^ N) = 0) :
    ∀ k, A k = 0 := by
  classical
  intro k; by_contra hAk
  obtain ⟨d₀, hd₀⟩ := support_nonempty.mpr hAk
  let N : ℕ := ∑ v : Fin 3, (A k).degreeOf v + 1
  have hlt : ∀ v : Fin 3, d₀ v < N := fun v ↦ Nat.lt_succ_of_le <| le_trans
    (le_degreeOf_of_mem_support v hd₀) (Finset.single_le_sum
      (f := fun w ↦ (A k).degreeOf w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))
  have hc := congrArg (fun f : MvPolynomial (Fin 3) R ↦
    f.coeff (d₀ + (Finsupp.single (p k).1 (2 * N) + Finsupp.single (p k).2 N))) (hsum N)
  rw [coeff_sum, Finset.sum_eq_single k] at hc
  · rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      coeff_mul_monomial, mul_one] at hc
    exact (mem_support_iff.mp hd₀) (by simpa using hc)
  · intro j _ hjk
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_mul_monomial']
    exact ite_eq_right_iff.mpr fun hle ↦
      absurd hle (not_le_add_single_pair (hp_ne j) (fun heq ↦ hjk (hp_inj heq)) hlt)
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

private lemma X_sub_X_fin3_ne_zero [Nontrivial R] {a b : Fin 3} (hab : a ≠ b) :
    (X a - X b : MvPolynomial (Fin 3) R) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : MvPolynomial (Fin 3) R ↦ p.coeff (Finsupp.single a 1)) h
  have hne : Finsupp.single b 1 ≠ Finsupp.single a 1 := fun h' ↦
    hab (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h').symm
  simp [coeff_X, hne] at hc

/-- **Lemma (`\ref{expansions}`, equivalence)**: over an integral domain `R`, adjacent operators
`π` and `ϖ` satisfy the cubic braid relation `π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ` iff all six
cleared-denominator coefficient polynomials vanish. -/
theorem cubicBraid_iff_coeffs_eq [IsDomain R] {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ) :
    π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ ↔
      cubicCoeffId (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffS (opT hπ) (opQ0 hπ) (opT hϖ) = 0 ∧
      cubicCoeffSigma (opT hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSSigma (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSigmaS (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSSigmaS (opQ0 hπ) (opQ0 hϖ) = 0 := by
  obtain ⟨iv, hiv⟩ := i; obtain ⟨jv, hjv⟩ := j
  let k : Fin (n - 2) := ⟨iv, by change iv + 1 = jv at hij; omega⟩
  revert hπ hϖ; rw [show (⟨iv, hiv⟩ : Fin (n - 1)) = leftIdx k from Fin.ext rfl,
    show (⟨jv, hjv⟩ : Fin (n - 1)) = rightIdx k from Fin.ext hij.symm]; intro hπ hϖ
  have h01 := X_sub_X_fin3_ne_zero (R := R) (by decide : (0 : Fin 3) ≠ 1)
  have h02 := X_sub_X_fin3_ne_zero (R := R) (by decide : (0 : Fin 3) ≠ 2)
  have h12 := X_sub_X_fin3_ne_zero (R := R) (by decide : (1 : Fin 3) ≠ 2)
  constructor
  · intro hbr
    let p : Fin 6 → Fin 3 × Fin 3 := ![(0, 1), (1, 0), (0, 2), (1, 2), (2, 0), (2, 1)]
    let A : Fin 6 → MvPolynomial (Fin 3) R := ![
      cubicCoeffId (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ),
      -((X 1 - X 2) * cubicCoeffS (opT hπ) (opQ0 hπ) (opT hϖ)),
      (X 0 - X 1) * cubicCoeffSigma (opT hπ) (opT hϖ) (opQ0 hϖ),
      (X 0 - X 1) * (X 1 - X 2) * cubicCoeffSSigma (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ),
      (X 0 - X 1) * (X 1 - X 2) * cubicCoeffSigmaS (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ),
      -((X 0 - X 1) * (X 1 - X 2) * cubicCoeffSSigmaS (opQ0 hπ) (opQ0 hϖ))]
    have hvan := pairMonom_sum_vanish (p := p) (by decide) (by decide) A fun N ↦ by
      let f₀ : MvPolynomial (Fin 3) R := X 0 ^ (2 * N) * X 1 ^ N
      have hev := mul_cubic_comp_sub_eq k hπ hϖ (tripleEmbed k f₀)
      have hbr0 : π (ϖ (π (tripleEmbed k f₀))) = ϖ (π (ϖ (tripleEmbed k f₀))) :=
        LinearMap.congr_fun hbr (tripleEmbed k f₀)
      rw [sub_eq_zero.mpr hbr0, mul_zero] at hev
      simp only [f₀, map_mul, map_pow, rename_transposition_leftIdx_tripleEmbed,
        rename_transposition_rightIdx_tripleEmbed, swap3_01_X_zero, swap3_01_X_one, swap3_01_X_two,
        swap3_12_X_zero, swap3_12_X_one] at hev
      apply tripleEmbed_injective k; rw [map_zero, hev]; simp [Fin.sum_univ_six, p, A]; ring
    exact ⟨hvan 0, (mul_eq_zero.mp (neg_eq_zero.mp (hvan 1))).resolve_left h12,
      (mul_eq_zero.mp (hvan 2)).resolve_left h01,
      (mul_eq_zero.mp (hvan 3)).resolve_left (mul_ne_zero h01 h12),
      (mul_eq_zero.mp (hvan 4)).resolve_left (mul_ne_zero h01 h12),
      (mul_eq_zero.mp (neg_eq_zero.mp (hvan 5))).resolve_left (mul_ne_zero h01 h12)⟩
  · rintro ⟨hId, hS, hSig, hSSig, hSigS, hSSigS⟩
    refine LinearMap.ext fun f ↦ ?_
    have hev := mul_cubic_comp_sub_eq k hπ hϖ f
    rw [hId, hS, hSig, hSSig, hSigS, hSSigS] at hev
    simp only [mul_zero, map_zero, zero_mul, sub_zero, add_zero, LinearMap.comp_apply] at hev ⊢
    exact sub_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left ((tripleEmbed_eq_zero_iff k).not.mpr
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h01) h02) (pow_ne_zero 2 h12))))

/-- `Fin (n - 2)`-indexed version of `cubicBraid_iff_coeffs_eq`. -/
theorem cubicBraid_finSubTwo_iff_coeffs_eq [IsDomain R] (i : Fin (n - 2))
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp (leftIdx i) π) (hϖ : IsPolDivDiffOp (rightIdx i) ϖ) :
    π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ ↔
      cubicCoeffId (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffS (opT hπ) (opQ0 hπ) (opT hϖ) = 0 ∧
      cubicCoeffSigma (opT hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSSigma (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSigmaS (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSSigmaS (opQ0 hπ) (opQ0 hϖ) = 0 :=
  cubicBraid_iff_coeffs_eq (leftIdx_add_one_eq_rightIdx i) hπ hϖ

end Expansions

/-! ### 3. Degenerate and Non-Degenerate Operators (`\ref{degnondeg}`) -/

section DegNonDeg

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Remark (`\ref{degnondeg}`)**: a polynomial divided difference operator `π` is
**non-degenerate** if neither its canonical `opQ0` polynomial nor its invariant `opT` polynomial
vanishes. -/
def IsNonDegenerateOp {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : Prop := opQ0 hπ ≠ 0 ∧ opT hπ ≠ 0

theorem isNonDegenerateOp_iff {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : IsNonDegenerateOp hπ ↔ opQ0 hπ ≠ 0 ∧ opT hπ ≠ 0 := Iff.rfl

/-- **Remark (`\ref{degnondeg}`)**: a polynomial divided difference operator `π` is **degenerate**
if either `opQ0` or `opT` vanishes. -/
def IsDegenerateOp {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : Prop := opQ0 hπ = 0 ∨ opT hπ = 0

theorem isDegenerateOp_iff {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : IsDegenerateOp hπ ↔ opQ0 hπ = 0 ∨ opT hπ = 0 := Iff.rfl

theorem not_isNonDegenerateOp_iff {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : ¬IsNonDegenerateOp hπ ↔ IsDegenerateOp hπ := by
  rw [isNonDegenerateOp_iff, isDegenerateOp_iff]; tauto

theorem not_isDegenerateOp_iff {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) : ¬IsDegenerateOp hπ ↔ IsNonDegenerateOp hπ := by
  rw [isNonDegenerateOp_iff, isDegenerateOp_iff]; tauto

theorem opQ0_eq_zero_and_opT_eq_zero_iff_eq_zero {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    opQ0 hπ = 0 ∧ opT hπ = 0 ↔ π = 0 := by
  refine ⟨fun ⟨hQ, hT⟩ ↦ ?_, fun h ↦ by
    subst h
    have hz : (0 : Module.End R (MvPolynomial (Fin n) R)) = polDivDiffMap i 0 0 0 0 := by
      ext f; simp [polDivDiffMap_apply]
    exact ⟨by simpa using opQ0_eq hπ hz, by simpa [polyT_def] using opT_eq hπ hz⟩⟩
  have hR : opR0 hπ = 0 := isLeftRegular_X_sub_X (by decide : (0 : Fin 2) ≠ 1) <| by
    beta_reduce; have h := opT_def hπ; rw [hQ, hT, add_zero] at h; rw [mul_zero]; exact h.symm
  rw [polDivDiffMap_opQ0_opR0 hπ, hQ, hR]; ext f; simp [polDivDiffMap_apply]

theorem opT_ne_zero_of_opQ0_eq_zero_of_ne_zero {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (hπ0 : π ≠ 0) (hQ : opQ0 hπ = 0) : opT hπ ≠ 0 :=
  fun hT ↦ hπ0 ((opQ0_eq_zero_and_opT_eq_zero_iff_eq_zero hπ).mp ⟨hQ, hT⟩)

theorem opQ0_ne_zero_of_opT_eq_zero_of_ne_zero {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (hπ0 : π ≠ 0) (hT : opT hπ = 0) : opQ0 hπ ≠ 0 :=
  fun hQ ↦ hπ0 ((opQ0_eq_zero_and_opT_eq_zero_iff_eq_zero hπ).mp ⟨hQ, hT⟩)

theorem apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (hQ : opQ0 hπ = 0) (f : MvPolynomial (Fin n) R) : π f = pairEmbed i (opR0 hπ) * f := by
  conv_lhs => rw [polDivDiffMap_opQ0_opR0 hπ]
  rw [hQ, polDivDiffMap_apply]; simp

theorem opQ0_eq_zero_iff_forall_eq_mul {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    opQ0 hπ = 0 ↔ ∀ f, π f = pairEmbed i (opR0 hπ) * f := by
  refine ⟨apply_eq_pairEmbed_opR0_mul_of_opQ0_eq_zero hπ, fun h ↦ ?_⟩
  have hQ := pairEmbed_canonQ0_eq i 0 (opQ0 hπ) (opR0 hπ) 0
  rw [canonQ0_zero_zero, ← polDivDiffMap_opQ0_opR0 hπ, h (X (strand i)), h 1, mul_one] at hQ
  exact pairEmbed_injective i (by rw [map_zero]; linear_combination hQ)

theorem opT_eq_of_opQ0_eq_zero {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hQ : opQ0 hπ = 0) : opT hπ = (X 0 - X 1) * opR0 hπ := by
  rw [opT_def, hQ, add_zero]

theorem opQ0_eq_of_opT_eq_zero {i : Fin (n - 1)} {π : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hT : opT hπ = 0) : opQ0 hπ = -(X 0 - X 1) * opR0 hπ := by
  have h := opT_def hπ; rw [hT] at h; linear_combination -h

theorem apply_eq_pairEmbed_opR0_mul_rename_of_opT_eq_zero {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π)
    (hT : opT hπ = 0) (f : MvPolynomial (Fin n) R) :
    π f = pairEmbed i (opR0 hπ) * rename (transposition i) f := by
  apply isLeftRegular_X_sub_X (strand_ne_strandSucc i); beta_reduce
  rw [mul_apply_eq_opT_sub_opQ0 hπ, hT, map_zero, zero_mul, zero_sub, opQ0_eq_of_opT_eq_zero hπ hT]
  simp only [neg_mul, map_neg, map_mul, map_sub, pairEmbed_X_zero, pairEmbed_X_one]; ring

theorem opT_eq_zero_iff_forall_eq_mul_rename {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    opT hπ = 0 ↔ ∀ f, π f = pairEmbed i (opR0 hπ) * rename (transposition i) f := by
  refine ⟨apply_eq_pairEmbed_opR0_mul_rename_of_opT_eq_zero hπ, fun h ↦ ?_⟩
  have hT := pairEmbed_polyT_eq i 0 (opQ0 hπ) (opR0 hπ) 0
  rw [← polDivDiffMap_opQ0_opR0 hπ, ← opT_eq hπ (polDivDiffMap_opQ0_opR0 hπ),
    h (X (strand i)), h 1, rename_X, transposition_apply_strand, map_one, mul_one] at hT
  exact pairEmbed_injective i (by rw [map_zero]; linear_combination hT)

theorem opT_eq_zero_iff_eq_polDivDiffMap_S {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    opT hπ = 0 ↔ ∃ S : MvPolynomial (Fin 2) R, π = polDivDiffMap i 0 0 0 S := by
  refine ⟨fun hT ↦ ⟨opR0 hπ, LinearMap.ext fun f ↦ ?_⟩, fun ⟨S, hS⟩ ↦ ?_⟩
  · rw [apply_eq_pairEmbed_opR0_mul_rename_of_opT_eq_zero hπ hT f, polDivDiffMap_apply]; simp
  · have hT := opT_eq hπ hS; rwa [polyT_def, zero_add, mul_zero, add_zero] at hT

end DegNonDeg

/-! ### 4. Almost Equality (`\ref{almosteq}`) and Pure Bivariate Irreducibles -/

section AlmostEqual

variable {R K : Type*}

/-- **Definition (`\ref{almosteq}`)**: two nonzero bivariate polynomials `Q` and `Qt` are
**almost equal** if they share a common factor `Qhat` up to univariate factors satisfying
`ql * qr = qtl * qtr`. -/
def AlmostEqual [CommSemiring R] (Q Qt : MvPolynomial (Fin 2) R) : Prop :=
  Q ≠ 0 ∧ Qt ≠ 0 ∧ ∃ (Qhat : MvPolynomial (Fin 2) R) (ql qr qtl qtr : Polynomial R),
    ql * qr = qtl * qtr ∧ Q = univar0 ql * univar1 qr * Qhat ∧ Qt = univar0 qtl * univar1 qtr * Qhat

theorem almostEqual_def [CommSemiring R] (Q Qt : MvPolynomial (Fin 2) R) :
    AlmostEqual Q Qt ↔
      Q ≠ 0 ∧ Qt ≠ 0 ∧ ∃ (Qhat : MvPolynomial (Fin 2) R) (ql qr qtl qtr : Polynomial R),
        ql * qr = qtl * qtr ∧
        Q = univar0 ql * univar1 qr * Qhat ∧ Qt = univar0 qtl * univar1 qtr * Qhat := Iff.rfl

theorem almostEqual_ne_zero_left [CommSemiring R] {Q Qt : MvPolynomial (Fin 2) R}
    (h : AlmostEqual Q Qt) : Q ≠ 0 := h.1
theorem almostEqual_ne_zero_right [CommSemiring R] {Q Qt : MvPolynomial (Fin 2) R}
    (h : AlmostEqual Q Qt) : Qt ≠ 0 := h.2.1
theorem almostEqual_refl [CommSemiring R] {Q : MvPolynomial (Fin 2) R} (hQ : Q ≠ 0) :
    AlmostEqual Q Q := ⟨hQ, hQ, Q, 1, 1, 1, 1, rfl, by simp, by simp⟩
theorem almostEqual_symm [CommSemiring R] {Q Qt : MvPolynomial (Fin 2) R}
    (h : AlmostEqual Q Qt) : AlmostEqual Qt Q :=
  ⟨h.2.1, h.1, let ⟨Qhat, ql, qr, qtl, qtr, hp, h1, h2⟩ := h.2.2;
    ⟨Qhat, qtl, qtr, ql, qr, hp.symm, h2, h1⟩⟩
theorem almostEqual_univar0_mul_univar1 [CommSemiring R] {p₁ p₂ q₁ q₂ : Polynomial R}
    (hp : univar0 p₁ * univar1 p₂ ≠ 0) (hq : univar0 q₁ * univar1 q₂ ≠ 0)
    (hprod : p₁ * p₂ = q₁ * q₂) :
    AlmostEqual (univar0 p₁ * univar1 p₂) (univar0 q₁ * univar1 q₂) :=
  ⟨hp, hq, 1, p₁, p₂, q₁, q₂, hprod, (mul_one _).symm, (mul_one _).symm⟩

private lemma isRelPrime_univar0_of_isRelPrime [Field K] {p q : Polynomial K}
    (hp : p ≠ 0) (hrel : IsRelPrime p q) : IsRelPrime (univar0 p) (univar0 q) := by
  intro d ⟨w, hw⟩ hdq
  have hdw := mul_ne_zero_iff.mp (hw ▸ univar0_eq_zero_iff.not.mpr hp)
  have hdeg : d.degreeOf 1 = 0 := by
    have h1 := degreeOf_mul_eq (n := (1 : Fin 2)) hdw.1 hdw.2
    rw [← hw, degreeOf_one_univar0] at h1; omega
  obtain ⟨dp, rfl⟩ := eq_univar0_of_degreeOf_one_eq_zero hdeg
  exact isUnit_univar0.mpr (hrel (univar0_dvd_iff.mp ⟨w, hw⟩) (univar0_dvd_iff.mp hdq))

private lemma isRelPrime_univar1_of_isRelPrime [Field K] {p q : Polynomial K}
    (hp : p ≠ 0) (hrel : IsRelPrime p q) : IsRelPrime (univar1 p) (univar1 q) :=
  fun d hd1 hd2 ↦ by
  rw [← swap2_univar0] at hd1 hd2
  have hu : IsUnit (swap2 (swap2 d)) := IsUnit.map swap2.toMonoidHom
    (isRelPrime_univar0_of_isRelPrime hp hrel
      (by simpa only [swap2_swap2] using map_dvd swap2 hd1)
      (by simpa only [swap2_swap2] using map_dvd swap2 hd2))
  rwa [swap2_swap2] at hu

private lemma isRelPrime_univar0_univar1 [Field K] {p q : Polynomial K}
    (hp : p ≠ 0) (hq : q ≠ 0) : IsRelPrime (univar0 p) (univar1 q) := by
  intro d ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  have hdw₁ := mul_ne_zero_iff.mp (hw₁ ▸ univar0_eq_zero_iff.not.mpr hp)
  have hd1 : d.degreeOf 1 = 0 := by
    have h := degreeOf_mul_eq (n := (1 : Fin 2)) hdw₁.1 hdw₁.2
    rw [← hw₁, degreeOf_one_univar0] at h; omega
  have hd0' : d.degreeOf 0 = 0 := by
    have h := degreeOf_mul_eq (n := (0 : Fin 2)) hdw₁.1
      (mul_ne_zero_iff.mp (hw₂ ▸ univar1_eq_zero_iff.not.mpr hq)).2
    rw [← hw₂, degreeOf_zero_univar1] at h; omega
  exact (MvPolynomial.isUnit_iff_totalDegree_eq_zero hdw₁.1).mpr
    ((MvPolynomial.totalDegree_eq_zero_iff (p := d)).mpr fun m hm x ↦ by
      have hle := le_degreeOf_of_mem_support x hm
      fin_cases x <;> [simpa [hd0'] using hle; simpa [hd1] using hle])

/-- Product characterization of `AlmostEqual` over a field `K` (`\ref{almosteq}`). -/
theorem almostEqual_iff_exists_mul_eq [Field K] {Q Qt : MvPolynomial (Fin 2) K} :
    AlmostEqual Q Qt ↔
      Q ≠ 0 ∧ Qt ≠ 0 ∧ ∃ ql qr qtl qtr : Polynomial K,
        ql ≠ 0 ∧ qr ≠ 0 ∧ qtl ≠ 0 ∧ qtr ≠ 0 ∧ ql * qr = qtl * qtr ∧
        univar0 qtl * univar1 qtr * Q = univar0 ql * univar1 qr * Qt := by
  constructor
  · rintro ⟨hQ, hQt, Qhat, ql, qr, qtl, qtr, hprod, h1, h2⟩
    exact ⟨hQ, hQt, ql, qr, qtl, qtr,
      fun h ↦ hQ (by simp [h1, h]), fun h ↦ hQ (by simp [h1, h]),
      fun h ↦ hQt (by simp [h2, h]), fun h ↦ hQt (by simp [h2, h]), hprod, by rw [h1, h2]; ring⟩
  · rintro ⟨hQ, hQt, ql, qr, qtl, qtr, hql, hqr, hqtl, hqtr, hprod, heq⟩
    obtain ⟨ql', qtl', d₀, hrel0, hdl, hdtl⟩ :=
      UniqueFactorizationMonoid.exists_reduced_factors ql hql qtl
    obtain ⟨qr', qtr', d₁, hrel1, hdr, hdtr⟩ :=
      UniqueFactorizationMonoid.exists_reduced_factors qr hqr qtr
    obtain ⟨hd₀, hql'⟩ := mul_ne_zero_iff.mp (hdl.symm ▸ hql)
    obtain ⟨hd₁, hqr'⟩ := mul_ne_zero_iff.mp (hdr.symm ▸ hqr)
    have hqtl' : qtl' ≠ 0 := (mul_ne_zero_iff.mp (hdtl.symm ▸ hqtl)).2
    have hqtr' : qtr' ≠ 0 := (mul_ne_zero_iff.mp (hdtr.symm ▸ hqtr)).2
    have hprod' : ql' * qr' = qtl' * qtr' := mul_left_cancel₀ (mul_ne_zero hd₀ hd₁) <| by
      rw [← hdl, ← hdr, ← hdtl, ← hdtr] at hprod; linear_combination hprod
    have heq' : univar0 qtl' * univar1 qtr' * Q = univar0 ql' * univar1 qr' * Qt :=
      mul_left_cancel₀ (mul_ne_zero (univar0_eq_zero_iff.not.mpr hd₀)
        (univar1_eq_zero_iff.not.mpr hd₁)) <| by
        rw [← hdtl, ← hdtr, ← hdl, ← hdr] at heq
        simp only [map_mul] at heq; linear_combination heq
    have hrelA : IsRelPrime (univar0 ql' * univar1 qr') (univar0 qtl' * univar1 qtr') :=
      IsRelPrime.mul_left (IsRelPrime.mul_right (isRelPrime_univar0_of_isRelPrime hql' hrel0)
          (isRelPrime_univar0_univar1 hql' hqtr'))
        (IsRelPrime.mul_right (isRelPrime_univar0_univar1 hqtl' hqr').symm
          (isRelPrime_univar1_of_isRelPrime hqr' hrel1))
    obtain ⟨Qhat, hQhat⟩ : univar0 ql' * univar1 qr' ∣ Q := by
      let := UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 2) K)
      exact hrelA.dvd_of_dvd_mul_left ⟨Qt, by linear_combination heq'⟩
    refine ⟨hQ, hQt, Qhat, ql', qr', qtl', qtr', hprod', hQhat, mul_left_cancel₀
      (mul_ne_zero (univar0_eq_zero_iff.not.mpr hql') (univar1_eq_zero_iff.not.mpr hqr')) ?_⟩
    rw [← heq', hQhat]; ring

theorem almostEqual_trans [Field K] {Q₁ Q₂ Q₃ : MvPolynomial (Fin 2) K}
    (h₁ : AlmostEqual Q₁ Q₂) (h₂ : AlmostEqual Q₂ Q₃) : AlmostEqual Q₁ Q₃ := by
  obtain ⟨hQ₁, _, ql₁, qr₁, qtl₁, qtr₁, hql₁, hqr₁, hqtl₁, hqtr₁, hp₁, he₁⟩ :=
    almostEqual_iff_exists_mul_eq.mp h₁
  obtain ⟨_, hQ₃, ql₂, qr₂, qtl₂, qtr₂, hql₂, hqr₂, hqtl₂, hqtr₂, hp₂, he₂⟩ :=
    almostEqual_iff_exists_mul_eq.mp h₂
  refine almostEqual_iff_exists_mul_eq.mpr ⟨hQ₁, hQ₃, ql₁ * ql₂, qr₁ * qr₂, qtl₁ * qtl₂,
    qtr₁ * qtr₂, mul_ne_zero hql₁ hql₂, mul_ne_zero hqr₁ hqr₂, mul_ne_zero hqtl₁ hqtl₂,
    mul_ne_zero hqtr₁ hqtr₂, by rw [mul_mul_mul_comm ql₁ ql₂, hp₁, hp₂]; ring, ?_⟩
  simp only [map_mul]
  linear_combination (univar0 qtl₂ * univar1 qtr₂) * he₁ + (univar0 ql₁ * univar1 qr₁) * he₂

theorem almostEqual_mul_left [CommRing R] [NoZeroDivisors R] {H A B : MvPolynomial (Fin 2) R}
    (hH : H ≠ 0) (hAB : AlmostEqual A B) : AlmostEqual (H * A) (H * B) :=
  ⟨mul_ne_zero hH hAB.1, mul_ne_zero hH hAB.2.1,
    let ⟨Qhat, ql, qr, qtl, qtr, hp, h1, h2⟩ := hAB.2.2
    ⟨H * Qhat, ql, qr, qtl, qtr, hp, by rw [h1]; ring, by rw [h2]; ring⟩⟩

theorem almostEqual_of_mul_left [Field K] {H A B : MvPolynomial (Fin 2) K}
    (hH : H ≠ 0) (h : AlmostEqual (H * A) (H * B)) : AlmostEqual A B := by
  obtain ⟨hHA, hHB, ql, qr, qtl, qtr, hql, hqr, hqtl, hqtr, hprod, heq⟩ :=
    almostEqual_iff_exists_mul_eq.mp h
  exact almostEqual_iff_exists_mul_eq.mpr ⟨right_ne_zero_of_mul hHA, right_ne_zero_of_mul hHB,
    ql, qr, qtl, qtr, hql, hqr, hqtl, hqtr, hprod, mul_left_cancel₀ hH (by linear_combination heq)⟩

/-- A bivariate polynomial `H : MvPolynomial (Fin 2) R` is **pure** if both variables `0` and `1`
occur in `H.vars` (`\ref{almosteq}`). -/
def IsPureTwoVar [CommSemiring R] (H : MvPolynomial (Fin 2) R) : Prop :=
  (0 : Fin 2) ∈ H.vars ∧ (1 : Fin 2) ∈ H.vars

theorem isPureTwoVar_iff_degreeOf [CommSemiring R] (H : MvPolynomial (Fin 2) R) :
    IsPureTwoVar H ↔ H.degreeOf 0 ≠ 0 ∧ H.degreeOf 1 ≠ 0 := by
  simp only [IsPureTwoVar, mem_vars_iff_degreeOf_ne_zero]

theorem isPureTwoVar_ne_zero [CommSemiring R] {H : MvPolynomial (Fin 2) R}
    (hH : IsPureTwoVar H) : H ≠ 0 :=
  ne_zero_of_degreeOf_ne_zero ((isPureTwoVar_iff_degreeOf H).mp hH).1

theorem isPureTwoVar_X_zero_sub_X_one [CommRing R] [Nontrivial R] :
    IsPureTwoVar (X 0 - X 1 : MvPolynomial (Fin 2) R) := by
  have hs : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦
    Fin.zero_ne_one (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) h).symm
  have hm0 : Finsupp.single (0 : Fin 2) 1 ∈ (X 0 - X 1 : MvPolynomial (Fin 2) R).support :=
    mem_support_iff.mpr (by simp [coeff_X, hs])
  have hm1 : Finsupp.single (1 : Fin 2) 1 ∈ (X 0 - X 1 : MvPolynomial (Fin 2) R).support :=
    mem_support_iff.mpr (by simp [coeff_X, hs.symm])
  have hd0 := le_degreeOf_of_mem_support 0 hm0
  have hd1 := le_degreeOf_of_mem_support 1 hm1
  rw [isPureTwoVar_iff_degreeOf]; simp only [Finsupp.single_eq_same] at hd0 hd1; omega

theorem almostEqual_of_mul_X_sub_X [Field K] {A B : MvPolynomial (Fin 2) K}
    (h : AlmostEqual ((X 0 - X 1) * A) ((X 0 - X 1) * B)) : AlmostEqual A B :=
  almostEqual_of_mul_left (isPureTwoVar_ne_zero isPureTwoVar_X_zero_sub_X_one) h

private lemma exists_C_of_isUnit [Field K] {p : MvPolynomial (Fin 2) K} (hp : IsUnit p) :
    ∃ c : K, c ≠ 0 ∧ p = C c := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hp.ne_zero).mp hp)
  exact ⟨p.coeff 0, fun hc ↦ hp.ne_zero (by rw [hC, hc, map_zero]), hC⟩

private lemma degreeOf_eq_zero_of_isUnit [Field K] {p : MvPolynomial (Fin 2) K}
    (hp : IsUnit p) (v : Fin 2) : p.degreeOf v = 0 := by
  obtain ⟨c, _, rfl⟩ := exists_C_of_isUnit hp; simp

private lemma isUnit_univar0_of_irreducible_mul [Field K] {Q W : MvPolynomial (Fin 2) K}
    (hQirr : Irreducible Q) (hQpure : IsPureTwoVar Q) {q : Polynomial K}
    (h : Q = univar0 q * W) : IsUnit (univar0 q) :=
  (hQirr.isUnit_or_isUnit h).resolve_right fun hu ↦
    ((isPureTwoVar_iff_degreeOf Q).mp hQpure).2 <| by
      have hdeg := degreeOf_mul_eq (n := (1 : Fin 2))
        (mul_ne_zero_iff.mp (h ▸ isPureTwoVar_ne_zero hQpure)).1 hu.ne_zero
      rw [← h, degreeOf_one_univar0, degreeOf_eq_zero_of_isUnit hu 1, zero_add] at hdeg
      exact hdeg

private lemma isUnit_univar1_of_irreducible_mul [Field K] {Q W : MvPolynomial (Fin 2) K}
    (hQirr : Irreducible Q) (hQpure : IsPureTwoVar Q) {q : Polynomial K}
    (h : Q = univar1 q * W) : IsUnit (univar1 q) :=
  (hQirr.isUnit_or_isUnit h).resolve_right fun hu ↦
    ((isPureTwoVar_iff_degreeOf Q).mp hQpure).1 <| by
      have hdeg := degreeOf_mul_eq (n := (0 : Fin 2))
        (mul_ne_zero_iff.mp (h ▸ isPureTwoVar_ne_zero hQpure)).1 hu.ne_zero
      rw [← h, degreeOf_zero_univar1, degreeOf_eq_zero_of_isUnit hu 0, zero_add] at hdeg
      exact hdeg

theorem almostEqual_eq_C_mul_of_irreducible_of_isPureTwoVar [Field K]
    {Q Qt : MvPolynomial (Fin 2) K} (h : AlmostEqual Q Qt)
    (hQirr : Irreducible Q) (hQpure : IsPureTwoVar Q) :
    ∃ c : K, c ≠ 0 ∧ Qt = C c * Q := by
  obtain ⟨_, _, Qhat, ql, qr, qtl, qtr, hprod, hQ, hQt⟩ := h
  have huql : IsUnit ql := isUnit_univar0.mp
    (isUnit_univar0_of_irreducible_mul hQirr hQpure (by rw [hQ, mul_assoc]))
  have huqr : IsUnit qr := isUnit_univar1.mp (isUnit_univar1_of_irreducible_mul hQirr hQpure
    (show Q = univar1 qr * (univar0 ql * Qhat) by rw [hQ]; ring))
  have huqt : IsUnit (qtl * qtr) := hprod ▸ huql.mul huqr
  obtain ⟨a, ha0, ha⟩ :=
    exists_C_of_isUnit ((isUnit_univar0.mpr huql).mul (isUnit_univar1.mpr huqr))
  obtain ⟨b, hb0, hb⟩ := exists_C_of_isUnit
    ((isUnit_univar0.mpr (isUnit_of_mul_isUnit_left huqt)).mul
      (isUnit_univar1.mpr (isUnit_of_mul_isUnit_right huqt)))
  refine ⟨b * a⁻¹, mul_ne_zero hb0 (inv_ne_zero ha0), ?_⟩
  rw [hQt, hb, hQ, ha, ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]

private lemma leftInverse_retractRename [CommSemiring R] {f : Fin 2 → Fin 3}
    (hf : Function.Injective f) :
    ∃ g : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 2) R,
      Function.LeftInverse g (MvPolynomial.rename f) := by
  classical
  let gfn : Fin 3 → MvPolynomial (Fin 2) R := fun j ↦
    if h : ∃ i : Fin 2, f i = j then X h.choose else 0
  have hcomp : (MvPolynomial.aeval gfn).comp (MvPolynomial.rename f) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, rename_X, aeval_X, AlgHom.id_apply, gfn]
    split_ifs with hex <;> [exact congrArg X (hf hex.choose_spec); exact absurd ⟨i, rfl⟩ hex]
  exact ⟨MvPolynomial.aeval gfn, fun p ↦ AlgHom.congr_fun hcomp p⟩

private lemma dvd_rename_iff [CommSemiring R] {f : Fin 2 → Fin 3} (hf : Function.Injective f)
    (a b : MvPolynomial (Fin 2) R) : MvPolynomial.rename f a ∣ MvPolynomial.rename f b ↔ a ∣ b := by
  obtain ⟨g, hg⟩ := leftInverse_retractRename (R := R) hf
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨g w, by simpa only [map_mul, hg a, hg b] using congrArg g hw⟩,
    map_dvd (MvPolynomial.rename f)⟩

private lemma degreeOf_rename_eq_zero [CommSemiring R] {f : Fin 2 → Fin 3} {j : Fin 3}
    (hj : j ∉ Set.range f) (p : MvPolynomial (Fin 2) R) :
    (MvPolynomial.rename f p).degreeOf j = 0 := by
  by_contra h
  obtain ⟨i, _, rfl⟩ := mem_vars_rename f p (mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact hj ⟨i, rfl⟩

private lemma irreducible_rename_fin2_fin3 [CommRing R] [IsDomain R] {f : Fin 2 → Fin 3}
    (hf : Function.Injective f) {H : MvPolynomial (Fin 2) R} (hH : Irreducible H) :
    Irreducible (MvPolynomial.rename f H) := by
  obtain ⟨g, hg⟩ := leftInverse_retractRename (R := R) hf
  refine ⟨fun hu ↦ hH.not_isUnit (hg H ▸ IsUnit.map g.toMonoidHom hu), fun {u v} huv ↦ ?_⟩
  have hne : MvPolynomial.rename f H ≠ 0 := fun h0 ↦ hH.ne_zero (hg H ▸ by rw [h0, map_zero])
  have huv0 := mul_ne_zero_iff.mp (huv ▸ hne)
  have hvars : ∀ p : MvPolynomial (Fin 3) R,
      (∀ j ∉ Set.range f, p.degreeOf j = 0) → (p.vars : Set (Fin 3)) ⊆ Set.range f :=
    fun p hp j hj ↦ by by_contra hnr; exact (mem_vars_iff_degreeOf_ne_zero.mp hj) (hp j hnr)
  have hdeguv : ∀ j ∉ Set.range f, u.degreeOf j = 0 ∧ v.degreeOf j = 0 := fun j hj ↦ by
    have h1 := degreeOf_mul_eq (n := j) huv0.1 huv0.2
    rw [← huv, degreeOf_rename_eq_zero hj H] at h1; omega
  obtain ⟨u₀, rfl⟩ :=
    exists_rename_eq_of_vars_subset_range u f hf (hvars u fun j hj ↦ (hdeguv j hj).1)
  obtain ⟨v₀, rfl⟩ :=
    exists_rename_eq_of_vars_subset_range v f hf (hvars v fun j hj ↦ (hdeguv j hj).2)
  exact (hH.isUnit_or_isUnit (MvPolynomial.rename_injective f hf (by rw [map_mul, huv]))).imp
    (IsUnit.map (MvPolynomial.rename f).toMonoidHom)
    (IsUnit.map (MvPolynomial.rename f).toMonoidHom)

theorem irreducible_embedXY [CommRing R] [IsDomain R] {H : MvPolynomial (Fin 2) R}
    (hH : Irreducible H) : Irreducible (embedXY H) := irreducible_rename_fin2_fin3 (by decide) hH
theorem irreducible_embedXZ [CommRing R] [IsDomain R] {H : MvPolynomial (Fin 2) R}
    (hH : Irreducible H) : Irreducible (embedXZ H) := irreducible_rename_fin2_fin3 (by decide) hH
theorem irreducible_embedYZ [CommRing R] [IsDomain R] {H : MvPolynomial (Fin 2) R}
    (hH : Irreducible H) : Irreducible (embedYZ H) := irreducible_rename_fin2_fin3 (by decide) hH

theorem embedXY_dvd_iff [CommSemiring R] (a b : MvPolynomial (Fin 2) R) :
    embedXY a ∣ embedXY b ↔ a ∣ b := dvd_rename_iff (by decide) a b
theorem embedXZ_dvd_iff [CommSemiring R] (a b : MvPolynomial (Fin 2) R) :
    embedXZ a ∣ embedXZ b ↔ a ∣ b := dvd_rename_iff (by decide) a b
theorem embedYZ_dvd_iff [CommSemiring R] (a b : MvPolynomial (Fin 2) R) :
    embedYZ a ∣ embedYZ b ↔ a ∣ b := dvd_rename_iff (by decide) a b

private lemma degreeOf_rename_at [CommSemiring R] {f : Fin 2 → Fin 3}
    (hf : Function.Injective f) {a : Fin 2} {b : Fin 3} (hab : f a = b)
    (p : MvPolynomial (Fin 2) R) : (MvPolynomial.rename f p).degreeOf b = p.degreeOf a := by
  subst hab; exact degreeOf_rename_of_injective hf a

theorem degreeOf_two_embedXY [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (embedXY p).degreeOf 2 = 0 :=
  degreeOf_rename_eq_zero (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi) p
theorem degreeOf_one_embedXZ [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (embedXZ p).degreeOf 1 = 0 :=
  degreeOf_rename_eq_zero (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi) p
theorem degreeOf_zero_embedYZ [CommSemiring R] (p : MvPolynomial (Fin 2) R) :
    (embedYZ p).degreeOf 0 = 0 :=
  degreeOf_rename_eq_zero (by rintro ⟨i, hi⟩; fin_cases i <;> simp at hi) p

private lemma not_dvd_of_degreeOf_lt [CommRing R] [IsDomain R] (a : MvPolynomial (Fin 3) R)
    {b : MvPolynomial (Fin 3) R} {j : Fin 3} (hb : b ≠ 0) (hlt : b.degreeOf j < a.degreeOf j) :
    ¬(a ∣ b) := fun ⟨w, hw⟩ ↦ by
  have haw := mul_ne_zero_iff.mp (hw ▸ hb)
  have hdeg := degreeOf_mul_eq (n := j) haw.1 haw.2; rw [← hw] at hdeg; omega

end AlmostEqual

/-! ### 5. Lemma `\ref{Qneq0}`, `\eqref{relswithT}`, and `\eqref{RanddQ}` -/

section QNeqZero

variable {n : ℕ} {R K : Type*}

/-- **Lemma (`\ref{Qneq0}`, `T`-equality over any integral domain)**: if `π` and `ϖ` satisfy the
cubic braid relation and `opQ0 hπ ≠ 0`, `opQ0 hϖ ≠ 0`, then `opT hπ = opT hϖ`. -/
theorem opT_eq_of_cubicBraid [CommRing R] [IsDomain R] {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ)
    (hQ : opQ0 hπ ≠ 0) (hQt : opQ0 hϖ ≠ 0) (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    opT hπ = opT hϖ := by
  have hSSig := (cubicBraid_iff_coeffs_eq hij hπ hϖ).mp hbraid |>.2.2.2.1
  rw [cubicCoeffSSigma_def] at hSSig
  exact embedYZ_injective (sub_eq_zero.mp ((mul_eq_zero.mp hSSig).resolve_left (mul_ne_zero
    (embedXY_eq_zero_iff.not.mpr hQ) (embedXZ_eq_zero_iff.not.mpr hQt))))

private lemma exists_univar_mul_pure_of_ne_zero [Field K] :
    ∀ (m : ℕ) (Q : MvPolynomial (Fin 2) K), Q.totalDegree ≤ m → Q ≠ 0 →
      ∃ (ql qr : Polynomial K) (Qpure : MvPolynomial (Fin 2) K),
        ql ≠ 0 ∧ qr ≠ 0 ∧ Qpure ≠ 0 ∧ Q = univar0 ql * univar1 qr * Qpure ∧
        ∀ H : MvPolynomial (Fin 2) K, Irreducible H → H ∣ Qpure → IsPureTwoVar H
  | m, Q, hm, hQ => by
    classical
    by_cases hex : ∃ H : MvPolynomial (Fin 2) K, Irreducible H ∧ H ∣ Q ∧ ¬IsPureTwoVar H
    · obtain ⟨H, hHirr, ⟨Q', hQeq⟩, hnotpure⟩ := hex
      have hH0 := hHirr.ne_zero; have hQ'0 : Q' ≠ 0 := fun h ↦ hQ (by rw [hQeq, h, mul_zero])
      have hHdeg : 0 < H.totalDegree := Nat.pos_of_ne_zero fun h0 ↦
        hHirr.not_isUnit ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hH0).mpr h0)
      have htot := totalDegree_mul_of_isDomain hH0 hQ'0; rw [← hQeq] at htot
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      obtain ⟨ql', qr', Qpure', hql', hqr', hQp', hdecomp, hpure'⟩ :=
        exists_univar_mul_pure_of_ne_zero m' Q' (by omega) hQ'0
      rw [isPureTwoVar_iff_degreeOf, not_and_or, not_not, not_not] at hnotpure
      rcases hnotpure with hd0 | hd1
      · obtain ⟨p, rfl⟩ := eq_univar1_of_degreeOf_zero_eq_zero hd0
        exact ⟨ql', p * qr', Qpure', hql', mul_ne_zero (univar1_eq_zero_iff.not.mp hH0) hqr',
          hQp', by rw [hQeq, hdecomp, map_mul]; ring, hpure'⟩
      · obtain ⟨p, rfl⟩ := eq_univar0_of_degreeOf_one_eq_zero hd1
        exact ⟨p * ql', qr', Qpure', mul_ne_zero (univar0_eq_zero_iff.not.mp hH0) hql', hqr',
          hQp', by rw [hQeq, hdecomp, map_mul]; ring, hpure'⟩
    · exact ⟨1, 1, Q, one_ne_zero, one_ne_zero, hQ, by simp,
        fun H hHirr hHd ↦ Classical.byContradiction fun hnot ↦ hex ⟨H, hHirr, hHd, hnot⟩⟩

private lemma embedXZ_dvd_of_dvd_prod [Field K] {H Q₁ Q₂ Q₃ : MvPolynomial (Fin 2) K}
    {p : Polynomial K} (hHirr : Irreducible H) (hHp : IsPureTwoVar H)
    (hp : p ≠ 0) (hQ₁ : Q₁ ≠ 0) (hQ₃ : Q₃ ≠ 0)
    (hdvd : embedXZ H ∣ embedYZ (univar0 p) * embedXY Q₁ * embedXZ Q₂ * embedYZ Q₃) :
    embedXZ H ∣ embedXZ Q₂ := by
  have hXZpr : Prime (embedXZ H) := irreducible_iff_prime.mp (irreducible_embedXZ hHirr)
  have hpD := (isPureTwoVar_iff_degreeOf H).mp hHp
  have h0H : 0 < (embedXZ H).degreeOf 0 := by
    rw [embedXZ_def, degreeOf_rename_at (f := ![0, 2]) (by decide) (a := 0) (b := 0) rfl H]
    exact Nat.pos_of_ne_zero hpD.1
  have h2H : 0 < (embedXZ H).degreeOf 2 := by
    rw [embedXZ_def, degreeOf_rename_at (f := ![0, 2]) (by decide) (a := 1) (b := 2) rfl H]
    exact Nat.pos_of_ne_zero hpD.2
  have hn1 := not_dvd_of_degreeOf_lt (embedXZ H)
    (embedYZ_eq_zero_iff.not.mpr (univar0_eq_zero_iff.not.mpr hp))
    (by rw [degreeOf_zero_embedYZ]; exact h0H)
  have hn2 := not_dvd_of_degreeOf_lt (embedXZ H) (embedXY_eq_zero_iff.not.mpr hQ₁)
    (by rw [degreeOf_two_embedXY]; exact h2H)
  have hn3 := not_dvd_of_degreeOf_lt (embedXZ H) (embedYZ_eq_zero_iff.not.mpr hQ₃)
    (by rw [degreeOf_zero_embedYZ]; exact h0H)
  exact (hXZpr.dvd_or_dvd ((hXZpr.dvd_or_dvd hdvd).resolve_right hn3)).resolve_left
    fun h ↦ (hXZpr.dvd_or_dvd h).elim hn1 hn2

private lemma eq_C_mul_of_pure_factors [Field K] :
    ∀ (m : ℕ) (Qpure Qtpure : MvPolynomial (Fin 2) K) (p₁ p₂ : Polynomial K),
      Qpure.totalDegree ≤ m → Qpure ≠ 0 → Qtpure ≠ 0 → p₁ ≠ 0 → p₂ ≠ 0 →
      (∀ H : MvPolynomial (Fin 2) K, Irreducible H → H ∣ Qpure → IsPureTwoVar H) →
      (∀ H : MvPolynomial (Fin 2) K, Irreducible H → H ∣ Qtpure → IsPureTwoVar H) →
      embedYZ (univar0 p₁) * embedXY Qpure * embedXZ Qtpure * embedYZ Qpure =
        embedYZ (univar0 p₂) * embedXY Qtpure * embedXZ Qpure * embedYZ Qtpure →
      ∃ c : K, c ≠ 0 ∧ Qtpure = C c * Qpure ∧ p₁ = Polynomial.C c * p₂
  | m, Qpure, Qtpure, p₁, p₂, hm, hQp, hQtp, hp₁, hp₂, hpure, htpure, heq => by
    classical
    by_cases hu : IsUnit Qpure
    · have hut : IsUnit Qtpure := Classical.byContradiction fun hnu ↦ by
        obtain ⟨H, hHirr, hHd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hQtp
        have hdvdL := heq ▸ dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right ((embedXZ_dvd_iff H Qtpure).mpr hHd) _) _
        exact hHirr.not_isUnit (isUnit_of_dvd_unit ((embedXZ_dvd_iff H Qpure).mp
          (embedXZ_dvd_of_dvd_prod hHirr (htpure H hHirr hHd) hp₂ hQtp hQtp hdvdL)) hu)
      obtain ⟨a, ha0, rfl⟩ := exists_C_of_isUnit hu; obtain ⟨b, hb0, rfl⟩ := exists_C_of_isUnit hut
      refine ⟨b * a⁻¹, mul_ne_zero hb0 (inv_ne_zero ha0),
        by rw [← map_mul, mul_assoc, inv_mul_cancel₀ ha0, mul_one], ?_⟩
      simp only [embedXY_C, embedXZ_C, embedYZ_C] at heq
      have h1 : embedYZ (univar0 (p₁ * Polynomial.C a)) =
          embedYZ (univar0 (p₂ * Polynomial.C b)) := by
        simp only [map_mul, univar0_C, embedYZ_C]
        exact mul_left_cancel₀ (mt C_eq_zero.mp (mul_ne_zero ha0 hb0) :
          (C (a * b) : MvPolynomial (Fin 3) K) ≠ 0) (by rw [map_mul]; linear_combination heq)
      have ha1 : Polynomial.C a * Polynomial.C a⁻¹ = 1 := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ ha0, Polynomial.C_1]
      calc p₁ = p₁ * Polynomial.C a * Polynomial.C a⁻¹ := by rw [mul_assoc, ha1, mul_one]
        _ = Polynomial.C (b * a⁻¹) * p₂ := by
          rw [univar0_injective (embedYZ_injective h1), Polynomial.C_mul]; ring
    · obtain ⟨H, hHirr, hHd⟩ := WfDvdMonoid.exists_irreducible_factor hu hQp
      have hdvdR := heq.symm ▸ dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right ((embedXZ_dvd_iff H Qpure).mpr hHd) _) _
      obtain ⟨Q₁, hQ₁⟩ := hHd
      obtain ⟨Qt₁, hQt₁⟩ := (embedXZ_dvd_iff H Qtpure).mp
        (embedXZ_dvd_of_dvd_prod hHirr (hpure H hHirr ⟨Q₁, hQ₁⟩) hp₁ hQp hQp hdvdR)
      have hH0 := hHirr.ne_zero
      have hQ₁0 : Q₁ ≠ 0 := fun h ↦ hQp (by rw [hQ₁, h, mul_zero])
      have hQt₁0 : Qt₁ ≠ 0 := fun h ↦ hQtp (by rw [hQt₁, h, mul_zero])
      have hHdeg : 0 < H.totalDegree := Nat.pos_of_ne_zero fun h0 ↦
        hHirr.not_isUnit ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hH0).mpr h0)
      have htot := totalDegree_mul_of_isDomain hH0 hQ₁0; rw [← hQ₁] at htot
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have heq1 : embedYZ (univar0 p₁) * embedXY Q₁ * embedXZ Qt₁ * embedYZ Q₁ =
          embedYZ (univar0 p₂) * embedXY Qt₁ * embedXZ Q₁ * embedYZ Qt₁ :=
        mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (embedXY_eq_zero_iff.not.mpr hH0)
          (embedXZ_eq_zero_iff.not.mpr hH0)) (embedYZ_eq_zero_iff.not.mpr hH0)) <| by
          rw [hQ₁, hQt₁] at heq; simp only [map_mul] at heq; linear_combination heq
      obtain ⟨c, hc0, hQtc, hpc⟩ :=
        eq_C_mul_of_pure_factors m' Q₁ Qt₁ p₁ p₂ (by omega) hQ₁0 hQt₁0 hp₁ hp₂
          (fun K' hK' hKd ↦ hpure K' hK' (dvd_trans hKd ⟨H, by rw [hQ₁]; ring⟩))
          (fun K' hK' hKd ↦ htpure K' hK' (dvd_trans hKd ⟨H, by rw [hQt₁]; ring⟩)) heq1
      exact ⟨c, hc0, by rw [hQt₁, hQtc, hQ₁]; ring, hpc⟩

/-- **Lemma (`\ref{Qneq0}`)**: over a field `K`, if adjacent nonzero operators `π` and `ϖ`
satisfy the cubic braid relation and `opQ0 hπ ≠ 0`, `opQ0 hϖ ≠ 0`, then `opT hπ = opT hϖ` and
`AlmostEqual (opQ0 hπ) (opQ0 hϖ)`. -/
theorem Qneq0 [Field K] {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j)
    {π ϖ : Module.End K (MvPolynomial (Fin n) K)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ)
    (hQ : opQ0 hπ ≠ 0) (hQt : opQ0 hϖ ≠ 0) (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    opT hπ = opT hϖ ∧ AlmostEqual (opQ0 hπ) (opQ0 hϖ) := by
  refine ⟨opT_eq_of_cubicBraid hij hπ hϖ hQ hQt hbraid, ?_⟩
  have hSSS := (cubicBraid_iff_coeffs_eq hij hπ hϖ).mp hbraid |>.2.2.2.2.2
  rw [cubicCoeffSSigmaS_def, sub_eq_zero] at hSSS
  obtain ⟨ql, qr, Qpure, hql, hqr, hQp, hQeq, hpure⟩ :=
    exists_univar_mul_pure_of_ne_zero (opQ0 hπ).totalDegree (opQ0 hπ) le_rfl hQ
  obtain ⟨qtl, qtr, Qtpure, hqtl, hqtr, hQtp, hQteq, htpure⟩ :=
    exists_univar_mul_pure_of_ne_zero (opQ0 hϖ).totalDegree (opQ0 hϖ) le_rfl hQt
  have heq3 : embedYZ (univar0 (qr * ql)) * embedXY Qpure * embedXZ Qtpure * embedYZ Qpure =
      embedYZ (univar0 (qtr * qtl)) * embedXY Qtpure * embedXZ Qpure * embedYZ Qtpure :=
    mul_left_cancel₀ (mul_ne_zero
      (embedXZ_eq_zero_iff.not.mpr (univar0_eq_zero_iff.not.mpr (mul_ne_zero hql hqtl)))
      (embedYZ_eq_zero_iff.not.mpr (univar1_eq_zero_iff.not.mpr (mul_ne_zero hqtr hqr)))) <| by
      simp only [map_mul]; rw [hQeq, hQteq] at hSSS
      simp only [map_mul, embedXY_univar0, embedXY_univar1, embedXZ_univar1] at hSSS
      linear_combination hSSS
  obtain ⟨c, hc0, hQtc, hp⟩ :=
    eq_C_mul_of_pure_factors Qpure.totalDegree Qpure Qtpure (qr * ql) (qtr * qtl)
      le_rfl hQp hQtp (mul_ne_zero hqr hql) (mul_ne_zero hqtr hqtl) hpure htpure heq3
  refine almostEqual_iff_exists_mul_eq.mpr ⟨hQ, hQt, ql, qr, Polynomial.C c * qtl, qtr,
    hql, hqr, mul_ne_zero (Polynomial.C_ne_zero.mpr hc0) hqtl, hqtr, by linear_combination hp, ?_⟩
  rw [hQeq, hQteq, hQtc, map_mul, univar0_C]; ring

/-- **Remark after Lemma (`\ref{Qneq0}`, converse for last three coefficients)**: if
`opT hπ = opT hϖ` and `AlmostEqual (opQ0 hπ) (opQ0 hϖ)`, then the three tail coefficients
(`s (σ f)`, `σ (s f)`, and `s (σ (s f))`) in `cubicBraid_iff_coeffs_eq` automatically vanish. -/
theorem cubicTailCoeffs_eq_zero_of_eq_of_almostEqual [CommRing R] {i j : Fin (n - 1)}
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ)
    (hT : opT hπ = opT hϖ) (hQ : AlmostEqual (opQ0 hπ) (opQ0 hϖ)) :
    cubicCoeffSSigma (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSigmaS (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 ∧
      cubicCoeffSSigmaS (opQ0 hπ) (opQ0 hϖ) = 0 := by
  refine ⟨by rw [cubicCoeffSSigma_def, hT, sub_self, mul_zero],
    by rw [cubicCoeffSigmaS_def, hT, sub_self, mul_zero], ?_⟩
  obtain ⟨_, _, Qhat, ql, qr, qtl, qtr, hprod, h1, h2⟩ := hQ
  rw [cubicCoeffSSigmaS_def, sub_eq_zero, h1, h2]
  simp only [map_mul, embedXY_univar0, embedXY_univar1, embedXZ_univar1]
  have hp : (embedYZ (univar0 ql) : MvPolynomial (Fin 3) R) * embedYZ (univar0 qr) =
      embedYZ (univar0 qtl) * embedYZ (univar0 qtr) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hprod]
  linear_combination (embedXZ (univar0 ql) * embedXZ (univar0 qtl) * embedYZ (univar1 qtr) *
    embedYZ (univar1 qr) * embedXY Qhat * embedXZ Qhat * embedYZ Qhat) * hp

/-- Equation `\eqref{relswithT}` deduced from `cubicCoeffS = 0` and `cubicCoeffSigma = 0` when
`opQ0 hπ ≠ 0`, `opQ0 hϖ ≠ 0`, and `opT hπ = opT hϖ`. -/
theorem relswithT_of_cubicBraid [CommRing R] [IsDomain R] {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ)
    (hQ : opQ0 hπ ≠ 0) (hQt : opQ0 hϖ ≠ 0) (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    let T := opT hπ
    embedXZ T * (embedYX T * (X 1 - X 2) + embedYZ T * (X 0 - X 1)) =
      embedXY T * embedYZ T * (X 0 - X 2) ∧
    embedXY T * embedYZ T * (X 0 - X 2) =
      embedXZ T * (embedZY T * (X 0 - X 1) + embedXY T * (X 1 - X 2)) := by
  have hT := opT_eq_of_cubicBraid hij hπ hϖ hQ hQt hbraid
  have hc := (cubicBraid_iff_coeffs_eq hij hπ hϖ).mp hbraid
  have hS := hc.2.1; have hSig := hc.2.2.1
  rw [cubicCoeffS_def, ← hT] at hS; rw [cubicCoeffSigma_def, ← hT] at hSig
  exact ⟨by linear_combination -((mul_eq_zero.mp hS).resolve_left (embedXY_eq_zero_iff.not.mpr hQ)),
    by linear_combination (mul_eq_zero.mp hSig).resolve_left (embedYZ_eq_zero_iff.not.mpr hQt)⟩

theorem cubicCoeffS_eq_zero_of_relswithT [CommRing R] {T Q₀ Tt : MvPolynomial (Fin 2) R}
    (hT : T = Tt) (hrel : embedXZ T * (embedYX T * (X 1 - X 2) + embedYZ T * (X 0 - X 1)) =
      embedXY T * embedYZ T * (X 0 - X 2)) : cubicCoeffS T Q₀ Tt = 0 := by
  rw [cubicCoeffS_def, ← hT]; linear_combination -(embedXY Q₀) * hrel

theorem cubicCoeffSigma_eq_zero_of_relswithT [CommRing R] {T Tt Qt₀ : MvPolynomial (Fin 2) R}
    (hT : T = Tt) (hrel : embedXY T * embedYZ T * (X 0 - X 2) =
      embedXZ T * (embedZY T * (X 0 - X 1) + embedXY T * (X 1 - X 2))) :
    cubicCoeffSigma T Tt Qt₀ = 0 := by
  rw [cubicCoeffSigma_def, ← hT]; linear_combination (embedYZ Qt₀) * hrel

private lemma embedXY_mul_swap2_sub_opQ0 [CommRing R] {i : Fin (n - 1)}
    {π : Module.End R (MvPolynomial (Fin n) R)} (hπ : IsPolDivDiffOp i π) :
    opT hπ * swap2 (opT hπ) - opQ0 hπ * swap2 (opQ0 hπ) =
      (X 0 - X 1) ^ 2 * (divDiff2 (opR0 hπ * swap2 (opT hπ)) + opR0 hπ * swap2 (opR0 hπ)) := by
  have hQ : opQ0 hπ = opT hπ - (X 0 - X 1) * opR0 hπ := by
    have := opT_def hπ; linear_combination -this
  have hsQ : swap2 (opQ0 hπ) = swap2 (opT hπ) + (X 0 - X 1) * swap2 (opR0 hπ) := by
    rw [hQ, map_sub, map_mul, map_sub, swap2_X_zero, swap2_X_one]; ring
  have hmul : (X 0 - X 1) * divDiff2 (opR0 hπ * swap2 (opT hπ)) =
      opR0 hπ * swap2 (opT hπ) - swap2 (opR0 hπ) * opT hπ := by
    rw [mul_divDiff2, map_mul, swap2_swap2]
  rw [hsQ, hQ]; linear_combination -(X 0 - X 1) * hmul

private lemma cubicCoeffId_eq_of_relswithT [CommRing R] {i j : Fin (n - 1)}
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ) (hT : opT hπ = opT hϖ)
    (hrel1 : embedXZ (opT hπ) *
        (embedYX (opT hπ) * (X 1 - X 2) + embedYZ (opT hπ) * (X 0 - X 1)) =
      embedXY (opT hπ) * embedYZ (opT hπ) * (X 0 - X 2))
    (hrel2 : embedXY (opT hπ) * embedYZ (opT hπ) * (X 0 - X 2) =
      embedXZ (opT hπ) *
        (embedZY (opT hπ) * (X 0 - X 1) + embedXY (opT hπ) * (X 1 - X 2))) :
    cubicCoeffId (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) =
      embedXZ (opT hπ) * (X 0 - X 1) ^ 2 * (X 1 - X 2) ^ 2 *
        (embedXY (divDiff2 (opR0 hπ * swap2 (opT hπ)) + opR0 hπ * swap2 (opR0 hπ)) -
          embedYZ (divDiff2 (opR0 hϖ * swap2 (opT hπ)) + opR0 hϖ * swap2 (opR0 hϖ))) := by
  have hXY := congrArg (embedXY (R := R)) (embedXY_mul_swap2_sub_opQ0 hπ)
  have hYZ := congrArg (embedYZ (R := R)) (embedXY_mul_swap2_sub_opQ0 hϖ)
  simp only [map_sub, map_mul, map_pow, embedXY_swap2, embedYZ_swap2, embedXY_X_zero,
    embedXY_X_one, embedYZ_X_zero, embedYZ_X_one, ← hT] at hXY hYZ
  rw [cubicCoeffId_def, ← hT]
  linear_combination -(embedXY (opT hπ) * (X 1 - X 2)) * hrel1 -
    (embedYZ (opT hπ) * (X 0 - X 1)) * hrel2 +
    (embedXZ (opT hπ) * (X 1 - X 2) ^ 2) * hXY - (embedXZ (opT hπ) * (X 0 - X 1) ^ 2) * hYZ

private lemma eq_C_of_degreeOf_zero_of_isSymmetric [CommSemiring R] {p : MvPolynomial (Fin 2) R}
    (hs : p.IsSymmetric) (h0 : p.degreeOf 0 = 0) : p = C (p.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.mp ((MvPolynomial.totalDegree_eq_zero_iff (p := p)).mpr
    fun m hm x ↦ by
      have hle := le_degreeOf_of_mem_support x hm
      fin_cases x <;> [simpa [h0] using hle;
        simpa [degreeOf_one_eq_degreeOf_zero_of_isSymmetric hs, h0] using hle])

/-- Equation `\eqref{RanddQ}` deduced from the cubic braid relation in the non-degenerate case
(`opQ0 hπ ≠ 0`, `opQ0 hϖ ≠ 0`, `opT hπ ≠ 0`). -/
theorem randdQ_of_cubicBraid [CommRing R] [IsDomain R] {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ)
    (hQ : opQ0 hπ ≠ 0) (hQt : opQ0 hϖ ≠ 0) (hT0 : opT hπ ≠ 0)
    (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    ∃ ν : R,
      divDiff2 (opR0 hπ * swap2 (opT hπ)) + opR0 hπ * swap2 (opR0 hπ) = C ν ∧
      divDiff2 (opR0 hϖ * swap2 (opT hπ)) + opR0 hϖ * swap2 (opR0 hϖ) = C ν := by
  have hT := opT_eq_of_cubicBraid hij hπ hϖ hQ hQt hbraid
  obtain ⟨hrel1, hrel2⟩ := relswithT_of_cubicBraid hij hπ hϖ hQ hQt hbraid
  have hId := (cubicBraid_iff_coeffs_eq hij hπ hϖ).mp hbraid |>.1
  rw [cubicCoeffId_eq_of_relswithT hπ hϖ hT hrel1 hrel2] at hId
  let A := divDiff2 (opR0 hπ * swap2 (opT hπ)) + opR0 hπ * swap2 (opR0 hπ)
  let B := divDiff2 (opR0 hϖ * swap2 (opT hπ)) + opR0 hϖ * swap2 (opR0 hϖ)
  have heq : embedXY A = embedYZ B := sub_eq_zero.mp ((mul_eq_zero.mp hId).resolve_left
    (mul_ne_zero (mul_ne_zero (embedXZ_eq_zero_iff.not.mpr hT0)
      (pow_ne_zero 2 (X_sub_X_fin3_ne_zero (by decide))))
      (pow_ne_zero 2 (X_sub_X_fin3_ne_zero (by decide)))))
  have hAsym : A.IsSymmetric := (isSymmetric_finTwo_iff A).mpr
    (by simp only [A, map_add, swap2_divDiff2, map_mul, swap2_swap2, mul_comm])
  have hBsym : B.IsSymmetric := (isSymmetric_finTwo_iff B).mpr
    (by simp only [B, map_add, swap2_divDiff2, map_mul, swap2_swap2, mul_comm])
  have hA0 : A.degreeOf 0 = 0 := by
    rw [← degreeOf_rename_at (f := ![0, 1]) (by decide) (a := 0) (b := 0) rfl A,
      ← embedXY_def, heq, degreeOf_zero_embedYZ]
  have hB0 : B.degreeOf 0 = 0 := by
    rw [← degreeOf_one_eq_degreeOf_zero_of_isSymmetric hBsym,
      ← degreeOf_rename_at (f := ![1, 2]) (by decide) (a := 1) (b := 2) rfl B,
      ← embedYZ_def, ← heq, degreeOf_two_embedXY]
  have hAC := eq_C_of_degreeOf_zero_of_isSymmetric hAsym hA0
  have hBC := eq_C_of_degreeOf_zero_of_isSymmetric hBsym hB0
  have hν : A.coeff 0 = B.coeff 0 := by
    simpa using congrArg (fun p : MvPolynomial (Fin 3) R ↦ p.coeff 0)
      (show (C (A.coeff 0) : MvPolynomial (Fin 3) R) = C (B.coeff 0) from by
        conv_lhs => rw [← embedXY_C, ← hAC, heq, hBC, embedYZ_C])
  exact ⟨A.coeff 0, hAC, hν ▸ hBC⟩

theorem cubicCoeffId_eq_zero_of_relswithT_of_randdQ [CommRing R] {i j : Fin (n - 1)}
    {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ) (hT : opT hπ = opT hϖ)
    (hrel1 : embedXZ (opT hπ) *
        (embedYX (opT hπ) * (X 1 - X 2) + embedYZ (opT hπ) * (X 0 - X 1)) =
      embedXY (opT hπ) * embedYZ (opT hπ) * (X 0 - X 2))
    (hrel2 : embedXY (opT hπ) * embedYZ (opT hπ) * (X 0 - X 2) =
      embedXZ (opT hπ) *
        (embedZY (opT hπ) * (X 0 - X 1) + embedXY (opT hπ) * (X 1 - X 2)))
    (hν : ∃ ν : R,
      divDiff2 (opR0 hπ * swap2 (opT hπ)) + opR0 hπ * swap2 (opR0 hπ) = C ν ∧
      divDiff2 (opR0 hϖ * swap2 (opT hπ)) + opR0 hϖ * swap2 (opR0 hϖ) = C ν) :
    cubicCoeffId (opT hπ) (opQ0 hπ) (opT hϖ) (opQ0 hϖ) = 0 := by
  obtain ⟨ν, h1, h2⟩ := hν
  simp [cubicCoeffId_eq_of_relswithT hπ hϖ hT hrel1 hrel2, h1, h2]

end QNeqZero

/-! ### 6. Vanishing `T`-Polynomial (`\ref{degenT}`) -/

section DegenT

variable {n : ℕ} {R K : Type*}

/-- Adjacent operators satisfying the cubic braid relation have vanishing `T`-polynomial
simultaneously (`\ref{degenT}`). -/
theorem opT_eq_zero_iff_of_cubicBraid [CommRing R] [IsDomain R] {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {π ϖ : Module.End R (MvPolynomial (Fin n) R)}
    (hπ : IsPolDivDiffOp i π) (hϖ : IsPolDivDiffOp j ϖ)
    (hπ0 : π ≠ 0) (hϖ0 : ϖ ≠ 0) (hbraid : π ∘ₗ ϖ ∘ₗ π = ϖ ∘ₗ π ∘ₗ ϖ) :
    opT hπ = 0 ↔ opT hϖ = 0 := by
  have hc := (cubicBraid_iff_coeffs_eq hij hπ hϖ).mp hbraid
  constructor
  · intro hT; have hS := hc.2.1
    simp only [cubicCoeffS_def, hT, map_zero, zero_mul, sub_zero, zero_sub, mul_neg, neg_eq_zero,
      mul_eq_zero, embedXY_eq_zero_iff, embedYZ_eq_zero_iff, embedXZ_eq_zero_iff] at hS
    have hQ := opQ0_ne_zero_of_opT_eq_zero_of_ne_zero hπ hπ0 hT
    have h01 := X_sub_X_fin3_ne_zero (R := R) (by decide : (0 : Fin 3) ≠ 1)
    tauto
  · intro hTt; have hSig := hc.2.2.1
    simp only [cubicCoeffSigma_def, hTt, map_zero, mul_zero, zero_mul, sub_zero, zero_sub, mul_neg,
      neg_eq_zero, mul_eq_zero, embedYZ_eq_zero_iff, embedXY_eq_zero_iff,
      embedXZ_eq_zero_iff] at hSig
    have hQt := opQ0_ne_zero_of_opT_eq_zero_of_ne_zero hϖ hϖ0 hTt
    have h12 := X_sub_X_fin3_ne_zero (R := R) (by decide : (1 : Fin 3) ≠ 2)
    tauto

theorem opT_eq_zero_iff_of_forall_cubicBraid [CommRing R] [IsDomain R]
    {π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    (i j : Fin (n - 1)) : opT (hπ i) = 0 ↔ opT (hπ j) = 0 := by
  have hshift : ∀ (d : ℕ) (a b : Fin (n - 1)), (a : ℕ) + d = b →
      (opT (hπ a) = 0 ↔ opT (hπ b) = 0) := by
    intro d; induction d with
    | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; rfl
    | succ d ih =>
      intro a b hab; let c : Fin (n - 1) := ⟨(a : ℕ) + d, by have := b.isLt; omega⟩
      exact (ih a c rfl).trans
        (opT_eq_zero_iff_of_cubicBraid hab (hπ c) (hπ b) (hne c) (hne b) (hbraid hab))
  rcases le_total (i : ℕ) (j : ℕ) with hij | hji
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij; exact hshift d i j hd.symm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hji; exact (hshift d j i hd.symm).symm

theorem opT_ne_zero_forall_of_exists [CommRing R] [IsDomain R]
    {π : Fin (n - 1) → Module.End R (MvPolynomial (Fin n) R)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    (h0 : ∃ i₀, opT (hπ i₀) ≠ 0) : ∀ i, opT (hπ i) ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := h0
  exact fun i hi ↦ hi₀ ((opT_eq_zero_iff_of_forall_cubicBraid hne hπ hbraid i i₀).mp hi)

/-- **Proposition (`\ref{degenT}`)**: if a family of nonzero polynomial divided difference operators
over a field `K` satisfies the cubic braid relations and one operator has `opT = 0`, then all
operators have `opT = 0`, `opQ0 ≠ 0`, each `π i` is multiplication by `pairEmbed i (opR0 (hπ i))`
composed with `rename (transposition i)`, and adjacent `opR0` polynomials are almost equal. -/
theorem degenT [Field K] {π : Fin (n - 1) → Module.End K (MvPolynomial (Fin n) K)}
    (hne : ∀ i, π i ≠ 0) (hπ : ∀ i, IsPolDivDiffOp i (π i))
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → π i ∘ₗ π j ∘ₗ π i = π j ∘ₗ π i ∘ₗ π j)
    (h0 : ∃ i₀, opT (hπ i₀) = 0) :
    (∀ i, opT (hπ i) = 0) ∧ (∀ i, opQ0 (hπ i) ≠ 0) ∧
    (∀ i f, π i f = pairEmbed i (opR0 (hπ i)) * rename (transposition i) f) ∧
    (∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j → AlmostEqual (opR0 (hπ i)) (opR0 (hπ j))) := by
  obtain ⟨i₀, hi₀⟩ := h0
  have hTall : ∀ i, opT (hπ i) = 0 := fun i ↦
    (opT_eq_zero_iff_of_forall_cubicBraid hne hπ hbraid i₀ i).mp hi₀
  have hQall : ∀ i, opQ0 (hπ i) ≠ 0 := fun i ↦
    opQ0_ne_zero_of_opT_eq_zero_of_ne_zero (hπ i) (hne i) (hTall i)
  refine ⟨hTall, hQall,
    fun i f ↦ apply_eq_pairEmbed_opR0_mul_rename_of_opT_eq_zero (hπ i) (hTall i) f, fun hij ↦ ?_⟩
  have hQae := (Qneq0 hij (hπ _) (hπ _) (hQall _) (hQall _) (hbraid hij)).2
  rw [opQ0_eq_of_opT_eq_zero (hπ _) (hTall _), opQ0_eq_of_opT_eq_zero (hπ _) (hTall _)] at hQae
  exact almostEqual_of_mul_left
    (neg_ne_zero.mpr (isPureTwoVar_ne_zero isPureTwoVar_X_zero_sub_X_one)) hQae

end DegenT

end Papers.arxiv_2404_19395
