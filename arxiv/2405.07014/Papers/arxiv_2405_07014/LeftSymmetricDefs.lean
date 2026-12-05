module

public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Papers.arxiv_2405_07014.Algebra
public import Papers.arxiv_2405_07014.Quotient

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Graded Left-Symmetric Algebra Structures on the Mirror Heisenberg–Virasoro Algebra

Defines compatible left-symmetric algebra structures on `\mathfrak{D}` (`MHV`) and
`\widetilde{\mathfrak{D}}` (`CenterlessMHV`), formalizes the natural grading condition
`(\diamond)` via `MHVGradedLSAData`, establishes the equivalence with the defining systems
`(\star)` and `(\ast)` (Lemmas 2.4 and 2.5), and verifies that the family `gradedMHVLSAData ε`
yields a compatible left-symmetric algebra structure on `\mathfrak{D}`.

## Main declarations

- `Papers.arxiv_2405_07014.IsCompatibleMHVLSA`,
  `Papers.arxiv_2405_07014.IsCompatibleCenterlessMHVLSA`: compatible left-symmetric algebra
  predicates on `\mathfrak{D}` and `\widetilde{\mathfrak{D}}`.
- `Papers.arxiv_2405_07014.MHVGradedLSAData`,
  `Papers.arxiv_2405_07014.mhvGradedLSAMul`,
  `Papers.arxiv_2405_07014.centerlessGradedLSAMul`,
  `Papers.arxiv_2405_07014.HasNaturalGradingMHV`: natural grading condition `(\diamond)`.
- `Papers.arxiv_2405_07014.SatisfiesStar`,
  `Papers.arxiv_2405_07014.SatisfiesAst`,
  `Papers.arxiv_2405_07014.isCompatibleCenterlessMHVLSA_iff_star`,
  `Papers.arxiv_2405_07014.isCompatibleMHVLSA_iff_star_and_ast`: characterization of naturally
  graded compatible left-symmetric structures (Lemmas 2.4 and 2.5).
- `Papers.arxiv_2405_07014.gradedMHVLSAData`,
  `Papers.arxiv_2405_07014.gradedMHVLSAMul`,
  `Papers.arxiv_2405_07014.isCompatibleMHVLSA_gradedMHVLSAData`: the graded mirror
  Heisenberg–Virasoro left-symmetric algebra `\mathcal{A}`.

## Source correspondence

`arXiv:2405.07014` (`main.tex`):

- Section 2, Definition 2.1 (`\label{5.1}`, lines 343–384): `IsCompatibleMHVLSA`,
  `IsCompatibleCenterlessMHVLSA`, `MHVGradedLSAData`, `mhvGradedLSAMul`,
  `centerlessGradedLSAMul`, `HasNaturalGradingMHV`.
- Section 2.1, Lemma 2.4 (lines 401–498): `SatisfiesStar`,
  `isCompatibleCenterlessMHVLSA_iff_star`.
- Section 2.1, Lemma 2.5 (lines 500–585): `SatisfiesAst`,
  `isCompatibleMHVLSA_iff_star_and_ast`.
- Section 2, Theorem 2.3 (`\label{T5.6}`, lines 386–397) and Theorem 2.6 (`\label{t5.4}`,
  lines 591–604, 1015): `gradedMHVLSAData`, `gradedMHVLSAMul`,
  `isCompatibleMHVLSA_gradedMHVLSAData`.

## Formalization Notes

- In Lemma 2.4 (`main.tex` lines 413 and 415), `a(a, m+k)` and `b(m, k)a(m, n+k)` are
  typographical errors for `a(n, m+k)` and `b(n, k)a(m, n+k)`, as derived in the paper's proof
  at lines 484 and 492.
- In Lemma 2.5 (`main.tex` line 506), the indices `(m, n)` in
  `g(m, k)ρ(n, m+k) - (n + 1/2)ρ(m+n, k) = 0` are swapped relative to line 560, which proves
  `g(n, k)ρ(m, n+k) = (m + 1/2)ρ(m+n, k)`.
- In Theorem 2.3 (`main.tex` line 391),
  `h_{m+1/2}h_{n+1/2} = \frac{1}{2}(n + \frac{1}{2})\delta_{n+m+1,0}\mathbf{l}` swaps `m` and `n` in
  the prefactor; Theorem 2.6 (lines 599 and 1000) gives the consistent formula
  `\rho(m, n) = \frac{1}{2}(m + \frac{1}{2})\delta_{m+n+1,0}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07014

/-! ### 1. Compatible Left-Symmetric Algebras and Natural Grading `(\diamond)` -/

/-- A bilinear product on `\mathfrak{D}` (`MHV`) is a *compatible left-symmetric algebra
structure* if it is left-symmetric and its commutator bracket coincides with the Lie bracket on
`\mathfrak{D}`. -/
def IsCompatibleMHVLSA (mul : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV) : Prop :=
  LinearMap.IsLeftSymmetric mul ∧ ∀ x y : MHV, mul x y - mul y x = ⁅x, y⁆

/-- A bilinear product on `\widetilde{\mathfrak{D}}` (`CenterlessMHV`) is a *compatible
left-symmetric algebra structure* if it is left-symmetric and its commutator bracket coincides
with the Lie bracket on `\widetilde{\mathfrak{D}}`. -/
def IsCompatibleCenterlessMHVLSA
    (mul : CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV) : Prop :=
  LinearMap.IsLeftSymmetric mul ∧ ∀ x y : CenterlessMHV, mul x y - mul y x = ⁅x, y⁆

/-- Structure functions `(f, ω, g, h, a, b, ρ)` parametrizing a multiplication satisfying the
natural grading condition `(\diamond)` on `\mathfrak{D}` and `\widetilde{\mathfrak{D}}`. -/
structure MHVGradedLSAData where
  /-- Virasoro-to-Virasoro coefficient `f(m, n)` in `d_m d_n`. -/
  f : ℤ → ℤ → ℂ
  /-- Central `\mathbf{c}` coefficient `\omega(m, n)` in `d_m d_n`. -/
  ω : ℤ → ℤ → ℂ
  /-- Left Virasoro-to-Heisenberg coefficient `g(m, n)` in `d_m h_{n + 1/2}`. -/
  g : ℤ → ℤ → ℂ
  /-- Right Heisenberg-to-Virasoro coefficient `h(m, n)` in `h_{m + 1/2} d_n`. -/
  h : ℤ → ℤ → ℂ
  /-- Virasoro coefficient `a(m, n)` in `h_{m + 1/2} h_{n + 1/2}`. -/
  a : ℤ → ℤ → ℂ
  /-- Heisenberg coefficient `b(m, n)` in `h_{m + 1/2} h_{n + 1/2}`. -/
  b : ℤ → ℤ → ℂ
  /-- Central `\mathbf{l}` coefficient `\rho(m, n)` in `h_{m + 1/2} h_{n + 1/2}`. -/
  ρ : ℤ → ℤ → ℂ

/-- Basis multiplication table for `mhvGradedLSAMul`. -/
def mhvGradedLSAMulBasis (D : MHVGradedLSAData) : MHVBasis → MHVBasis → MHV
  | .d m, .d n => D.f m n • MHV.d (m + n) + D.ω m n • MHV.c
  | .d m, .h n => D.g m n • MHV.h (m + n)
  | .h m, .d n => D.h m n • MHV.h (m + n)
  | .h m, .h n => D.a m n • MHV.d (m + n) + D.b m n • MHV.h (m + n) + D.ρ m n • MHV.l
  | _, _ => 0

/-- Underlying bilinear evaluation function for `mhvGradedLSAMul`. -/
def mhvGradedLSAMulFn (D : MHVGradedLSAData) (x y : MHV) : MHV :=
  x.toFinsupp.sum fun i a ↦ y.toFinsupp.sum fun j b ↦ (a * b) • mhvGradedLSAMulBasis D i j

/-- Bilinear multiplication on `\mathfrak{D}` induced by `D : MHVGradedLSAData` under
`(\diamond)`. -/
def mhvGradedLSAMul (D : MHVGradedLSAData) : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV :=
  LinearMap.mk₂ ℂ (mhvGradedLSAMulFn D)
    (fun x₁ x₂ y ↦ by
      simp only [mhvGradedLSAMulFn, MHV.add_toFinsupp]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp [Finsupp.sum]) (fun i a b ↦ by
        simp only [add_mul, add_smul, Finsupp.sum_add])])
    (fun r x y ↦ by
      simp only [mhvGradedLSAMulFn, MHV.smul_toFinsupp]
      rw [Finsupp.sum_smul_index' (fun _ ↦ by simp [Finsupp.sum])]
      simp only [smul_eq_mul, mul_assoc, mul_smul, Finsupp.smul_sum])
    (fun x y₁ y₂ ↦ by
      simp only [mhvGradedLSAMulFn, MHV.add_toFinsupp]
      have h1 : ∀ i a, (y₁.toFinsupp + y₂.toFinsupp).sum (fun j b ↦
          (a * b) • mhvGradedLSAMulBasis D i j) =
          y₁.toFinsupp.sum (fun j b ↦ (a * b) • mhvGradedLSAMulBasis D i j) +
          y₂.toFinsupp.sum (fun j b ↦ (a * b) • mhvGradedLSAMulBasis D i j) := by
        intro i a
        exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun j b₁ b₂ ↦ by simp [mul_add, add_smul])
      simp only [h1, Finsupp.sum_add])
    (fun r x y ↦ by
      simp only [mhvGradedLSAMulFn, MHV.smul_toFinsupp]
      have h1 : ∀ i a, (r • y.toFinsupp).sum (fun j b ↦
          (a * b) • mhvGradedLSAMulBasis D i j) =
          r • y.toFinsupp.sum (fun j b ↦ (a * b) • mhvGradedLSAMulBasis D i j) := by
        intro i a
        rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
        simp only [smul_eq_mul, mul_left_comm a r, mul_smul, Finsupp.smul_sum]
      simp only [h1, Finsupp.smul_sum])

private theorem mhvGradedLSAMul_basis (D : MHVGradedLSAData) (i j : MHVBasis) :
    mhvGradedLSAMul D (MHV.basis i) (MHV.basis j) = mhvGradedLSAMulBasis D i j := by
  change mhvGradedLSAMulFn D (MHV.basis i) (MHV.basis j) = mhvGradedLSAMulBasis D i j
  rw [mhvGradedLSAMulFn, MHV.basis_toFinsupp, MHV.basis_toFinsupp]
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem mhvGradedLSAMul_d_d (D : MHVGradedLSAData) (m n : ℤ) :
    mhvGradedLSAMul D (MHV.d m) (MHV.d n) = D.f m n • MHV.d (m + n) + D.ω m n • MHV.c :=
  mhvGradedLSAMul_basis D (.d m) (.d n)

@[simp]
theorem mhvGradedLSAMul_d_h (D : MHVGradedLSAData) (m n : ℤ) :
    mhvGradedLSAMul D (MHV.d m) (MHV.h n) = D.g m n • MHV.h (m + n) :=
  mhvGradedLSAMul_basis D (.d m) (.h n)

@[simp]
theorem mhvGradedLSAMul_h_d (D : MHVGradedLSAData) (m n : ℤ) :
    mhvGradedLSAMul D (MHV.h m) (MHV.d n) = D.h m n • MHV.h (m + n) :=
  mhvGradedLSAMul_basis D (.h m) (.d n)

@[simp]
theorem mhvGradedLSAMul_h_h (D : MHVGradedLSAData) (m n : ℤ) :
    mhvGradedLSAMul D (MHV.h m) (MHV.h n) =
      D.a m n • MHV.d (m + n) + D.b m n • MHV.h (m + n) + D.ρ m n • MHV.l :=
  mhvGradedLSAMul_basis D (.h m) (.h n)

@[simp]
theorem mhvGradedLSAMul_c_left (D : MHVGradedLSAData) (y : MHV) :
    mhvGradedLSAMul D MHV.c y = 0 := by
  rw [MHV.eq_sum_basis y, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, ← MHV.basis_c, mhvGradedLSAMul_basis]
  cases j <;> simp [mhvGradedLSAMulBasis]

@[simp]
theorem mhvGradedLSAMul_c_right (D : MHVGradedLSAData) (x : MHV) :
    mhvGradedLSAMul D x MHV.c = 0 := by
  rw [MHV.eq_sum_basis x, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, ← MHV.basis_c, mhvGradedLSAMul_basis]
  cases i <;> simp [mhvGradedLSAMulBasis]

@[simp]
theorem mhvGradedLSAMul_l_left (D : MHVGradedLSAData) (y : MHV) :
    mhvGradedLSAMul D MHV.l y = 0 := by
  rw [MHV.eq_sum_basis y, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, ← MHV.basis_l, mhvGradedLSAMul_basis]
  cases j <;> simp [mhvGradedLSAMulBasis]

@[simp]
theorem mhvGradedLSAMul_l_right (D : MHVGradedLSAData) (x : MHV) :
    mhvGradedLSAMul D x MHV.l = 0 := by
  rw [MHV.eq_sum_basis x, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, ← MHV.basis_l, mhvGradedLSAMul_basis]
  cases i <;> simp [mhvGradedLSAMulBasis]

/-- Basis multiplication table for `centerlessGradedLSAMul`. -/
def centerlessGradedLSAMulBasis (D : MHVGradedLSAData) :
    CenterlessMHVBasis → CenterlessMHVBasis → CenterlessMHV
  | .d m, .d n => D.f m n • CenterlessMHV.d (m + n)
  | .d m, .h n => D.g m n • CenterlessMHV.h (m + n)
  | .h m, .d n => D.h m n • CenterlessMHV.h (m + n)
  | .h m, .h n => D.a m n • CenterlessMHV.d (m + n) + D.b m n • CenterlessMHV.h (m + n)

/-- Underlying bilinear evaluation function for `centerlessGradedLSAMul`. -/
def centerlessGradedLSAMulFn (D : MHVGradedLSAData) (x y : CenterlessMHV) :
    CenterlessMHV :=
  x.toFinsupp.sum fun i a ↦ y.toFinsupp.sum fun j b ↦
    (a * b) • centerlessGradedLSAMulBasis D i j

/-- Bilinear multiplication on `\widetilde{\mathfrak{D}}` induced by `D : MHVGradedLSAData`. -/
def centerlessGradedLSAMul (D : MHVGradedLSAData) :
    CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV :=
  LinearMap.mk₂ ℂ (centerlessGradedLSAMulFn D)
    (fun x₁ x₂ y ↦ by
      simp only [centerlessGradedLSAMulFn, CenterlessMHV.add_toFinsupp]
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp [Finsupp.sum]) (fun i a b ↦ by
        simp only [add_mul, add_smul, Finsupp.sum_add])])
    (fun r x y ↦ by
      simp only [centerlessGradedLSAMulFn, CenterlessMHV.smul_toFinsupp]
      rw [Finsupp.sum_smul_index' (fun _ ↦ by simp [Finsupp.sum])]
      simp only [smul_eq_mul, mul_assoc, mul_smul, Finsupp.smul_sum])
    (fun x y₁ y₂ ↦ by
      simp only [centerlessGradedLSAMulFn, CenterlessMHV.add_toFinsupp]
      have h1 : ∀ i a, (y₁.toFinsupp + y₂.toFinsupp).sum (fun j b ↦
          (a * b) • centerlessGradedLSAMulBasis D i j) =
          y₁.toFinsupp.sum (fun j b ↦ (a * b) • centerlessGradedLSAMulBasis D i j) +
          y₂.toFinsupp.sum (fun j b ↦ (a * b) • centerlessGradedLSAMulBasis D i j) := by
        intro i a
        exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun j b₁ b₂ ↦ by simp [mul_add, add_smul])
      simp only [h1, Finsupp.sum_add])
    (fun r x y ↦ by
      simp only [centerlessGradedLSAMulFn, CenterlessMHV.smul_toFinsupp]
      have h1 : ∀ i a, (r • y.toFinsupp).sum (fun j b ↦
          (a * b) • centerlessGradedLSAMulBasis D i j) =
          r • y.toFinsupp.sum (fun j b ↦ (a * b) • centerlessGradedLSAMulBasis D i j) := by
        intro i a
        rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
        simp only [smul_eq_mul, mul_left_comm a r, mul_smul, Finsupp.smul_sum]
      simp only [h1, Finsupp.smul_sum])

private theorem centerlessGradedLSAMul_basis (D : MHVGradedLSAData) (i j : CenterlessMHVBasis) :
    centerlessGradedLSAMul D (CenterlessMHV.basis i) (CenterlessMHV.basis j) =
      centerlessGradedLSAMulBasis D i j := by
  change centerlessGradedLSAMulFn D (CenterlessMHV.basis i) (CenterlessMHV.basis j) =
    centerlessGradedLSAMulBasis D i j
  rw [centerlessGradedLSAMulFn, CenterlessMHV.basis_toFinsupp, CenterlessMHV.basis_toFinsupp]
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem centerlessGradedLSAMul_d_d (D : MHVGradedLSAData) (m n : ℤ) :
    centerlessGradedLSAMul D (CenterlessMHV.d m) (CenterlessMHV.d n) =
      D.f m n • CenterlessMHV.d (m + n) :=
  centerlessGradedLSAMul_basis D (.d m) (.d n)

@[simp]
theorem centerlessGradedLSAMul_d_h (D : MHVGradedLSAData) (m n : ℤ) :
    centerlessGradedLSAMul D (CenterlessMHV.d m) (CenterlessMHV.h n) =
      D.g m n • CenterlessMHV.h (m + n) :=
  centerlessGradedLSAMul_basis D (.d m) (.h n)

@[simp]
theorem centerlessGradedLSAMul_h_d (D : MHVGradedLSAData) (m n : ℤ) :
    centerlessGradedLSAMul D (CenterlessMHV.h m) (CenterlessMHV.d n) =
      D.h m n • CenterlessMHV.h (m + n) :=
  centerlessGradedLSAMul_basis D (.h m) (.d n)

@[simp]
theorem centerlessGradedLSAMul_h_h (D : MHVGradedLSAData) (m n : ℤ) :
    centerlessGradedLSAMul D (CenterlessMHV.h m) (CenterlessMHV.h n) =
      D.a m n • CenterlessMHV.d (m + n) + D.b m n • CenterlessMHV.h (m + n) :=
  centerlessGradedLSAMul_basis D (.h m) (.h n)

/-- A bilinear product on `\mathfrak{D}` satisfies the *natural grading condition* `(\diamond)`
if it arises from some `MHVGradedLSAData`. -/
def HasNaturalGradingMHV (mul : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV) : Prop :=
  ∃ D : MHVGradedLSAData, mul = mhvGradedLSAMul D

/-- A bilinear product on `\widetilde{\mathfrak{D}}` satisfies the *natural grading condition*
if it arises from some `MHVGradedLSAData`. -/
def HasNaturalGradingCenterlessMHV
    (mul : CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV) : Prop :=
  ∃ D : MHVGradedLSAData, mul = centerlessGradedLSAMul D

/-! ### 2. Defining Systems `(\star)` and `(\ast)` (Lemmas 2.4 and 2.5) -/

/-- The 13 structure equations `(\star)` characterizing compatible left-symmetric algebra
structures on `\widetilde{\mathfrak{D}}` (Lemma 2.4). -/
def SatisfiesStar (D : MHVGradedLSAData) : Prop :=
  (∀ m n : ℤ, D.f m n - D.f n m = ((m - n : ℤ) : ℂ)) ∧
  (∀ m n : ℤ, D.g m n - D.h n m = -((n : ℂ) + 1 / 2)) ∧
  (∀ m n : ℤ, D.a m n = D.a n m) ∧
  (∀ m n : ℤ, D.b m n = D.b n m) ∧
  (∀ m n k : ℤ,
    D.f m k * D.f n (m + k) - D.f n k * D.f m (n + k) = ((n - m : ℤ) : ℂ) * D.f (m + n) k) ∧
  (∀ m n k : ℤ,
    D.g m k * D.g n (m + k) - D.g n k * D.g m (n + k) = ((n - m : ℤ) : ℂ) * D.g (m + n) k) ∧
  (∀ m n k : ℤ,
    D.h m k * D.g n (m + k) - D.f n k * D.h m (n + k) = -((m : ℂ) + 1 / 2) * D.h (m + n) k) ∧
  (∀ m n k : ℤ,
    D.a m k * D.f n (m + k) - D.g n k * D.a m (n + k) = -((m : ℂ) + 1 / 2) * D.a (m + n) k) ∧
  (∀ m n k : ℤ,
    D.b m k * D.g n (m + k) - D.g n k * D.b m (n + k) = -((m : ℂ) + 1 / 2) * D.b (m + n) k) ∧
  (∀ m n k : ℤ, D.h m k * D.a n (m + k) - D.h n k * D.a m (n + k) = 0) ∧
  (∀ m n k : ℤ, D.h m k * D.b n (m + k) - D.h n k * D.b m (n + k) = 0) ∧
  (∀ m n k : ℤ, D.b m k * D.a n (m + k) - D.b n k * D.a m (n + k) = 0) ∧
  (∀ m n k : ℤ,
    D.a m k * D.h n (m + k) + D.b m k * D.b n (m + k) =
      D.a n k * D.h m (n + k) + D.b n k * D.b m (n + k))

/-- The 7 central cocycle structure equations `(\ast)` characterizing compatible left-symmetric
algebra structures on `\mathfrak{D}` alongside `(\star)` (Lemma 2.5). -/
def SatisfiesAst (D : MHVGradedLSAData) : Prop :=
  (∀ m n : ℤ, D.ω m n - D.ω n m = MHV.virasoroCocycle m n) ∧
  (∀ m n : ℤ, D.ρ m n - D.ρ n m = MHV.heisenbergCocycle m n) ∧
  (∀ m n k : ℤ,
    D.f n k * D.ω m (n + k) - D.f m k * D.ω n (m + k) = ((m - n : ℤ) : ℂ) * D.ω (m + n) k) ∧
  (∀ m n k : ℤ,
    D.g n k * D.ρ m (n + k) - ((m : ℂ) + 1 / 2) * D.ρ (m + n) k = 0) ∧
  (∀ m n k : ℤ, D.a m k * D.ω n (m + k) = 0) ∧
  (∀ m n k : ℤ, D.h n k * D.ρ m (n + k) = D.h m k * D.ρ n (m + k)) ∧
  (∀ m n k : ℤ, D.b m k * D.ρ n (m + k) = D.b n k * D.ρ m (n + k))

@[simp]
private lemma centerless_d_toFinsupp (m : ℤ) :
    (CenterlessMHV.d m).toFinsupp = Finsupp.single (.d m) 1 := rfl

@[simp]
private lemma centerless_h_toFinsupp (n : ℤ) :
    (CenterlessMHV.h n).toFinsupp = Finsupp.single (.h n) 1 := rfl

private lemma centerless_bilin_comm_iff
    (mul : CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV) :
    (∀ x y : CenterlessMHV, mul x y - mul y x = ⁅x, y⁆) ↔
      ∀ i j : CenterlessMHVBasis,
        mul (CenterlessMHV.basis i) (CenterlessMHV.basis j) -
          mul (CenterlessMHV.basis j) (CenterlessMHV.basis i) =
          ⁅CenterlessMHV.basis i, CenterlessMHV.basis j⁆ := by
  refine ⟨fun h i j ↦ h _ _, fun h x y ↦ ?_⟩
  rw [CenterlessMHV.eq_sum_basis x, CenterlessMHV.eq_sum_basis y]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    CenterlessMHV.bracket_sum_left, CenterlessMHV.bracket_sum_right,
    CenterlessMHV.bracket_smul_left, CenterlessMHV.bracket_smul_right, Finset.smul_sum]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, mul_comm (x.toFinsupp i) (y.toFinsupp j), ← smul_sub, h i j]

private lemma centerless_isLeftSymmetric_iff
    (mul : CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV) :
    LinearMap.IsLeftSymmetric mul ↔
      ∀ i j k : CenterlessMHVBasis,
        mul (mul (CenterlessMHV.basis i) (CenterlessMHV.basis j)) (CenterlessMHV.basis k) -
          mul (CenterlessMHV.basis i) (mul (CenterlessMHV.basis j) (CenterlessMHV.basis k)) =
        mul (mul (CenterlessMHV.basis j) (CenterlessMHV.basis i)) (CenterlessMHV.basis k) -
          mul (CenterlessMHV.basis j) (mul (CenterlessMHV.basis i) (CenterlessMHV.basis k)) := by
  refine ⟨fun h i j k ↦ h _ _ _, fun h x y z ↦ ?_⟩
  simp only [LinearMap.mulAssociator_apply]
  rw [CenterlessMHV.eq_sum_basis x, CenterlessMHV.eq_sum_basis y, CenterlessMHV.eq_sum_basis z]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum]
  conv_lhs => rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [← Finset.sum_sub_distrib]
  conv_rhs =>
    arg 1
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  conv_rhs => rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_smul, mul_comm (x.toFinsupp i) (y.toFinsupp j)]
  rw [← smul_sub, ← smul_sub, h i j k]

private lemma mhv_bilin_comm_iff (mul : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV) :
    (∀ x y : MHV, mul x y - mul y x = ⁅x, y⁆) ↔
      ∀ i j : MHVBasis,
        mul (MHV.basis i) (MHV.basis j) - mul (MHV.basis j) (MHV.basis i) =
          ⁅MHV.basis i, MHV.basis j⁆ := by
  refine ⟨fun h i j ↦ h _ _, fun h x y ↦ ?_⟩
  rw [MHV.eq_sum_basis x, MHV.eq_sum_basis y]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    MHV.bracket_sum_left, MHV.bracket_sum_right, MHV.bracket_smul_left, MHV.bracket_smul_right,
    Finset.smul_sum]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, mul_comm (x.toFinsupp i) (y.toFinsupp j), ← smul_sub, h i j]

private lemma mhv_isLeftSymmetric_iff (mul : MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV) :
    LinearMap.IsLeftSymmetric mul ↔
      ∀ i j k : MHVBasis,
        mul (mul (MHV.basis i) (MHV.basis j)) (MHV.basis k) -
          mul (MHV.basis i) (mul (MHV.basis j) (MHV.basis k)) =
        mul (mul (MHV.basis j) (MHV.basis i)) (MHV.basis k) -
          mul (MHV.basis j) (mul (MHV.basis i) (MHV.basis k)) := by
  refine ⟨fun h i j k ↦ h _ _ _, fun h x y z ↦ ?_⟩
  simp only [LinearMap.mulAssociator_apply]
  rw [MHV.eq_sum_basis x, MHV.eq_sum_basis y, MHV.eq_sum_basis z]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Finset.smul_sum]
  conv_lhs => rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [← Finset.sum_sub_distrib]
  conv_rhs =>
    arg 1
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    rw [Finset.sum_comm]
  conv_rhs => rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_smul, mul_comm (x.toFinsupp i) (y.toFinsupp j)]
  rw [← smul_sub, ← smul_sub, h i j k]

/-- Lemma 2.4: A naturally graded multiplication on `\widetilde{\mathfrak{D}}` defines a
compatible left-symmetric algebra structure if and only if `SatisfiesStar D` holds. -/
theorem isCompatibleCenterlessMHVLSA_iff_star (D : MHVGradedLSAData) :
    IsCompatibleCenterlessMHVLSA (centerlessGradedLSAMul D) ↔ SatisfiesStar D := by
  rw [IsCompatibleCenterlessMHVLSA, centerless_isLeftSymmetric_iff, centerless_bilin_comm_iff]
  constructor
  · rintro ⟨hls, hcomm⟩
    have hf_comm : ∀ m n : ℤ, D.f m n - D.f n m = ((m - n : ℤ) : ℂ) := by
      intro m n
      have h : D.f m n - D.f n m = ((m - n : ℤ) : ℂ) := by
        have h0 := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.d (m + n)))
          (hcomm (.d m) (.d n))
        have hnm : n + m = m + n := by omega
        simpa [hnm] using h0
      exact h
    have hgh_comm : ∀ m n : ℤ, D.g m n - D.h n m = -((n : ℂ) + 1 / 2) := by
      intro m n
      have h0 := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.h (m + n)))
        (hcomm (.d m) (.h n))
      have hnm : n + m = m + n := by omega
      simpa [hnm] using h0
    have ha_symm : ∀ m n : ℤ, D.a m n = D.a n m := by
      intro m n
      have h0 := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.d (m + n)))
        (hcomm (.h m) (.h n))
      have hnm : n + m = m + n := by omega
      simpa [hnm, sub_eq_zero] using h0
    have hb_symm : ∀ m n : ℤ, D.b m n = D.b n m := by
      intro m n
      have h0 := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.h (m + n)))
        (hcomm (.h m) (.h n))
      have hnm : n + m = m + n := by omega
      simpa [hnm, sub_eq_zero] using h0
    refine ⟨hf_comm, hgh_comm, ha_symm, hb_symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m n k
      have h := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.d (m + n + k)))
        (hls (.d n) (.d m) (.d k))
      simp [centerless_d_toFinsupp, Finsupp.single_apply] at h
      have h2 : n + (m + k) = m + n + k := by omega
      have h3 : m + (n + k) = m + n + k := by omega
      have h4 : n + m = m + n := by omega
      simp only [h2, h3, h4, ↓reduceIte] at h
      linear_combination -h + D.f (m + n) k * hf_comm n m
    · intro m n k
      have h := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.h (m + n + k)))
        (hls (.d n) (.d m) (.h k))
      simp [centerless_h_toFinsupp, Finsupp.single_apply] at h
      have h2 : n + (m + k) = m + n + k := by omega
      have h3 : m + (n + k) = m + n + k := by omega
      have h4 : n + m = m + n := by omega
      simp only [h2, h3, h4, ↓reduceIte] at h
      linear_combination -h + D.g (m + n) k * hf_comm n m
    · intro m n k
      have h := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.h (m + n + k)))
        (hls (.d n) (.h m) (.d k))
      simp [centerless_h_toFinsupp, Finsupp.single_apply] at h
      have h2 : n + (m + k) = m + n + k := by omega
      have h3 : m + (n + k) = m + n + k := by omega
      have h4 : n + m = m + n := by omega
      simp only [h2, h3, h4, ↓reduceIte] at h
      linear_combination -h + D.h (m + n) k * hgh_comm n m
    · intro m n k
      have h := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.d (m + n + k)))
        (hls (.d n) (.h m) (.h k))
      simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply] at h
      have h2 : n + (m + k) = m + n + k := by omega
      have h3 : m + (n + k) = m + n + k := by omega
      have h4 : n + m = m + n := by omega
      simp only [h2, h3, h4, ↓reduceIte] at h
      linear_combination -h + D.a (m + n) k * hgh_comm n m
    · intro m n k
      have h := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.h (m + n + k)))
        (hls (.d n) (.h m) (.h k))
      simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply] at h
      have h2 : n + (m + k) = m + n + k := by omega
      have h3 : m + (n + k) = m + n + k := by omega
      have h4 : n + m = m + n := by omega
      simp only [h2, h3, h4, ↓reduceIte] at h
      linear_combination -h + D.b (m + n) k * hgh_comm n m
    · intro m n k
      have h := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.d (m + n + k)))
        (hls (.h n) (.h m) (.d k))
      simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply] at h
      have h2 : n + (m + k) = m + n + k := by omega
      have h3 : m + (n + k) = m + n + k := by omega
      have h4 : n + m = m + n := by omega
      simp only [h2, h3, h4, ↓reduceIte] at h
      linear_combination -h + D.f (m + n) k * ha_symm n m
    · intro m n k
      have h := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.h (m + n + k)))
        (hls (.h n) (.h m) (.d k))
      simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply] at h
      have h2 : n + (m + k) = m + n + k := by omega
      have h3 : m + (n + k) = m + n + k := by omega
      have h4 : n + m = m + n := by omega
      simp only [h2, h3, h4, ↓reduceIte] at h
      linear_combination -h + D.h (m + n) k * hb_symm n m
    · intro m n k
      have h := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.d (m + n + k)))
        (hls (.h n) (.h m) (.h k))
      simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply] at h
      have h2 : n + (m + k) = m + n + k := by omega
      have h3 : m + (n + k) = m + n + k := by omega
      have h4 : n + m = m + n := by omega
      simp only [h2, h3, h4, ↓reduceIte] at h
      linear_combination -h + D.a (m + n) k * hb_symm n m
    · intro m n k
      have h := congrArg (fun z : CenterlessMHV ↦ z.toFinsupp (.h (m + n + k)))
        (hls (.h n) (.h m) (.h k))
      simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply] at h
      have h2 : n + (m + k) = m + n + k := by omega
      have h3 : m + (n + k) = m + n + k := by omega
      have h4 : n + m = m + n := by omega
      simp only [h2, h3, h4, ↓reduceIte] at h
      linear_combination -h + D.g (m + n) k * ha_symm n m + D.b (m + n) k * hb_symm n m
  · rintro ⟨hf_comm, hgh_comm, ha_symm, hb_symm, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
    · cases i with
      | d n =>
        cases j with
        | d m =>
          cases k with
          | d k =>
            simp only [CenterlessMHV.basis_d, centerlessGradedLSAMul_d_d, map_smul,
              LinearMap.smul_apply, smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : n + (m + k) = m + n + k := by omega
            have h3 : m + (n + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4, ← sub_smul, ← sub_smul]
            congr 1; linear_combination -(h5 m n k) + D.f (m + n) k * hf_comm n m
          | h k =>
            simp only [CenterlessMHV.basis_d, CenterlessMHV.basis_h, centerlessGradedLSAMul_d_d,
              centerlessGradedLSAMul_d_h, map_smul, LinearMap.smul_apply, smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : n + (m + k) = m + n + k := by omega
            have h3 : m + (n + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4, ← sub_smul, ← sub_smul]
            congr 1; linear_combination -(h6 m n k) + D.g (m + n) k * hf_comm n m
        | h m =>
          cases k with
          | d k =>
            simp only [CenterlessMHV.basis_d, CenterlessMHV.basis_h, centerlessGradedLSAMul_d_h,
              centerlessGradedLSAMul_h_d, centerlessGradedLSAMul_d_d, map_smul,
              LinearMap.smul_apply, smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : n + (m + k) = m + n + k := by omega
            have h3 : m + (n + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4, ← sub_smul, ← sub_smul]
            congr 1; linear_combination -(h7 m n k) + D.h (m + n) k * hgh_comm n m
          | h k =>
            simp only [CenterlessMHV.basis_d, CenterlessMHV.basis_h, centerlessGradedLSAMul_d_h,
              centerlessGradedLSAMul_h_h, centerlessGradedLSAMul_h_d, centerlessGradedLSAMul_d_d,
              map_smul, map_add, LinearMap.smul_apply, smul_add, smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : n + (m + k) = m + n + k := by omega
            have h3 : m + (n + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4]
            ext b
            cases b with
            | d r =>
              simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h8 m n k) + D.a (m + n) k * hgh_comm n m
              · ring
            | h r =>
              simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h9 m n k) + D.b (m + n) k * hgh_comm n m
              · ring
      | h m =>
        cases j with
        | d n =>
          cases k with
          | d k =>
            simp only [CenterlessMHV.basis_d, CenterlessMHV.basis_h, centerlessGradedLSAMul_h_d,
              centerlessGradedLSAMul_d_d, centerlessGradedLSAMul_d_h, map_smul,
              LinearMap.smul_apply, smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : m + (n + k) = m + n + k := by omega
            have h3 : n + (m + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4, ← sub_smul, ← sub_smul]
            congr 1; linear_combination h7 m n k - D.h (m + n) k * hgh_comm n m
          | h k =>
            simp only [CenterlessMHV.basis_d, CenterlessMHV.basis_h, centerlessGradedLSAMul_h_d,
              centerlessGradedLSAMul_d_h, centerlessGradedLSAMul_h_h, centerlessGradedLSAMul_d_d,
              map_smul, map_add, LinearMap.smul_apply, smul_add, smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : m + (n + k) = m + n + k := by omega
            have h3 : n + (m + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4]
            ext b
            cases b with
            | d r =>
              simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply]
              split_ifs with hr
              · linear_combination h8 m n k - D.a (m + n) k * hgh_comm n m
              · ring
            | h r =>
              simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply]
              split_ifs with hr
              · linear_combination h9 m n k - D.b (m + n) k * hgh_comm n m
              · ring
        | h n =>
          cases k with
          | d k =>
            simp only [CenterlessMHV.basis_d, CenterlessMHV.basis_h, centerlessGradedLSAMul_h_h,
              centerlessGradedLSAMul_h_d, centerlessGradedLSAMul_d_d, map_smul, map_add,
              LinearMap.smul_apply, LinearMap.add_apply, smul_add, smul_smul]
            have h2 : m + (n + k) = m + n + k := by omega
            have h3 : n + (m + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h2, h3, h4, ha_symm m n, hb_symm m n]
            ext b
            cases b with
            | d r =>
              simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h10 m n k)
              · ring
            | h r =>
              simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h11 m n k)
              · ring
          | h k =>
            simp only [CenterlessMHV.basis_h, centerlessGradedLSAMul_h_h,
              centerlessGradedLSAMul_d_h, centerlessGradedLSAMul_h_d, map_smul, map_add,
              LinearMap.smul_apply, LinearMap.add_apply, smul_add, smul_smul]
            have h2 : m + (n + k) = m + n + k := by omega
            have h3 : n + (m + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h2, h3, h4, ha_symm m n, hb_symm m n]
            ext b
            cases b with
            | d r =>
              simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h12 m n k)
              · ring
            | h r =>
              simp [centerless_d_toFinsupp, centerless_h_toFinsupp, Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h13 m n k)
              · ring
    · cases i with
      | d m =>
        cases j with
        | d n =>
          simp only [CenterlessMHV.basis_d, centerlessGradedLSAMul_d_d, CenterlessMHV.bracket_d_d,
            add_comm n m, ← sub_smul]
          congr 1; exact hf_comm m n
        | h n =>
          simp only [CenterlessMHV.basis_d, CenterlessMHV.basis_h, centerlessGradedLSAMul_d_h,
            centerlessGradedLSAMul_h_d, CenterlessMHV.bracket_d_h, add_comm n m, ← sub_smul]
          congr 1; exact hgh_comm m n
      | h m =>
        cases j with
        | d n =>
          simp only [CenterlessMHV.basis_d, CenterlessMHV.basis_h, centerlessGradedLSAMul_h_d,
            centerlessGradedLSAMul_d_h, CenterlessMHV.bracket_h_d, add_comm n m, ← sub_smul]
          congr 1
          have h := hgh_comm n m
          linear_combination -h
        | h n =>
          simp only [CenterlessMHV.basis_h, centerlessGradedLSAMul_h_h, CenterlessMHV.bracket_h_h,
            add_comm n m, ha_symm m n, hb_symm m n, sub_self]

/-- Lemma 2.5: A naturally graded multiplication on `\mathfrak{D}` defines a compatible
left-symmetric algebra structure if and only if `SatisfiesStar D ∧ SatisfiesAst D` holds. -/
theorem isCompatibleMHVLSA_iff_star_and_ast (D : MHVGradedLSAData) :
    IsCompatibleMHVLSA (mhvGradedLSAMul D) ↔ SatisfiesStar D ∧ SatisfiesAst D := by
  rw [IsCompatibleMHVLSA, mhv_isLeftSymmetric_iff, mhv_bilin_comm_iff]
  constructor
  · rintro ⟨hls, hcomm⟩
    have hf_comm : ∀ m n : ℤ, D.f m n - D.f n m = ((m - n : ℤ) : ℂ) := by
      intro m n
      have h : D.f m n - D.f n m = ((m - n : ℤ) : ℂ) := by
        have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.d (m + n))) (hcomm (.d m) (.d n))
        have hnm : n + m = m + n := by omega
        simpa [hnm] using h0
      exact h
    have hgh_comm : ∀ m n : ℤ, D.g m n - D.h n m = -((n : ℂ) + 1 / 2) := by
      intro m n
      have h : D.g m n - D.h n m = -((n : ℂ) + 1 / 2) := by
        have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.h (m + n))) (hcomm (.d m) (.h n))
        have hnm : n + m = m + n := by omega
        simpa [hnm] using h0
      exact h
    have ha_symm : ∀ m n : ℤ, D.a m n = D.a n m := by
      intro m n
      have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.d (m + n))) (hcomm (.h m) (.h n))
      have hnm : n + m = m + n := by omega
      simpa [hnm, sub_eq_zero] using h0
    have hb_symm : ∀ m n : ℤ, D.b m n = D.b n m := by
      intro m n
      have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.h (m + n))) (hcomm (.h m) (.h n))
      have hnm : n + m = m + n := by omega
      simpa [hnm, sub_eq_zero] using h0
    have hstar : SatisfiesStar D := by
      refine ⟨hf_comm, hgh_comm, ha_symm, hb_symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m n k
        have h : D.f n m * D.f (m + n) k - D.f m k * D.f n (m + k) =
            D.f m n * D.f (m + n) k - D.f n k * D.f m (n + k) := by
          have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.d (m + n + k)))
            (hls (.d n) (.d m) (.d k))
          have h2 : n + (m + k) = m + n + k := by omega
          have h3 : m + (n + k) = m + n + k := by omega
          have h4 : n + m = m + n := by omega
          simpa [Finsupp.single_apply, h2, h3, h4] using h0
        linear_combination -h + D.f (m + n) k * hf_comm n m
      · intro m n k
        have h : D.f n m * D.g (m + n) k - D.g m k * D.g n (m + k) =
            D.f m n * D.g (m + n) k - D.g n k * D.g m (n + k) := by
          have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.h (m + n + k)))
            (hls (.d n) (.d m) (.h k))
          have h2 : n + (m + k) = m + n + k := by omega
          have h3 : m + (n + k) = m + n + k := by omega
          have h4 : n + m = m + n := by omega
          simpa [Finsupp.single_apply, h2, h3, h4] using h0
        linear_combination -h + D.g (m + n) k * hf_comm n m
      · intro m n k
        have h : D.g n m * D.h (m + n) k - D.h m k * D.g n (m + k) =
            D.h m n * D.h (m + n) k - D.f n k * D.h m (n + k) := by
          have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.h (m + n + k)))
            (hls (.d n) (.h m) (.d k))
          have h2 : n + (m + k) = m + n + k := by omega
          have h3 : m + (n + k) = m + n + k := by omega
          have h4 : n + m = m + n := by omega
          simpa [Finsupp.single_apply, h2, h3, h4] using h0
        linear_combination -h + D.h (m + n) k * hgh_comm n m
      · intro m n k
        have h : D.g n m * D.a (m + n) k - D.a m k * D.f n (m + k) =
            D.h m n * D.a (m + n) k - D.g n k * D.a m (n + k) := by
          have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.d (m + n + k)))
            (hls (.d n) (.h m) (.h k))
          have h2 : n + (m + k) = m + n + k := by omega
          have h3 : m + (n + k) = m + n + k := by omega
          have h4 : n + m = m + n := by omega
          simpa [Finsupp.single_apply, h2, h3, h4] using h0
        linear_combination -h + D.a (m + n) k * hgh_comm n m
      · intro m n k
        have h : D.g n m * D.b (m + n) k - D.b m k * D.g n (m + k) =
            D.h m n * D.b (m + n) k - D.g n k * D.b m (n + k) := by
          have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.h (m + n + k)))
            (hls (.d n) (.h m) (.h k))
          have h2 : n + (m + k) = m + n + k := by omega
          have h3 : m + (n + k) = m + n + k := by omega
          have h4 : n + m = m + n := by omega
          simpa [Finsupp.single_apply, h2, h3, h4] using h0
        linear_combination -h + D.b (m + n) k * hgh_comm n m
      · intro m n k
        have h : D.a n m * D.f (m + n) k - D.h m k * D.a n (m + k) =
            D.a m n * D.f (m + n) k - D.h n k * D.a m (n + k) := by
          have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.d (m + n + k)))
            (hls (.h n) (.h m) (.d k))
          have h2 : n + (m + k) = m + n + k := by omega
          have h3 : m + (n + k) = m + n + k := by omega
          have h4 : n + m = m + n := by omega
          simpa [Finsupp.single_apply, h2, h3, h4] using h0
        linear_combination -h + D.f (m + n) k * ha_symm n m
      · intro m n k
        have h : D.b n m * D.h (m + n) k - D.h m k * D.b n (m + k) =
            D.b m n * D.h (m + n) k - D.h n k * D.b m (n + k) := by
          have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.h (m + n + k)))
            (hls (.h n) (.h m) (.d k))
          have h2 : n + (m + k) = m + n + k := by omega
          have h3 : m + (n + k) = m + n + k := by omega
          have h4 : n + m = m + n := by omega
          simpa [Finsupp.single_apply, h2, h3, h4] using h0
        linear_combination -h + D.h (m + n) k * hb_symm n m
      · intro m n k
        have h : D.b n m * D.a (m + n) k - D.b m k * D.a n (m + k) =
            D.b m n * D.a (m + n) k - D.b n k * D.a m (n + k) := by
          have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.d (m + n + k)))
            (hls (.h n) (.h m) (.h k))
          have h2 : n + (m + k) = m + n + k := by omega
          have h3 : m + (n + k) = m + n + k := by omega
          have h4 : n + m = m + n := by omega
          simpa [Finsupp.single_apply, h2, h3, h4] using h0
        linear_combination -h + D.a (m + n) k * hb_symm n m
      · intro m n k
        have h : D.a n m * D.g (m + n) k + D.b n m * D.b (m + n) k -
            (D.a m k * D.h n (m + k) + D.b m k * D.b n (m + k)) =
            D.a m n * D.g (m + n) k + D.b m n * D.b (m + n) k -
            (D.a n k * D.h m (n + k) + D.b n k * D.b m (n + k)) := by
          have h0 := congrArg (fun z : MHV ↦ z.toFinsupp (.h (m + n + k)))
            (hls (.h n) (.h m) (.h k))
          have h2 : n + (m + k) = m + n + k := by omega
          have h3 : m + (n + k) = m + n + k := by omega
          have h4 : n + m = m + n := by omega
          simpa [Finsupp.single_apply, h2, h3, h4] using h0
        linear_combination -h + D.g (m + n) k * ha_symm n m + D.b (m + n) k * hb_symm n m
    refine ⟨hstar, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m n
      have h := congrArg (fun z : MHV ↦ z.toFinsupp .c) (hcomm (.d m) (.d n))
      simpa [Finsupp.single_eq_of_ne] using h
    · intro m n
      have h := congrArg (fun z : MHV ↦ z.toFinsupp .l) (hcomm (.h m) (.h n))
      simpa [Finsupp.single_eq_of_ne] using h
    · intro m n k
      have h : D.f m n * D.ω (m + n) k - D.f n k * D.ω m (n + k) =
          D.f n m * D.ω (m + n) k - D.f m k * D.ω n (m + k) := by
        have h0 := congrArg (fun z : MHV ↦ z.toFinsupp .c) (hls (.d m) (.d n) (.d k))
        have h1 : n + m = m + n := by omega
        simpa [h1] using h0
      have hf := hstar.1 m n
      linear_combination -h + D.ω (m + n) k * hf
    · intro m n k
      have h : D.g n m * D.ρ (m + n) k = D.h m n * D.ρ (m + n) k - D.g n k * D.ρ m (n + k) := by
        have h0 := congrArg (fun z : MHV ↦ z.toFinsupp .l) (hls (.d n) (.h m) (.h k))
        have h1 : n + m = m + n := by omega
        simpa [h1] using h0
      have hgh := hstar.2.1 n m
      linear_combination h - D.ρ (m + n) k * hgh
    · intro m n k
      have h : D.a m k = 0 ∨ D.ω n (m + k) = 0 := by
        have h0 := congrArg (fun z : MHV ↦ z.toFinsupp .c) (hls (.d n) (.h m) (.h k))
        simpa using h0
      exact mul_eq_zero.2 h
    · intro m n k
      have h0 := congrArg (fun z : MHV ↦ z.toFinsupp .l) (hls (.h n) (.h m) (.d k))
      simpa [eq_comm] using h0
    · intro m n k
      have h : D.b n m * D.ρ (m + n) k - D.b m k * D.ρ n (m + k) =
          D.b m n * D.ρ (m + n) k - D.b n k * D.ρ m (n + k) := by
        have h0 := congrArg (fun z : MHV ↦ z.toFinsupp .l) (hls (.h n) (.h m) (.h k))
        have h1 : n + m = m + n := by omega
        simpa [h1] using h0
      rw [hstar.2.2.2.1 n m] at h
      linear_combination -h
  · rintro ⟨⟨hf_comm, hgh_comm, ha_symm, hb_symm, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩,
      ⟨hω_comm, hρ_comm, ha3, ha4, ha5, ha6, ha7⟩⟩
    refine ⟨fun i j k ↦ ?_, fun i j ↦ ?_⟩
    · cases i with
      | c => simp [MHV.basis_c]
      | l => simp [MHV.basis_l]
      | d n =>
        cases j with
        | c => simp [MHV.basis_c]
        | l => simp [MHV.basis_l]
        | d m =>
          cases k with
          | c => simp [MHV.basis_c]
          | l => simp [MHV.basis_l]
          | d k =>
            simp only [MHV.basis_d, mhvGradedLSAMul_d_d, map_add, map_smul, LinearMap.add_apply,
              LinearMap.smul_apply, mhvGradedLSAMul_c_left, smul_zero, add_zero, smul_add,
              smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : n + (m + k) = m + n + k := by omega
            have h3 : m + (n + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4]
            ext b
            cases b with
            | d r =>
              simp [Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h5 m n k) + D.f (m + n) k * hf_comm n m
              · ring
            | h r => simp
            | c =>
              simp
              have h_a3 := ha3 n m k
              have h_f := hf_comm n m
              rw [h4] at h_a3
              linear_combination -h_a3 + D.ω (m + n) k * h_f
            | l => simp
          | h k =>
            simp only [MHV.basis_d, MHV.basis_h, mhvGradedLSAMul_d_d, mhvGradedLSAMul_d_h,
              map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, mhvGradedLSAMul_c_left,
              smul_zero, add_zero, smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : n + (m + k) = m + n + k := by omega
            have h3 : m + (n + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4, ← sub_smul, ← sub_smul]
            refine congrArg (fun x : ℂ ↦ x • MHV.h (m + n + k)) ?_
            linear_combination -(h6 m n k) + D.g (m + n) k * hf_comm n m
        | h m =>
          cases k with
          | c => simp [MHV.basis_c]
          | l => simp [MHV.basis_l]
          | d k =>
            simp only [MHV.basis_d, MHV.basis_h, mhvGradedLSAMul_d_h, mhvGradedLSAMul_h_d,
              mhvGradedLSAMul_d_d, map_add, map_smul, LinearMap.smul_apply,
              mhvGradedLSAMul_c_right, smul_zero, add_zero, smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : n + (m + k) = m + n + k := by omega
            have h3 : m + (n + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4, ← sub_smul, ← sub_smul]
            refine congrArg (fun x : ℂ ↦ x • MHV.h (m + n + k)) ?_
            linear_combination -(h7 m n k) + D.h (m + n) k * hgh_comm n m
          | h k =>
            simp only [MHV.basis_d, MHV.basis_h, mhvGradedLSAMul_d_h, mhvGradedLSAMul_h_h,
              mhvGradedLSAMul_h_d, mhvGradedLSAMul_d_d, map_add, map_smul,
              LinearMap.smul_apply, mhvGradedLSAMul_l_right, smul_zero, add_zero, smul_add,
              smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : n + (m + k) = m + n + k := by omega
            have h3 : m + (n + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4]
            ext b
            cases b with
            | d r =>
              simp only [MHV.sub_toFinsupp, MHV.add_toFinsupp, MHV.smul_toFinsupp,
                Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, MHV.d_toFinsupp, MHV.h_toFinsupp,
                MHV.c_toFinsupp, MHV.l_toFinsupp, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                mul_zero, add_zero]
              split_ifs with hr
              · linear_combination -(h8 m n k) + D.a (m + n) k * (hgh_comm n m)
              · ring
            | h r =>
              simp only [MHV.sub_toFinsupp, MHV.add_toFinsupp, MHV.smul_toFinsupp,
                Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, MHV.d_toFinsupp, MHV.h_toFinsupp,
                MHV.c_toFinsupp, MHV.l_toFinsupp, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                mul_zero, zero_add, add_zero]
              split_ifs with hr
              · linear_combination -(h9 m n k) + D.b (m + n) k * (hgh_comm n m)
              · ring
            | c =>
              simp only [MHV.sub_toFinsupp, MHV.add_toFinsupp, MHV.smul_toFinsupp,
                Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, MHV.d_toFinsupp, MHV.h_toFinsupp,
                MHV.c_toFinsupp, MHV.l_toFinsupp, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                mul_zero, mul_one, zero_add, add_zero, zero_sub]
              linear_combination -(ha5 m n k)
            | l =>
              simp only [MHV.sub_toFinsupp, MHV.add_toFinsupp, MHV.smul_toFinsupp,
                Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, MHV.d_toFinsupp, MHV.h_toFinsupp,
                MHV.c_toFinsupp, MHV.l_toFinsupp, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                mul_zero, mul_one, zero_add, add_zero]
              linear_combination ha4 m n k + D.ρ (m + n) k * hgh_comm n m
      | h m =>
        cases j with
        | c => simp [MHV.basis_c]
        | l => simp [MHV.basis_l]
        | d n =>
          cases k with
          | c => simp [MHV.basis_c]
          | l => simp [MHV.basis_l]
          | d k =>
            simp only [MHV.basis_d, MHV.basis_h, mhvGradedLSAMul_h_d, mhvGradedLSAMul_d_d,
              mhvGradedLSAMul_d_h, map_add, map_smul, LinearMap.smul_apply,
              mhvGradedLSAMul_c_right, smul_zero, add_zero, smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : m + (n + k) = m + n + k := by omega
            have h3 : n + (m + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4, ← sub_smul, ← sub_smul]
            refine congrArg (fun x : ℂ ↦ x • MHV.h (m + n + k)) ?_
            linear_combination h7 m n k - D.h (m + n) k * hgh_comm n m
          | h k =>
            simp only [MHV.basis_d, MHV.basis_h, mhvGradedLSAMul_h_d, mhvGradedLSAMul_d_h,
              mhvGradedLSAMul_h_h, mhvGradedLSAMul_d_d, map_add, map_smul,
              LinearMap.smul_apply, mhvGradedLSAMul_l_right, smul_zero, add_zero, smul_add,
              smul_smul]
            have h1 : n + m + k = m + n + k := by omega
            have h2 : m + (n + k) = m + n + k := by omega
            have h3 : n + (m + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h1, h2, h3, h4]
            ext b
            cases b with
            | d r =>
              simp only [MHV.sub_toFinsupp, MHV.add_toFinsupp, MHV.smul_toFinsupp,
                Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, MHV.d_toFinsupp, MHV.h_toFinsupp,
                MHV.c_toFinsupp, MHV.l_toFinsupp, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                mul_zero, add_zero]
              split_ifs with hr
              · linear_combination h8 m n k - D.a (m + n) k * (hgh_comm n m)
              · ring
            | h r =>
              simp only [MHV.sub_toFinsupp, MHV.add_toFinsupp, MHV.smul_toFinsupp,
                Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, MHV.d_toFinsupp, MHV.h_toFinsupp,
                MHV.c_toFinsupp, MHV.l_toFinsupp, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                mul_zero, zero_add, add_zero]
              split_ifs with hr
              · linear_combination h9 m n k - D.b (m + n) k * (hgh_comm n m)
              · ring
            | c =>
              simp only [MHV.sub_toFinsupp, MHV.add_toFinsupp, MHV.smul_toFinsupp,
                Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, MHV.d_toFinsupp, MHV.h_toFinsupp,
                MHV.c_toFinsupp, MHV.l_toFinsupp, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                mul_zero, mul_one, zero_add, add_zero, zero_sub]
              linear_combination ha5 m n k
            | l =>
              simp only [MHV.sub_toFinsupp, MHV.add_toFinsupp, MHV.smul_toFinsupp,
                Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply,
                smul_eq_mul, MHV.d_toFinsupp, MHV.h_toFinsupp,
                MHV.c_toFinsupp, MHV.l_toFinsupp, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
                mul_zero, mul_one, zero_add, add_zero]
              linear_combination -ha4 m n k - D.ρ (m + n) k * hgh_comm n m
        | h n =>
          cases k with
          | c => simp [MHV.basis_c]
          | l => simp [MHV.basis_l]
          | d k =>
            simp only [MHV.basis_d, MHV.basis_h, mhvGradedLSAMul_h_h, mhvGradedLSAMul_h_d,
              mhvGradedLSAMul_d_d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              mhvGradedLSAMul_l_left, smul_zero, add_zero, smul_add, smul_smul]
            have h2 : m + (n + k) = m + n + k := by omega
            have h3 : n + (m + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h2, h3, h4, ha_symm m n, hb_symm m n]
            ext b
            cases b with
            | d r =>
              simp [Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h10 m n k)
              · ring
            | h r =>
              simp [Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h11 m n k)
              · ring
            | c => simp
            | l =>
              simp
              linear_combination ha6 m n k
          | h k =>
            simp only [MHV.basis_h, mhvGradedLSAMul_h_h, mhvGradedLSAMul_d_h, mhvGradedLSAMul_h_d,
              map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, mhvGradedLSAMul_l_left,
              mhvGradedLSAMul_l_right, smul_zero, add_zero, smul_add, smul_smul]
            have h2 : m + (n + k) = m + n + k := by omega
            have h3 : n + (m + k) = m + n + k := by omega
            have h4 : n + m = m + n := by omega
            rw [h2, h3, h4, ha_symm m n, hb_symm m n]
            ext b
            cases b with
            | d r =>
              simp [Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h12 m n k)
              · ring
            | h r =>
              simp [Finsupp.single_apply]
              split_ifs with hr
              · linear_combination -(h13 m n k)
              · ring
            | c => simp
            | l =>
              simp
              linear_combination -(ha7 m n k)
    · cases i with
      | c => simp [MHV.basis_c]
      | l => simp [MHV.basis_l]
      | d m =>
        cases j with
        | c => simp [MHV.basis_c]
        | l => simp [MHV.basis_l]
        | d n =>
          simp only [MHV.basis_d, mhvGradedLSAMul_d_d, MHV.bracket_d_d, add_comm n m]
          ext b
          cases b with
          | d r =>
            simp [Finsupp.single_apply]
            split_ifs with hr
            · have h := hf_comm m n; push_cast at h; linear_combination h
            · ring
          | h r => simp
          | c =>
            simp
            linear_combination hω_comm m n
          | l => simp
        | h n =>
          simp only [MHV.basis_d, MHV.basis_h, mhvGradedLSAMul_d_h, mhvGradedLSAMul_h_d,
            MHV.bracket_d_h, add_comm n m, ← sub_smul]
          refine congrArg (fun x : ℂ ↦ x • MHV.h (m + n)) ?_
          exact hgh_comm m n
      | h m =>
        cases j with
        | c => simp [MHV.basis_c]
        | l => simp [MHV.basis_l]
        | d n =>
          simp only [MHV.basis_d, MHV.basis_h, mhvGradedLSAMul_h_d, mhvGradedLSAMul_d_h,
            MHV.bracket_h_d, add_comm n m, ← sub_smul]
          refine congrArg (fun x : ℂ ↦ x • MHV.h (m + n)) ?_
          have h := hgh_comm n m
          linear_combination -h
        | h n =>
          simp only [MHV.basis_h, mhvGradedLSAMul_h_h, MHV.bracket_h_h, add_comm n m,
            ha_symm m n, hb_symm m n]
          ext b
          cases b with
          | d r => simp
          | h r => simp
          | c => simp
          | l =>
            simp
            linear_combination hρ_comm m n

/-! ### 3. The Graded Mirror Heisenberg–Virasoro Left-Symmetric Algebra `\mathcal{A}` -/

/-- Auxiliary lemma: `ε ≠ 0` and `∀ z : ℤ, ε⁻¹ ≠ z` implies `1 + ε * z ≠ 0` for all `z : ℤ`. -/
theorem one_add_mul_int_ne_zero {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) (z : ℤ) :
    1 + ε * (z : ℂ) ≠ 0 := by
  intro hz
  have hne : (z : ℂ) ≠ 0 := by
    intro hz0; rw [hz0, mul_zero, add_zero] at hz; exact one_ne_zero hz
  have hinv : ε⁻¹ = ((-z : ℤ) : ℂ) := by
    push_cast
    apply mul_right_cancel₀ hε
    rw [inv_mul_cancel₀ hε]
    linear_combination hz
  exact hεZ (-z) hinv

/-- Explicit structure functions of the graded mirror Heisenberg–Virasoro left-symmetric algebra
`\mathcal{A}` for parameter `ε : ℂ` (Theorems 2.3 and 2.6). -/
def gradedMHVLSAData (ε : ℂ) : MHVGradedLSAData where
  f m n := -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ))
  ω m n :=
    if m + n = 0 then (((m ^ 3 - m : ℤ) : ℂ) + (ε - ε⁻¹) * ((m ^ 2 : ℤ) : ℂ)) / 24 else 0
  g _ n := -((n : ℂ) + 1 / 2)
  h _ _ := 0
  a _ _ := 0
  b _ _ := 0
  ρ m n := if m + n + 1 = 0 then (1 / 2 : ℂ) * ((m : ℂ) + 1 / 2) else 0

@[simp]
theorem gradedMHVLSAData_f (ε : ℂ) (m n : ℤ) :
    (gradedMHVLSAData ε).f m n = -(n : ℂ) * (1 + ε * (n : ℂ)) / (1 + ε * ((m + n : ℤ) : ℂ)) :=
  rfl

@[simp]
theorem gradedMHVLSAData_ω (ε : ℂ) (m n : ℤ) :
    (gradedMHVLSAData ε).ω m n =
      if m + n = 0 then (((m ^ 3 - m : ℤ) : ℂ) + (ε - ε⁻¹) * ((m ^ 2 : ℤ) : ℂ)) / 24 else 0 :=
  rfl

@[simp]
theorem gradedMHVLSAData_g (ε : ℂ) (m n : ℤ) :
    (gradedMHVLSAData ε).g m n = -((n : ℂ) + 1 / 2) :=
  rfl

@[simp]
theorem gradedMHVLSAData_h (ε : ℂ) (m n : ℤ) : (gradedMHVLSAData ε).h m n = 0 := rfl

@[simp]
theorem gradedMHVLSAData_a (ε : ℂ) (m n : ℤ) : (gradedMHVLSAData ε).a m n = 0 := rfl

@[simp]
theorem gradedMHVLSAData_b (ε : ℂ) (m n : ℤ) : (gradedMHVLSAData ε).b m n = 0 := rfl

@[simp]
theorem gradedMHVLSAData_ρ (ε : ℂ) (m n : ℤ) :
    (gradedMHVLSAData ε).ρ m n = if m + n + 1 = 0 then (1 / 2 : ℂ) * ((m : ℂ) + 1 / 2) else 0 :=
  rfl

/-- The graded mirror Heisenberg–Virasoro left-symmetric algebra `\mathcal{A}` on `\mathfrak{D}`
for parameter `ε ≠ 0` with `ε⁻¹ ∉ ℤ`. -/
def gradedMHVLSAMul {ε : ℂ} (_hε : ε ≠ 0) (_hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) :
    MHV →ₗ[ℂ] MHV →ₗ[ℂ] MHV :=
  mhvGradedLSAMul (gradedMHVLSAData ε)

theorem gradedMHVLSAMul_def {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) :
    gradedMHVLSAMul hε hεZ = mhvGradedLSAMul (gradedMHVLSAData ε) :=
  rfl

@[simp]
theorem gradedMHVLSAMul_d_d {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) (m n : ℤ) :
    gradedMHVLSAMul hε hεZ (MHV.d m) (MHV.d n) =
      (gradedMHVLSAData ε).f m n • MHV.d (m + n) + (gradedMHVLSAData ε).ω m n • MHV.c :=
  mhvGradedLSAMul_d_d (gradedMHVLSAData ε) m n

@[simp]
theorem gradedMHVLSAMul_d_h {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) (m n : ℤ) :
    gradedMHVLSAMul hε hεZ (MHV.d m) (MHV.h n) = (gradedMHVLSAData ε).g m n • MHV.h (m + n) :=
  mhvGradedLSAMul_d_h (gradedMHVLSAData ε) m n

@[simp]
theorem gradedMHVLSAMul_h_d {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) (m n : ℤ) :
    gradedMHVLSAMul hε hεZ (MHV.h m) (MHV.d n) = (gradedMHVLSAData ε).h m n • MHV.h (m + n) :=
  mhvGradedLSAMul_h_d (gradedMHVLSAData ε) m n

@[simp]
theorem gradedMHVLSAMul_h_h {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) (m n : ℤ) :
    gradedMHVLSAMul hε hεZ (MHV.h m) (MHV.h n) =
      (gradedMHVLSAData ε).a m n • MHV.d (m + n) + (gradedMHVLSAData ε).b m n • MHV.h (m + n) +
        (gradedMHVLSAData ε).ρ m n • MHV.l :=
  mhvGradedLSAMul_h_h (gradedMHVLSAData ε) m n

@[simp]
theorem gradedMHVLSAMul_c_left {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) (y : MHV) :
    gradedMHVLSAMul hε hεZ MHV.c y = 0 :=
  mhvGradedLSAMul_c_left (gradedMHVLSAData ε) y

@[simp]
theorem gradedMHVLSAMul_c_right {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) (x : MHV) :
    gradedMHVLSAMul hε hεZ x MHV.c = 0 :=
  mhvGradedLSAMul_c_right (gradedMHVLSAData ε) x

@[simp]
theorem gradedMHVLSAMul_l_left {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) (y : MHV) :
    gradedMHVLSAMul hε hεZ MHV.l y = 0 :=
  mhvGradedLSAMul_l_left (gradedMHVLSAData ε) y

@[simp]
theorem gradedMHVLSAMul_l_right {ε : ℂ} (hε : ε ≠ 0) (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) (x : MHV) :
    gradedMHVLSAMul hε hεZ x MHV.l = 0 :=
  mhvGradedLSAMul_l_right (gradedMHVLSAData ε) x

/-- Converse direction of Theorems 2.3 and 2.6: for any `ε ≠ 0` with `ε⁻¹ ∉ ℤ`,
`gradedMHVLSAData ε` satisfies `(\star)` and `(\ast)` and defines a compatible left-symmetric
algebra structure on `\mathfrak{D}`. -/
theorem isCompatibleMHVLSA_gradedMHVLSAData {ε : ℂ} (hε : ε ≠ 0)
    (hεZ : ∀ z : ℤ, ε⁻¹ ≠ (z : ℂ)) :
    SatisfiesStar (gradedMHVLSAData ε) ∧ SatisfiesAst (gradedMHVLSAData ε) ∧
      IsCompatibleMHVLSA (gradedMHVLSAMul hε hεZ) := by
  have hd : ∀ z : ℤ, 1 + ε * (z : ℂ) ≠ 0 := one_add_mul_int_ne_zero hε hεZ
  have hstar : SatisfiesStar (gradedMHVLSAData ε) := by
    refine ⟨?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_,
      fun _ _ _ ↦ by simp [gradedMHVLSAData],
      fun _ _ _ ↦ by simp [gradedMHVLSAData],
      fun _ _ _ ↦ by simp [gradedMHVLSAData],
      fun _ _ _ ↦ by simp [gradedMHVLSAData],
      fun _ _ _ ↦ by simp [gradedMHVLSAData],
      fun _ _ _ ↦ by simp [gradedMHVLSAData],
      fun _ _ _ ↦ by simp [gradedMHVLSAData]⟩
    · intro m n
      simp only [gradedMHVLSAData]
      have h1 := hd (m + n)
      have h2 := hd (n + m)
      push_cast at h1 h2 ⊢
      field_simp
      ring
    · intro m n
      simp [gradedMHVLSAData]
    · intro m n k
      simp only [gradedMHVLSAData]
      have h1 := hd (m + k)
      have h2 := hd (n + (m + k))
      have h3 := hd (n + k)
      have h4 := hd (m + (n + k))
      have h5 := hd (m + n + k)
      push_cast at h1 h2 h3 h4 h5 ⊢
      field_simp
      ring
    · intro m n k
      simp only [gradedMHVLSAData]
      push_cast; ring
  have hast : SatisfiesAst (gradedMHVLSAData ε) := by
    refine ⟨?_, ?_, ?_, ?_, fun _ _ _ ↦ by simp [gradedMHVLSAData],
      fun _ _ _ ↦ by simp [gradedMHVLSAData],
      fun _ _ _ ↦ by simp [gradedMHVLSAData]⟩
    · intro m n
      rw [MHV.virasoroCocycle_def]
      simp only [gradedMHVLSAData]
      have hnm : n + m = 0 ↔ m + n = 0 := by omega
      simp only [hnm]
      split_ifs with h
      · have hn : (n : ℂ) = -(m : ℂ) := by
          have : n = -m := by omega
          exact_mod_cast this
        push_cast; rw [hn]; ring
      · simp
    · intro m n
      rw [MHV.heisenbergCocycle_def]
      simp only [gradedMHVLSAData]
      have hnm : n + m + 1 = 0 ↔ m + n + 1 = 0 := by omega
      simp only [hnm]
      split_ifs with h
      · have hn : (n : ℂ) = -(m : ℂ) - 1 := by
          have : n = -m - 1 := by omega
          exact_mod_cast this
        rw [hn]; ring
      · simp
    · intro m n k
      simp only [gradedMHVLSAData]
      have h1 : m + (n + k) = 0 ↔ m + n + k = 0 := by omega
      have h2 : n + (m + k) = 0 ↔ m + n + k = 0 := by omega
      simp only [h1, h2]
      split_ifs with h
      · have hk1 : ((n + k : ℤ) : ℂ) = -(m : ℂ) := by
          have : n + k = -m := by omega
          exact_mod_cast this
        have hk2 : ((m + k : ℤ) : ℂ) = -(n : ℂ) := by
          have : m + k = -n := by omega
          exact_mod_cast this
        have hk4 : (k : ℂ) = -(m : ℂ) - (n : ℂ) := by
          have : k = -m - n := by omega
          exact_mod_cast this
        have hm1 : 1 - (m : ℂ) * ε ≠ 0 := by
          convert hd (n + k) using 1
          push_cast [hk1]; ring
        have hn1 : 1 - (n : ℂ) * ε ≠ 0 := by
          convert hd (m + k) using 1
          push_cast [hk2]; ring
        have hm0 : 1 + ε * -(m : ℂ) = 1 - (m : ℂ) * ε := by ring
        have hn0 : 1 + ε * -(n : ℂ) = 1 - (n : ℂ) * ε := by ring
        rw [hk1, hk2, hk4, hm0, hn0]
        field_simp [hε, hm1, hn1]
        push_cast
        ring
      · simp
    · intro m n k
      simp only [gradedMHVLSAData]
      have h1 : m + (n + k) + 1 = 0 ↔ m + n + k + 1 = 0 := by omega
      simp only [h1]
      split_ifs with h
      · have hk : (k : ℂ) = -(m : ℂ) - (n : ℂ) - 1 := by
          have : k = -m - n - 1 := by omega
          exact_mod_cast this
        push_cast; rw [hk]; ring
      · simp
  exact ⟨hstar, hast, (isCompatibleMHVLSA_iff_star_and_ast (gradedMHVLSAData ε)).2 ⟨hstar, hast⟩⟩

/-- Counterexample to the swapped prefactor in Theorem 2.3 (`\label{T5.6}`, `main.tex` line 391):
replacing `\rho(m, n) = \frac{1}{2}(m + \frac{1}{2})\delta_{m+n+1, 0}` by
`\frac{1}{2}(n + \frac{1}{2})\delta_{m+n+1, 0}` fails Lie-bracket compatibility on
`(h_{1/2}, h_{-1/2})`. -/
theorem swappedRho_not_isCompatibleMHVLSA (ε : ℂ) :
    ¬ IsCompatibleMHVLSA (mhvGradedLSAMul
      { gradedMHVLSAData ε with
        ρ := fun m n ↦ if m + n + 1 = 0 then (1 / 2 : ℂ) * ((n : ℂ) + 1 / 2) else 0 }) := by
  intro hcompat
  have hbr := hcompat.2 (MHV.h 0) (MHV.h (-1))
  rw [mhvGradedLSAMul_h_h, mhvGradedLSAMul_h_h, MHV.bracket_h_h, MHV.heisenbergCocycle_def] at hbr
  have hc := congrArg (fun z : MHV ↦ z.toFinsupp .l) hbr
  simp only [gradedMHVLSAData_a, gradedMHVLSAData_b, zero_smul, zero_add, MHV.sub_toFinsupp,
    MHV.smul_toFinsupp, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, MHV.l_toFinsupp,
    Finsupp.single_eq_same, mul_one] at hc
  norm_num at hc

end Papers.arxiv_2405_07014
