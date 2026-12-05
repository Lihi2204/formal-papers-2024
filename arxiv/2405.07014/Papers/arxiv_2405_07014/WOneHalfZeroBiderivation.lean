module

public import Papers.arxiv_2405_07014.Biderivation
public import Papers.arxiv_2405_07014.Quotient

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Lie Biderivations on `\mathcal{W}(1/2, 0)` and `\widetilde{\mathfrak{D}}`

Establishes the universal biderivation commutator identity on arbitrary Lie algebras and proves
the complete classification of Lie biderivations on `\mathcal{W}(1/2, 0)` and on the centreless
mirror Heisenberg–Virasoro algebra `\widetilde{\mathfrak{D}}`: every Lie biderivation decomposes
uniquely as a sum `\lambda [x, y] + \Upsilon_{\Omega}(x, y)` of an inner biderivation and a
symmetric central-type biderivation parametrized by a finitely supported sequence `\Omega`.

## Main declarations

- `Papers.arxiv_2405_07014.IsLieBiderivation.bracket_comm`: universal Lie biderivation
  commutator identity `⁅f x u, ⁅y, v⁆⁆ + ⁅f y v, ⁅x, u⁆⁆ = ⁅f x v, ⁅y, u⁆⁆ + ⁅f y u, ⁅x, v⁆⁆`.
- `Papers.arxiv_2405_07014.wOneHalfZeroUpsilon`,
  `Papers.arxiv_2405_07014.isLieBiderivation_wOneHalfZeroUpsilon`,
  `Papers.arxiv_2405_07014.isLieBiderivation_wOneHalfZero_iff`: construction and complete
  classification of Lie biderivations on `\mathcal{W}(1/2, 0)`.
- `Papers.arxiv_2405_07014.centerlessMHVUpsilon`,
  `Papers.arxiv_2405_07014.isLieBiderivation_centerlessMHVUpsilon`,
  `Papers.arxiv_2405_07014.isLieBiderivation_centerlessMHV_iff`: construction and complete
  classification of Lie biderivations on `\widetilde{\mathfrak{D}}`.

## Source correspondence

`arXiv:2405.07014` (`main.tex`, lines 210–233):

- Section 1.1, Lemma 1.4: `wOneHalfZeroUpsilon`, `isLieBiderivation_wOneHalfZeroUpsilon`,
  `isLieBiderivation_wOneHalfZero_iff`.
- Section 1.1, Lemma 1.5: `centerlessMHVUpsilon`,
  `isLieBiderivation_centerlessMHVUpsilon`, `isLieBiderivation_centerlessMHV_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07014

/-! ### 1. Universal Biderivation Commutator Identity -/

/-- Universal commutator identity satisfied by every Lie biderivation `f` on any Lie algebra `L`,
obtained by expanding `f ⁅x, y⁆ ⁅u, v⁆` via both Leibniz rules and applying the Jacobi identity. -/
theorem IsLieBiderivation.bracket_comm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {f : L →ₗ[R] L →ₗ[R] L} (hf : IsLieBiderivation R L f) (x y u v : L) :
    ⁅f x u, ⁅y, v⁆⁆ + ⁅f y v, ⁅x, u⁆⁆ = ⁅f x v, ⁅y, u⁆⁆ + ⁅f y u, ⁅x, v⁆⁆ := by
  have h1 : f ⁅x, y⁆ ⁅u, v⁆ =
      ⁅⁅f x u, v⁆, y⁆ + ⁅⁅u, f x v⁆, y⁆ + ⁅x, ⁅f y u, v⁆⁆ + ⁅x, ⁅u, f y v⁆⁆ := by
    rw [hf.left_leibniz x y ⁅u, v⁆, hf.right_leibniz x u v, hf.right_leibniz y u v]
    simp only [add_lie, lie_add, add_assoc]
  have h2 : f ⁅x, y⁆ ⁅u, v⁆ =
      ⁅⁅f x u, y⁆, v⁆ + ⁅⁅x, f y u⁆, v⁆ + ⁅u, ⁅f x v, y⁆⁆ + ⁅u, ⁅x, f y v⁆⁆ := by
    rw [hf.right_leibniz ⁅x, y⁆ u v, hf.left_leibniz x y u, hf.left_leibniz x y v]
    simp only [add_lie, lie_add, add_assoc]
  have hj1 : ⁅f x u, ⁅y, v⁆⁆ = ⁅⁅f x u, y⁆, v⁆ - ⁅⁅f x u, v⁆, y⁆ := by
    rw [leibniz_lie (f x u) y v, ← lie_skew y ⁅f x u, v⁆, sub_eq_add_neg]
  have hj2 : ⁅f y v, ⁅x, u⁆⁆ = ⁅u, ⁅x, f y v⁆⁆ - ⁅x, ⁅u, f y v⁆⁆ := by
    have h : ⁅⁅x, f y v⁆, u⁆ + ⁅f y v, ⁅x, u⁆⁆ = ⁅x, ⁅f y v, u⁆⁆ :=
      (leibniz_lie x (f y v) u).symm
    rw [eq_sub_of_add_eq' h, ← lie_skew (f y v) u, lie_neg, ← lie_skew u ⁅x, f y v⁆]
    abel_nf
  have hj3 : ⁅f x v, ⁅y, u⁆⁆ = ⁅⁅u, f x v⁆, y⁆ - ⁅u, ⁅f x v, y⁆⁆ := by
    have h : ⁅⁅y, f x v⁆, u⁆ + ⁅f x v, ⁅y, u⁆⁆ = ⁅y, ⁅f x v, u⁆⁆ :=
      (leibniz_lie y (f x v) u).symm
    rw [eq_sub_of_add_eq' h, ← lie_skew (f x v) u, lie_neg, ← lie_skew y (f x v), neg_lie,
      ← lie_skew u ⁅f x v, y⁆, ← lie_skew y ⁅u, f x v⁆]
    abel_nf
  have hj4 : ⁅f y u, ⁅x, v⁆⁆ = ⁅x, ⁅f y u, v⁆⁆ - ⁅⁅x, f y u⁆, v⁆ :=
    eq_sub_of_add_eq' (leibniz_lie x (f y u) v).symm
  rw [hj1, hj2, hj3, hj4, ← sub_eq_zero, ← add_zero (_ - _), ← sub_self (f ⁅x, y⁆ ⁅u, v⁆)]
  conv_lhs => arg 2; arg 1; rw [h1]
  conv_lhs => arg 2; arg 2; rw [h2]
  abel_nf

/-! ### 2. Symmetric Biderivations `\widetilde{\Upsilon}_{\Omega}` on `\mathcal{W}(1/2, 0)` -/

private lemma half_int_ne_zero (n : ℤ) : ((n : ℂ) + 1 / 2) ≠ 0 := by
  intro h
  have h2 : (2 : ℂ) * ((n : ℂ) + 1 / 2) = 0 := by rw [h, mul_zero]
  have h3 : ((2 * n + 1 : ℤ) : ℂ) = 0 := by push_cast; linear_combination h2
  have h4 : 2 * n + 1 = 0 := Int.cast_eq_zero.mp h3
  omega

private lemma half_int_ne_int (n m : ℤ) : ((n : ℂ) + 1 / 2) ≠ (m : ℂ) := by
  intro h
  apply half_int_ne_zero (n - m)
  push_cast
  linear_combination h

private lemma wOneHalfZero_d_toFinsupp (m : ℤ) :
    (WOneHalfZero.d m).toFinsupp = Finsupp.single (.d m) 1 := rfl

private lemma wOneHalfZero_h_toFinsupp (n : ℤ) :
    (WOneHalfZero.h n).toFinsupp = Finsupp.single (.h n) 1 := rfl

private def wOneHalfZeroBasis : WOneHalfZeroBasis → WOneHalfZero
  | .d m => WOneHalfZero.d m
  | .h n => WOneHalfZero.h n

@[simp] private lemma wOneHalfZeroBasis_d (m : ℤ) :
    wOneHalfZeroBasis (.d m) = WOneHalfZero.d m := rfl

@[simp] private lemma wOneHalfZeroBasis_h (n : ℤ) :
    wOneHalfZeroBasis (.h n) = WOneHalfZero.h n := rfl

private lemma wOneHalfZeroBasis_toFinsupp (b : WOneHalfZeroBasis) :
    (wOneHalfZeroBasis b).toFinsupp = Finsupp.single b 1 := by
  cases b <;> rfl

private lemma toFinsupp_finsetSum {ι : Type*} (s : Finset ι) (g : ι → WOneHalfZero)
    (b : WOneHalfZeroBasis) :
    (∑ i ∈ s, g i).toFinsupp b = ∑ i ∈ s, (g i).toFinsupp b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, WOneHalfZero.add_toFinsupp,
      Finsupp.add_apply, ih]

private lemma toFinsupp_finsuppSum {α : Type*} (s : α →₀ ℂ) (g : α → ℂ → WOneHalfZero)
    (b : WOneHalfZeroBasis) :
    (s.sum g).toFinsupp b = s.sum fun i a ↦ (g i a).toFinsupp b :=
  toFinsupp_finsetSum s.support (fun i ↦ g i (s i)) b

private lemma wOneHalfZero_eq_sum_basis (x : WOneHalfZero) :
    x = x.toFinsupp.sum fun b a ↦ a • wOneHalfZeroBasis b := by
  ext i
  rw [toFinsupp_finsuppSum]
  have hterm : ∀ b : WOneHalfZeroBasis,
      (x.toFinsupp b • wOneHalfZeroBasis b).toFinsupp i =
        if b = i then x.toFinsupp i else 0 := by
    intro b
    rw [WOneHalfZero.smul_toFinsupp, wOneHalfZeroBasis_toFinsupp, Finsupp.smul_apply, smul_eq_mul]
    split_ifs with hbi
    · subst hbi; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hbi)]
  simp only [Finsupp.sum, hterm, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · exact not_not.mp hs

private lemma wOneHalfZero_bracket_sum_left {ι : Type*} (s : Finset ι) (f : ι → WOneHalfZero)
    (y : WOneHalfZero) : ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_lie, ih]

private lemma wOneHalfZero_bracket_sum_right {ι : Type*} (s : Finset ι) (x : WOneHalfZero)
    (f : ι → WOneHalfZero) : ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, lie_add, ih]

private lemma linearMap_finsetSum_apply {ι : Type*} (s : Finset ι)
    (f : ι → WOneHalfZero →ₗ[ℂ] WOneHalfZero) (y : WOneHalfZero) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, LinearMap.add_apply, ih]

private lemma wOneHalfZero_bilin_eq_zero {B : WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero}
    (h : ∀ i j : WOneHalfZeroBasis, B (wOneHalfZeroBasis i) (wOneHalfZeroBasis j) = 0)
    (x y : WOneHalfZero) : B x y = 0 := by
  rw [wOneHalfZero_eq_sum_basis x, wOneHalfZero_eq_sum_basis y]
  simp only [Finsupp.sum, map_sum, linearMap_finsetSum_apply, map_smul,
    LinearMap.smul_apply, h, smul_zero, Finset.sum_const_zero]

/-- Basis values defining `\widetilde{\Upsilon}_{\Omega}` on `\mathcal{W}(1/2, 0)`. -/
def wOneHalfZeroUpsilonBasis (Ω : ℤ →₀ ℂ) :
    WOneHalfZeroBasis → WOneHalfZeroBasis → WOneHalfZero
  | .d m, .d n => Ω.sum fun k c ↦ (c * ((k : ℂ) + 1 / 2)) • WOneHalfZero.h (m + n + k)
  | .d _, .h _ => 0
  | .h _, .d _ => 0
  | .h _, .h _ => 0

private lemma wOneHalfZeroUpsilonBasis_symm (Ω : ℤ →₀ ℂ) (i j : WOneHalfZeroBasis) :
    wOneHalfZeroUpsilonBasis Ω i j = wOneHalfZeroUpsilonBasis Ω j i := by
  cases i <;> cases j
  · rename_i m n
    simp only [wOneHalfZeroUpsilonBasis]
    refine Finsupp.sum_congr fun k _ ↦ ?_
    rw [add_comm m n]
  · rfl
  · rfl
  · rfl

/-- Symmetric central-type bilinear map `\widetilde{\Upsilon}_{\Omega}` on `\mathcal{W}(1/2, 0)`
defined by `\widetilde{\Upsilon}_{\Omega}(d_m, d_n) = \sum_{k \in \mathbb{Z}} \Omega(k)(k + 1/2)
h_{m + n + k}` and vanishing when either argument lies in the Heisenberg ideal. -/
def wOneHalfZeroUpsilon (Ω : ℤ →₀ ℂ) : WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ x.toFinsupp.sum fun i a ↦ y.toFinsupp.sum fun j b ↦
      (a * b) • wOneHalfZeroUpsilonBasis Ω i j)
    (fun x₁ x₂ y ↦ by
      simp only [WOneHalfZero.add_toFinsupp]
      exact Finsupp.sum_add_index' (fun _ ↦ by simp [Finsupp.sum]) (fun i a b ↦ by
        simp only [add_mul, add_smul, Finsupp.sum_add]))
    (fun r x y ↦ by
      simp only [WOneHalfZero.smul_toFinsupp]
      rw [Finsupp.sum_smul_index' (fun _ ↦ by simp [Finsupp.sum])]
      simp only [smul_eq_mul, mul_assoc, mul_smul, Finsupp.smul_sum])
    (fun x y₁ y₂ ↦ by
      simp only [WOneHalfZero.add_toFinsupp]
      have h1 : ∀ i a, (y₁.toFinsupp + y₂.toFinsupp).sum
          (fun j b ↦ (a * b) • wOneHalfZeroUpsilonBasis Ω i j) =
          y₁.toFinsupp.sum (fun j b ↦ (a * b) • wOneHalfZeroUpsilonBasis Ω i j) +
          y₂.toFinsupp.sum (fun j b ↦ (a * b) • wOneHalfZeroUpsilonBasis Ω i j) := by
        intro i a
        exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun j b₁ b₂ ↦ by simp [mul_add, add_smul])
      simp only [h1, Finsupp.sum_add])
    (fun r x y ↦ by
      simp only [WOneHalfZero.smul_toFinsupp]
      have h1 : ∀ i a, (r • y.toFinsupp).sum
          (fun j b ↦ (a * b) • wOneHalfZeroUpsilonBasis Ω i j) =
          r • y.toFinsupp.sum (fun j b ↦ (a * b) • wOneHalfZeroUpsilonBasis Ω i j) := by
        intro i a
        rw [Finsupp.sum_smul_index' (fun _ ↦ by simp)]
        simp only [smul_eq_mul, mul_left_comm a r, mul_smul, Finsupp.smul_sum]
      simp only [h1, Finsupp.smul_sum])

private lemma wOneHalfZeroUpsilon_basis (Ω : ℤ →₀ ℂ) (i j : WOneHalfZeroBasis) :
    wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i) (wOneHalfZeroBasis j) =
      wOneHalfZeroUpsilonBasis Ω i j := by
  simp only [wOneHalfZeroUpsilon, LinearMap.mk₂_apply, wOneHalfZeroBasis_toFinsupp]
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp)]
  simp

@[simp]
theorem wOneHalfZeroUpsilon_d_d (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    wOneHalfZeroUpsilon Ω (WOneHalfZero.d m) (WOneHalfZero.d n) =
      Ω.sum fun k c ↦ (c * ((k : ℂ) + 1 / 2)) • WOneHalfZero.h (m + n + k) :=
  wOneHalfZeroUpsilon_basis Ω (.d m) (.d n)

@[simp]
theorem wOneHalfZeroUpsilon_d_h (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    wOneHalfZeroUpsilon Ω (WOneHalfZero.d m) (WOneHalfZero.h n) = 0 :=
  wOneHalfZeroUpsilon_basis Ω (.d m) (.h n)

@[simp]
theorem wOneHalfZeroUpsilon_h_d (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    wOneHalfZeroUpsilon Ω (WOneHalfZero.h m) (WOneHalfZero.d n) = 0 :=
  wOneHalfZeroUpsilon_basis Ω (.h m) (.d n)

@[simp]
theorem wOneHalfZeroUpsilon_h_h (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    wOneHalfZeroUpsilon Ω (WOneHalfZero.h m) (WOneHalfZero.h n) = 0 :=
  wOneHalfZeroUpsilon_basis Ω (.h m) (.h n)

/-- Symmetry `\widetilde{\Upsilon}_{\Omega}(x, y) = \widetilde{\Upsilon}_{\Omega}(y, x)`. -/
theorem wOneHalfZeroUpsilon_symm (Ω : ℤ →₀ ℂ) (x y : WOneHalfZero) :
    wOneHalfZeroUpsilon Ω x y = wOneHalfZeroUpsilon Ω y x := by
  simp only [wOneHalfZeroUpsilon, LinearMap.mk₂_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, wOneHalfZeroUpsilonBasis_symm]

private lemma wOneHalfZeroUpsilon_right_leibniz_basis (Ω : ℤ →₀ ℂ)
    (i j k : WOneHalfZeroBasis) :
    wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i)
        ⁅wOneHalfZeroBasis j, wOneHalfZeroBasis k⁆ =
      ⁅wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i) (wOneHalfZeroBasis j),
        wOneHalfZeroBasis k⁆ +
      ⁅wOneHalfZeroBasis j,
        wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i) (wOneHalfZeroBasis k)⁆ := by
  cases i with
  | h m => cases j <;> cases k <;> simp [map_smul]
  | d m =>
    cases j with
    | h n =>
      cases k with
      | d p =>
        simp only [wOneHalfZeroBasis_d, wOneHalfZeroBasis_h, WOneHalfZero.bracket_h_d,
          map_smul, wOneHalfZeroUpsilon_d_h, smul_zero, zero_lie, zero_add,
          wOneHalfZeroUpsilon_d_d]
        simp only [Finsupp.sum, wOneHalfZero_bracket_sum_right, lie_smul,
          WOneHalfZero.bracket_h_h, smul_zero, Finset.sum_const_zero]
      | h p => simp
    | d n =>
      cases k with
      | h p =>
        simp only [wOneHalfZeroBasis_d, wOneHalfZeroBasis_h, WOneHalfZero.bracket_d_h,
          map_smul, wOneHalfZeroUpsilon_d_h, smul_zero, lie_zero, add_zero,
          wOneHalfZeroUpsilon_d_d]
        simp only [Finsupp.sum, wOneHalfZero_bracket_sum_left, smul_lie,
          WOneHalfZero.bracket_h_h, smul_zero, Finset.sum_const_zero]
      | d p =>
        simp only [wOneHalfZeroBasis_d, WOneHalfZero.bracket_d_d, map_smul,
          wOneHalfZeroUpsilon_d_d, Finsupp.sum, Finset.smul_sum,
          wOneHalfZero_bracket_sum_left, wOneHalfZero_bracket_sum_right,
          smul_lie, lie_smul, WOneHalfZero.bracket_h_d, WOneHalfZero.bracket_d_h,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hi1 : m + n + r + p = m + (n + p) + r := by omega
        have hi2 : n + (m + p + r) = m + (n + p) + r := by omega
        rw [hi1, hi2, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        push_cast
        ring

/-- For every finitely supported `Ω : ℤ →₀ ℂ`, `wOneHalfZeroUpsilon Ω` is a Lie biderivation of
`\mathcal{W}(1/2, 0)`. -/
theorem isLieBiderivation_wOneHalfZeroUpsilon (Ω : ℤ →₀ ℂ) :
    IsLieBiderivation ℂ WOneHalfZero (wOneHalfZeroUpsilon Ω) := by
  have hright : ∀ x y z : WOneHalfZero,
      wOneHalfZeroUpsilon Ω x ⁅y, z⁆ =
        ⁅wOneHalfZeroUpsilon Ω x y, z⁆ + ⁅y, wOneHalfZeroUpsilon Ω x z⁆ := by
    have h2 : ∀ (i j : WOneHalfZeroBasis) (z : WOneHalfZero),
        wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i) ⁅wOneHalfZeroBasis j, z⁆ =
          ⁅wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i) (wOneHalfZeroBasis j), z⁆ +
          ⁅wOneHalfZeroBasis j, wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i) z⁆ := by
      intro i j z
      conv_lhs => rw [wOneHalfZero_eq_sum_basis z]
      conv_rhs => rw [wOneHalfZero_eq_sum_basis z]
      simp only [Finsupp.sum, wOneHalfZero_bracket_sum_right, map_sum, map_smul,
        lie_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [wOneHalfZeroUpsilon_right_leibniz_basis, smul_add]
    have h1 : ∀ (i : WOneHalfZeroBasis) (y z : WOneHalfZero),
        wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i) ⁅y, z⁆ =
          ⁅wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i) y, z⁆ +
          ⁅y, wOneHalfZeroUpsilon Ω (wOneHalfZeroBasis i) z⁆ := by
      intro i y z
      conv_lhs => rw [wOneHalfZero_eq_sum_basis y]
      conv_rhs => rw [wOneHalfZero_eq_sum_basis y]
      simp only [Finsupp.sum, wOneHalfZero_bracket_sum_left, map_sum, map_smul,
        smul_lie, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h2 i j z, smul_add]
    intro x y z
    rw [wOneHalfZero_eq_sum_basis x]
    simp only [Finsupp.sum]
    classical
    induction x.toFinsupp.support using Finset.induction with
    | empty => simp
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, add_lie, lie_add, smul_lie, lie_smul, h1 i y z, smul_add, ih]
      abel_nf
  refine ⟨fun x y z ↦ ?_, hright⟩
  rw [wOneHalfZeroUpsilon_symm Ω ⁅x, y⁆ z, hright z x y,
    wOneHalfZeroUpsilon_symm Ω z x, wOneHalfZeroUpsilon_symm Ω z y]

/-! ### 3. Classification of Lie Biderivations on `\mathcal{W}(1/2, 0)` -/

private lemma wOneHalfZero_bracket_d_m_toFinsupp_d (m : ℤ) (x : WOneHalfZero) (k : ℤ) :
    ⁅WOneHalfZero.d m, x⁆.toFinsupp (.d k) =
      ((2 * m - k : ℤ) : ℂ) * x.toFinsupp (.d (k - m)) := by
  conv_lhs => rw [wOneHalfZero_eq_sum_basis x]
  rw [Finsupp.sum, wOneHalfZero_bracket_sum_right, toFinsupp_finsetSum]
  have hsub : ∀ i : WOneHalfZeroBasis,
      (⁅WOneHalfZero.d m, x.toFinsupp i • wOneHalfZeroBasis i⁆).toFinsupp (.d k) =
        if i = .d (k - m) then ((2 * m - k : ℤ) : ℂ) * x.toFinsupp (.d (k - m)) else 0 := by
    intro i
    cases i with
    | d j =>
      simp only [wOneHalfZeroBasis_d, lie_smul, WOneHalfZero.bracket_d_d,
        WOneHalfZero.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, WOneHalfZeroBasis.d.injEq]
      split_ifs with hj
      · subst hj
        have hmj : m + (k - m) = k := by omega
        have hc : ((m - (k - m) : ℤ) : ℂ) = ((2 * m - k : ℤ) : ℂ) := by push_cast; ring
        rw [hmj, hc]
        simp [wOneHalfZero_d_toFinsupp, mul_comm]
      · have hne : WOneHalfZeroBasis.d (m + j) ≠ .d k := fun h ↦
          hj (by have := WOneHalfZeroBasis.d.inj h; omega)
        simp [wOneHalfZero_d_toFinsupp, Finsupp.single_eq_of_ne hne.symm]
    | h j =>
      simp only [wOneHalfZeroBasis_h, lie_smul, WOneHalfZero.bracket_d_h,
        WOneHalfZero.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul]
      simp [wOneHalfZero_h_toFinsupp, Finsupp.single_eq_of_ne]
  simp only [hsub, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · simp [not_not.mp hs]

private lemma wOneHalfZero_bracket_d_m_toFinsupp_h (m : ℤ) (x : WOneHalfZero) (n : ℤ) :
    ⁅WOneHalfZero.d m, x⁆.toFinsupp (.h n) =
      -(((n - m : ℤ) : ℂ) + 1 / 2) * x.toFinsupp (.h (n - m)) := by
  conv_lhs => rw [wOneHalfZero_eq_sum_basis x]
  rw [Finsupp.sum, wOneHalfZero_bracket_sum_right, toFinsupp_finsetSum]
  have hsub : ∀ i : WOneHalfZeroBasis,
      (⁅WOneHalfZero.d m, x.toFinsupp i • wOneHalfZeroBasis i⁆).toFinsupp (.h n) =
        if i = .h (n - m) then
          -(((n - m : ℤ) : ℂ) + 1 / 2) * x.toFinsupp (.h (n - m))
        else 0 := by
    intro i
    cases i with
    | d j =>
      simp only [wOneHalfZeroBasis_d, lie_smul, WOneHalfZero.bracket_d_d,
        WOneHalfZero.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul]
      simp [wOneHalfZero_d_toFinsupp, Finsupp.single_eq_of_ne]
    | h j =>
      simp only [wOneHalfZeroBasis_h, lie_smul, WOneHalfZero.bracket_d_h,
        WOneHalfZero.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, WOneHalfZeroBasis.h.injEq]
      split_ifs with hj
      · subst hj
        have hmj : m + (n - m) = n := by omega
        rw [hmj]
        simp [wOneHalfZero_h_toFinsupp, mul_comm]
      · have hne : WOneHalfZeroBasis.h (m + j) ≠ .h n := fun h ↦
          hj (by have := WOneHalfZeroBasis.h.inj h; omega)
        simp [wOneHalfZero_h_toFinsupp, Finsupp.single_eq_of_ne hne.symm]
  simp only [hsub, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with hs
  · rfl
  · simp [not_not.mp hs]

private lemma wOneHalfZero_bracket_d_zero_toFinsupp_d (x : WOneHalfZero) (m : ℤ) :
    ⁅WOneHalfZero.d 0, x⁆.toFinsupp (.d m) = -(m : ℂ) * x.toFinsupp (.d m) := by
  rw [wOneHalfZero_bracket_d_m_toFinsupp_d]; simp

private lemma wOneHalfZero_bracket_d_zero_toFinsupp_h (x : WOneHalfZero) (n : ℤ) :
    ⁅WOneHalfZero.d 0, x⁆.toFinsupp (.h n) = -((n : ℂ) + 1 / 2) * x.toFinsupp (.h n) := by
  rw [wOneHalfZero_bracket_d_m_toFinsupp_h]; simp

private lemma wOneHalfZero_toFinsupp_d_eq_zero_of_eigen {x : WOneHalfZero} {μ : ℂ}
    (h : ⁅WOneHalfZero.d 0, x⁆ = -μ • x) {k : ℤ} (hk : (k : ℂ) ≠ μ) :
    x.toFinsupp (.d k) = 0 := by
  have hc := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.d k)) h
  rw [wOneHalfZero_bracket_d_zero_toFinsupp_d, WOneHalfZero.smul_toFinsupp,
    Finsupp.smul_apply, smul_eq_mul] at hc
  have hzero : ((k : ℂ) - μ) * x.toFinsupp (.d k) = 0 := by linear_combination -hc
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hk)

private lemma wOneHalfZero_toFinsupp_h_eq_zero_of_eigen {x : WOneHalfZero} {μ : ℂ}
    (h : ⁅WOneHalfZero.d 0, x⁆ = -μ • x) {n : ℤ} (hn : (n : ℂ) + 1 / 2 ≠ μ) :
    x.toFinsupp (.h n) = 0 := by
  have hc := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.h n)) h
  rw [wOneHalfZero_bracket_d_zero_toFinsupp_h, WOneHalfZero.smul_toFinsupp,
    Finsupp.smul_apply, smul_eq_mul] at hc
  have hzero : ((n : ℂ) + 1 / 2 - μ) * x.toFinsupp (.h n) = 0 := by linear_combination -hc
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hn)

private lemma wOneHalfZero_eq_single_d {x : WOneHalfZero} (m : ℤ)
    (h : ⁅WOneHalfZero.d 0, x⁆ = -(m : ℂ) • x) :
    x = x.toFinsupp (.d m) • WOneHalfZero.d m := by
  ext idx
  cases idx with
  | d k =>
    by_cases hkm : k = m
    · subst hkm; simp [wOneHalfZero_d_toFinsupp]
    · simp [wOneHalfZero_d_toFinsupp,
        Finsupp.single_eq_of_ne (fun heq ↦ hkm (WOneHalfZeroBasis.d.inj heq)),
        wOneHalfZero_toFinsupp_d_eq_zero_of_eigen h (Int.cast_injective.ne hkm)]
  | h n =>
    simp [wOneHalfZero_d_toFinsupp, Finsupp.single_eq_of_ne,
      wOneHalfZero_toFinsupp_h_eq_zero_of_eigen h (half_int_ne_int n m)]

private lemma wOneHalfZero_eq_single_h {x : WOneHalfZero} (n : ℤ)
    (h : ⁅WOneHalfZero.d 0, x⁆ = -((n : ℂ) + 1 / 2) • x) :
    x = x.toFinsupp (.h n) • WOneHalfZero.h n := by
  ext idx
  cases idx with
  | d k =>
    simp [wOneHalfZero_h_toFinsupp, Finsupp.single_eq_of_ne,
      wOneHalfZero_toFinsupp_d_eq_zero_of_eigen h (half_int_ne_int n k).symm]
  | h j =>
    by_cases hjn : j = n
    · subst hjn; simp [wOneHalfZero_h_toFinsupp]
    · simp [wOneHalfZero_h_toFinsupp,
        Finsupp.single_eq_of_ne (fun heq ↦ hjn (WOneHalfZeroBasis.h.inj heq)),
        wOneHalfZero_toFinsupp_h_eq_zero_of_eigen h (fun heq ↦ hjn (Int.cast_injective
          (add_right_cancel heq)))]

private lemma wOneHalfZero_center_eq_zero {z : WOneHalfZero}
    (hz : ∀ w : WOneHalfZero, ⁅z, w⁆ = 0) : z = 0 := by
  have hz0 : ⁅WOneHalfZero.d 0, z⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
  have hz_single := wOneHalfZero_eq_single_d 0 (by simpa using hz0)
  have h1 : ⁅WOneHalfZero.d 1, z⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
  have hc := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.d 1)) h1
  rw [wOneHalfZero_bracket_d_m_toFinsupp_d, WOneHalfZero.zero_toFinsupp,
    Finsupp.zero_apply] at hc
  norm_num at hc
  rw [hz_single, hc, zero_smul]

private lemma wOneHalfZero_comm_d_zero_image_eq_zero {z : WOneHalfZero}
    (hz : ∀ w : WOneHalfZero, ⁅z, ⁅WOneHalfZero.d 0, w⁆⁆ = 0) : z = 0 := by
  apply wOneHalfZero_center_eq_zero
  intro w
  rw [wOneHalfZero_eq_sum_basis w, Finsupp.sum, wOneHalfZero_bracket_sum_right]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [lie_smul]
  cases b with
  | d m =>
    by_cases hm : m = 0
    · subst hm
      have h1 := hz (WOneHalfZero.d 1)
      have hm1 := hz (WOneHalfZero.d (-1))
      simp only [WOneHalfZero.bracket_d_d, zero_sub, zero_add, Int.cast_one, Int.cast_neg,
        neg_neg, one_smul, neg_smul, lie_neg, neg_eq_zero] at h1 hm1
      have h0 : ⁅z, ⁅WOneHalfZero.d 1, WOneHalfZero.d (-1)⁆⁆ = 0 := by
        rw [leibniz_lie, h1, hm1, zero_lie, lie_zero, add_zero]
      simp only [WOneHalfZero.bracket_d_d, sub_neg_eq_add, add_neg_cancel, lie_smul,
        smul_eq_zero] at h0
      rw [wOneHalfZeroBasis_d, h0.resolve_left (by norm_num), smul_zero]
    · have h := hz (WOneHalfZero.d m)
      simp only [WOneHalfZero.bracket_d_d, zero_sub, zero_add, Int.cast_neg, neg_smul,
        lie_neg, lie_smul, neg_eq_zero, smul_eq_zero] at h
      rw [wOneHalfZeroBasis_d, h.resolve_left (Int.cast_ne_zero.mpr hm), smul_zero]
  | h n =>
    have h := hz (WOneHalfZero.h n)
    simp only [WOneHalfZero.bracket_d_h, zero_add, lie_smul, neg_eq_zero, smul_eq_zero] at h
    rw [wOneHalfZeroBasis_h, h.resolve_left (half_int_ne_zero n), smul_zero]

private lemma wOneHalfZero_d_zero_d_zero_eq_zero
    {g : WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero}
    (hg : IsLieBiderivation ℂ WOneHalfZero g)
    (hh : ∀ k : ℤ, (g (WOneHalfZero.d 0) (WOneHalfZero.d 0)).toFinsupp (.h k) = 0) :
    g (WOneHalfZero.d 0) (WOneHalfZero.d 0) = 0 := by
  let y := g (WOneHalfZero.d 0) (WOneHalfZero.d 0)
  have hright : ∀ m : ℤ,
      -((m : ℂ)) • g (WOneHalfZero.d 0) (WOneHalfZero.d m) =
        ⁅y, WOneHalfZero.d m⁆ + ⁅WOneHalfZero.d 0, g (WOneHalfZero.d 0) (WOneHalfZero.d m)⁆ := by
    intro m
    simpa [WOneHalfZero.bracket_d_d] using
      hg.right_leibniz (WOneHalfZero.d 0) (WOneHalfZero.d 0) (WOneHalfZero.d m)
  have hleft : ∀ m : ℤ,
      -((m : ℂ)) • g (WOneHalfZero.d m) (WOneHalfZero.d 0) =
        ⁅y, WOneHalfZero.d m⁆ + ⁅WOneHalfZero.d 0, g (WOneHalfZero.d m) (WOneHalfZero.d 0)⁆ := by
    intro m
    simpa [WOneHalfZero.bracket_d_d] using
      hg.left_leibniz (WOneHalfZero.d 0) (WOneHalfZero.d m) (WOneHalfZero.d 0)
  have ha0 : y.toFinsupp (.d 0) = 0 := by
    have hc := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.d 1)) (hright 1)
    rw [WOneHalfZero.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul, WOneHalfZero.add_toFinsupp,
      Finsupp.add_apply, wOneHalfZero_bracket_d_zero_toFinsupp_d, ← lie_skew y,
      WOneHalfZero.neg_toFinsupp, Finsupp.neg_apply, wOneHalfZero_bracket_d_m_toFinsupp_d] at hc
    norm_num at hc
    exact hc
  have hak : ∀ k : ℤ, k ≠ 0 → y.toFinsupp (.d k) = 0 := by
    intro k hk
    have hcoord : ∀ (m : ℤ) (w : WOneHalfZero),
        -((m : ℂ)) • w = ⁅y, WOneHalfZero.d m⁆ + ⁅WOneHalfZero.d 0, w⁆ →
        (k : ℂ) * w.toFinsupp (.d (m + k)) = ((k - m : ℤ) : ℂ) * y.toFinsupp (.d k) := by
      intro m w hw
      have hc := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.d (m + k))) hw
      rw [WOneHalfZero.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul,
        WOneHalfZero.add_toFinsupp, Finsupp.add_apply, wOneHalfZero_bracket_d_zero_toFinsupp_d,
        ← lie_skew y, WOneHalfZero.neg_toFinsupp, Finsupp.neg_apply,
        wOneHalfZero_bracket_d_m_toFinsupp_d] at hc
      have hidx : m + k - m = k := by omega
      rw [hidx] at hc
      push_cast at hc ⊢
      linear_combination hc
    have hcomm := hg.bracket_comm (WOneHalfZero.d 0) (WOneHalfZero.d 1)
      (WOneHalfZero.d 0) (WOneHalfZero.d (-1))
    simp only [WOneHalfZero.bracket_d_d, sub_neg_eq_add, add_neg_cancel, sub_zero, zero_add,
      Int.reduceAdd, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_smul, lie_zero, one_smul,
      add_zero] at hcomm
    rw [two_smul, lie_add,
      ← lie_skew (g (WOneHalfZero.d 0) (WOneHalfZero.d 0)) (WOneHalfZero.d 0)] at hcomm
    have hcomm_k := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.d k)) hcomm
    simp only [WOneHalfZero.add_toFinsupp, Finsupp.add_apply, WOneHalfZero.neg_toFinsupp,
      Finsupp.neg_apply, sub_zero,
      ← lie_skew (g (WOneHalfZero.d 0) (WOneHalfZero.d (-1))),
      wOneHalfZero_bracket_d_m_toFinsupp_d,
      ← lie_skew (g (WOneHalfZero.d 1) (WOneHalfZero.d 0))] at hcomm_k
    have h1 := hcoord (-1) _ (hright (-1))
    have h2 := hcoord 1 _ (hleft 1)
    have hi1 : -1 + k = k - 1 := by omega
    have hi2 : 1 + k = k - -1 := by omega
    rw [hi1] at h1
    rw [hi2] at h2
    have h4 : (4 : ℂ) * y.toFinsupp (.d k) = 0 := by
      dsimp only [y]
      push_cast at hcomm_k h1 h2
      linear_combination (k : ℂ) * hcomm_k + ((k - 2 : ℂ)) * h1 + ((k + 2 : ℂ)) * h2
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  ext b
  cases b with
  | d k =>
    by_cases hk : k = 0
    · subst hk; exact ha0
    · exact hak k hk
  | h k => exact hh k

private lemma wOneHalfZero_d_zero_d_eq_smul
    {g : WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero}
    (hg : IsLieBiderivation ℂ WOneHalfZero g)
    (hg00 : g (WOneHalfZero.d 0) (WOneHalfZero.d 0) = 0) :
    ∃ lam : ℂ, ∀ m : ℤ, g (WOneHalfZero.d 0) (WOneHalfZero.d m) =
      lam • ⁅WOneHalfZero.d 0, WOneHalfZero.d m⁆ := by
  let c : ℤ → ℂ := fun m ↦ (g (WOneHalfZero.d 0) (WOneHalfZero.d m)).toFinsupp (.d m)
  have hdiag : ∀ m : ℤ, g (WOneHalfZero.d 0) (WOneHalfZero.d m) = c m • WOneHalfZero.d m := by
    intro m
    apply wOneHalfZero_eq_single_d m
    have h := hg.right_leibniz (WOneHalfZero.d 0) (WOneHalfZero.d 0) (WOneHalfZero.d m)
    rw [hg00, zero_lie, zero_add] at h
    simpa [WOneHalfZero.bracket_d_d] using h.symm
  have hrel : ∀ m n : ℤ,
      ((m - n : ℤ) : ℂ) * c (m + n) = ((m - n : ℤ) : ℂ) * (c m + c n) := by
    intro m n
    have h := hg.right_leibniz (WOneHalfZero.d 0) (WOneHalfZero.d m) (WOneHalfZero.d n)
    simp only [WOneHalfZero.bracket_d_d, map_smul, hdiag, smul_lie, lie_smul] at h
    have hc := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.d (m + n))) h
    simp only [WOneHalfZero.smul_toFinsupp, WOneHalfZero.add_toFinsupp, Finsupp.smul_apply,
      Finsupp.add_apply, smul_eq_mul, wOneHalfZero_d_toFinsupp, Finsupp.single_eq_same,
      mul_one] at hc
    linear_combination hc
  have hc0 : c 0 = 0 := by simp [c, hg00]
  have hcm1 : c (-1) = -c 1 := by
    have h := hrel 1 (-1); norm_num [hc0] at h; linear_combination h
  have hc2 : c 2 = 2 * c 1 := by
    have h := hrel 2 (-1); norm_num [hcm1] at h; linear_combination -h
  have hc_nat : ∀ k : ℕ, c (k : ℤ) = (k : ℂ) * c 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | k
      · simp [hc0]
      · simp
      · simpa using hc2
      · have h := hrel 1 ((k + 2 : ℕ) : ℤ)
        have hne : ((1 - ((k + 2 : ℕ) : ℤ) : ℤ) : ℂ) ≠ 0 := by
          intro h0
          have h0' := Int.cast_eq_zero.mp h0
          simp only [Nat.cast_add, Nat.cast_ofNat] at h0'
          have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
          linarith
        have hi : (1 : ℤ) + ((k + 2 : ℕ) : ℤ) = ((k + 3 : ℕ) : ℤ) := by
          simp only [Nat.cast_add, Nat.cast_ofNat]; ring
        rw [hi] at h
        rw [mul_left_cancel₀ hne h, ih (k + 2) (by omega)]
        push_cast; ring
  have hc_int : ∀ m : ℤ, c m = (m : ℂ) * c 1 := by
    intro m
    cases m with
    | ofNat k => exact hc_nat k
    | negSucc k =>
      induction k with
      | zero => simp [hcm1]
      | succ k ih =>
        have h := hrel 1 (Int.negSucc (k + 1))
        have hne : ((1 - Int.negSucc (k + 1) : ℤ) : ℂ) ≠ 0 := by
          simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
          exact Int.cast_ne_zero.mpr (by omega)
        have hi : (1 : ℤ) + Int.negSucc (k + 1) = Int.negSucc k := by
          simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]; ring
        rw [hi] at h
        have hstep := mul_left_cancel₀ hne h
        rw [ih] at hstep
        have hcast : (Int.negSucc (k + 1) : ℂ) = (Int.negSucc k : ℂ) - 1 := by
          simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring
        rw [hcast]; linear_combination -hstep
  refine ⟨-c 1, fun m ↦ ?_⟩
  rw [hdiag m, hc_int m, WOneHalfZero.bracket_d_d]
  simp only [zero_sub, zero_add, Int.cast_neg, neg_smul, smul_neg, smul_smul]
  rw [neg_mul, ← neg_smul, neg_neg]
  congr 1; ring

private lemma wOneHalfZero_d_zero_h_eq_smul
    {g : WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero}
    (hg : IsLieBiderivation ℂ WOneHalfZero g)
    (hg00 : g (WOneHalfZero.d 0) (WOneHalfZero.d 0) = 0)
    {lam : ℂ}
    (hd : ∀ m : ℤ, g (WOneHalfZero.d 0) (WOneHalfZero.d m) =
      lam • ⁅WOneHalfZero.d 0, WOneHalfZero.d m⁆) :
    ∀ n : ℤ, g (WOneHalfZero.d 0) (WOneHalfZero.h n) =
      lam • ⁅WOneHalfZero.d 0, WOneHalfZero.h n⁆ := by
  let b : ℤ → ℂ := fun n ↦ (g (WOneHalfZero.d 0) (WOneHalfZero.h n)).toFinsupp (.h n)
  have hdiag : ∀ n : ℤ, g (WOneHalfZero.d 0) (WOneHalfZero.h n) = b n • WOneHalfZero.h n := by
    intro n
    apply wOneHalfZero_eq_single_h n
    have h := hg.right_leibniz (WOneHalfZero.d 0) (WOneHalfZero.d 0) (WOneHalfZero.h n)
    rw [hg00, zero_lie, zero_add] at h
    simpa [WOneHalfZero.bracket_d_h] using h.symm
  have hshift : ∀ m : ℤ, b m = -lam * (m : ℂ) + b 0 := by
    intro m
    have h := hg.right_leibniz (WOneHalfZero.d 0) (WOneHalfZero.d m) (WOneHalfZero.h 0)
    simp only [WOneHalfZero.bracket_d_h, add_zero, map_neg, map_smul, hd, hdiag,
      WOneHalfZero.bracket_d_d, zero_sub, zero_add, Int.cast_neg, neg_smul, neg_lie, smul_lie,
      lie_smul] at h
    have hc := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.h m)) h
    simp only [WOneHalfZero.neg_toFinsupp, WOneHalfZero.smul_toFinsupp, WOneHalfZero.add_toFinsupp,
      Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
      wOneHalfZero_h_toFinsupp, Finsupp.single_eq_same, mul_one, Int.cast_zero, zero_add] at hc
    linear_combination -2 * hc
  have hd10 : g (WOneHalfZero.d 1) (WOneHalfZero.d 0) = lam • WOneHalfZero.d 1 := by
    have h1 := hg.left_leibniz (WOneHalfZero.d 0) (WOneHalfZero.d 1) (WOneHalfZero.d 0)
    rw [hg00, zero_lie, zero_add] at h1
    have hsingle := wOneHalfZero_eq_single_d 1 (by simpa [WOneHalfZero.bracket_d_d] using h1.symm)
    have hcomm := hg.bracket_comm (WOneHalfZero.d 0) (WOneHalfZero.d 1)
      (WOneHalfZero.d 0) (WOneHalfZero.d 2)
    rw [hg00] at hcomm
    simp only [zero_lie, WOneHalfZero.bracket_d_d, sub_zero, zero_sub, zero_add, Int.reduceSub,
      Int.reduceAdd, Int.cast_one, Int.cast_neg, one_smul, neg_smul, neg_lie, lie_neg, neg_zero,
      add_zero, zero_add, hd, lie_smul, smul_lie] at hcomm
    have hc := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.d 3)) hcomm
    rw [← lie_skew (g (WOneHalfZero.d 1) (WOneHalfZero.d 0))] at hc
    simp only [WOneHalfZero.add_toFinsupp, WOneHalfZero.neg_toFinsupp, WOneHalfZero.smul_toFinsupp,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
      wOneHalfZero_bracket_d_m_toFinsupp_d] at hc
    have hidx : (3 : ℤ) - 2 = 1 := by omega
    have hd3 : (WOneHalfZero.d 3).toFinsupp (.d 3) = 1 := by simp [wOneHalfZero_d_toFinsupp]
    rw [hidx, hd3] at hc
    norm_num at hc
    have hc1 : (g (WOneHalfZero.d 1) (WOneHalfZero.d 0)).toFinsupp (.d 1) = lam := by
      linear_combination -(1 / 2 : ℂ) * hc
    rw [hsingle, hc1]
  have hb0 : b 0 = -lam * (1 / 2) := by
    have hcomm := hg.bracket_comm (WOneHalfZero.d 0) (WOneHalfZero.d 1)
      (WOneHalfZero.d 0) (WOneHalfZero.h 0)
    rw [hg00] at hcomm
    simp only [zero_lie, WOneHalfZero.bracket_d_d, sub_zero, Int.cast_one, one_smul, add_zero,
      zero_add, hdiag, hd10, WOneHalfZero.bracket_d_h, Int.cast_zero, zero_add, smul_lie,
      lie_smul, WOneHalfZero.bracket_h_d] at hcomm
    have hc := congrArg (fun u : WOneHalfZero ↦ u.toFinsupp (.h 1)) hcomm
    simp only [WOneHalfZero.zero_toFinsupp, WOneHalfZero.add_toFinsupp, WOneHalfZero.smul_toFinsupp,
      Finsupp.zero_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      wOneHalfZero_h_toFinsupp, Finsupp.single_eq_same, mul_one] at hc
    linear_combination -2 * hc
  intro n
  rw [hdiag n, hshift n, hb0, WOneHalfZero.bracket_d_h]
  simp only [zero_add, smul_smul]
  congr 1; ring

private lemma wOneHalfZero_eq_zero_of_d_zero_left
    {r : WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero}
    (hr : IsLieBiderivation ℂ WOneHalfZero r)
    (hr0 : ∀ w : WOneHalfZero, r (WOneHalfZero.d 0) w = 0) :
    ∀ x y : WOneHalfZero, r x y = 0 := by
  have hr_right0 : ∀ x : WOneHalfZero, r x (WOneHalfZero.d 0) = 0 := by
    intro x
    apply wOneHalfZero_comm_d_zero_image_eq_zero
    intro w
    have hcomm := hr.bracket_comm x (WOneHalfZero.d 0) w (WOneHalfZero.d 0)
    rw [hr0, hr0, zero_lie, zero_lie, add_zero, add_zero, WOneHalfZero.bracket_d_d,
      sub_self, Int.cast_zero, zero_smul, lie_zero] at hcomm
    exact hcomm.symm
  have hl_d0 : ∀ x y : WOneHalfZero,
      r ⁅WOneHalfZero.d 0, x⁆ y = ⁅WOneHalfZero.d 0, r x y⁆ := by
    intro x y; rw [hr.left_leibniz, hr0, zero_lie, zero_add]
  have hr_d0 : ∀ x y : WOneHalfZero,
      r x ⁅WOneHalfZero.d 0, y⁆ = ⁅WOneHalfZero.d 0, r x y⁆ := by
    intro x y; rw [hr.right_leibniz, hr_right0, zero_lie, zero_add]
  have heigen : ∀ (a b : ℂ) {z : WOneHalfZero},
      a ≠ b → -(a • z) = ⁅WOneHalfZero.d 0, z⁆ → -(b • z) = ⁅WOneHalfZero.d 0, z⁆ → z = 0 := by
    intro a b z hab ha hb
    have hdiff : (b - a) • z = 0 := by
      calc
        (b - a) • z = -(a • z) - -(b • z) := by rw [sub_smul]; abel
        _ = ⁅WOneHalfZero.d 0, z⁆ - ⁅WOneHalfZero.d 0, z⁆ := by rw [ha, hb]
        _ = 0 := sub_self _
    exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hab.symm)
  have hr_dd : ∀ m n : ℤ, r (WOneHalfZero.d m) (WOneHalfZero.d n) = 0 := by
    have hne : ∀ m n : ℤ, m ≠ n → r (WOneHalfZero.d m) (WOneHalfZero.d n) = 0 := by
      intro m n hmn
      have h1 := hl_d0 (WOneHalfZero.d m) (WOneHalfZero.d n)
      have h2 := hr_d0 (WOneHalfZero.d m) (WOneHalfZero.d n)
      simp only [WOneHalfZero.bracket_d_d, zero_sub, zero_add, Int.cast_neg, neg_smul, map_neg,
        map_smul, LinearMap.neg_apply, LinearMap.smul_apply] at h1 h2
      exact heigen (m : ℂ) (n : ℂ) (Int.cast_injective.ne hmn) h1 h2
    intro m n
    by_cases hmn : m = n
    · subst hmn
      by_cases hm1 : m = 1
      · subst hm1
        have h := hr.right_leibniz (WOneHalfZero.d 1) (WOneHalfZero.d 2) (WOneHalfZero.d (-1))
        simp only [WOneHalfZero.bracket_d_d, sub_neg_eq_add, map_smul, hne 1 2 (by omega),
          hne 1 (-1) (by omega), zero_lie, lie_zero, add_zero] at h
        have hi : (2 : ℤ) + -1 = 1 := by omega
        rw [hi] at h
        exact (smul_eq_zero.mp h).resolve_left (by norm_num)
      · by_cases hm2 : m = 2
        · subst hm2
          have h := hr.right_leibniz (WOneHalfZero.d 2) (WOneHalfZero.d 3) (WOneHalfZero.d (-1))
          simp only [WOneHalfZero.bracket_d_d, sub_neg_eq_add, map_smul, hne 2 3 (by omega),
            hne 2 (-1) (by omega), zero_lie, lie_zero, add_zero] at h
          have hi : (3 : ℤ) + -1 = 2 := by omega
          rw [hi] at h
          exact (smul_eq_zero.mp h).resolve_left (by norm_num)
        · have hne1 : m ≠ m - 1 := by omega
          have hne2 : m ≠ 1 := hm1
          have h := hr.right_leibniz (WOneHalfZero.d m) (WOneHalfZero.d (m - 1)) (WOneHalfZero.d 1)
          simp only [WOneHalfZero.bracket_d_d, map_smul, hne m (m - 1) hne1,
            hne m 1 hne2, zero_lie, lie_zero, add_zero] at h
          have hi : m - 1 + 1 = m := by omega
          rw [hi] at h
          exact (smul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr (by omega))
    · exact hne m n hmn
  have hr_dh : ∀ m n : ℤ, r (WOneHalfZero.d m) (WOneHalfZero.h n) = 0 := by
    intro m n
    have h1 := hl_d0 (WOneHalfZero.d m) (WOneHalfZero.h n)
    have h2 := hr_d0 (WOneHalfZero.d m) (WOneHalfZero.h n)
    simp only [WOneHalfZero.bracket_d_d, WOneHalfZero.bracket_d_h, zero_sub, zero_add,
      Int.cast_neg, neg_smul, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply] at h1 h2
    exact heigen (m : ℂ) ((n : ℂ) + 1 / 2) (half_int_ne_int n m).symm h1 h2
  have hr_hd : ∀ m n : ℤ, r (WOneHalfZero.h m) (WOneHalfZero.d n) = 0 := by
    intro m n
    have h1 := hl_d0 (WOneHalfZero.h m) (WOneHalfZero.d n)
    have h2 := hr_d0 (WOneHalfZero.h m) (WOneHalfZero.d n)
    simp only [WOneHalfZero.bracket_d_h, WOneHalfZero.bracket_d_d, zero_sub, zero_add,
      Int.cast_neg, neg_smul, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply] at h1 h2
    exact heigen ((m : ℂ) + 1 / 2) (n : ℂ) (half_int_ne_int m n) h1 h2
  have hr_hh : ∀ m n : ℤ, r (WOneHalfZero.h m) (WOneHalfZero.h n) = 0 := by
    have hne : ∀ m n : ℤ, m ≠ n → r (WOneHalfZero.h m) (WOneHalfZero.h n) = 0 := by
      intro m n hmn
      have h1 := hl_d0 (WOneHalfZero.h m) (WOneHalfZero.h n)
      have h2 := hr_d0 (WOneHalfZero.h m) (WOneHalfZero.h n)
      simp only [WOneHalfZero.bracket_d_h, zero_add, map_smul, LinearMap.smul_apply,
        neg_smul, map_neg, LinearMap.neg_apply] at h1 h2
      exact heigen ((m : ℂ) + 1 / 2) ((n : ℂ) + 1 / 2)
        (fun heq ↦ hmn (Int.cast_injective (add_right_cancel heq))) h1 h2
    intro m n
    by_cases hmn : m = n
    · subst hmn
      have h := hr.right_leibniz (WOneHalfZero.h m) (WOneHalfZero.d 1) (WOneHalfZero.h (m - 1))
      simp only [WOneHalfZero.bracket_d_h, map_smul, hr_hd, hne m (m - 1) (by omega),
        zero_lie, lie_zero, add_zero] at h
      have hi : 1 + (m - 1) = m := by omega
      rw [hi] at h
      exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (half_int_ne_zero (m - 1)))
    · exact hne m n hmn
  refine wOneHalfZero_bilin_eq_zero fun i j ↦ ?_
  cases i <;> cases j
  · exact hr_dd _ _
  · exact hr_dh _ _
  · exact hr_hd _ _
  · exact hr_hh _ _

/-- Complete classification of Lie biderivations on `\mathcal{W}(1/2, 0)`: a bilinear map `f` is a
Lie biderivation if and only if `f x y = lam • ⁅x, y⁆ + wOneHalfZeroUpsilon Ω x y` for some
`lam : ℂ` and finitely supported `Ω : ℤ →₀ ℂ`. -/
theorem isLieBiderivation_wOneHalfZero_iff
    (f : WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero) :
    IsLieBiderivation ℂ WOneHalfZero f ↔
      ∃ (lam : ℂ) (Ω : ℤ →₀ ℂ), ∀ x y : WOneHalfZero,
        f x y = lam • ⁅x, y⁆ + wOneHalfZeroUpsilon Ω x y := by
  constructor
  · intro hf
    let y0 := f (WOneHalfZero.d 0) (WOneHalfZero.d 0)
    let S : Finset ℤ := y0.toFinsupp.support.biUnion fun b ↦
      match b with
      | .d _ => ∅
      | .h k => {k}
    let Ω : ℤ →₀ ℂ := Finsupp.onFinset S
      (fun k ↦ y0.toFinsupp (.h k) / ((k : ℂ) + 1 / 2))
      (fun k hk ↦ by
        have hne : y0.toFinsupp (.h k) ≠ 0 := fun h0 ↦ hk (by simp [h0])
        exact Finset.mem_biUnion.mpr ⟨.h k, Finsupp.mem_support_iff.mpr hne, by simp⟩)
    let g : WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero := f - wOneHalfZeroUpsilon Ω
    have hg : IsLieBiderivation ℂ WOneHalfZero g :=
      (biderivationSubmodule ℂ WOneHalfZero).sub_mem hf (isLieBiderivation_wOneHalfZeroUpsilon Ω)
    have hgh : ∀ k : ℤ, (g (WOneHalfZero.d 0) (WOneHalfZero.d 0)).toFinsupp (.h k) = 0 := by
      intro k
      change (y0 - wOneHalfZeroUpsilon Ω (WOneHalfZero.d 0) (WOneHalfZero.d 0)).toFinsupp (.h k) = 0
      rw [WOneHalfZero.sub_toFinsupp, Finsupp.sub_apply, wOneHalfZeroUpsilon_d_d,
        toFinsupp_finsuppSum]
      have hterm : ∀ r : ℤ,
          ((Ω r * ((r : ℂ) + 1 / 2)) • WOneHalfZero.h (0 + 0 + r)).toFinsupp (.h k) =
            if r = k then y0.toFinsupp (.h k) else 0 := by
        intro r
        rw [WOneHalfZero.smul_toFinsupp, Finsupp.smul_apply, smul_eq_mul]
        split_ifs with hrk
        · subst hrk
          have hidx : (0 : ℤ) + 0 + r = r := by omega
          rw [hidx]
          simp only [wOneHalfZero_h_toFinsupp, Finsupp.single_eq_same, mul_one]
          rw [Finsupp.onFinset_apply, div_mul_cancel₀ _ (half_int_ne_zero r)]
        · have hne : WOneHalfZeroBasis.h (0 + 0 + r) ≠ .h k := fun h ↦
            hrk (by have := WOneHalfZeroBasis.h.inj h; omega)
          simp only [wOneHalfZero_h_toFinsupp]
          rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
      simp only [Finsupp.sum, hterm, Finset.sum_ite_eq', Finsupp.mem_support_iff]
      split_ifs with hs
      · exact sub_self _
      · have h0 : Ω k = 0 := not_not.mp hs
        rw [Finsupp.onFinset_apply] at h0
        have hyk : y0.toFinsupp (.h k) = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right (half_int_ne_zero k)
        simp [hyk]
    have hg00 : g (WOneHalfZero.d 0) (WOneHalfZero.d 0) = 0 :=
      wOneHalfZero_d_zero_d_zero_eq_zero hg hgh
    rcases wOneHalfZero_d_zero_d_eq_smul hg hg00 with ⟨lam, hd⟩
    have hh := wOneHalfZero_d_zero_h_eq_smul hg hg00 hd
    have h0w : ∀ w : WOneHalfZero, g (WOneHalfZero.d 0) w = lam • ⁅WOneHalfZero.d 0, w⁆ := by
      intro w
      rw [wOneHalfZero_eq_sum_basis w, Finsupp.sum, map_sum, wOneHalfZero_bracket_sum_right,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, lie_smul, smul_comm]
      cases b with
      | d m => rw [wOneHalfZeroBasis_d, hd]
      | h n => rw [wOneHalfZeroBasis_h, hh]
    let r : WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero :=
      g - lam • LieAlgebra.lieBracket ℂ WOneHalfZero
    have hinner : IsLieBiderivation ℂ WOneHalfZero (lam • LieAlgebra.lieBracket ℂ WOneHalfZero) :=
      IsInnerLieBiderivation.isLieBiderivation ⟨lam, fun _ _ ↦ rfl⟩
    have hr : IsLieBiderivation ℂ WOneHalfZero r :=
      (biderivationSubmodule ℂ WOneHalfZero).sub_mem hg hinner
    have hr0 : ∀ w : WOneHalfZero, r (WOneHalfZero.d 0) w = 0 := by
      intro w
      change g (WOneHalfZero.d 0) w - lam • ⁅WOneHalfZero.d 0, w⁆ = 0
      rw [h0w w, sub_self]
    have hr_zero := wOneHalfZero_eq_zero_of_d_zero_left hr hr0
    refine ⟨lam, Ω, fun x y ↦ ?_⟩
    have hxy := hr_zero x y
    change f x y - wOneHalfZeroUpsilon Ω x y - lam • ⁅x, y⁆ = 0 at hxy
    rw [sub_eq_zero, sub_eq_iff_eq_add] at hxy
    rw [hxy, add_comm]
  · rintro ⟨lam, Ω, hf⟩
    have heq : f = lam • LieAlgebra.lieBracket ℂ WOneHalfZero + wOneHalfZeroUpsilon Ω :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hf x y
    rw [heq]
    exact (biderivationSubmodule ℂ WOneHalfZero).add_mem
      (IsInnerLieBiderivation.isLieBiderivation ⟨lam, fun _ _ ↦ rfl⟩)
      (isLieBiderivation_wOneHalfZeroUpsilon Ω)

/-! ### 4. Symmetric Biderivations `\Upsilon_{\Omega}` on `\widetilde{\mathfrak{D}}` -/

/-- Symmetric central-type bilinear map `\Upsilon_{\Omega}` on the centreless mirror
Heisenberg–Virasoro algebra `\widetilde{\mathfrak{D}}`, obtained by transporting
`wOneHalfZeroUpsilon Ω` along `centerlessMHVEquivWOneHalfZero`. -/
def centerlessMHVUpsilon (Ω : ℤ →₀ ℂ) :
    CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ centerlessMHVEquivWOneHalfZero.symm
      (wOneHalfZeroUpsilon Ω (centerlessMHVEquivWOneHalfZero x)
        (centerlessMHVEquivWOneHalfZero y)))
    (fun x₁ x₂ y ↦ by simp [map_add])
    (fun r x y ↦ by simp [map_smul])
    (fun x y₁ y₂ ↦ by simp [map_add])
    (fun r x y ↦ by simp [map_smul])

theorem centerlessMHVUpsilon_apply (Ω : ℤ →₀ ℂ) (x y : CenterlessMHV) :
    centerlessMHVUpsilon Ω x y =
      centerlessMHVEquivWOneHalfZero.symm
        (wOneHalfZeroUpsilon Ω (centerlessMHVEquivWOneHalfZero x)
          (centerlessMHVEquivWOneHalfZero y)) :=
  rfl

@[simp]
theorem centerlessMHVUpsilon_d_d (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    centerlessMHVUpsilon Ω (CenterlessMHV.d m) (CenterlessMHV.d n) =
      Ω.sum fun k c ↦ (c * ((k : ℂ) + 1 / 2)) • CenterlessMHV.h (m + n + k) := by
  rw [centerlessMHVUpsilon_apply]
  change WOneHalfZero.centerlessLinearEquiv.symm
      (wOneHalfZeroUpsilon Ω (WOneHalfZero.centerlessLinearEquiv (CenterlessMHV.d m))
        (WOneHalfZero.centerlessLinearEquiv (CenterlessMHV.d n))) = _
  rw [WOneHalfZero.centerlessLinearEquiv_d, WOneHalfZero.centerlessLinearEquiv_d,
    wOneHalfZeroUpsilon_d_d, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, ← WOneHalfZero.centerlessLinearEquiv_h, LinearEquiv.symm_apply_apply]

@[simp]
theorem centerlessMHVUpsilon_d_h (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    centerlessMHVUpsilon Ω (CenterlessMHV.d m) (CenterlessMHV.h n) = 0 := by
  rw [centerlessMHVUpsilon_apply]
  change WOneHalfZero.centerlessLinearEquiv.symm
      (wOneHalfZeroUpsilon Ω (WOneHalfZero.centerlessLinearEquiv (CenterlessMHV.d m))
        (WOneHalfZero.centerlessLinearEquiv (CenterlessMHV.h n))) = 0
  simp

@[simp]
theorem centerlessMHVUpsilon_h_d (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    centerlessMHVUpsilon Ω (CenterlessMHV.h m) (CenterlessMHV.d n) = 0 := by
  rw [centerlessMHVUpsilon_apply]
  change WOneHalfZero.centerlessLinearEquiv.symm
      (wOneHalfZeroUpsilon Ω (WOneHalfZero.centerlessLinearEquiv (CenterlessMHV.h m))
        (WOneHalfZero.centerlessLinearEquiv (CenterlessMHV.d n))) = 0
  simp

@[simp]
theorem centerlessMHVUpsilon_h_h (Ω : ℤ →₀ ℂ) (m n : ℤ) :
    centerlessMHVUpsilon Ω (CenterlessMHV.h m) (CenterlessMHV.h n) = 0 := by
  rw [centerlessMHVUpsilon_apply]
  change WOneHalfZero.centerlessLinearEquiv.symm
      (wOneHalfZeroUpsilon Ω (WOneHalfZero.centerlessLinearEquiv (CenterlessMHV.h m))
        (WOneHalfZero.centerlessLinearEquiv (CenterlessMHV.h n))) = 0
  simp

/-- Symmetry `\Upsilon_{\Omega}(x, y) = \Upsilon_{\Omega}(y, x)` on `\widetilde{\mathfrak{D}}`. -/
theorem centerlessMHVUpsilon_symm (Ω : ℤ →₀ ℂ) (x y : CenterlessMHV) :
    centerlessMHVUpsilon Ω x y = centerlessMHVUpsilon Ω y x := by
  rw [centerlessMHVUpsilon_apply, centerlessMHVUpsilon_apply, wOneHalfZeroUpsilon_symm]

/-- For every finitely supported `Ω : ℤ →₀ ℂ`, `centerlessMHVUpsilon Ω` is a Lie biderivation of
`\widetilde{\mathfrak{D}}`. -/
theorem isLieBiderivation_centerlessMHVUpsilon (Ω : ℤ →₀ ℂ) :
    IsLieBiderivation ℂ CenterlessMHV (centerlessMHVUpsilon Ω) := by
  have hups := isLieBiderivation_wOneHalfZeroUpsilon Ω
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [centerlessMHVUpsilon_apply, LieEquiv.map_lie, hups.left_leibniz, map_add,
      LieEquiv.symm_apply_apply]
  · simp only [centerlessMHVUpsilon_apply, LieEquiv.map_lie, hups.right_leibniz, map_add,
      LieEquiv.symm_apply_apply]

private def conjToWOneHalfZero
    (f : CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV) :
    WOneHalfZero →ₗ[ℂ] WOneHalfZero →ₗ[ℂ] WOneHalfZero :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ centerlessMHVEquivWOneHalfZero
      (f (centerlessMHVEquivWOneHalfZero.symm x) (centerlessMHVEquivWOneHalfZero.symm y)))
    (fun x₁ x₂ y ↦ by simp [map_add])
    (fun r x y ↦ by simp [map_smul])
    (fun x y₁ y₂ ↦ by simp [map_add])
    (fun r x y ↦ by simp [map_smul])

private lemma isLieBiderivation_conjToWOneHalfZero
    {f : CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV}
    (hf : IsLieBiderivation ℂ CenterlessMHV f) :
    IsLieBiderivation ℂ WOneHalfZero (conjToWOneHalfZero f) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [conjToWOneHalfZero, LinearMap.mk₂_apply, LieEquiv.map_lie, hf.left_leibniz, map_add,
      LieEquiv.apply_symm_apply]
  · simp only [conjToWOneHalfZero, LinearMap.mk₂_apply, LieEquiv.map_lie, hf.right_leibniz, map_add,
      LieEquiv.apply_symm_apply]

/-- Complete classification of Lie biderivations on `\widetilde{\mathfrak{D}}`: a bilinear map `f`
is a Lie biderivation if and only if `f x y = lam • ⁅x, y⁆ + centerlessMHVUpsilon Ω x y` for some
`lam : ℂ` and finitely supported `Ω : ℤ →₀ ℂ`. -/
theorem isLieBiderivation_centerlessMHV_iff
    (f : CenterlessMHV →ₗ[ℂ] CenterlessMHV →ₗ[ℂ] CenterlessMHV) :
    IsLieBiderivation ℂ CenterlessMHV f ↔
      ∃ (lam : ℂ) (Ω : ℤ →₀ ℂ), ∀ x y : CenterlessMHV,
        f x y = lam • ⁅x, y⁆ + centerlessMHVUpsilon Ω x y := by
  constructor
  · intro hf
    rcases (isLieBiderivation_wOneHalfZero_iff (conjToWOneHalfZero f)).mp
      (isLieBiderivation_conjToWOneHalfZero hf) with ⟨lam, Ω, hconj⟩
    refine ⟨lam, Ω, fun x y ↦ ?_⟩
    have h := congrArg centerlessMHVEquivWOneHalfZero.symm
      (hconj (centerlessMHVEquivWOneHalfZero x) (centerlessMHVEquivWOneHalfZero y))
    simp only [conjToWOneHalfZero, LinearMap.mk₂_apply, LieEquiv.symm_apply_apply, map_add,
      map_smul, ← LieEquiv.map_lie] at h
    exact h
  · rintro ⟨lam, Ω, hf⟩
    have heq : f = lam • LieAlgebra.lieBracket ℂ CenterlessMHV + centerlessMHVUpsilon Ω :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hf x y
    rw [heq]
    exact (biderivationSubmodule ℂ CenterlessMHV).add_mem
      (IsInnerLieBiderivation.isLieBiderivation ⟨lam, fun _ _ ↦ rfl⟩)
      (isLieBiderivation_centerlessMHVUpsilon Ω)

end Papers.arxiv_2405_07014
