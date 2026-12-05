module

public import Papers.arxiv_2405_11108.Preliminaries
public import Papers.arxiv_2405_11108.WittGroupDefs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# $\frac{1}{2}$-Derivations and Transposed Poisson Structures on $W_n(G)$ and $W_{f_0}(G, F)$

Classifies all $\frac{1}{2}$-derivations and transposed Poisson structures on the generalized
not-finitely graded Witt-type Lie algebras `WittAlgebra G F f₀` (`W_{f₀}(G, F)`) and
`WittGroup G n` (`W_n(G)`) over `ℂ` for every nontrivial additive subgroup `G : AddSubgroup ℂ`,
every additive submonoid `F : AddSubmonoid ℂ`, and every `f₀ : F` (in particular, every `n : ℤ`).

## Main declarations

- `Papers.arxiv_2405_11108.halfDeriv_wittAlgebra`, `halfDeriv_wittAlgebra_L`: complete
  classification of `1/2`-derivations on `WittAlgebra G F f₀` (`φ x = ⟨x.val * (φ (L 0 0)).val⟩`).
- `Papers.arxiv_2405_11108.homogeneous_halfDeriv_wittAlgebra`,
  `homogeneous_halfDeriv_wittAlgebra_L`: homogeneous `1/2`-derivation classification on
  `WittAlgebra G F f₀`.
- `Papers.arxiv_2405_11108.halfDeriv_wittGroup`: explicit `Finsupp`-sum description of every
  `1/2`-derivation on `WittGroup G n` (`n : ℤ`).
- `Papers.arxiv_2405_11108.intSubmonoidEquiv`,
  `Papers.arxiv_2405_11108.WittGroup.mutationMul`: additive equivalence `ℤ ≃+ intSubmonoid`
  and associative algebra mutations on `WittGroup G n`.
- `Papers.arxiv_2405_11108.exists_mutation_of_isTransposedPoissonAlgebra_wittAlgebra`,
  `isTransposedPoissonAlgebra_mutationMul_wittAlgebra`: classification of transposed Poisson
  structures on `WittAlgebra G F f₀` and proof that none are Poisson algebras.
- `Papers.arxiv_2405_11108.exists_mutation_of_isTransposedPoissonAlgebra_wittGroup`,
  `isTransposedPoissonAlgebra_mutationMul_wittGroup`: specialization to `WittGroup G n`.

## Source correspondence

From `main.tex` (`\section{... W_n(G)}`,
`arXiv:2405.11108`):
- `\label{main5}` (`main.tex:888-893`): `halfDeriv_wittGroup`, `halfDeriv_wittAlgebra`.
- `\label{tpwn}` (`main.tex:987-989`):
  `exists_mutation_of_isTransposedPoissonAlgebra_wittGroup`,
  `isTransposedPoissonAlgebra_mutationMul_wittGroup`.
- `\label{ab1}` (`main.tex:1031-1046`): `halfDeriv_wittAlgebra`,
  `exists_mutation_of_isTransposedPoissonAlgebra_wittAlgebra`,
  `isTransposedPoissonAlgebra_mutationMul_wittAlgebra`.

## Formalization Notes

None in the statements of `\label{main5}`, and `\label{ab1}`. Note that
`main.tex:905-906` invokes `\label{l01}` without finite generation; our proof works directly in
`AddMonoidAlgebra ℂ (G × F)` for every nontrivial `G : AddSubgroup ℂ` and every
`F : AddSubmonoid ℂ`, avoiding both finite-generation assumptions and case splits on `n = 0`.
-/

public section

namespace Papers.arxiv_2405_11108

section HalfDerivWittAlgebra

private lemma exists_ne_zero_of_ne_bot {G : AddSubgroup ℂ} (hG : G ≠ ⊥) :
    ∃ α : G, α ≠ 0 := by
  by_contra h
  push Not at h
  apply hG
  ext x
  simp only [AddSubgroup.mem_bot]
  exact ⟨fun hx ↦ congrArg Subtype.val (h ⟨x, hx⟩), fun hx ↦ hx ▸ G.zero_mem⟩

private lemma coe_ne_zero_of_ne_zero {G : AddSubgroup ℂ} {α : G} (hα : α ≠ 0) :
    (α : ℂ) ≠ 0 :=
  mt ZeroMemClass.coe_eq_zero.mp hα

private lemma single_zero_zero_eq_one {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} :
    (AddMonoidAlgebra.single ((0 : G), (0 : F)) (1 : ℂ) : AddMonoidAlgebra ℂ (G × F)) = 1 :=
  (AddMonoidAlgebra.one_def).symm

private lemma single_neg_zero_mul_single {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ}
    (α : G) (f : F) :
    AddMonoidAlgebra.single (-α, (0 : F)) (1 : ℂ) * AddMonoidAlgebra.single (α, f) (1 : ℂ) =
      AddMonoidAlgebra.single (0, f) (1 : ℂ) := by
  rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, neg_add_cancel, zero_add, mul_one]

private lemma single_zero_mul_single_neg {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ}
    (α : G) :
    AddMonoidAlgebra.single (α, (0 : F)) (1 : ℂ) * AddMonoidAlgebra.single (-α, (0 : F)) (1 : ℂ) =
      1 := by
  rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_neg_cancel, zero_add, mul_one,
    single_zero_zero_eq_one]

private lemma single_neg_zero_mul_single_zero {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ}
    (α : G) :
    AddMonoidAlgebra.single (-α, (0 : F)) (1 : ℂ) * AddMonoidAlgebra.single (α, (0 : F)) (1 : ℂ) =
      1 := by
  rw [single_neg_zero_mul_single, single_zero_zero_eq_one]

private lemma single_triple_f_mul {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ}
    (α β : G) (h : F) (v : AddMonoidAlgebra ℂ (G × F)) :
    AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
        (AddMonoidAlgebra.single (α, h) 1 * (AddMonoidAlgebra.single (β, (0 : F)) 1 * v)) =
      AddMonoidAlgebra.single ((0 : G), h) 1 * v := by
  calc AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
        (AddMonoidAlgebra.single (α, h) 1 * (AddMonoidAlgebra.single (β, (0 : F)) 1 * v))
      = (AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
          (AddMonoidAlgebra.single (α, h) 1 *
            AddMonoidAlgebra.single (β, (0 : F)) 1)) * v := by ring
    _ = (AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
          AddMonoidAlgebra.single (α + β, h) 1) * v := by
        rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, mul_one]
    _ = AddMonoidAlgebra.single ((0 : G), h) 1 * v := by rw [single_neg_zero_mul_single]

private lemma single_triple_zero_mul {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ}
    (α β : G) (v : AddMonoidAlgebra ℂ (G × F)) :
    AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
        (AddMonoidAlgebra.single (β, (0 : F)) 1 *
          (AddMonoidAlgebra.single (α, (0 : F)) 1 * v)) = v := by
  rw [mul_left_comm (AddMonoidAlgebra.single (β, (0 : F)) 1),
    single_triple_f_mul α β 0 v, single_zero_zero_eq_one, one_mul]

private lemma wittDeriv_single_zero {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (g : G) :
    wittDeriv G F f₀ (AddMonoidAlgebra.single (g, (0 : F)) 1) =
      (g : ℂ) • AddMonoidAlgebra.single (g, (0 : F)) 1 := by
  rw [wittDeriv_single, AddSubmonoid.coe_zero, zero_smul, add_zero]

private lemma wittDeriv_single_zero_mul {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (g : G) (u : AddMonoidAlgebra ℂ (G × F)) :
    wittDeriv G F f₀ (AddMonoidAlgebra.single (g, (0 : F)) 1 * u) =
      (g : ℂ) • (AddMonoidAlgebra.single (g, (0 : F)) 1 * u) +
        AddMonoidAlgebra.single (g, (0 : F)) 1 * wittDeriv G F f₀ u := by
  have hD := (LinearMap.isMulDerivation_iff).mp (isMulDerivation_wittDeriv G F f₀)
  rw [hD, wittDeriv_single_zero, mul_smul_comm, mul_comm u _, add_comm]

private lemma lie_L_zero_right {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (α β : G) (f : F) :
    ⁅WittAlgebra.L G F f₀ α f, WittAlgebra.L G F f₀ β 0⁆ =
      ((β : ℂ) - α) • WittAlgebra.L G F f₀ (α + β) f -
        (f : ℂ) • WittAlgebra.L G F f₀ (α + β) (f + f₀) := by
  rw [WittAlgebra.lie_L, AddSubmonoid.coe_zero, zero_sub, neg_smul, add_zero]
  exact (sub_eq_add_neg _ _).symm

private lemma lie_L_zero_left {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (α : G) (f : F) :
    ⁅WittAlgebra.L G F f₀ α 0, WittAlgebra.L G F f₀ 0 f⁆ =
      -(α : ℂ) • WittAlgebra.L G F f₀ α f +
        (f : ℂ) • WittAlgebra.L G F f₀ α (f + f₀) := by
  rw [WittAlgebra.lie_L, AddSubgroup.coe_zero, AddSubmonoid.coe_zero, zero_sub, add_zero,
    zero_add, sub_zero, neg_smul]

private noncomputable def shiftVal {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀) (g : G) (f : F) :
    AddMonoidAlgebra ℂ (G × F) :=
  AddMonoidAlgebra.single (-g, (0 : F)) 1 * (φ (WittAlgebra.L G F f₀ g f)).val

private lemma single_mul_shiftVal {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀) (g : G) (f : F) :
    AddMonoidAlgebra.single (g, (0 : F)) 1 * shiftVal φ g f =
      (φ (WittAlgebra.L G F f₀ g f)).val := by
  rw [shiftVal, ← mul_assoc, single_zero_mul_single_neg, one_mul]

private lemma shiftVal_zero {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀) (f : F) :
    shiftVal φ 0 f = (φ (WittAlgebra.L G F f₀ 0 f)).val := by
  rw [shiftVal, neg_zero, single_zero_zero_eq_one, one_mul]

private lemma shift_lie_right_zero {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (α β : G) (u : AddMonoidAlgebra ℂ (G × F)) :
    AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
        ⁅(⟨AddMonoidAlgebra.single (α, (0 : F)) 1 * u⟩ : WittAlgebra G F f₀),
          WittAlgebra.L G F f₀ β 0⁆.val =
      ((β : ℂ) - α) • u - wittDeriv G F f₀ u := by
  rw [WittAlgebra.lie_val, LinearMap.wronskianBracket_apply, WittAlgebra.L_val,
    wittDeriv_single_zero, wittDeriv_single_zero_mul, mul_sub, mul_smul_comm, mul_smul_comm,
    mul_add, mul_add, mul_smul_comm, mul_smul_comm]
  have ha1 : AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
      ((AddMonoidAlgebra.single (α, (0 : F)) 1 * u) *
        AddMonoidAlgebra.single (β, (0 : F)) 1) = u := by
    rw [mul_comm (AddMonoidAlgebra.single (α, (0 : F)) 1 * u),
      ← mul_assoc (AddMonoidAlgebra.single (β, (0 : F)) 1),
      mul_comm (AddMonoidAlgebra.single (β, (0 : F)) 1), mul_assoc,
      add_comm α β, single_triple_zero_mul]
  rw [ha1, single_triple_zero_mul, single_triple_zero_mul, sub_smul]
  abel

private lemma shift_lie_left_zero {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (α β : G) (v : AddMonoidAlgebra ℂ (G × F)) :
    AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
        ⁅WittAlgebra.L G F f₀ α 0,
          (⟨AddMonoidAlgebra.single (β, (0 : F)) 1 * v⟩ : WittAlgebra G F f₀)⁆.val =
      ((β : ℂ) - α) • v + wittDeriv G F f₀ v := by
  rw [← lie_skew, WittAlgebra.neg_val, mul_neg, add_comm α β, shift_lie_right_zero,
    ← neg_sub (β : ℂ) (α : ℂ), neg_smul, neg_sub]
  abel

private lemma halfDeriv_shiftVal_zero_rel {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    {φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀} (hφ : IsHalfDerivation φ)
    (α β : G) :
    ((2 : ℂ) * ((β : ℂ) - α)) • shiftVal φ (α + β) 0 =
      ((β : ℂ) - α) • (shiftVal φ α 0 + shiftVal φ β 0) -
        wittDeriv G F f₀ (shiftVal φ α 0) + wittDeriv G F f₀ (shiftVal φ β 0) := by
  have h2 := (isHalfDerivation_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hφ
      (WittAlgebra.L G F f₀ α 0) (WittAlgebra.L G F f₀ β 0)
  have hval := congrArg (fun x : WittAlgebra G F f₀ ↦
      AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 * x.val) h2
  have hbr : ⁅WittAlgebra.L G F f₀ α 0, WittAlgebra.L G F f₀ β 0⁆ =
      ((β : ℂ) - α) • WittAlgebra.L G F f₀ (α + β) 0 := by
    rw [lie_L_zero_right, AddSubmonoid.coe_zero, zero_smul, sub_zero]
  have hLHS : AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
      ((2 : ℂ) • φ ⁅WittAlgebra.L G F f₀ α 0, WittAlgebra.L G F f₀ β 0⁆).val =
      ((2 : ℂ) * ((β : ℂ) - α)) • shiftVal φ (α + β) 0 := by
    rw [hbr, map_smul, WittAlgebra.smul_val, WittAlgebra.smul_val, smul_smul, mul_smul_comm]
    rfl
  have hA : ∀ g : G, φ (WittAlgebra.L G F f₀ g 0) =
      ⟨AddMonoidAlgebra.single (g, (0 : F)) 1 * shiftVal φ g 0⟩ := fun g ↦
    WittAlgebra.ext (single_mul_shiftVal φ g 0).symm
  rw [WittAlgebra.add_val, mul_add] at hval
  conv_rhs at hval =>
    rw [hA α, hA β, shift_lie_right_zero, shift_lie_left_zero]
  rw [← hLHS, hval, smul_add]
  abel

private lemma halfDeriv_L_zero_eq {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    {φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀} (hφ : IsHalfDerivation φ)
    (α : G) :
    (φ (WittAlgebra.L G F f₀ α 0)).val =
      AddMonoidAlgebra.single (α, (0 : F)) 1 * (φ (WittAlgebra.L G F f₀ 0 0)).val := by
  by_cases hα : α = 0
  · subst hα; rw [single_zero_zero_eq_one, one_mul]
  let w : AddMonoidAlgebra ℂ (G × F) := (φ (WittAlgebra.L G F f₀ 0 0)).val
  have hk1 : ∀ g : G, wittDeriv G F f₀ (shiftVal φ g 0) - wittDeriv G F f₀ w =
      (g : ℂ) • (shiftVal φ g 0 - w) := by
    intro g
    have hr := halfDeriv_shiftVal_zero_rel hφ g 0
    rw [add_zero, AddSubgroup.coe_zero, zero_sub, shiftVal_zero] at hr
    change ((2 : ℂ) * -(g : ℂ)) • shiftVal φ g 0 =
      -(g : ℂ) • (shiftVal φ g 0 + w) - wittDeriv G F f₀ (shiftVal φ g 0) +
        wittDeriv G F f₀ w at hr
    apply sub_eq_zero.mp
    rw [← sub_eq_zero] at hr
    have h2g : ((2 : ℂ) * -(g : ℂ)) • shiftVal φ g 0 =
        -((g : ℂ) • shiftVal φ g 0 + (g : ℂ) • shiftVal φ g 0) := by
      rw [mul_neg, neg_smul, show ((2 : ℂ) * (g : ℂ)) • shiftVal φ g 0 =
        (g : ℂ) • shiftVal φ g 0 + (g : ℂ) • shiftVal φ g 0 by rw [← add_smul, ← two_mul]]
    simp only [h2g, smul_add, neg_smul] at hr
    rw [smul_sub]
    calc (wittDeriv G F f₀ (shiftVal φ g 0) - wittDeriv G F f₀ w) -
          ((g : ℂ) • shiftVal φ g 0 - (g : ℂ) • w)
        = (-((g : ℂ) • shiftVal φ g 0 + (g : ℂ) • shiftVal φ g 0) -
            (-((g : ℂ) • shiftVal φ g 0) + -((g : ℂ) • w) -
              wittDeriv G F f₀ (shiftVal φ g 0) + wittDeriv G F f₀ w)) := by abel
      _ = 0 := hr
  have hk3 : wittDeriv G F f₀ (shiftVal φ (-α) 0) - wittDeriv G F f₀ w =
      -(α : ℂ) • (shiftVal φ (-α) 0 - w) := by
    simpa only [AddSubgroup.coe_neg, neg_smul] using hk1 (-α)
  have hk2 := halfDeriv_shiftVal_zero_rel hφ α (-α)
  rw [add_neg_cancel, shiftVal_zero, AddSubgroup.coe_neg] at hk2
  have hdiff : wittDeriv G F f₀ (shiftVal φ (-α) 0) - wittDeriv G F f₀ (shiftVal φ α 0) =
      -(α : ℂ) • (shiftVal φ (-α) 0 - w) - (α : ℂ) • (shiftVal φ α 0 - w) := by
    rw [← hk3, ← hk1 α]; abel
  have hk2' : ((2 : ℂ) * (-(α : ℂ) - α)) • w =
      (-(α : ℂ) - α) • (shiftVal φ α 0 + shiftVal φ (-α) 0) +
        (-(α : ℂ) • (shiftVal φ (-α) 0 - w) - (α : ℂ) • (shiftVal φ α 0 - w)) := by
    rw [← hdiff]; change _ = _ at hk2; rw [hk2]; abel
  have hsum_zero : ((3 : ℂ) * (α : ℂ)) • (shiftVal φ α 0 + shiftVal φ (-α) 0 - (2 : ℂ) • w) =
      0 := by
    have heq0 : (-(α : ℂ) - α) • (shiftVal φ α 0 + shiftVal φ (-α) 0) +
        (-(α : ℂ) • (shiftVal φ (-α) 0 - w) - (α : ℂ) • (shiftVal φ α 0 - w)) -
        ((2 : ℂ) * (-(α : ℂ) - α)) • w = 0 := by rw [← hk2', sub_self]
    have hlin : -(((-(α : ℂ) - α) • (shiftVal φ α 0 + shiftVal φ (-α) 0) +
          (-(α : ℂ) • (shiftVal φ (-α) 0 - w) - (α : ℂ) • (shiftVal φ α 0 - w))) -
          ((2 : ℂ) * (-(α : ℂ) - α)) • w) =
        ((3 : ℂ) * (α : ℂ)) • (shiftVal φ α 0 + shiftVal φ (-α) 0 - (2 : ℂ) • w) := by
      rw [show -(α : ℂ) - α = (α : ℂ) * (-2 : ℂ) by ring,
        show (2 : ℂ) * ((α : ℂ) * (-2 : ℂ)) = (α : ℂ) * (-4 : ℂ) by ring,
        show (3 : ℂ) * (α : ℂ) = (α : ℂ) * (3 : ℂ) by ring]
      simp only [neg_smul, mul_smul (α : ℂ), ← smul_neg, ← smul_sub, ← smul_add]
      congr 1
      have h2u : ∀ m : AddMonoidAlgebra ℂ (G × F), (2 : ℂ) • m = m + m := fun m ↦ by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      have h4w : (4 : ℂ) • w = (w + w) + (w + w) := by
        rw [show (4 : ℂ) = 2 + 2 by norm_num, add_smul, h2u]
      have h3m : ∀ m : AddMonoidAlgebra ℂ (G × F), (3 : ℂ) • m = m + (m + m) := fun m ↦ by
        rw [show (3 : ℂ) = 1 + 2 by norm_num, add_smul, one_smul, h2u]
      rw [smul_neg, smul_neg, h2u, h2u w, h4w, h3m]
      abel
    rw [← hlin, heq0, neg_zero]
  have hαc : (α : ℂ) ≠ 0 := coe_ne_zero_of_ne_zero hα
  have hsum_eq : shiftVal φ α 0 + shiftVal φ (-α) 0 = (2 : ℂ) • w :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsum_zero).resolve_left (mul_ne_zero (by norm_num) hαc))
  have hDsum : wittDeriv G F f₀ (shiftVal φ α 0) + wittDeriv G F f₀ (shiftVal φ (-α) 0) =
      (2 : ℂ) • wittDeriv G F f₀ w := by
    rw [← map_add, hsum_eq, map_smul]
  have hadd := congrArg₂ (· + ·) (hk1 α) hk3
  have hLHS0 : (wittDeriv G F f₀ (shiftVal φ α 0) - wittDeriv G F f₀ w) +
      (wittDeriv G F f₀ (shiftVal φ (-α) 0) - wittDeriv G F f₀ w) = 0 := by
    calc (wittDeriv G F f₀ (shiftVal φ α 0) - wittDeriv G F f₀ w) +
          (wittDeriv G F f₀ (shiftVal φ (-α) 0) - wittDeriv G F f₀ w)
        = (wittDeriv G F f₀ (shiftVal φ α 0) + wittDeriv G F f₀ (shiftVal φ (-α) 0)) -
            (2 : ℂ) • wittDeriv G F f₀ w := by rw [two_smul]; abel
      _ = 0 := by rw [hDsum, sub_self]
  rw [hLHS0, smul_sub, smul_sub] at hadd
  simp only [neg_smul] at hadd
  have heq : shiftVal φ α 0 = shiftVal φ (-α) 0 :=
    sub_eq_zero.mp ((smul_eq_zero.mp (by rw [smul_sub, hadd]; abel :
      (α : ℂ) • (shiftVal φ α 0 - shiftVal φ (-α) 0) = 0)).resolve_left hαc)
  have h2B : (2 : ℂ) • shiftVal φ α 0 = (2 : ℂ) • w := by
    calc (2 : ℂ) • shiftVal φ α 0 = shiftVal φ α 0 + shiftVal φ (-α) 0 := by
          rw [← heq, two_smul]
      _ = (2 : ℂ) • w := hsum_eq
  have hBw : shiftVal φ α 0 = w :=
    sub_eq_zero.mp ((smul_eq_zero.mp (show (2 : ℂ) • (shiftVal φ α 0 - w) = 0 by
      rw [smul_sub, h2B, sub_self])).resolve_left (by norm_num))
  rw [← single_mul_shiftVal φ α 0, hBw]

private lemma halfDeriv_shiftVal_rel {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    {φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀} (hφ : IsHalfDerivation φ)
    (α β : G) (f : F) :
    ((2 : ℂ) * ((β : ℂ) - α)) • shiftVal φ (α + β) f -
        ((2 : ℂ) * (f : ℂ)) • shiftVal φ (α + β) (f + f₀) =
      ((β : ℂ) - α) • shiftVal φ α f - wittDeriv G F f₀ (shiftVal φ α f) +
        ((β : ℂ) - α) • (AddMonoidAlgebra.single ((0 : G), f) 1 *
          (φ (WittAlgebra.L G F f₀ 0 0)).val) +
        AddMonoidAlgebra.single ((0 : G), f) 1 *
          wittDeriv G F f₀ (φ (WittAlgebra.L G F f₀ 0 0)).val -
        (f : ℂ) • (AddMonoidAlgebra.single ((0 : G), f + f₀) 1 *
          (φ (WittAlgebra.L G F f₀ 0 0)).val) := by
  let w : AddMonoidAlgebra ℂ (G × F) := (φ (WittAlgebra.L G F f₀ 0 0)).val
  have h2 := (isHalfDerivation_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hφ
      (WittAlgebra.L G F f₀ α f) (WittAlgebra.L G F f₀ β 0)
  have hval := congrArg (fun x : WittAlgebra G F f₀ ↦
      AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 * x.val) h2
  have hLHS : AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
      ((2 : ℂ) • φ ⁅WittAlgebra.L G F f₀ α f, WittAlgebra.L G F f₀ β 0⁆).val =
      ((2 : ℂ) * ((β : ℂ) - α)) • shiftVal φ (α + β) f -
        ((2 : ℂ) * (f : ℂ)) • shiftVal φ (α + β) (f + f₀) := by
    rw [lie_L_zero_right, map_sub, map_smul, map_smul, WittAlgebra.smul_val,
      WittAlgebra.sub_val, WittAlgebra.smul_val, WittAlgebra.smul_val, smul_sub,
      smul_smul, smul_smul, mul_sub, mul_smul_comm, mul_smul_comm]
    rfl
  have hA : φ (WittAlgebra.L G F f₀ α f) =
      ⟨AddMonoidAlgebra.single (α, (0 : F)) 1 * shiftVal φ α f⟩ :=
    WittAlgebra.ext (single_mul_shiftVal φ α f).symm
  have hT1 : AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
      ⁅φ (WittAlgebra.L G F f₀ α f), WittAlgebra.L G F f₀ β 0⁆.val =
      ((β : ℂ) - α) • shiftVal φ α f - wittDeriv G F f₀ (shiftVal φ α f) := by
    rw [hA, shift_lie_right_zero]
  have hT2 : AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
      ⁅WittAlgebra.L G F f₀ α f, φ (WittAlgebra.L G F f₀ β 0)⁆.val =
      ((β : ℂ) - α) • (AddMonoidAlgebra.single ((0 : G), f) 1 * w) +
        AddMonoidAlgebra.single ((0 : G), f) 1 * wittDeriv G F f₀ w -
        (f : ℂ) • (AddMonoidAlgebra.single ((0 : G), f + f₀) 1 * w) := by
    rw [WittAlgebra.lie_val, LinearMap.wronskianBracket_apply, WittAlgebra.L_val,
      halfDeriv_L_zero_eq hφ β, wittDeriv_single_zero_mul, wittDeriv_single, mul_sub, mul_add,
      mul_add, mul_smul_comm, mul_smul_comm, single_triple_f_mul, single_triple_f_mul]
    have ha3 : AddMonoidAlgebra.single (-(α + β), (0 : F)) 1 *
        ((AddMonoidAlgebra.single (β, (0 : F)) 1 * w) *
          ((α : ℂ) • AddMonoidAlgebra.single (α, f) 1 +
            (f : ℂ) • AddMonoidAlgebra.single (α, f + f₀) 1)) =
        (α : ℂ) • (AddMonoidAlgebra.single ((0 : G), f) 1 * w) +
          (f : ℂ) • (AddMonoidAlgebra.single ((0 : G), f + f₀) 1 * w) := by
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        mul_comm (AddMonoidAlgebra.single (β, (0 : F)) 1 * w),
        mul_comm (AddMonoidAlgebra.single (β, (0 : F)) 1 * w),
        single_triple_f_mul, single_triple_f_mul]
    rw [ha3, sub_smul]
    abel
  rw [WittAlgebra.add_val, mul_add, hT1, hT2] at hval
  rw [← hLHS, hval]
  abel

private lemma halfDeriv_L_0_f_rel {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    {φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀} (hφ : IsHalfDerivation φ)
    (α : G) (f : F) :
    (-(2 : ℂ) * (α : ℂ)) • shiftVal φ α f + ((2 : ℂ) * (f : ℂ)) • shiftVal φ α (f + f₀) =
      (f : ℂ) • (AddMonoidAlgebra.single ((0 : G), f + f₀) 1 *
          (φ (WittAlgebra.L G F f₀ 0 0)).val) -
        (α : ℂ) • (AddMonoidAlgebra.single ((0 : G), f) 1 *
          (φ (WittAlgebra.L G F f₀ 0 0)).val) -
        AddMonoidAlgebra.single ((0 : G), f) 1 *
          wittDeriv G F f₀ (φ (WittAlgebra.L G F f₀ 0 0)).val +
        wittDeriv G F f₀ (shiftVal φ 0 f) - (α : ℂ) • shiftVal φ 0 f := by
  let w : AddMonoidAlgebra ℂ (G × F) := (φ (WittAlgebra.L G F f₀ 0 0)).val
  have h2 := (isHalfDerivation_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hφ
      (WittAlgebra.L G F f₀ α 0) (WittAlgebra.L G F f₀ 0 f)
  have hval := congrArg (fun x : WittAlgebra G F f₀ ↦
      AddMonoidAlgebra.single (-α, (0 : F)) 1 * x.val) h2
  have hLHS : AddMonoidAlgebra.single (-α, (0 : F)) 1 *
      ((2 : ℂ) • φ ⁅WittAlgebra.L G F f₀ α 0, WittAlgebra.L G F f₀ 0 f⁆).val =
      (-(2 : ℂ) * (α : ℂ)) • shiftVal φ α f + ((2 : ℂ) * (f : ℂ)) • shiftVal φ α (f + f₀) := by
    rw [lie_L_zero_left, map_add, map_smul, map_smul, WittAlgebra.smul_val,
      WittAlgebra.add_val, WittAlgebra.smul_val, WittAlgebra.smul_val, smul_add,
      smul_smul, smul_smul, mul_add, mul_smul_comm, mul_smul_comm, mul_neg, neg_mul]
    rfl
  have hT1 : AddMonoidAlgebra.single (-α, (0 : F)) 1 *
      ⁅φ (WittAlgebra.L G F f₀ α 0), WittAlgebra.L G F f₀ 0 f⁆.val =
      (f : ℂ) • (AddMonoidAlgebra.single ((0 : G), f + f₀) 1 * w) -
        (α : ℂ) • (AddMonoidAlgebra.single ((0 : G), f) 1 * w) -
        AddMonoidAlgebra.single ((0 : G), f) 1 * wittDeriv G F f₀ w := by
    rw [WittAlgebra.lie_val, LinearMap.wronskianBracket_apply, WittAlgebra.L_val,
      halfDeriv_L_zero_eq hφ α, wittDeriv_single_zero_mul, wittDeriv_single,
      AddSubgroup.coe_zero, zero_smul, zero_add]
    have ha1 : AddMonoidAlgebra.single (-α, (0 : F)) 1 *
        ((AddMonoidAlgebra.single (α, (0 : F)) 1 * w) *
          ((f : ℂ) • AddMonoidAlgebra.single ((0 : G), f + f₀) 1)) =
        (f : ℂ) • (AddMonoidAlgebra.single ((0 : G), f + f₀) 1 * w) := by
      rw [mul_smul_comm, mul_smul_comm, mul_comm (AddMonoidAlgebra.single (α, (0 : F)) 1 * w),
        mul_left_comm (AddMonoidAlgebra.single ((0 : G), f + f₀) 1), ← mul_assoc,
        single_neg_zero_mul_single_zero, one_mul]
    have ha2 : AddMonoidAlgebra.single (-α, (0 : F)) 1 *
        (AddMonoidAlgebra.single ((0 : G), f) 1 *
          ((α : ℂ) • (AddMonoidAlgebra.single (α, (0 : F)) 1 * w) +
            AddMonoidAlgebra.single (α, (0 : F)) 1 * wittDeriv G F f₀ w)) =
        (α : ℂ) • (AddMonoidAlgebra.single ((0 : G), f) 1 * w) +
          AddMonoidAlgebra.single ((0 : G), f) 1 * wittDeriv G F f₀ w := by
      rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm,
        mul_left_comm (AddMonoidAlgebra.single ((0 : G), f) 1), ← mul_assoc,
        single_neg_zero_mul_single_zero, one_mul,
        mul_left_comm (AddMonoidAlgebra.single ((0 : G), f) 1), ← mul_assoc,
        single_neg_zero_mul_single_zero, one_mul]
    rw [mul_sub, ha1, ha2]
    abel
  have hT2 : AddMonoidAlgebra.single (-α, (0 : F)) 1 *
      ⁅WittAlgebra.L G F f₀ α 0, φ (WittAlgebra.L G F f₀ 0 f)⁆.val =
      wittDeriv G F f₀ (shiftVal φ 0 f) - (α : ℂ) • shiftVal φ 0 f := by
    rw [WittAlgebra.lie_val, LinearMap.wronskianBracket_apply, WittAlgebra.L_val,
      ← shiftVal_zero φ f, wittDeriv_single_zero, mul_sub, ← mul_assoc,
      single_neg_zero_mul_single_zero, one_mul, mul_smul_comm, mul_smul_comm,
      mul_comm (shiftVal φ 0 f), ← mul_assoc, single_neg_zero_mul_single_zero, one_mul]
  rw [WittAlgebra.add_val, mul_add, hT1, hT2] at hval
  rw [← hLHS, hval]
  abel

private lemma halfDeriv_L_general {G : AddSubgroup ℂ} (hG : G ≠ ⊥)
    {F : AddSubmonoid ℂ} {f₀ : F}
    {φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀} (hφ : IsHalfDerivation φ)
    (α : G) (f : F) :
    (φ (WittAlgebra.L G F f₀ α f)).val =
      (WittAlgebra.L G F f₀ α f).val * (φ (WittAlgebra.L G F f₀ 0 0)).val := by
  let w : AddMonoidAlgebra ℂ (G × F) := (φ (WittAlgebra.L G F f₀ 0 0)).val
  let W₀ : F → AddMonoidAlgebra ℂ (G × F) := fun h ↦
    AddMonoidAlgebra.single ((0 : G), h) 1 * w
  have hk5 : ∀ (g : G) (h : F),
      wittDeriv G F f₀ (shiftVal φ g h) =
        (g : ℂ) • shiftVal φ g h + ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) -
          (g : ℂ) • W₀ h + AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
          (h : ℂ) • W₀ (h + f₀) := by
    intro g h
    have hr := halfDeriv_shiftVal_rel hφ g 0 h
    rw [add_zero, AddSubgroup.coe_zero, zero_sub] at hr
    change ((2 : ℂ) * -(g : ℂ)) • shiftVal φ g h - ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) =
      -(g : ℂ) • shiftVal φ g h - wittDeriv G F f₀ (shiftVal φ g h) +
        -(g : ℂ) • W₀ h + AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
        (h : ℂ) • W₀ (h + f₀) at hr
    apply sub_eq_zero.mp
    rw [← sub_eq_zero] at hr
    have h2g : ((2 : ℂ) * -(g : ℂ)) • shiftVal φ g h =
        -((g : ℂ) • shiftVal φ g h + (g : ℂ) • shiftVal φ g h) := by
      rw [mul_neg, neg_smul, show ((2 : ℂ) * (g : ℂ)) • shiftVal φ g h =
        (g : ℂ) • shiftVal φ g h + (g : ℂ) • shiftVal φ g h by rw [← add_smul, ← two_mul]]
    simp only [h2g, neg_smul] at hr
    calc wittDeriv G F f₀ (shiftVal φ g h) -
          ((g : ℂ) • shiftVal φ g h + ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) -
            (g : ℂ) • W₀ h + AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
            (h : ℂ) • W₀ (h + f₀))
        = (-((g : ℂ) • shiftVal φ g h + (g : ℂ) • shiftVal φ g h) -
              ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀)) -
            (-((g : ℂ) • shiftVal φ g h) - wittDeriv G F f₀ (shiftVal φ g h) +
              -((g : ℂ) • W₀ h) + AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
              (h : ℂ) • W₀ (h + f₀)) := by abel
      _ = 0 := hr
  have hk4 : ∀ (g : G) (h : F),
      wittDeriv G F f₀ (shiftVal φ g h) =
        ((4 : ℂ) * (g : ℂ)) • shiftVal φ 0 h - ((2 : ℂ) * (g : ℂ)) • shiftVal φ g h +
          ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) - ((2 : ℂ) * (g : ℂ)) • W₀ h +
          AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
          (h : ℂ) • W₀ (h + f₀) := by
    intro g h
    have hr := halfDeriv_shiftVal_rel hφ g (-g) h
    rw [add_neg_cancel, AddSubgroup.coe_neg] at hr
    change ((2 : ℂ) * (-(g : ℂ) - g)) • shiftVal φ 0 h -
        ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) =
      (-(g : ℂ) - g) • shiftVal φ g h - wittDeriv G F f₀ (shiftVal φ g h) +
        (-(g : ℂ) - g) • W₀ h + AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
        (h : ℂ) • W₀ (h + f₀) at hr
    apply sub_eq_zero.mp
    rw [← sub_eq_zero] at hr
    rw [show -(g : ℂ) - (g : ℂ) = -((2 : ℂ) * (g : ℂ)) by ring,
      show (2 : ℂ) * -((2 : ℂ) * (g : ℂ)) = -((4 : ℂ) * (g : ℂ)) by ring] at hr
    simp only [neg_smul] at hr
    calc wittDeriv G F f₀ (shiftVal φ g h) -
          (((4 : ℂ) * (g : ℂ)) • shiftVal φ 0 h - ((2 : ℂ) * (g : ℂ)) • shiftVal φ g h +
            ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) - ((2 : ℂ) * (g : ℂ)) • W₀ h +
            AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
            (h : ℂ) • W₀ (h + f₀))
        = (-(((4 : ℂ) * (g : ℂ)) • shiftVal φ 0 h) -
              ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀)) -
            (-(((2 : ℂ) * (g : ℂ)) • shiftVal φ g h) - wittDeriv G F f₀ (shiftVal φ g h) +
              -(((2 : ℂ) * (g : ℂ)) • W₀ h) +
              AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
              (h : ℂ) • W₀ (h + f₀)) := by abel
      _ = 0 := hr
  have hk6 : ∀ (g : G) (h : F),
      (g : ℂ) • ((3 : ℂ) • shiftVal φ g h + W₀ h - (4 : ℂ) • shiftVal φ 0 h) =
        ((2 : ℂ) * (h : ℂ)) • (shiftVal φ 0 (h + f₀) - shiftVal φ g (h + f₀)) := by
    intro g h
    have heq := (hk4 g h).symm.trans (hk5 g h)
    have hdiff : ((3 : ℂ) * (g : ℂ)) • shiftVal φ g h + (g : ℂ) • W₀ h -
        ((4 : ℂ) * (g : ℂ)) • shiftVal φ 0 h =
        ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) -
          ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) := by
      have h3 : ((3 : ℂ) * (g : ℂ)) • shiftVal φ g h =
          (g : ℂ) • shiftVal φ g h + ((2 : ℂ) * (g : ℂ)) • shiftVal φ g h := by
        rw [← add_smul]; ring_nf
      have h2w : ((2 : ℂ) * (g : ℂ)) • W₀ h = (g : ℂ) • W₀ h + (g : ℂ) • W₀ h := by
        rw [← add_smul]; ring_nf
      calc ((3 : ℂ) * (g : ℂ)) • shiftVal φ g h + (g : ℂ) • W₀ h -
            ((4 : ℂ) * (g : ℂ)) • shiftVal φ 0 h
          = ((g : ℂ) • shiftVal φ g h + ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) -
                (g : ℂ) • W₀ h + AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
                (h : ℂ) • W₀ (h + f₀)) -
              (((4 : ℂ) * (g : ℂ)) • shiftVal φ 0 h -
                ((2 : ℂ) * (g : ℂ)) • shiftVal φ g h +
                ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) - ((2 : ℂ) * (g : ℂ)) • W₀ h +
                AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
                (h : ℂ) • W₀ (h + f₀)) +
              ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) -
              ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) := by rw [h3, h2w]; abel
        _ = ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) -
              ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) := by rw [heq, sub_self, zero_add]
    rw [← smul_sub, mul_comm (3 : ℂ) (g : ℂ), mul_comm (4 : ℂ) (g : ℂ), mul_smul, mul_smul,
      ← smul_add, ← smul_sub] at hdiff
    exact hdiff
  have hk8 : ∀ (g : G) (h : F),
      (g : ℂ) • ((2 : ℂ) • shiftVal φ g h - W₀ h - shiftVal φ 0 h) =
        ((2 : ℂ) * (h : ℂ)) • (shiftVal φ g (h + f₀) - shiftVal φ 0 (h + f₀)) := by
    intro g h
    have hk7 := halfDeriv_L_0_f_rel hφ g h
    have hk5_0 := hk5 0 h
    simp only [AddSubgroup.coe_zero, zero_smul, zero_add, sub_zero] at hk5_0
    rw [hk5_0] at hk7
    have hdiff : ((2 : ℂ) * (g : ℂ)) • shiftVal φ g h - (g : ℂ) • W₀ h -
        (g : ℂ) • shiftVal φ 0 h =
        ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) -
          ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) := by
      calc ((2 : ℂ) * (g : ℂ)) • shiftVal φ g h - (g : ℂ) • W₀ h - (g : ℂ) • shiftVal φ 0 h
          = -((-(2 : ℂ) * (g : ℂ)) • shiftVal φ g h +
                ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀)) +
              ((h : ℂ) • W₀ (h + f₀) - (g : ℂ) • W₀ h -
                AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w +
                (((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) +
                  AddMonoidAlgebra.single ((0 : G), h) 1 * wittDeriv G F f₀ w -
                  (h : ℂ) • W₀ (h + f₀)) - (g : ℂ) • shiftVal φ 0 h) +
              ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) -
              ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) := by rw [neg_mul, neg_smul]; abel
        _ = ((2 : ℂ) * (h : ℂ)) • shiftVal φ g (h + f₀) -
              ((2 : ℂ) * (h : ℂ)) • shiftVal φ 0 (h + f₀) := by
            rw [← hk7, neg_add_cancel, zero_add]
    rw [← smul_sub, mul_comm (2 : ℂ) (g : ℂ), mul_smul, ← smul_sub, ← smul_sub] at hdiff
    exact hdiff
  have hB_eq_of_ne : ∀ (g : G) (h : F), g ≠ 0 → shiftVal φ g h = shiftVal φ 0 h := by
    intro g h hg
    have hadd := congrArg₂ (· + ·) (hk6 g h) (hk8 g h)
    have hRHS0 : ((2 : ℂ) * (h : ℂ)) • (shiftVal φ 0 (h + f₀) - shiftVal φ g (h + f₀)) +
        ((2 : ℂ) * (h : ℂ)) • (shiftVal φ g (h + f₀) - shiftVal φ 0 (h + f₀)) = 0 := by
      rw [← smul_add, sub_add_sub_cancel, sub_self, smul_zero]
    have hLHS5 : (g : ℂ) • ((3 : ℂ) • shiftVal φ g h + W₀ h - (4 : ℂ) • shiftVal φ 0 h) +
        (g : ℂ) • ((2 : ℂ) • shiftVal φ g h - W₀ h - shiftVal φ 0 h) =
        ((5 : ℂ) * (g : ℂ)) • (shiftVal φ g h - shiftVal φ 0 h) := by
      rw [← smul_add, mul_comm (5 : ℂ) (g : ℂ), mul_smul]
      congr 1
      have h5a : (3 : ℂ) • shiftVal φ g h + (2 : ℂ) • shiftVal φ g h =
          (5 : ℂ) • shiftVal φ g h := by rw [← add_smul]; norm_num
      have h5b : (4 : ℂ) • shiftVal φ 0 h + shiftVal φ 0 h = (5 : ℂ) • shiftVal φ 0 h := by
        conv_lhs => rhs; rw [← one_smul ℂ (shiftVal φ 0 h)]
        rw [← add_smul]; norm_num
      calc ((3 : ℂ) • shiftVal φ g h + W₀ h - (4 : ℂ) • shiftVal φ 0 h) +
            ((2 : ℂ) • shiftVal φ g h - W₀ h - shiftVal φ 0 h)
          = ((3 : ℂ) • shiftVal φ g h + (2 : ℂ) • shiftVal φ g h) -
              ((4 : ℂ) • shiftVal φ 0 h + shiftVal φ 0 h) := by abel
        _ = (5 : ℂ) • (shiftVal φ g h - shiftVal φ 0 h) := by rw [h5a, h5b, smul_sub]
    rw [hLHS5, hRHS0] at hadd
    exact sub_eq_zero.mp ((smul_eq_zero.mp hadd).resolve_left
      (mul_ne_zero (by norm_num) (coe_ne_zero_of_ne_zero hg)))
  have hB0_eq : ∀ h : F, shiftVal φ 0 h = W₀ h := by
    intro h
    obtain ⟨α₀, hα₀⟩ := exists_ne_zero_of_ne_bot hG
    have hk := hk6 α₀ h
    rw [hB_eq_of_ne α₀ h hα₀, hB_eq_of_ne α₀ (h + f₀) hα₀, sub_self, smul_zero] at hk
    have h4 : (4 : ℂ) • shiftVal φ 0 h = (3 : ℂ) • shiftVal φ 0 h + shiftVal φ 0 h := by
      conv_rhs => rhs; rw [← one_smul ℂ (shiftVal φ 0 h)]
      rw [← add_smul]; norm_num
    rw [h4] at hk
    have hk' : (α₀ : ℂ) • (W₀ h - shiftVal φ 0 h) = 0 := by
      convert hk using 2; abel
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hk').resolve_left
      (coe_ne_zero_of_ne_zero hα₀))).symm
  have hB_eq : shiftVal φ α f = W₀ f := by
    by_cases hα : α = 0
    · subst hα; exact hB0_eq f
    · rw [hB_eq_of_ne α f hα, hB0_eq f]
  calc (φ (WittAlgebra.L G F f₀ α f)).val
      = AddMonoidAlgebra.single (α, (0 : F)) 1 * shiftVal φ α f :=
        (single_mul_shiftVal φ α f).symm
    _ = AddMonoidAlgebra.single (α, (0 : F)) 1 * (AddMonoidAlgebra.single ((0 : G), f) 1 * w) := by
        rw [hB_eq]
    _ = (WittAlgebra.L G F f₀ α f).val * w := by
        rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, zero_add,
          mul_one, WittAlgebra.L_val]

/-- Every `1/2`-derivation `φ` of `WittAlgebra G F f₀` (for `G ≠ ⊥`, any `F : AddSubmonoid ℂ`,
and any `f₀ : F`) is right multiplication by `(φ (WittAlgebra.L G F f₀ 0 0)).val` in
`AddMonoidAlgebra ℂ (G × F)`. -/
theorem halfDeriv_wittAlgebra {G : AddSubgroup ℂ} (hG : G ≠ ⊥)
    {F : AddSubmonoid ℂ} {f₀ : F}
    {φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀} (hφ : IsHalfDerivation φ) :
    ∀ x : WittAlgebra G F f₀, φ x = ⟨x.val * (φ (WittAlgebra.L G F f₀ 0 0)).val⟩ := by
  let w : AddMonoidAlgebra ℂ (G × F) := (φ (WittAlgebra.L G F f₀ 0 0)).val
  let Rw : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀ :=
    { toFun := fun x ↦ ⟨x.val * w⟩
      map_add' := fun _ _ ↦ WittAlgebra.ext (by
        rw [WittAlgebra.add_val, WittAlgebra.add_val, add_mul])
      map_smul' := fun _ _ ↦ WittAlgebra.ext (by
        rw [WittAlgebra.smul_val, RingHom.id_apply, WittAlgebra.smul_val, smul_mul_assoc]) }
  have hEq : φ = Rw := WittAlgebra.linearMap_ext G F f₀ fun α f ↦
    WittAlgebra.ext (halfDeriv_L_general hG hφ α f)
  intro x
  exact DFunLike.congr_fun hEq x

private lemma eq_coeff_sum_L {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (x : WittAlgebra G F f₀) :
    x = x.val.coeff.sum fun p c ↦ c • WittAlgebra.L G F f₀ p.1 p.2 := by
  apply WittAlgebra.ext
  apply AddMonoidAlgebra.coeff_inj.mp
  rw [Finsupp.sum]
  conv_lhs => rw [← Finsupp.sum_single x.val.coeff, Finsupp.sum]
  symm
  induction x.val.coeff.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WittAlgebra.add_val,
      AddMonoidAlgebra.coeff_add, ih]
    congr 1; ext q; simp [WittAlgebra.L_val]

private lemma L_mul_val_eq_sum {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (g : G) (f : F) (w : AddMonoidAlgebra ℂ (G × F)) :
    (⟨(WittAlgebra.L G F f₀ g f).val * w⟩ : WittAlgebra G F f₀) =
      w.coeff.sum fun p c ↦ c • WittAlgebra.L G F f₀ (g + p.1) (f + p.2) := by
  let T : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀ :=
    { toFun := fun x ↦ ⟨(WittAlgebra.L G F f₀ g f).val * x.val⟩
      map_add' := fun _ _ ↦ WittAlgebra.ext (by
        rw [WittAlgebra.add_val, WittAlgebra.add_val, mul_add])
      map_smul' := fun _ _ ↦ WittAlgebra.ext (by
        rw [WittAlgebra.smul_val, RingHom.id_apply, WittAlgebra.smul_val, mul_smul_comm]) }
  change T ⟨w⟩ = _
  conv_lhs => rw [eq_coeff_sum_L (⟨w⟩ : WittAlgebra G F f₀)]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  rw [map_smul]
  congr 1
  apply WittAlgebra.ext
  change (WittAlgebra.L G F f₀ g f).val * (WittAlgebra.L G F f₀ p.1 p.2).val =
    (WittAlgebra.L G F f₀ (g + p.1) (f + p.2)).val
  rw [WittAlgebra.L_val, WittAlgebra.L_val, WittAlgebra.L_val,
    AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]

/-- Basis-expansion corollary of `halfDeriv_wittAlgebra` on `WittAlgebra.L G F f₀ g f`. -/
theorem halfDeriv_wittAlgebra_L {G : AddSubgroup ℂ} (hG : G ≠ ⊥)
    {F : AddSubmonoid ℂ} {f₀ : F}
    {φ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀} (hφ : IsHalfDerivation φ)
    (g : G) (f : F) :
    φ (WittAlgebra.L G F f₀ g f) =
      (φ (WittAlgebra.L G F f₀ 0 0)).val.coeff.sum fun p c ↦
        c • WittAlgebra.L G F f₀ (g + p.1) (f + p.2) := by
  rw [halfDeriv_wittAlgebra hG hφ (WittAlgebra.L G F f₀ g f), L_mul_val_eq_sum]

/-- Every homogeneous `1/2`-derivation `ψ` of `WittAlgebra G F f₀` (`G ≠ ⊥`) is right
multiplication by `(ψ (WittAlgebra.L G F f₀ 0 0)).val` in `AddMonoidAlgebra ℂ (G × F)`. -/
theorem homogeneous_halfDeriv_wittAlgebra {G : AddSubgroup ℂ} (hG : G ≠ ⊥)
    {F : AddSubmonoid ℂ} {f₀ : F} {d : G}
    {ψ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (WittAlgebra.grading G F f₀) ((2 : ℂ)⁻¹) d ψ) :
    ∀ x : WittAlgebra G F f₀, ψ x = ⟨x.val * (ψ (WittAlgebra.L G F f₀ 0 0)).val⟩ :=
  halfDeriv_wittAlgebra hG hψ.1

/-- Explicit degree-`d` basis expansion of a homogeneous `1/2`-derivation `ψ` on
`WittAlgebra G F f₀` (`G ≠ ⊥`) evaluated at `WittAlgebra.L G F f₀ g f`. -/
theorem homogeneous_halfDeriv_wittAlgebra_L {G : AddSubgroup ℂ} (hG : G ≠ ⊥)
    {F : AddSubmonoid ℂ} {f₀ : F} {d : G}
    {ψ : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀}
    (hψ : LieAlgebra.IsHomogeneousDeltaDerivation (WittAlgebra.grading G F f₀) ((2 : ℂ)⁻¹) d ψ)
    (g : G) (f : F) :
    ψ (WittAlgebra.L G F f₀ g f) =
      (ψ (WittAlgebra.L G F f₀ 0 0)).val.coeff.sum fun p c ↦
        c • WittAlgebra.L G F f₀ (g + d) (f + p.2) := by
  rw [halfDeriv_wittAlgebra_L hG hψ.1 g f]
  refine Finsupp.sum_congr fun p hp ↦ ?_
  have hmem : ψ (WittAlgebra.L G F f₀ 0 0) ∈ WittAlgebra.grading G F f₀ (d + 0) :=
    hψ.2 (WittAlgebra.L_mem_grading G F f₀ 0 0)
  rw [add_zero, WittAlgebra.mem_grading_iff] at hmem
  have hp1 : p.1 = d := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hp (hmem p.1 p.2 hne)
  rw [hp1]

end HalfDerivWittAlgebra

section WittGroupAndMutations

/-- Canonical additive equivalence `ℤ ≃+ intSubmonoid` identifying `i : ℤ` with `(i : ℂ)`. -/
@[expose] noncomputable def intSubmonoidEquiv : ℤ ≃+ intSubmonoid where
  toFun i := ⟨(i : ℂ), i, rfl⟩
  invFun f := f.2.choose
  left_inv i := Int.cast_injective
    (Exists.choose_spec (⟨(i : ℂ), i, rfl⟩ : intSubmonoid).2)
  right_inv f := Subtype.ext (Exists.choose_spec f.2)
  map_add' i j := Subtype.ext (Int.cast_add i j)

@[simp]
theorem intSubmonoidEquiv_apply (i : ℤ) :
    intSubmonoidEquiv i = ⟨(i : ℂ), i, rfl⟩ := rfl

@[simp]
theorem intSubmonoidEquiv_symm_mk (i : ℤ) :
    intSubmonoidEquiv.symm ⟨(i : ℂ), i, rfl⟩ = i :=
  intSubmonoidEquiv.symm_apply_apply i

/-- Canonical additive equivalence `(G × ℤ) ≃+ (G × intSubmonoid)`. -/
@[expose] noncomputable def wittGroupIndexEquiv (G : AddSubgroup ℂ) :
    (G × ℤ) ≃+ (G × intSubmonoid) :=
  AddEquiv.prodCongr (AddEquiv.refl G) intSubmonoidEquiv

private lemma wittGroup_L_eq {G : AddSubgroup ℂ} {n : ℤ} (α : G) (i : ℤ) :
    WittGroup.L (G := G) (n := n) α i =
      WittAlgebra.L G intSubmonoid ⟨(n : ℂ), n, rfl⟩ α (intSubmonoidEquiv i) := rfl

/-- Classification of `1/2`-derivations on `WittGroup G n` (`G ≠ ⊥`, all `n : ℤ`). -/
theorem halfDeriv_wittGroup {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ}
    {φ : WittGroup G n →ₗ[ℂ] WittGroup G n} (hφ : IsHalfDerivation φ) :
    ∃ a : (G × ℤ) →₀ ℂ,
      ∀ (α : G) (i : ℤ),
        φ (WittGroup.L α i) = a.sum fun p c ↦ c • WittGroup.L (α + p.1) (i + p.2) := by
  let e : (G × ℤ) ≃ (G × intSubmonoid) := (wittGroupIndexEquiv G).toEquiv
  let w0 : AddMonoidAlgebra ℂ (G × intSubmonoid) :=
    (φ (WittAlgebra.L G intSubmonoid ⟨(n : ℂ), n, rfl⟩ 0 0)).val
  refine ⟨w0.coeff.equivMapDomain e.symm, fun α i ↦ ?_⟩
  have hsum : (w0.coeff.equivMapDomain e.symm).sum
      (fun p c ↦ c • WittGroup.L (G := G) (n := n) (α + p.1) (i + p.2)) =
      w0.coeff.sum fun p c ↦
        c • WittGroup.L (G := G) (n := n) (α + p.1) (i + intSubmonoidEquiv.symm p.2) := by
    rw [Finsupp.equivMapDomain_eq_mapDomain]
    exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul ℂ _) (fun _ _ _ ↦ add_smul _ _ _)
  rw [hsum, wittGroup_L_eq, halfDeriv_wittAlgebra_L hG hφ]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  congr 1
  rw [wittGroup_L_eq, map_add, intSubmonoidEquiv.apply_symm_apply]

/-- Mutation multiplication on `WittGroup G n` induced by `w : AddMonoidAlgebra ℂ (G × ℤ)`. -/
@[expose] noncomputable def WittGroup.mutationMul {G : AddSubgroup ℂ} {n : ℤ}
    (w : AddMonoidAlgebra ℂ (G × ℤ)) :
    WittGroup G n →ₗ[ℂ] WittGroup G n →ₗ[ℂ] WittGroup G n :=
  WittAlgebra.mutationMul (AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G) w)

/-- Definitional unfolding of `WittGroup.mutationMul`. -/
theorem WittGroup.mutationMul_def {G : AddSubgroup ℂ} {n : ℤ}
    (w : AddMonoidAlgebra ℂ (G × ℤ)) :
    WittGroup.mutationMul (G := G) (n := n) w =
      WittAlgebra.mutationMul (AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G) w) := rfl

/-- Evaluation of `WittGroup.mutationMul` on basis vectors `WittGroup.L α i` and
`WittGroup.L β j`. -/
theorem WittGroup.mutationMul_L {G : AddSubgroup ℂ} {n : ℤ}
    (w : AddMonoidAlgebra ℂ (G × ℤ)) (α β : G) (i j : ℤ) :
    WittGroup.mutationMul (G := G) (n := n) w (WittGroup.L α i) (WittGroup.L β j) =
      w.coeff.sum fun p c ↦ c • WittGroup.L (α + p.1 + β) (i + p.2 + j) := by
  rw [WittGroup.mutationMul_def, WittAlgebra.mutationMul_apply]
  have hL : ∀ g k, (WittGroup.L (G := G) (n := n) g k).val =
      AddMonoidAlgebra.single (g, intSubmonoidEquiv k) (1 : ℂ) := fun g k ↦ by
    rw [wittGroup_L_eq, WittAlgebra.L_val]
  let W : AddMonoidAlgebra ℂ (G × intSubmonoid) :=
    AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G) w
  have hmul : (WittGroup.L (G := G) (n := n) α i).val * W *
      (WittGroup.L (G := G) (n := n) β j).val =
      (WittAlgebra.L G intSubmonoid ⟨(n : ℂ), n, rfl⟩ (α + β)
        (intSubmonoidEquiv (i + j))).val * W := by
    rw [hL α i, hL β j, WittAlgebra.L_val, map_add]
    calc AddMonoidAlgebra.single (α, intSubmonoidEquiv i) 1 * W *
          AddMonoidAlgebra.single (β, intSubmonoidEquiv j) 1
        = (AddMonoidAlgebra.single (α, intSubmonoidEquiv i) 1 *
            AddMonoidAlgebra.single (β, intSubmonoidEquiv j) 1) * W := by ring
      _ = AddMonoidAlgebra.single (α + β, intSubmonoidEquiv i + intSubmonoidEquiv j) 1 * W := by
          rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]
  rw [hmul, L_mul_val_eq_sum]
  have hdom : W.coeff = w.coeff.mapDomain (wittGroupIndexEquiv G) := by
    ext q
    simp only [W, AddMonoidAlgebra.coeff_domCongr]
    exact (Finsupp.mapDomain_equiv_apply (f := (wittGroupIndexEquiv G).toEquiv) w.coeff q).symm
  let Ff : (G × intSubmonoid) → ℂ → WittGroup G n := fun p c ↦
    c • WittAlgebra.L G intSubmonoid ⟨(n : ℂ), n, rfl⟩ (α + β + p.1)
      (intSubmonoidEquiv (i + j) + p.2)
  have hsum : (w.coeff.mapDomain (wittGroupIndexEquiv G)).sum Ff =
      w.coeff.sum fun p c ↦ Ff (wittGroupIndexEquiv G p) c :=
    Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul ℂ _) (fun _ _ _ ↦ add_smul _ _ _)
  change W.coeff.sum Ff = _
  rw [hdom, hsum]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  dsimp only [Ff]
  congr 1
  have hp1 : α + β + p.1 = α + p.1 + β := add_right_comm α β p.1
  have hp2 : intSubmonoidEquiv (i + j) + intSubmonoidEquiv p.2 =
      intSubmonoidEquiv (i + p.2 + j) := by
    rw [← map_add, add_right_comm i j p.2]
  change WittAlgebra.L G intSubmonoid ⟨(n : ℂ), n, rfl⟩ (α + β + p.1)
      (intSubmonoidEquiv (i + j) + intSubmonoidEquiv p.2) =
    WittGroup.L (α + p.1 + β) (i + p.2 + j)
  rw [hp1, hp2]
  exact (wittGroup_L_eq (α + p.1 + β) (i + p.2 + j)).symm

/-- Every transposed Poisson multiplication on `WittAlgebra G F f₀` (`G ≠ ⊥`) is a mutation
`WittAlgebra.mutationMul w` for a unique `w : AddMonoidAlgebra ℂ (G × F)`. -/
theorem exists_mutation_of_isTransposedPoissonMul_wittAlgebra
    {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {F : AddSubmonoid ℂ} {f₀ : F}
    {mul : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) :
    ∃ w : AddMonoidAlgebra ℂ (G × F), mul = WittAlgebra.mutationMul w := by
  let L0 : WittAlgebra G F f₀ := WittAlgebra.L G F f₀ 0 0
  let w : AddMonoidAlgebra ℂ (G × F) := (mul L0 L0).val
  refine ⟨w, ?_⟩
  ext x y
  have hx : IsHalfDerivation (mul x) := by
    rw [isHalfDerivation_def]
    exact hmul.isDeltaDerivation_mulLeft (mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)) x
  have hL0 : IsHalfDerivation (mul L0) := by
    rw [isHalfDerivation_def]
    exact hmul.isDeltaDerivation_mulLeft (mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)) L0
  have hx0 : mul x L0 = ⟨x.val * w⟩ := by
    rw [hmul.mul_comm x L0]
    exact halfDeriv_wittAlgebra hG hL0 x
  rw [halfDeriv_wittAlgebra hG hx y, hx0, WittAlgebra.mutationMul_apply]
  congr 1
  ring

private lemma wittAlgebra_nonabelian {G : AddSubgroup ℂ} (hG : G ≠ ⊥)
    {F : AddSubmonoid ℂ} {f₀ : F} :
    ∃ x y : WittAlgebra G F f₀, ⁅x, y⁆ ≠ 0 := by
  obtain ⟨α, hα⟩ := exists_ne_zero_of_ne_bot hG
  refine ⟨WittAlgebra.L G F f₀ α 0, WittAlgebra.L G F f₀ 0 0, ?_⟩
  rw [WittAlgebra.lie_L, AddSubgroup.coe_zero, zero_sub, add_zero, AddSubmonoid.coe_zero,
    add_zero, sub_self, zero_smul, add_zero, neg_smul]
  exact neg_ne_zero.mpr (smul_ne_zero (coe_ne_zero_of_ne_zero hα)
    (WittAlgebra.L_ne_zero G F f₀ α 0))

private lemma not_isPoissonMul_mutationMul_wittAlgebra
    {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {F : AddSubmonoid ℂ} {f₀ : F}
    {w : AddMonoidAlgebra ℂ (G × F)} (hw : w ≠ 0) :
    ¬ IsPoissonMul (WittAlgebra.mutationMul (G := G) (F := F) (f₀ := f₀) w) := by
  refine not_isPoissonMul_of_isTransposedPoissonMul (by norm_num : (2 : ℂ) ≠ 0)
    (WittAlgebra.isTransposedPoissonMul_mutationMul w) ?_
  obtain ⟨α, hα⟩ := exists_ne_zero_of_ne_bot hG
  refine ⟨WittAlgebra.L G F f₀ α 0, WittAlgebra.L G F f₀ 0 0, WittAlgebra.L G F f₀ (-α) 0, ?_⟩
  rw [WittAlgebra.lie_L, AddSubgroup.coe_zero, zero_sub, add_zero, AddSubmonoid.coe_zero,
    add_zero, sub_self, zero_smul, add_zero, map_smul, WittAlgebra.mutationMul_apply]
  intro h0
  have hval := congrArg WittAlgebra.val h0
  rw [WittAlgebra.smul_val, WittAlgebra.zero_val, WittAlgebra.L_val, WittAlgebra.L_val] at hval
  have hmul_w : AddMonoidAlgebra.single (-α, (0 : F)) 1 * w *
      AddMonoidAlgebra.single (α, (0 : F)) 1 = w := by
    rw [mul_comm (AddMonoidAlgebra.single (-α, (0 : F)) 1 * w), ← mul_assoc,
      mul_comm (AddMonoidAlgebra.single (α, (0 : F)) 1), single_neg_zero_mul_single_zero, one_mul]
  rw [hmul_w] at hval
  exact hw ((smul_eq_zero.mp hval).resolve_left (neg_ne_zero.mpr (coe_ne_zero_of_ne_zero hα)))

/-- Classification of nontrivial transposed Poisson structures on `WittAlgebra G F f₀` (`G ≠ ⊥`):
every such multiplication is a nonzero mutation `WittAlgebra.mutationMul w` and never forms a
Poisson algebra. -/
theorem exists_mutation_of_isTransposedPoissonAlgebra_wittAlgebra
    {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {F : AddSubmonoid ℂ} {f₀ : F}
    {mul : WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀}
    (hmul : LieAlgebra.IsTransposedPoissonAlgebra mul) :
    ¬ IsPoissonMul mul ∧
      ∃ w : AddMonoidAlgebra ℂ (G × F), w ≠ 0 ∧ mul = WittAlgebra.mutationMul w := by
  obtain ⟨w, rfl⟩ :=
    exists_mutation_of_isTransposedPoissonMul_wittAlgebra hG hmul.isTransposedPoissonMul
  have hw : w ≠ 0 := by
    intro h0
    apply hmul.mul_ne_zero
    ext x y
    rw [WittAlgebra.mutationMul_apply, h0, mul_zero, zero_mul, LinearMap.zero_apply,
      LinearMap.zero_apply]
    rfl
  exact ⟨not_isPoissonMul_mutationMul_wittAlgebra hG hw, w, hw, rfl⟩

/-- Every nonzero mutation `WittAlgebra.mutationMul w` on `WittAlgebra G F f₀` (`G ≠ ⊥`) defines
a nontrivial transposed Poisson algebra structure that is not a Poisson algebra. -/
theorem isTransposedPoissonAlgebra_mutationMul_wittAlgebra
    {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {F : AddSubmonoid ℂ} {f₀ : F}
    {w : AddMonoidAlgebra ℂ (G × F)} (hw : w ≠ 0) :
    LieAlgebra.IsTransposedPoissonAlgebra
        (WittAlgebra.mutationMul (G := G) (F := F) (f₀ := f₀) w) ∧
      ¬ IsPoissonMul (WittAlgebra.mutationMul (G := G) (F := F) (f₀ := f₀) w) := by
  have hne : WittAlgebra.mutationMul (G := G) (F := F) (f₀ := f₀) w ≠ 0 := by
    intro h0
    have hL := DFunLike.congr_fun (DFunLike.congr_fun h0 (WittAlgebra.L G F f₀ 0 0))
      (WittAlgebra.L G F f₀ 0 0)
    have hval := congrArg WittAlgebra.val hL
    rw [WittAlgebra.mutationMul_apply, WittAlgebra.L_val, single_zero_zero_eq_one,
      one_mul, mul_one, LinearMap.zero_apply, LinearMap.zero_apply, WittAlgebra.zero_val] at hval
    exact hw hval
  exact ⟨⟨hne, wittAlgebra_nonabelian hG, WittAlgebra.isTransposedPoissonMul_mutationMul w⟩,
    not_isPoissonMul_mutationMul_wittAlgebra hG hw⟩

/-- Every transposed Poisson multiplication on `WittGroup G n` (`G ≠ ⊥`, all `n : ℤ`) is a
mutation `WittGroup.mutationMul w` for some `w : AddMonoidAlgebra ℂ (G × ℤ)`. -/
theorem exists_mutation_of_isTransposedPoissonMul_wittGroup
    {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ}
    {mul : WittGroup G n →ₗ[ℂ] WittGroup G n →ₗ[ℂ] WittGroup G n}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) :
    ∃ w : AddMonoidAlgebra ℂ (G × ℤ), mul = WittGroup.mutationMul w := by
  obtain ⟨w', hw'⟩ := exists_mutation_of_isTransposedPoissonMul_wittAlgebra hG hmul
  let e : AddMonoidAlgebra ℂ (G × ℤ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (G × intSubmonoid) :=
    AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)
  refine ⟨e.symm w', ?_⟩
  rw [hw', WittGroup.mutationMul_def]
  change WittAlgebra.mutationMul w' = WittAlgebra.mutationMul (e (e.symm w'))
  rw [e.apply_symm_apply]

/-- Classification of nontrivial transposed Poisson structures on `WittGroup G n` (`G ≠ ⊥`, all
`n : ℤ`): every such multiplication is a nonzero mutation `WittGroup.mutationMul w` and is never a
Poisson algebra. -/
theorem exists_mutation_of_isTransposedPoissonAlgebra_wittGroup
    {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ}
    {mul : WittGroup G n →ₗ[ℂ] WittGroup G n →ₗ[ℂ] WittGroup G n}
    (hmul : LieAlgebra.IsTransposedPoissonAlgebra mul) :
    ¬ IsPoissonMul mul ∧
      ∃ w : AddMonoidAlgebra ℂ (G × ℤ), w ≠ 0 ∧ mul = WittGroup.mutationMul w := by
  obtain ⟨hnp, w', hw', hmul'⟩ := exists_mutation_of_isTransposedPoissonAlgebra_wittAlgebra hG hmul
  let e : AddMonoidAlgebra ℂ (G × ℤ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (G × intSubmonoid) :=
    AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)
  refine ⟨hnp, e.symm w', ?_, ?_⟩
  · intro h0
    apply hw'
    have h1 := congrArg e h0
    rw [e.apply_symm_apply, map_zero] at h1
    exact h1
  · rw [hmul', WittGroup.mutationMul_def]
    change WittAlgebra.mutationMul w' = WittAlgebra.mutationMul (e (e.symm w'))
    rw [e.apply_symm_apply]

/-- Every nonzero mutation `WittGroup.mutationMul w` on `WittGroup G n` (`G ≠ ⊥`, all `n : ℤ`)
defines a nontrivial transposed Poisson algebra structure that is not a Poisson algebra. -/
theorem isTransposedPoissonAlgebra_mutationMul_wittGroup
    {G : AddSubgroup ℂ} (hG : G ≠ ⊥) {n : ℤ}
    {w : AddMonoidAlgebra ℂ (G × ℤ)} (hw : w ≠ 0) :
    LieAlgebra.IsTransposedPoissonAlgebra
        (WittGroup.mutationMul (G := G) (n := n) w) ∧
      ¬ IsPoissonMul (WittGroup.mutationMul (G := G) (n := n) w) := by
  let e : AddMonoidAlgebra ℂ (G × ℤ) ≃ₐ[ℂ] AddMonoidAlgebra ℂ (G × intSubmonoid) :=
    AddMonoidAlgebra.domCongr ℂ ℂ (wittGroupIndexEquiv G)
  have hew : (e w : AddMonoidAlgebra ℂ (G × intSubmonoid)) ≠ 0 := by
    intro h0
    exact hw (e.injective (h0.trans (map_zero e).symm))
  rw [WittGroup.mutationMul_def]
  exact isTransposedPoissonAlgebra_mutationMul_wittAlgebra hG hew

end WittGroupAndMutations

end Papers.arxiv_2405_11108
