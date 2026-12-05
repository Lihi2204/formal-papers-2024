module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01792.CoproductAndStar

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Deformed Addition and Coproduct Components

Formalization of the $4\mathrm{D}$ decompositions of $\mathcal{D}^{\mu\nu}(s, t)$ and
$\Delta K^{\mu\nu}$ in Section 4 (lines 447–460, 471–486) of Martinić-Bilać, Meljanac, and
Mignemi, "Realizations and star-product of doubly $\kappa$-deformed Yang models"
(`arXiv:2404.01792v1`), under standard Lean axioms.

## Main declarations

- `deformedAdd1_ij`, `deformedAdd1_4`, `deformedAdd1_bar4`, `deformedAdd1_scalar`: noncommutative
  repaired $4\mathrm{D}$ components of `deformedAdd1 (deformedMetric A B r a b) s t`
  (lines 474–484).
- `deltaK_ij`, `deltaK_Q`, `deltaK_Y`, `deltaK_W`: repaired $4\mathrm{D}$ coproduct components
  derived via `deltaK_eq_deformedAdd1` (lines 449–460).
- Genuine-carrier counterexamples in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` and over
  `Fin 6 → Fin 6 → ℂ` to the errata in lines 453–486.
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. 4D index lowering and `deformedMetric` contraction helpers -/

section LoweringHelpers

private theorem sum_eta4_col_eq_lower4 {R A : Type*} [Ring R] [AddCommGroup A] [Module R A]
    (v : Fin 4 → A) (k : Fin 4) : (∑ l : Fin 4, eta4 R l k • v l) = lower4 v k := by
  fin_cases k <;> simp

private theorem sum_eta4_smul_comm {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (c : R) (v : Fin 4 → A) (k : Fin 4) :
    (∑ l : Fin 4, (eta4 R l k * c) • v l) = c • lower4 v k := by
  rw [← sum_eta4_col_eq_lower4 (R := R) v k, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]

private theorem sum_mul_smul_comm {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (f : Fin 4 → R) (c : R) (v : Fin 4 → A) :
    (∑ l : Fin 4, (f l * c) • v l) = c • ∑ l : Fin 4, f l • v l := by
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, mul_comm]

private theorem sum_smul_mul_lower4 {R U : Type*} [Ring R] [NonUnitalNonAssocRing U]
    [Module R U] (c : R) (u w : Fin 4 → U) :
    ∑ k : Fin 4, c • (u k * lower4 w k) = ∑ k : Fin 4, c • (lower4 u k * w k) := by
  simp only [← Finset.smul_sum, lower4_apply, Fin.sum_univ_four, Fin.isValue]; simp

private theorem self_eq_zero_of_antisymm {R U : Type*} [CommRing R] [Invertible (2 : R)]
    [Ring U] [Algebra R U] {s : Fin 6 → Fin 6 → U} (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ)
    (μ : Fin 6) : s μ μ = 0 := by
  have h2 : (2 : R) • s μ μ = 0 := by rw [two_smul]; nth_rw 2 [hs μ μ]; exact add_neg_cancel _
  simpa [smul_smul] using congrArg (fun y => ⅟(2 : R) • y) h2

private theorem entry_castAdd_four {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    {β βInv : R} (hβ : β * βInv = 1) (s : Fin 6 → Fin 6 → U) (i : Fin 4) :
    s (i.castAdd 2) 4 = β • heisQ βInv s i := by rw [heisQ_apply, smul_smul, hβ, one_smul]
private theorem entry_castAdd_five {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    {α αInv : R} (hα : α * αInv = 1) (s : Fin 6 → Fin 6 → U) (i : Fin 4) :
    s (i.castAdd 2) 5 = α • heisY αInv s i := by rw [heisY_apply, smul_smul, hα, one_smul]
private theorem entry_four_five {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    {α αInv β βInv : R} (hα : α * αInv = 1) (hβ : β * βInv = 1) (s : Fin 6 → Fin 6 → U) :
    s 4 5 = (α * β) • heisW αInv βInv s := by
  rw [heisW_apply, smul_smul,
    show α * β * (αInv * βInv) = (α * αInv) * (β * βInv) by ring, hα, hβ, mul_one, one_smul]
private theorem entry_four_castAdd {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    {β βInv : R} (hβ : β * βInv = 1) {s : Fin 6 → Fin 6 → U}
    (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ) (i : Fin 4) :
    s 4 (i.castAdd 2) = -(β • heisQ βInv s i) := by rw [hs 4 _, entry_castAdd_four hβ s i]
private theorem entry_five_castAdd {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    {α αInv : R} (hα : α * αInv = 1) {s : Fin 6 → Fin 6 → U}
    (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ) (i : Fin 4) :
    s 5 (i.castAdd 2) = -(α • heisY αInv s i) := by rw [hs 5 _, entry_castAdd_five hα s i]
private theorem entry_five_four {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    {α αInv β βInv : R} (hα : α * αInv = 1) (hβ : β * βInv = 1) {s : Fin 6 → Fin 6 → U}
    (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ) :
    s 5 4 = -((α * β) • heisW αInv βInv s) := by rw [hs 5 4, entry_four_five hα hβ s]

section LowerCastAdd
variable {R U : Type*} [CommRing R] [Ring U] [Algebra R U] (A B r : R) (a b : Fin 4 → R)
variable {α αInv β βInv : R} (hα : α * αInv = 1) (hβ : β * βInv = 1) (t : Fin 6 → Fin 6 → U)
include hα hβ

private theorem lower_deformed_castAdd_castAdd (j k : Fin 4) :
    lowerSecondIndex (deformedMetric A B r a b) t (j.castAdd 2) (k.castAdd 2) =
      lower4 (fun l => yangM t j l) k +
        (β * a k) • heisQ βInv t j + (α * b k) • heisY αInv t j := by
  rw [lowerSecondIndex_apply, sum_fin6_split]
  simp only [deformedMetric_apply_castAdd, deformedMetric_apply_four_castAdd,
    deformedMetric_apply_five_castAdd, entry_castAdd_four hβ t j, entry_castAdd_five hα t j,
    smul_smul, ← yangM_def, sum_eta4_col_eq_lower4, mul_comm (a k) β, mul_comm (b k) α]

private theorem lower_deformed_castAdd_four (j : Fin 4) :
    lowerSecondIndex (deformedMetric A B r a b) t (j.castAdd 2) 4 =
      (∑ l : Fin 4, a l • yangM t j l) + (β * aTilde A a) • heisQ βInv t j +
        (α * rhoTilde A B r a b) • heisY αInv t j := by
  rw [lowerSecondIndex_apply, sum_fin6_split]
  simp only [deformedMetric_apply_castAdd_four, deformedMetric_apply_four_four,
    deformedMetric_apply_five_four, entry_castAdd_four hβ t j, entry_castAdd_five hα t j,
    smul_smul, ← yangM_def, mul_comm (aTilde A a) β, mul_comm (rhoTilde A B r a b) α]

private theorem lower_deformed_castAdd_five (j : Fin 4) :
    lowerSecondIndex (deformedMetric A B r a b) t (j.castAdd 2) 5 =
      (∑ l : Fin 4, b l • yangM t j l) + (β * rhoTilde A B r a b) • heisQ βInv t j +
        (α * bTilde B b) • heisY αInv t j := by
  rw [lowerSecondIndex_apply, sum_fin6_split]
  simp only [deformedMetric_apply_castAdd_five, deformedMetric_apply_four_five,
    deformedMetric_apply_five_five, entry_castAdd_four hβ t j, entry_castAdd_five hα t j,
    smul_smul, ← yangM_def, mul_comm (rhoTilde A B r a b) β, mul_comm (bTilde B b) α]
end LowerCastAdd

section Lower45
variable {R U : Type*} [CommRing R] [inst2 : Invertible (2 : R)] [Ring U] [Algebra R U]
variable (A B r : R) (a b : Fin 4 → R) {α αInv β βInv : R}
variable (hα : α * αInv = 1) (hβ : β * βInv = 1)
variable {t : Fin 6 → Fin 6 → U} (ht : ∀ μ ν : Fin 6, t μ ν = -t ν μ)
include inst2 hα hβ ht

private theorem lower_deformed_four_castAdd (k : Fin 4) :
    lowerSecondIndex (deformedMetric A B r a b) t 4 (k.castAdd 2) =
      -(β • lower4 (heisQ βInv t) k) + (β * (α * b k)) • heisW αInv βInv t := by
  rw [lowerSecondIndex_apply, sum_fin6_split, self_eq_zero_of_antisymm (R := R) ht 4]
  simp only [deformedMetric_apply_castAdd, deformedMetric_apply_four_castAdd,
    deformedMetric_apply_five_castAdd, entry_four_castAdd hβ ht, entry_four_five hα hβ t,
    smul_neg, smul_zero, add_zero, Finset.sum_neg_distrib, smul_smul, sum_eta4_smul_comm,
    show b k * (α * β) = β * (α * b k) by ring]

private theorem lower_deformed_four_four :
    lowerSecondIndex (deformedMetric A B r a b) t 4 4 =
      -(β • ∑ l : Fin 4, a l • heisQ βInv t l) +
        (β * (α * rhoTilde A B r a b)) • heisW αInv βInv t := by
  rw [lowerSecondIndex_apply, sum_fin6_split, self_eq_zero_of_antisymm (R := R) ht 4]
  simp only [deformedMetric_apply_castAdd_four, deformedMetric_apply_four_four,
    deformedMetric_apply_five_four, entry_four_castAdd hβ ht, entry_four_five hα hβ t,
    smul_neg, smul_zero, add_zero, Finset.sum_neg_distrib, smul_smul, sum_mul_smul_comm,
    show rhoTilde A B r a b * (α * β) = β * (α * rhoTilde A B r a b) by ring]

private theorem lower_deformed_four_five :
    lowerSecondIndex (deformedMetric A B r a b) t 4 5 =
      -(β • ∑ l : Fin 4, b l • heisQ βInv t l) + (β * (α * bTilde B b)) • heisW αInv βInv t := by
  rw [lowerSecondIndex_apply, sum_fin6_split, self_eq_zero_of_antisymm (R := R) ht 4]
  simp only [deformedMetric_apply_castAdd_five, deformedMetric_apply_four_five,
    deformedMetric_apply_five_five, entry_four_castAdd hβ ht, entry_four_five hα hβ t,
    smul_neg, smul_zero, add_zero, Finset.sum_neg_distrib, smul_smul, sum_mul_smul_comm,
    show bTilde B b * (α * β) = β * (α * bTilde B b) by ring]

private theorem lower_deformed_five_castAdd (k : Fin 4) :
    lowerSecondIndex (deformedMetric A B r a b) t 5 (k.castAdd 2) =
      -(α • lower4 (heisY αInv t) k) - (α * (β * a k)) • heisW αInv βInv t := by
  rw [lowerSecondIndex_apply, sum_fin6_split, self_eq_zero_of_antisymm (R := R) ht 5]
  simp only [deformedMetric_apply_castAdd, deformedMetric_apply_four_castAdd,
    deformedMetric_apply_five_castAdd, entry_five_castAdd hα ht, entry_five_four hα hβ ht,
    smul_neg, smul_zero, add_zero, Finset.sum_neg_distrib, smul_smul, sub_eq_add_neg,
    sum_eta4_smul_comm, show a k * (α * β) = α * (β * a k) by ring]

private theorem lower_deformed_five_four :
    lowerSecondIndex (deformedMetric A B r a b) t 5 4 =
      -(α • ∑ l : Fin 4, a l • heisY αInv t l) - (α * (β * aTilde A a)) • heisW αInv βInv t := by
  rw [lowerSecondIndex_apply, sum_fin6_split, self_eq_zero_of_antisymm (R := R) ht 5]
  simp only [deformedMetric_apply_castAdd_four, deformedMetric_apply_four_four,
    deformedMetric_apply_five_four, entry_five_castAdd hα ht, entry_five_four hα hβ ht,
    smul_neg, smul_zero, add_zero, Finset.sum_neg_distrib, smul_smul, sub_eq_add_neg,
    sum_mul_smul_comm, show aTilde A a * (α * β) = α * (β * aTilde A a) by ring]

private theorem lower_deformed_five_five :
    lowerSecondIndex (deformedMetric A B r a b) t 5 5 =
      -(α • ∑ l : Fin 4, b l • heisY αInv t l) -
        (α * (β * rhoTilde A B r a b)) • heisW αInv βInv t := by
  rw [lowerSecondIndex_apply, sum_fin6_split, self_eq_zero_of_antisymm (R := R) ht 5]
  simp only [deformedMetric_apply_castAdd_five, deformedMetric_apply_four_five,
    deformedMetric_apply_five_five, entry_five_castAdd hα ht, entry_five_four hα hβ ht,
    smul_neg, smul_zero, add_zero, Finset.sum_neg_distrib, smul_smul, sub_eq_add_neg,
    sum_mul_smul_comm, show rhoTilde A B r a b * (α * β) = α * (β * rhoTilde A B r a b) by ring]
end Lower45

end LoweringHelpers

/-! ### 2. Noncommutative 4D components of `deformedAdd1 g s t` (lines 474–484) -/

section DeformedAdd1Components

private theorem inv_half_1 {R : Type*} [CommRing R] [Invertible (2 : R)] {x xInv : R}
    (hx : x * xInv = 1) : xInv * (⅟(2 : R) * x) = ⅟(2 : R) := by
  rw [mul_left_comm, mul_comm xInv x, hx, mul_one]
private theorem inv_half_mul {R : Type*} [CommRing R] [Invertible (2 : R)] {x xInv : R}
    (hx : x * xInv = 1) (c : R) : xInv * (⅟(2 : R) * (x * c)) = ⅟(2 : R) * c := by
  calc xInv * (⅟(2 : R) * (x * c)) = (xInv * (⅟(2 : R) * x)) * c := by ring
  _ = ⅟(2 : R) * c := by rw [inv_half_1 hx]
private theorem inv_half_mid {R : Type*} [CommRing R] [Invertible (2 : R)] {x xInv : R}
    (hx : x * xInv = 1) (c d : R) : xInv * (⅟(2 : R) * (c * (x * d))) = ⅟(2 : R) * (c * d) := by
  calc xInv * (⅟(2 : R) * (c * (x * d))) = (xInv * (⅟(2 : R) * x)) * (c * d) := by ring
  _ = ⅟(2 : R) * (c * d) := by rw [inv_half_1 hx]
private theorem inv_half_pair {R : Type*} [CommRing R] [Invertible (2 : R)] {x xInv : R}
    (hx : x * xInv = 1) (c : R) : xInv * (⅟(2 : R) * (c * x)) = ⅟(2 : R) * c := by
  rw [mul_comm c x, inv_half_mul hx]

/-- The $(i, j)$ Lorentz component of `deformedAdd1 (deformedMetric A B r a b) s t` (eqs.
474–475), valid in any $R$-algebra `U` without assuming `s` and `t` commute. -/
theorem deformedAdd1_ij {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (A B r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) (s t : Fin 6 → Fin 6 → U) (i j : Fin 4) :
    let s_ij := yangM s; let t_ij := yangM t; let s4 := heisQ βInv s; let t4 := heisQ βInv t
    let sbar := heisY αInv s; let tbar := heisY αInv t
    let term : Fin 4 → Fin 4 → U := fun u v =>
      (∑ k : Fin 4, s_ij u k * lower4 (fun l => t_ij v l) k) +
        (β ^ 2 * aTilde A a) • (s4 u * t4 v) + (α ^ 2 * bTilde B b) • (sbar u * tbar v) +
        (α * β * rhoTilde A B r a b) • (s4 u * tbar v + sbar u * t4 v) +
        β • ∑ k : Fin 4, a k • (s_ij u k * t4 v + s4 u * t_ij v k) +
        α • ∑ k : Fin 4, b k • (s_ij u k * tbar v + sbar u * t_ij v k)
    yangM (deformedAdd1 (deformedMetric A B r a b) s t) i j =
      s_ij i j + t_ij i j - ⅟(2 : R) • (term i j - term j i) := by
  dsimp only
  have hprod : ∀ u v : Fin 4,
      (∑ γ : Fin 6, s (u.castAdd 2) γ * lowerSecondIndex (deformedMetric A B r a b) t
        (v.castAdd 2) γ) =
      (∑ k : Fin 4, yangM s u k * lower4 (fun l => yangM t v l) k) +
        (β ^ 2 * aTilde A a) • (heisQ βInv s u * heisQ βInv t v) +
        (α ^ 2 * bTilde B b) • (heisY αInv s u * heisY αInv t v) +
        (α * β * rhoTilde A B r a b) •
          (heisQ βInv s u * heisY αInv t v + heisY αInv s u * heisQ βInv t v) +
        β • ∑ k : Fin 4, a k • (yangM s u k * heisQ βInv t v + heisQ βInv s u * yangM t v k) +
        α • ∑ k : Fin 4, b k • (yangM s u k * heisY αInv t v + heisY αInv s u * yangM t v k) := by
    intro u v
    rw [sum_fin6_split, entry_castAdd_four hβ s u, entry_castAdd_five hα s u]
    simp_rw [lower_deformed_castAdd_castAdd A B r a b hα hβ t v,
      lower_deformed_castAdd_four A B r a b hα hβ t v,
      lower_deformed_castAdd_five A B r a b hα hβ t v]
    simp only [mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.smul_sum, smul_smul, smul_add, mul_assoc, sq, ← yangM_def]
    rw [mul_comm (aTilde A a) β, mul_comm (bTilde B b) α, mul_comm (rhoTilde A B r a b) β,
      mul_comm (rhoTilde A B r a b) α, mul_left_comm β α (rhoTilde A B r a b)]
    simp_rw [show ∀ k, a k * β = β * a k from fun _ => mul_comm _ _,
      show ∀ k, b k * α = α * b k from fun _ => mul_comm _ _]
    module
  rw [yangM_def, deformedAdd1_def, deformedAddParam_apply, one_mul, Finset.sum_sub_distrib,
    hprod i j, hprod j i]; rfl

/-- Repaired $4\mathrm{D}$ component $\mathcal{D}^i(s, t) = \beta^{-1}\mathcal{D}^{i4}(s, t)$
(correcting eqs. 477–478), valid in any $R$-algebra `U` without assuming `s` and `t` commute. -/
theorem deformedAdd1_4 {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (A B r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) {s t : Fin 6 → Fin 6 → U}
    (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ) (ht : ∀ μ ν : Fin 6, t μ ν = -t ν μ) (i : Fin 4) :
    let s_ij := yangM s; let t_ij := yangM t; let s4 := heisQ βInv s; let t4 := heisQ βInv t
    let s_ := lower4 s4; let t_ := lower4 t4; let sbar := heisY αInv s
    let tbar := heisY αInv t; let s0 := heisW αInv βInv s; let t0 := heisW αInv βInv t
    heisQ βInv (deformedAdd1 (deformedMetric A B r a b) s t) i =
      s4 i + t4 i - ⅟(2 : R) •
        (-(∑ k : Fin 4, (s_ij i k * t_ k - s_ k * t_ij i k)) +
          (α * β * rhoTilde A B r a b) • (s4 i * t0 - s0 * t4 i) +
          (α ^ 2 * bTilde B b) • (sbar i * t0 - s0 * tbar i) +
          α • ∑ k : Fin 4, b k • (s_ij i k * t0 - s0 * t_ij i k) +
          β • ∑ k : Fin 4, a k • (s4 k * t4 i - s4 i * t4 k) +
          α • ∑ k : Fin 4, b k • (s4 k * tbar i - sbar i * t4 k)) := by
  dsimp only
  rw [heisQ_apply, deformedAdd1_def, deformedAddParam_apply, one_mul, Finset.sum_sub_distrib,
    smul_sub, smul_add, ← heisQ_apply, ← heisQ_apply]
  refine congrArg (heisQ βInv s i + heisQ βInv t i - ·) ?_
  simp only [sum_fin6_split, self_eq_zero_of_antisymm (R := R) hs 4, zero_mul, add_zero,
    entry_castAdd_four hβ s, entry_castAdd_five hα s, entry_four_castAdd hβ hs,
    entry_four_five hα hβ s, lower_deformed_four_castAdd A B r a b hα hβ ht,
    lower_deformed_four_four A B r a b hα hβ ht, lower_deformed_four_five A B r a b hα hβ ht,
    lower_deformed_castAdd_castAdd A B r a b hα hβ t i,
    lower_deformed_castAdd_five A B r a b hα hβ t i]
  simp only [mul_add, mul_neg, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.smul_sum, smul_add, smul_sub, smul_neg, smul_smul, mul_assoc, sq, ← yangM_def,
    inv_half_1 hβ, inv_half_mul hβ]
  have hb1 : ∀ x, βInv * (⅟(2 : R) * (α * (b x * β))) = ⅟(2 : R) * (α * b x) := fun x => by
    calc _ = (β * βInv) * (⅟(2 : R) * (α * b x)) := by ring
      _ = ⅟(2 : R) * (α * b x) := by rw [hβ, one_mul]
  have hb2 : ∀ x, βInv * (⅟(2 : R) * (b x * (α * β))) = ⅟(2 : R) * (α * b x) := fun x => by
    calc _ = (β * βInv) * (⅟(2 : R) * (α * b x)) := by ring
      _ = ⅟(2 : R) * (α * b x) := by rw [hβ, one_mul]
  have hb3 : βInv * (⅟(2 : R) * (α * (bTilde B b * (α * β)))) =
      ⅟(2 : R) * (α * (α * bTilde B b)) := by
    calc _ = (β * βInv) * (⅟(2 : R) * (α * (α * bTilde B b))) := by ring
      _ = ⅟(2 : R) * (α * (α * bTilde B b)) := by rw [hβ, one_mul]
  rw [sum_smul_mul_lower4, sum_smul_mul_lower4, hb3, mul_comm (bTilde B b) α,
    show rhoTilde A B r a b * (α * β) = α * (β * rhoTilde A B r a b) by ring]
  simp_rw [hb1, hb2, show ∀ k, a k * β = β * a k from fun _ => mul_comm _ _,
    show ∀ k, b k * α = α * b k from fun _ => mul_comm _ _]
  module

/-- Repaired $4\mathrm{D}$ component $\bar{\mathcal{D}}^i(s, t) = \alpha^{-1}\mathcal{D}^{i5}(s, t)$
(correcting eqs. 480–481), valid in any $R$-algebra `U` without assuming `s` and `t` commute. -/
theorem deformedAdd1_bar4 {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (A B r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) {s t : Fin 6 → Fin 6 → U}
    (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ) (ht : ∀ μ ν : Fin 6, t μ ν = -t ν μ) (i : Fin 4) :
    let s_ij := yangM s; let t_ij := yangM t; let s4 := heisQ βInv s; let t4 := heisQ βInv t
    let sbar := heisY αInv s; let tbar := heisY αInv t; let sbar_ := lower4 sbar
    let tbar_ := lower4 tbar; let s0 := heisW αInv βInv s; let t0 := heisW αInv βInv t
    heisY αInv (deformedAdd1 (deformedMetric A B r a b) s t) i =
      sbar i + tbar i - ⅟(2 : R) •
        (-(∑ k : Fin 4, (s_ij i k * tbar_ k - sbar_ k * t_ij i k)) -
          (α * β * rhoTilde A B r a b) • (sbar i * t0 - s0 * tbar i) -
          (β ^ 2 * aTilde A a) • (s4 i * t0 - s0 * t4 i) -
          β • ∑ k : Fin 4, a k • (s_ij i k * t0 - s0 * t_ij i k) +
          β • ∑ k : Fin 4, a k • (sbar k * t4 i - s4 i * tbar k) +
          α • ∑ k : Fin 4, b k • (sbar k * tbar i - sbar i * tbar k)) := by
  dsimp only
  rw [heisY_apply, deformedAdd1_def, deformedAddParam_apply, one_mul, Finset.sum_sub_distrib,
    smul_sub, smul_add, ← heisY_apply, ← heisY_apply]
  refine congrArg (heisY αInv s i + heisY αInv t i - ·) ?_
  simp only [sum_fin6_split, self_eq_zero_of_antisymm (R := R) hs 5, zero_mul, add_zero,
    entry_castAdd_four hβ s, entry_castAdd_five hα s, entry_five_castAdd hα hs,
    entry_five_four hα hβ hs, lower_deformed_five_castAdd A B r a b hα hβ ht,
    lower_deformed_five_four A B r a b hα hβ ht, lower_deformed_five_five A B r a b hα hβ ht,
    lower_deformed_castAdd_castAdd A B r a b hα hβ t i,
    lower_deformed_castAdd_four A B r a b hα hβ t i,
    lower_deformed_castAdd_five A B r a b hα hβ t i]
  simp only [mul_add, mul_sub, mul_neg, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.smul_sum, smul_add, smul_sub, smul_neg, smul_smul, mul_assoc, sq, ← yangM_def,
    inv_half_1 hα, inv_half_mul hα, inv_half_mid hα]
  have ha1 : ∀ x, αInv * (⅟(2 : R) * (β * (a x * α))) = ⅟(2 : R) * (β * a x) := fun x => by
    calc _ = (α * αInv) * (⅟(2 : R) * (β * a x)) := by ring
      _ = ⅟(2 : R) * (β * a x) := by rw [hα, one_mul]
  have ha2 : αInv * (⅟(2 : R) * (β * (aTilde A a * (α * β)))) =
      ⅟(2 : R) * (β ^ 2 * aTilde A a) := by
    calc _ = (α * αInv) * (⅟(2 : R) * (β ^ 2 * aTilde A a)) := by ring
      _ = ⅟(2 : R) * (β ^ 2 * aTilde A a) := by rw [hα, one_mul]
  rw [sum_smul_mul_lower4, sum_smul_mul_lower4,
    show β * (rhoTilde A B r a b * α) = α * (β * rhoTilde A B r a b) by ring]
  simp_rw [ha1, ha2, show ∀ k, a k * β = β * a k from fun _ => mul_comm _ _,
    show ∀ k, b k * α = α * b k from fun _ => mul_comm _ _]
  module

/-- Repaired scalar component $\mathcal{D}(s, t) = (\alpha\beta)^{-1}\mathcal{D}^{45}(s, t)$
(correcting eq. 483), valid in any $R$-algebra `U` without assuming `s` and `t` commute. -/
theorem deformedAdd1_scalar {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (A B r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) {s t : Fin 6 → Fin 6 → U}
    (hs : ∀ μ ν : Fin 6, s μ ν = -s ν μ) (ht : ∀ μ ν : Fin 6, t μ ν = -t ν μ) :
    let s4 := heisQ βInv s; let t4 := heisQ βInv t; let t_ := lower4 t4
    let sbar := heisY αInv s; let tbar := heisY αInv t; let tbar_ := lower4 tbar
    let s0 := heisW αInv βInv s; let t0 := heisW αInv βInv t
    heisW αInv βInv (deformedAdd1 (deformedMetric A B r a b) s t) =
      s0 + t0 - ⅟(2 : R) •
        ((∑ k : Fin 4, (s4 k * tbar_ k - sbar k * t_ k)) +
          β • ∑ k : Fin 4, a k • (s4 k * t0 - s0 * t4 k) +
          α • ∑ k : Fin 4, b k • (sbar k * t0 - s0 * tbar k)) := by
  dsimp only
  rw [heisW_apply, deformedAdd1_def, deformedAddParam_apply, one_mul, Finset.sum_sub_distrib,
    smul_sub, smul_add, ← heisW_apply, ← heisW_apply]
  refine congrArg (heisW αInv βInv s + heisW αInv βInv t - ·) ?_
  simp only [sum_fin6_split, self_eq_zero_of_antisymm (R := R) hs 4,
    self_eq_zero_of_antisymm (R := R) hs 5, zero_mul, add_zero, entry_four_castAdd hβ hs,
    entry_four_five hα hβ s, entry_five_castAdd hα hs, entry_five_four hα hβ hs,
    lower_deformed_five_castAdd A B r a b hα hβ ht, lower_deformed_five_five A B r a b hα hβ ht,
    lower_deformed_four_castAdd A B r a b hα hβ ht, lower_deformed_four_four A B r a b hα hβ ht,
    mul_add, mul_sub, mul_neg, neg_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.smul_sum, smul_add, smul_sub, smul_neg, smul_smul, mul_assoc, inv_half_mul hβ,
    inv_half_mid hβ, inv_half_pair hβ, inv_half_1 hα, inv_half_mul hα, inv_half_mid hα]
  have hb : ∀ k, αInv * (βInv * (⅟(2 : R) * (α * (b k * (α * β))))) = ⅟(2 : R) * (α * b k) :=
    fun k => by calc
      _ = (α * αInv) * (β * βInv) * (⅟(2 : R) * (α * b k)) := by ring
      _ = ⅟(2 : R) * (α * b k) := by rw [hα, hβ, one_mul, one_mul]
  simp_rw [hb, show ∀ k, a k * β = β * a k from fun _ => mul_comm _ _,
    show ∀ k, b k * α = α * b k from fun _ => mul_comm _ _]
  module

end DeformedAdd1Components

/-! ### 3. 4D components of the coproduct `deltaK g K` (lines 449–460) -/

section DeltaKComponents

private theorem tmul_antisymm {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    {K : Fin 6 → Fin 6 → U} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (μ ν : Fin 6) :
    K μ ν ⊗ₜ[R] (1 : U) = -(K ν μ ⊗ₜ[R] (1 : U)) := by rw [hK μ ν, TensorProduct.neg_tmul]
private theorem one_tmul_antisymm {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    {K : Fin 6 → Fin 6 → U} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (μ ν : Fin 6) :
    (1 : U) ⊗ₜ[R] K μ ν = -((1 : U) ⊗ₜ[R] K ν μ) := by rw [hK μ ν, TensorProduct.tmul_neg]
private theorem heisQ_tmul_one_fun {R U : Type*} [CommRing R] [Ring U] [Algebra R U] (c : R)
    (K : Fin 6 → Fin 6 → U) :
    heisQ c (fun a b => K a b ⊗ₜ[R] (1 : U)) = fun i => heisQ c K i ⊗ₜ[R] (1 : U) := by
  funext i; simp [heisQ_apply, TensorProduct.smul_tmul']
private theorem heisQ_one_tmul_fun {R U : Type*} [CommRing R] [Ring U] [Algebra R U] (c : R)
    (K : Fin 6 → Fin 6 → U) :
    heisQ c (fun a b => (1 : U) ⊗ₜ[R] K a b) = fun i => (1 : U) ⊗ₜ[R] heisQ c K i := by
  funext i; simp [heisQ_apply, TensorProduct.tmul_smul]
private theorem heisY_tmul_one_fun {R U : Type*} [CommRing R] [Ring U] [Algebra R U] (c : R)
    (K : Fin 6 → Fin 6 → U) :
    heisY c (fun a b => K a b ⊗ₜ[R] (1 : U)) = fun i => heisY c K i ⊗ₜ[R] (1 : U) := by
  funext i; simp [heisY_apply, TensorProduct.smul_tmul']
private theorem heisY_one_tmul_fun {R U : Type*} [CommRing R] [Ring U] [Algebra R U] (c : R)
    (K : Fin 6 → Fin 6 → U) :
    heisY c (fun a b => (1 : U) ⊗ₜ[R] K a b) = fun i => (1 : U) ⊗ₜ[R] heisY c K i := by
  funext i; simp [heisY_apply, TensorProduct.tmul_smul]
private theorem heisW_tmul_one {R U : Type*} [CommRing R] [Ring U] [Algebra R U] (c d : R)
    (K : Fin 6 → Fin 6 → U) :
    heisW c d (fun a b => K a b ⊗ₜ[R] (1 : U)) = heisW c d K ⊗ₜ[R] (1 : U) := by
  simp [heisW_apply, TensorProduct.smul_tmul']
private theorem heisW_one_tmul {R U : Type*} [CommRing R] [Ring U] [Algebra R U] (c d : R)
    (K : Fin 6 → Fin 6 → U) :
    heisW c d (fun a b => (1 : U) ⊗ₜ[R] K a b) = (1 : U) ⊗ₜ[R] heisW c d K := by
  simp [heisW_apply, TensorProduct.tmul_smul]
private theorem lower4_tmul_one {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    (v : Fin 4 → U) (k : Fin 4) :
    lower4 (fun i => v i ⊗ₜ[R] (1 : U)) k = lower4 v k ⊗ₜ[R] (1 : U) := by
  fin_cases k <;> simp [TensorProduct.neg_tmul]
private theorem lower4_one_tmul {R U : Type*} [CommRing R] [Ring U] [Algebra R U]
    (v : Fin 4 → U) (k : Fin 4) :
    lower4 (fun i => (1 : U) ⊗ₜ[R] v i) k = (1 : U) ⊗ₜ[R] lower4 v k := by
  fin_cases k <;> simp [TensorProduct.tmul_neg]

/-- The $(i, j)$ component of the coproduct $\Delta K^{ij}$ (eqs. 449–451). -/
theorem deltaK_ij {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (A B r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) (K : Fin 6 → Fin 6 → U) (i j : Fin 4) :
    let K_ij := yangM K; let Q := heisQ βInv K; let Y := heisY αInv K
    let term : Fin 4 → Fin 4 → U ⊗[R] U := fun u v =>
      (∑ k : Fin 4, K_ij u k ⊗ₜ[R] lower4 (fun l => K_ij v l) k) +
        (β ^ 2 * aTilde A a) • (Q u ⊗ₜ[R] Q v) + (α ^ 2 * bTilde B b) • (Y u ⊗ₜ[R] Y v) +
        (α * β * rhoTilde A B r a b) • (Q u ⊗ₜ[R] Y v + Y u ⊗ₜ[R] Q v) +
        β • ∑ k : Fin 4, a k • (K_ij u k ⊗ₜ[R] Q v + Q u ⊗ₜ[R] K_ij v k) +
        α • ∑ k : Fin 4, b k • (K_ij u k ⊗ₜ[R] Y v + Y u ⊗ₜ[R] K_ij v k)
    yangM (deltaK (deformedMetric A B r a b) K) i j =
      deltaZero (R := R) (K_ij i j) - ⅟(2 : R) • (term i j - term j i) := by
  dsimp only
  let KL : Fin 6 → Fin 6 → U ⊗[R] U := fun x y => K x y ⊗ₜ[R] 1
  let KR : Fin 6 → Fin 6 → U ⊗[R] U := fun x y => 1 ⊗ₜ[R] K x y
  rw [yangM_def, deltaK_eq_deformedAdd1]
  change yangM (deformedAdd1 (deformedMetric A B r a b) KL KR) i j = _
  rw [deformedAdd1_ij A B r a b α αInv β βInv hα hβ KL KR i j]
  simp only [KL, KR, yangM_def, heisQ_tmul_one_fun, heisQ_one_tmul_fun, heisY_tmul_one_fun,
    heisY_one_tmul_fun, lower4_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    one_mul, deltaZero_apply]

/-- Repaired coproduct $\Delta Q^i$ (correcting eqs. 453–454). -/
theorem deltaK_Q {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (A B r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1)
    {K : Fin 6 → Fin 6 → U} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (i : Fin 4) :
    let K_ij := yangM K; let Q := heisQ βInv K; let Q_ := lower4 Q
    let Y := heisY αInv K; let W := heisW αInv βInv K
    heisQ βInv (deltaK (deformedMetric A B r a b) K) i =
      deltaZero (R := R) (Q i) - ⅟(2 : R) •
        (-(∑ k : Fin 4, (K_ij i k ⊗ₜ[R] Q_ k - Q_ k ⊗ₜ[R] K_ij i k)) +
          (α * β * rhoTilde A B r a b) • (Q i ⊗ₜ[R] W - W ⊗ₜ[R] Q i) +
          (α ^ 2 * bTilde B b) • (Y i ⊗ₜ[R] W - W ⊗ₜ[R] Y i) +
          α • ∑ k : Fin 4, b k • (K_ij i k ⊗ₜ[R] W - W ⊗ₜ[R] K_ij i k) +
          β • ∑ k : Fin 4, a k • (Q k ⊗ₜ[R] Q i - Q i ⊗ₜ[R] Q k) +
          α • ∑ k : Fin 4, b k • (Q k ⊗ₜ[R] Y i - Y i ⊗ₜ[R] Q k)) := by
  dsimp only
  have hq := deformedAdd1_4 A B r a b α αInv β βInv hα hβ
    (tmul_antisymm (R := R) hK) (one_tmul_antisymm (R := R) hK) i
  dsimp only at hq; conv_lhs at hq => rw [heisQ_apply]
  rw [heisQ_apply, deltaK_eq_deformedAdd1, hq]
  simp only [yangM_def, heisQ_tmul_one_fun, heisQ_one_tmul_fun, heisY_tmul_one_fun,
    heisY_one_tmul_fun, heisW_tmul_one, heisW_one_tmul, lower4_tmul_one, lower4_one_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, deltaZero_apply]

/-- Repaired coproduct $\Delta Y^i$ (correcting eqs. 456–457). -/
theorem deltaK_Y {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (A B r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1)
    {K : Fin 6 → Fin 6 → U} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (i : Fin 4) :
    let K_ij := yangM K; let Q := heisQ βInv K; let Y := heisY αInv K
    let Y_ := lower4 Y; let W := heisW αInv βInv K
    heisY αInv (deltaK (deformedMetric A B r a b) K) i =
      deltaZero (R := R) (Y i) - ⅟(2 : R) •
        (-(∑ k : Fin 4, (K_ij i k ⊗ₜ[R] Y_ k - Y_ k ⊗ₜ[R] K_ij i k)) -
          (α * β * rhoTilde A B r a b) • (Y i ⊗ₜ[R] W - W ⊗ₜ[R] Y i) -
          (β ^ 2 * aTilde A a) • (Q i ⊗ₜ[R] W - W ⊗ₜ[R] Q i) -
          β • ∑ k : Fin 4, a k • (K_ij i k ⊗ₜ[R] W - W ⊗ₜ[R] K_ij i k) +
          β • ∑ k : Fin 4, a k • (Y k ⊗ₜ[R] Q i - Q i ⊗ₜ[R] Y k) +
          α • ∑ k : Fin 4, b k • (Y k ⊗ₜ[R] Y i - Y i ⊗ₜ[R] Y k)) := by
  dsimp only
  have hy := deformedAdd1_bar4 A B r a b α αInv β βInv hα hβ
    (tmul_antisymm (R := R) hK) (one_tmul_antisymm (R := R) hK) i
  dsimp only at hy; conv_lhs at hy => rw [heisY_apply]
  rw [heisY_apply, deltaK_eq_deformedAdd1, hy]
  simp only [yangM_def, heisQ_tmul_one_fun, heisQ_one_tmul_fun, heisY_tmul_one_fun,
    heisY_one_tmul_fun, heisW_tmul_one, heisW_one_tmul, lower4_tmul_one, lower4_one_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, deltaZero_apply]

/-- Repaired coproduct $\Delta W$ (correcting eq. 459). -/
theorem deltaK_W {R U : Type*} [CommRing R] [Invertible (2 : R)] [Ring U] [Algebra R U]
    (A B r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1)
    {K : Fin 6 → Fin 6 → U} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) :
    let Q := heisQ βInv K; let Q_ := lower4 Q; let Y := heisY αInv K
    let Y_ := lower4 Y; let W := heisW αInv βInv K
    heisW αInv βInv (deltaK (deformedMetric A B r a b) K) =
      deltaZero (R := R) W - ⅟(2 : R) •
        ((∑ k : Fin 4, (Q k ⊗ₜ[R] Y_ k - Y k ⊗ₜ[R] Q_ k)) +
          β • ∑ k : Fin 4, a k • (Q k ⊗ₜ[R] W - W ⊗ₜ[R] Q k) +
          α • ∑ k : Fin 4, b k • (Y k ⊗ₜ[R] W - W ⊗ₜ[R] Y k)) := by
  dsimp only
  have hw := deformedAdd1_scalar A B r a b α αInv β βInv hα hβ
    (tmul_antisymm (R := R) hK) (one_tmul_antisymm (R := R) hK)
  dsimp only at hw; conv_lhs at hw => rw [heisW_apply]
  rw [heisW_apply, deltaK_eq_deformedAdd1, hw]
  simp only [heisQ_tmul_one_fun, heisQ_one_tmul_fun, heisY_tmul_one_fun, heisY_one_tmul_fun,
    heisW_tmul_one, heisW_one_tmul, lower4_one_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, deltaZero_apply]

end DeltaKComponents

/-! ### 4. Genuine-carrier counterexamples to source discrepancies (lines 453–460, 477–486) -/

section Counterexamples

private noncomputable def weylEv (p : Pair6) : WeylAlgebra ℂ Pair6 →ₗ[ℂ] ℂ where
  toFun T := MvPolynomial.constantCoeff
    ((WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6 T) (MvPolynomial.X p))
  map_add' x y := by simp
  map_smul' c x := by simp

private noncomputable def weylTensorEv2 (p₁ p₂ : Pair6) :
    WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6 →ₗ[ℂ] ℂ :=
  (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map (weylEv p₁) (weylEv p₂))

private theorem weylEv_one (p : Pair6) : weylEv p 1 = 0 := by simp [weylEv]

private theorem weylEv_D (p q : Pair6) :
    weylEv p (WeylAlgebra.D ℂ q) = if q = p then 1 else 0 := by
  simp only [weylEv, LinearMap.coe_mk, AddHom.coe_mk, WeylAlgebra.toPolynomialEndAlgHom_D,
    MvPolynomial.weylPderiv_apply, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases h : p = q
  · subst h; simp
  · have h' : q ≠ p := Ne.symm h
    simp [h, h']

private theorem weylEv_weylHeisK (p : Pair6) (μ ν : Fin 6) :
    weylEv p (weylHeisK ℂ Complex.I μ ν) =
      if (μ, ν) = p.1 then -Complex.I else if (ν, μ) = p.1 then Complex.I else 0 := by
  have hlt : ∀ {a b : Fin 6}, a < b → weylEv p (weylHeisK ℂ Complex.I a b) =
      if (a, b) = p.1 then -Complex.I else if (b, a) = p.1 then Complex.I else 0 := by
    intro a b hab
    have hne : (b, a) ≠ p.1 := fun h => lt_asymm hab (by have hp := p.2; rw [← h] at hp; exact hp)
    rw [weylHeisK_apply_lt ℂ Complex.I hab, map_smul, weylEv_D, smul_eq_mul]
    simp only [hne, ↓reduceIte]
    by_cases hp : ⟨(a, b), hab⟩ = p
    · subst hp; simp
    · have h2 : (a, b) ≠ p.1 := fun h1 => hp (Subtype.ext h1)
      simp [h2, hp]
  rcases lt_trichotomy μ ν with h | rfl | h
  · exact hlt h
  · have hne : (μ, μ) ≠ p.1 := fun h => lt_irrefl μ (by have hp := p.2; rw [← h] at hp; exact hp)
    simp [weylEv, hne]
  · rw [(weylHeis_isHeisenbergPair (R := ℂ) Complex.I).k_antisymm μ ν, map_neg, hlt h]
    have hne : (μ, ν) ≠ p.1 := fun h2 => lt_asymm h (by have hp := p.2; rw [← h2] at hp; exact hp)
    split_ifs <;> simp_all

private theorem weylEv_lower4 (p : Pair6) (v : Fin 4 → WeylAlgebra ℂ Pair6) (k : Fin 4) :
    weylEv p (lower4 v k) = if k = 0 then (-1 : ℂ) * weylEv p (v 0) else weylEv p (v k) := by
  fin_cases k <;> simp

private theorem skewBasis_antisymm {μ₀ ν₀ : Fin 6} (hne : μ₀ ≠ ν₀) (μ ν : Fin 6) :
    (if μ = μ₀ ∧ ν = ν₀ then (1 : ℂ) else if μ = ν₀ ∧ ν = μ₀ then -1 else 0) =
      -(if ν = μ₀ ∧ μ = ν₀ then (1 : ℂ) else if ν = ν₀ ∧ μ = μ₀ then -1 else 0) := by
  split_ifs <;> simp_all

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to
eq. (453) of `arXiv:2404.01792v1` (sign flip on $K^{ik}\otimes Q_k - Q_k\otimes K^{ik}$ and
missing $a_k, b_k$ terms). -/
theorem deltaK_Q_eq453_paper_counterexample :
    let a : Fin 4 → ℂ := ![0, 1, 0, 0]
    let K := weylHeisK ℂ Complex.I; let K_ij := yangM K
    let Q := heisQ (1 : ℂ) K; let Y := heisY (1 : ℂ) K; let W := heisW (1 : ℂ) 1 K
    IsHeisenbergPair Complex.I (weylHeisX ℂ) K ∧
      (heisQ (1 : ℂ) (deltaK (deformedMetric (1 : ℂ) 1 0 0 0) K) 1 ≠
        deltaZero (R := ℂ) (Q 1) - ⅟(2 : ℂ) •
          ((∑ k : Fin 4, (K_ij 1 k ⊗ₜ[ℂ] lower4 Q k - lower4 Q k ⊗ₜ[ℂ] K_ij 1 k)) +
            ((1 : ℂ) * 1 * rhoTilde 1 1 0 0 0) • (Q 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Q 1) +
            ((1 : ℂ) ^ 2 * bTilde 1 0) • (Y 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Y 1) +
            (1 : ℂ) • ∑ k : Fin 4, (0 : Fin 4 → ℂ) k • (K_ij 1 k ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] K_ij 1 k))) ∧
      (heisQ (1 : ℂ) (deltaK (deformedMetric (1 : ℂ) 1 0 a 0) K) 2 ≠
        deltaZero (R := ℂ) (Q 2) - ⅟(2 : ℂ) •
          (-(∑ k : Fin 4, (K_ij 2 k ⊗ₜ[ℂ] lower4 Q k - lower4 Q k ⊗ₜ[ℂ] K_ij 2 k)) +
            ((1 : ℂ) * 1 * rhoTilde 1 1 0 a 0) • (Q 2 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Q 2) +
            ((1 : ℂ) ^ 2 * bTilde 1 0) • (Y 2 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Y 2) +
            (1 : ℂ) • ∑ k : Fin 4, (0 : Fin 4 → ℂ) k • (K_ij 2 k ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] K_ij 2 k))) := by
  intro a; have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, fun h1 => ?_, fun h2 => ?_⟩
  · rw [deltaK_Q (1 : ℂ) 1 0 0 0 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm 1] at h1
    have hev := congrArg (weylTensorEv2 ⟨(1, 2), by decide⟩ ⟨(2, 4), by decide⟩) h1
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply, deltaZero_apply, weylEv_lower4,
      heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four, invOf_eq_inv] at hev
    simp only [weylEv_weylHeisK, weylEv_one] at hev; norm_num at hev
  · rw [deltaK_Q (1 : ℂ) 1 0 a 0 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm 2] at h2
    have hev := congrArg (weylTensorEv2 ⟨(1, 4), by decide⟩ ⟨(2, 4), by decide⟩) h2
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply, deltaZero_apply, weylEv_lower4,
      heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four, invOf_eq_inv, a] at hev
    simp only [weylEv_weylHeisK, weylEv_one] at hev; norm_num at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to
eq. (456) of `arXiv:2404.01792v1` (sign errors on $K^{ik}\otimes Y_k - Y_k\otimes K^{ik}$ and
$\beta^2\tilde{A}(Q^i\otimes W - W\otimes Q^i)$). -/
theorem deltaK_Y_eq456_paper_counterexample :
    let K := weylHeisK ℂ Complex.I; let K_ij := yangM K
    let Q := heisQ (1 : ℂ) K; let Y := heisY (1 : ℂ) K; let W := heisW (1 : ℂ) 1 K
    IsHeisenbergPair Complex.I (weylHeisX ℂ) K ∧
      (heisY (1 : ℂ) (deltaK (deformedMetric (1 : ℂ) 1 0 0 0) K) 1 ≠
        deltaZero (R := ℂ) (Y 1) - ⅟(2 : ℂ) •
          ((∑ k : Fin 4, (K_ij 1 k ⊗ₜ[ℂ] lower4 Y k - lower4 Y k ⊗ₜ[ℂ] K_ij 1 k)) -
            ((1 : ℂ) * 1 * rhoTilde 1 1 0 0 0) • (Y 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Y 1) +
            ((1 : ℂ) ^ 2 * aTilde 1 0) • (Q 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Q 1) -
            (1 : ℂ) • ∑ k : Fin 4, (0 : Fin 4 → ℂ) k • (K_ij 1 k ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] K_ij 1 k))) ∧
      (heisY (1 : ℂ) (deltaK (deformedMetric (1 : ℂ) 1 0 0 0) K) 1 ≠
        deltaZero (R := ℂ) (Y 1) - ⅟(2 : ℂ) •
          (-(∑ k : Fin 4, (K_ij 1 k ⊗ₜ[ℂ] lower4 Y k - lower4 Y k ⊗ₜ[ℂ] K_ij 1 k)) -
            ((1 : ℂ) * 1 * rhoTilde 1 1 0 0 0) • (Y 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Y 1) +
            ((1 : ℂ) ^ 2 * aTilde 1 0) • (Q 1 ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] Q 1) -
            (1 : ℂ) • ∑ k : Fin 4, (0 : Fin 4 → ℂ) k • (K_ij 1 k ⊗ₜ[ℂ] W - W ⊗ₜ[ℂ] K_ij 1 k))) := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, fun h1 => ?_, fun h2 => ?_⟩
  · rw [deltaK_Y (1 : ℂ) 1 0 0 0 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm 1] at h1
    have hev := congrArg (weylTensorEv2 ⟨(1, 2), by decide⟩ ⟨(2, 5), by decide⟩) h1
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply, deltaZero_apply, weylEv_lower4,
      heisQ_apply, heisY_apply, heisW_apply, yangM_def, Fin.sum_univ_four, invOf_eq_inv] at hev
    simp only [weylEv_weylHeisK, weylEv_one] at hev; norm_num at hev
  · rw [deltaK_Y (1 : ℂ) 1 0 0 0 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm 1] at h2
    have hev := congrArg (weylTensorEv2 ⟨(1, 4), by decide⟩ ⟨(4, 5), by decide⟩) h2
    simp only [map_sub, map_add, map_smul, map_neg, weylTensorEv2, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.mul'_apply, deltaZero_apply, weylEv_lower4,
      heisQ_apply, heisY_apply, heisW_apply, yangM_def, aTilde_def, lorentzSq_def, lorentzDot_def,
      Fin.sum_univ_four, invOf_eq_inv] at hev
    simp only [weylEv_weylHeisK, weylEv_one] at hev; norm_num at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to
eq. (459) of `arXiv:2404.01792v1` (missing $a_k, b_k$ terms in $\Delta W$). -/
theorem deltaK_W_eq459_paper_counterexample :
    let a : Fin 4 → ℂ := ![0, 1, 0, 0]; let K := weylHeisK ℂ Complex.I
    let Q := heisQ (1 : ℂ) K; let Y := heisY (1 : ℂ) K; let W := heisW (1 : ℂ) 1 K
    IsHeisenbergPair Complex.I (weylHeisX ℂ) K ∧
      heisW (1 : ℂ) 1 (deltaK (deformedMetric (1 : ℂ) 1 0 a 0) K) ≠
        deltaZero (R := ℂ) W -
          ⅟(2 : ℂ) • (∑ k : Fin 4, (Q k ⊗ₜ[ℂ] lower4 Y k - Y k ⊗ₜ[ℂ] lower4 Q k)) := by
  intro a; have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, fun heq => ?_⟩
  rw [deltaK_W (1 : ℂ) 1 0 a 0 1 1 1 1 (by norm_num) (by norm_num) hk.k_antisymm] at heq
  have hev := congrArg (weylTensorEv2 ⟨(1, 4), by decide⟩ ⟨(4, 5), by decide⟩) heq
  simp only [map_sub, map_add, map_smul, weylTensorEv2, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply, deltaZero_apply, weylEv_lower4,
    heisQ_apply, heisY_apply, heisW_apply, Fin.sum_univ_four, invOf_eq_inv, a] at hev
  simp only [weylEv_weylHeisK, weylEv_one] at hev; norm_num at hev

/-- Counterexample over $\mathbb{C}$ to eq. (477) of `arXiv:2404.01792v1` (wrong sign on
$s^{ik} t_k - t^{ik} s_k$). -/
theorem deformedAdd1_4_eq477_paper_counterexample :
    let s : Fin 6 → Fin 6 → ℂ := fun μ ν =>
      if μ = 1 ∧ ν = 2 then 1 else if μ = 2 ∧ ν = 1 then -1 else 0
    let t : Fin 6 → Fin 6 → ℂ := fun μ ν =>
      if μ = 2 ∧ ν = 4 then 1 else if μ = 4 ∧ ν = 2 then -1 else 0
    let s4 := heisQ (1 : ℂ) s; let t4 := heisQ (1 : ℂ) t; let sbar := heisY (1 : ℂ) s
    let tbar := heisY (1 : ℂ) t; let s0 := heisW (1 : ℂ) 1 s; let t0 := heisW (1 : ℂ) 1 t
    (∀ μ ν : Fin 6, s μ ν = -s ν μ) ∧ (∀ μ ν : Fin 6, t μ ν = -t ν μ) ∧
      heisQ (1 : ℂ) (deformedAdd1 (deformedMetric (1 : ℂ) 1 0 0 0) s t) 1 ≠
        s4 1 + t4 1 - ⅟(2 : ℂ) •
          ((∑ k : Fin 4, (yangM s 1 k * lower4 t4 k - yangM t 1 k * lower4 s4 k)) +
            ((1 : ℂ) * 1 * rhoTilde 1 1 0 0 0) • (s4 1 * t0 - s0 * t4 1) +
            ((1 : ℂ) ^ 2 * bTilde 1 0) • (sbar 1 * t0 - s0 * tbar 1) +
            (1 : ℂ) • ∑ k : Fin 4, (0 : Fin 4 → ℂ) k • (yangM s 1 k * t0 - s0 * yangM t 1 k)) := by
  have hs := skewBasis_antisymm (by decide : (1 : Fin 6) ≠ 2)
  have ht := skewBasis_antisymm (by decide : (2 : Fin 6) ≠ 4)
  refine ⟨hs, ht, fun heq => ?_⟩
  rw [deformedAdd1_4 (1 : ℂ) 1 0 0 0 1 1 1 1 (by norm_num) (by norm_num) hs ht 1] at heq
  simp [yangM_def, heisQ_apply, heisY_apply, heisW_apply, Fin.sum_univ_four] at heq; norm_num at heq

/-- Counterexample over $\mathbb{C}$ to eq. (480) of `arXiv:2404.01792v1` (wrong signs on
$s^{ik}\bar{t}_k - \bar{s}_k t^{ik}$ and $\beta^2\tilde{A}(s^i t - s t^i)$). -/
theorem deformedAdd1_bar4_eq480_paper_counterexample :
    let s : Fin 6 → Fin 6 → ℂ := fun μ ν =>
      if μ = 1 ∧ ν = 2 then 1 else if μ = 2 ∧ ν = 1 then -1 else 0
    let t : Fin 6 → Fin 6 → ℂ := fun μ ν =>
      if μ = 2 ∧ ν = 5 then 1 else if μ = 5 ∧ ν = 2 then -1 else 0
    let s4 := heisQ (1 : ℂ) s; let t4 := heisQ (1 : ℂ) t; let sbar := heisY (1 : ℂ) s
    let tbar := heisY (1 : ℂ) t; let s0 := heisW (1 : ℂ) 1 s; let t0 := heisW (1 : ℂ) 1 t
    (∀ μ ν : Fin 6, s μ ν = -s ν μ) ∧ (∀ μ ν : Fin 6, t μ ν = -t ν μ) ∧
      heisY (1 : ℂ) (deformedAdd1 (deformedMetric (1 : ℂ) 1 0 0 0) s t) 1 ≠
        sbar 1 + tbar 1 - ⅟(2 : ℂ) •
          ((∑ k : Fin 4, (yangM s 1 k * lower4 tbar k - lower4 sbar k * yangM t 1 k)) -
            ((1 : ℂ) * 1 * rhoTilde 1 1 0 0 0) • (sbar 1 * t0 - s0 * tbar 1) +
            ((1 : ℂ) ^ 2 * aTilde 1 0) • (s4 1 * t0 - s0 * t4 1) -
            (1 : ℂ) • ∑ k : Fin 4, (0 : Fin 4 → ℂ) k • (yangM s 1 k * t0 - s0 * yangM t 1 k)) := by
  have hs := skewBasis_antisymm (by decide : (1 : Fin 6) ≠ 2)
  have ht := skewBasis_antisymm (by decide : (2 : Fin 6) ≠ 5)
  refine ⟨hs, ht, fun heq => ?_⟩
  rw [deformedAdd1_bar4 (1 : ℂ) 1 0 0 0 1 1 1 1 (by norm_num) (by norm_num) hs ht 1] at heq
  simp [yangM_def, heisQ_apply, heisY_apply, heisW_apply, Fin.sum_univ_four] at heq; norm_num at heq

/-- Counterexample over $\mathbb{C}$ to eq. (483) of `arXiv:2404.01792v1` (missing $a_k, b_k$
terms in $\mathcal{D}(s, t)$). -/
theorem deformedAdd1_scalar_eq483_paper_counterexample :
    let a : Fin 4 → ℂ := ![0, 1, 0, 0]
    let s : Fin 6 → Fin 6 → ℂ := fun μ ν =>
      if μ = 1 ∧ ν = 4 then 1 else if μ = 4 ∧ ν = 1 then -1 else 0
    let t : Fin 6 → Fin 6 → ℂ := fun μ ν =>
      if μ = 4 ∧ ν = 5 then 1 else if μ = 5 ∧ ν = 4 then -1 else 0
    let s4 := heisQ (1 : ℂ) s; let t4 := heisQ (1 : ℂ) t; let sbar := heisY (1 : ℂ) s
    let tbar := heisY (1 : ℂ) t; let s0 := heisW (1 : ℂ) 1 s; let t0 := heisW (1 : ℂ) 1 t
    (∀ μ ν : Fin 6, s μ ν = -s ν μ) ∧ (∀ μ ν : Fin 6, t μ ν = -t ν μ) ∧
      heisW (1 : ℂ) 1 (deformedAdd1 (deformedMetric (1 : ℂ) 1 0 a 0) s t) ≠
        s0 + t0 - ⅟(2 : ℂ) •
          (∑ k : Fin 4, (s4 k * lower4 tbar k - sbar k * lower4 t4 k)) := by
  intro a
  have hs := skewBasis_antisymm (by decide : (1 : Fin 6) ≠ 4)
  have ht := skewBasis_antisymm (by decide : (4 : Fin 6) ≠ 5)
  refine ⟨hs, ht, fun heq => ?_⟩
  rw [deformedAdd1_scalar (1 : ℂ) 1 0 a 0 1 1 1 1 (by norm_num) (by norm_num) hs ht] at heq
  simp [heisQ_apply, heisY_apply, heisW_apply, Fin.sum_univ_four, a] at heq

/-- Counterexample over $\mathbb{C}$ at $\beta = 2$ showing that taking $t^i = t^{i4}$,
$t = t^{45}$, and $\mathcal{D}^i = \mathcal{D}^{i4}$ literally from lines 485–486 (without the
$\beta^{-1}, (\alpha\beta)^{-1}$ scalings of eq. 331) violates eq. (477), using the
non-singular metric $A = 5/3, B = 1, r = 3/5$ ($\tilde{\rho} = 1$, $\det g = -16/9 \ne 0$). -/
theorem deformedAdd1_4_lines485_lit_counterexample :
    let g := deformedMetric (5 / 3 : ℂ) 1 (3 / 5) 0 0
    let s : Fin 6 → Fin 6 → ℂ := fun μ ν =>
      if μ = 1 ∧ ν = 4 then 1 else if μ = 4 ∧ ν = 1 then -1 else 0
    let t : Fin 6 → Fin 6 → ℂ := fun μ ν =>
      if μ = 4 ∧ ν = 5 then 1 else if μ = 5 ∧ ν = 4 then -1 else 0
    let s4_lit : Fin 4 → ℂ := fun k => s (k.castAdd 2) 4
    let t4_lit : Fin 4 → ℂ := fun k => t (k.castAdd 2) 4
    let sbar_lit : Fin 4 → ℂ := fun k => s (k.castAdd 2) 5
    let tbar_lit : Fin 4 → ℂ := fun k => t (k.castAdd 2) 5
    g.det ≠ 0 ∧ (∀ μ ν : Fin 6, s μ ν = -s ν μ) ∧ (∀ μ ν : Fin 6, t μ ν = -t ν μ) ∧
      deformedAdd1 g s t ((1 : Fin 4).castAdd 2) 4 ≠
        s4_lit 1 + t4_lit 1 - ⅟(2 : ℂ) •
          (-(∑ k : Fin 4, (yangM s 1 k * lower4 t4_lit k -
              lower4 s4_lit k * yangM t 1 k)) +
            ((1 : ℂ) * 2 * rhoTilde (5 / 3 : ℂ) 1 (3 / 5) 0 0) •
              (s4_lit 1 * t 4 5 - s 4 5 * t4_lit 1) +
            ((1 : ℂ) ^ 2 * bTilde (1 : ℂ) 0) • (sbar_lit 1 * t 4 5 - s 4 5 * tbar_lit 1)) := by
  intro g s t s4_lit t4_lit sbar_lit tbar_lit
  have hdet : g.det ≠ 0 := by
    dsimp only [g]
    rw [det_deformedMetric 0 0 (by norm_num : (3 / 5 : ℂ) ^ 2 + (4 / 5 : ℂ) ^ 2 = 1)]; norm_num
  have hs := skewBasis_antisymm (by decide : (1 : Fin 6) ≠ 4)
  have ht := skewBasis_antisymm (by decide : (4 : Fin 6) ≠ 5)
  refine ⟨hdet, hs, ht, fun heq => ?_⟩
  have hq := deformedAdd1_4 (5 / 3 : ℂ) 1 (3 / 5) 0 0 1 1 2 (2 : ℂ)⁻¹
    (by norm_num) (by norm_num) hs ht 1
  have hval : deformedAdd1 g s t ((1 : Fin 4).castAdd 2) 4 =
      2 * heisQ (2 : ℂ)⁻¹ (deformedAdd1 g s t) 1 := by
    rw [heisQ_apply, smul_eq_mul, ← mul_assoc]; norm_num
  rw [hval, hq] at heq
  simp [yangM_def, heisQ_apply, heisY_apply, heisW_apply, rhoTilde_def, lorentzDot_def,
    bTilde_def, lorentzSq_def, Fin.sum_univ_four, s, t, s4_lit, t4_lit, sbar_lit] at heq
  norm_num at heq

end Counterexamples

end Papers.arxiv_2404_01792
