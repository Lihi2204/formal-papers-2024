module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohui Niu, Wenxi Li, Zhongzhi Wang, "On
   Grobner-Shirshov bases for Markov semirings", arXiv:2401.05731,
   https://arxiv.org/abs/2401.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Congruence.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commutative Semiring Algebras, Congruence Bridge, and Monomial Orderings

This module sets up the commutative semiring algebra `k Rig[X]`, its ideals `Id(R)`, the exact
correspondence between semiring congruences on `Rig[X]` and ideals of `k Rig[X]`, and monomial
orderings on `Rig[X]` from Section 2 of Xiaohui Niu, Wenxi Li, and Zhongzhi Wang,
*On Gröbner-Shirshov bases for Markov semirings* (`arXiv:2401.05731`), following
Bokut–Chen–Mo (2013).

The free commutative monoid `[X]` is represented canonically by `X →₀ ℕ`, the free commutative
semiring `Rig[X]` (addition `∘`, identity `θ`, multiplication `·`, identity `1`) by
`MvPolynomial X ℕ` (`+`, `0`, `*`, `1`), and the semiring algebra `k Rig[X]` by
`SemiringAlgebra k X := MvPolynomial X ℕ →₀ k`.

## Main definitions

- `rigLcm`, `rigSub`, `rigLe`: `∘`-least common multiple, subtraction, and divisibility on `Rig[X]`.
- `SemiringAlgebra`, `monomialMul`, `circAdd`, `circMul`: `k Rig[X]` and its operations.
- `semiringIdeal`, `SemiringAlgebraQuot`, `relPolys`: ideals `Id(R)` and quotients `k Rig[X | R]`.
- `SemiringMonomialOrder`, `SemiringMonomialOrder.leadingMonomial`, `SemiringMonomialOrder.IsMonic`:
  monomial orderings on `Rig[X]` and leading monomials.

## Main results

- `ker_congrQuotLinearMap_eq_semiringIdeal`, `ringConGen_iff_sub_mem_semiringIdeal`,
  `semiringAlgebraQuotEquivCongr`: canonical equivalence `k Rig[X | r] ≃ₗ[k] k(Rig[X] / ≡_r)`.
- `SemiringMonomialOrder.lt_of_div_ne`, `SemiringMonomialOrder.leadingMonomial_monomialMul`,
  `SemiringMonomialOrder.leadingMonomial_circAdd`, `SemiringMonomialOrder.leadingMonomial_sub_lt`.
-/

public section

namespace Papers.arxiv_2401_05731

universe u v

/-! ### Free commutative semiring `Rig[X]` helper operations -/

section RigOps

variable {X : Type u}

/-- The least common multiple `lcm_∘(A, B)` of two elements of `Rig[X] = MvPolynomial X ℕ`
with respect to semiring addition `∘` (pointwise maximum of monomial multiplicities). -/
noncomputable def rigLcm (A B : MvPolynomial X ℕ) : MvPolynomial X ℕ :=
  AddMonoidAlgebra.ofCoeff (A.coeff ⊔ B.coeff)

/-- Pointwise truncated subtraction on `Rig[X] = MvPolynomial X ℕ`. -/
noncomputable def rigSub (A B : MvPolynomial X ℕ) : MvPolynomial X ℕ :=
  AddMonoidAlgebra.ofCoeff (A.coeff - B.coeff)

/-- Semiring-addition divisibility `A ≤_∘ B` on `Rig[X]`, meaning `A` is a sub-sum of `B`. -/
def rigLe (A B : MvPolynomial X ℕ) : Prop :=
  ∃ u : MvPolynomial X ℕ, A + u = B

theorem rigLe_iff_exists {A B : MvPolynomial X ℕ} :
    rigLe A B ↔ ∃ u : MvPolynomial X ℕ, A + u = B :=
  Iff.rfl

theorem coeff_rigLcm (A B : MvPolynomial X ℕ) (m : X →₀ ℕ) :
    (rigLcm A B).coeff m = max (A.coeff m) (B.coeff m) := by
  change (AddMonoidAlgebra.ofCoeff (A.coeff ⊔ B.coeff)).coeff m = max (A.coeff m) (B.coeff m)
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.sup_apply]

theorem coeff_rigSub (A B : MvPolynomial X ℕ) (m : X →₀ ℕ) :
    (rigSub A B).coeff m = A.coeff m - B.coeff m := by
  change (AddMonoidAlgebra.ofCoeff (A.coeff - B.coeff)).coeff m = A.coeff m - B.coeff m
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.tsub_apply]

theorem rigLcm_comm (A B : MvPolynomial X ℕ) : rigLcm A B = rigLcm B A := by
  ext m
  rw [coeff_rigLcm, coeff_rigLcm, max_comm]

theorem add_rigSub_eq_rigLcm (A B : MvPolynomial X ℕ) :
    A + rigSub B A = rigLcm A B := by
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_rigSub, coeff_rigLcm]
  omega

theorem rigLcm_eq_add_rigSub_right (A B : MvPolynomial X ℕ) :
    B + rigSub A B = rigLcm A B := by
  rw [rigLcm_comm, add_rigSub_eq_rigLcm]

theorem rigLe_iff_coeff_le {A B : MvPolynomial X ℕ} :
    rigLe A B ↔ ∀ m : X →₀ ℕ, A.coeff m ≤ B.coeff m := by
  constructor
  · rintro ⟨u, rfl⟩ m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Nat.le_add_right _ _
  · intro h
    refine ⟨rigSub B A, ?_⟩
    ext m
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_rigSub]
    exact Nat.add_sub_of_le (h m)

theorem rigLe_rigLcm_left (A B : MvPolynomial X ℕ) : rigLe A (rigLcm A B) :=
  ⟨rigSub B A, add_rigSub_eq_rigLcm A B⟩

theorem rigLe_rigLcm_right (A B : MvPolynomial X ℕ) : rigLe B (rigLcm A B) :=
  ⟨rigSub A B, rigLcm_eq_add_rigSub_right A B⟩

theorem rigLcm_rigLe {A B C : MvPolynomial X ℕ} (hA : rigLe A C) (hB : rigLe B C) :
    rigLe (rigLcm A B) C := by
  rw [rigLe_iff_coeff_le] at hA hB ⊢
  intro m
  rw [coeff_rigLcm]
  exact max_le (hA m) (hB m)

theorem coeff_monomial_one_mul (a : X →₀ ℕ) (w : MvPolynomial X ℕ) (m : X →₀ ℕ) :
    (MvPolynomial.monomial a (1 : ℕ) * w).coeff (a + m) = w.coeff m := by
  classical
  rw [MvPolynomial.coeff_monomial_mul']
  simp

theorem coeff_monomial_one_mul_eq (a : X →₀ ℕ) (w : MvPolynomial X ℕ) (m : X →₀ ℕ) :
    (MvPolynomial.monomial a (1 : ℕ) * w).coeff m =
      if a ≤ m then w.coeff (m - a) else 0 := by
  classical
  rw [MvPolynomial.coeff_monomial_mul']
  split_ifs <;> simp

theorem monomial_one_mul_injective (a : X →₀ ℕ) :
    Function.Injective (fun w : MvPolynomial X ℕ ↦ MvPolynomial.monomial a (1 : ℕ) * w) := by
  intro w₁ w₂ h
  ext m
  have hm := congrArg (fun p : MvPolynomial X ℕ ↦ p.coeff (a + m)) h
  simpa [coeff_monomial_one_mul] using hm

theorem monomial_one_mul_rigLcm (c : X →₀ ℕ) (A B : MvPolynomial X ℕ) :
    MvPolynomial.monomial c (1 : ℕ) * rigLcm A B =
      rigLcm (MvPolynomial.monomial c 1 * A) (MvPolynomial.monomial c 1 * B) := by
  classical
  ext m
  rw [coeff_monomial_one_mul_eq, coeff_rigLcm]
  conv_rhs => rw [coeff_rigLcm, coeff_monomial_one_mul_eq, coeff_monomial_one_mul_eq]
  split_ifs <;> simp

theorem mem_support_monomial_one_mul {a : X →₀ ℕ} {w : MvPolynomial X ℕ} {m : X →₀ ℕ} :
    m ∈ (MvPolynomial.monomial a (1 : ℕ) * w).support ↔ ∃ u ∈ w.support, a + u = m := by
  classical
  simp only [MvPolynomial.mem_support_iff, coeff_monomial_one_mul_eq]
  constructor
  · intro h
    have hle : a ≤ m := by
      by_contra hnot
      simp [hnot] at h
    refine ⟨m - a, ?_, add_tsub_cancel_of_le hle⟩
    simpa [hle] using h
  · rintro ⟨u, hu, rfl⟩
    have hle : a ≤ a + u := le_self_add
    simpa [hle] using hu

end RigOps

/-! ### Semiring algebra `k Rig[X]` and its ideals -/

section SemiringAlgebraDefs

variable {k : Type v} {X : Type u}

/-- The commutative semiring algebra `k Rig[X]`, realized as the free `k`-module on
`Rig[X] = MvPolynomial X ℕ`. -/
public abbrev SemiringAlgebra (k : Type v) (X : Type u) [Semiring k] :=
  MvPolynomial X ℕ →₀ k

/-- Action of a multiplicative monomial `a ∈ [X]` on `k Rig[X]` by `w ↦ a · w`. -/
noncomputable def monomialMul [Semiring k] (a : X →₀ ℕ) (f : SemiringAlgebra k X) :
    SemiringAlgebra k X :=
  f.mapDomain (fun w ↦ MvPolynomial.monomial a 1 * w)

/-- Action of a semiring element `u ∈ Rig[X]` on `k Rig[X]` by `w ↦ w ∘ u`. -/
noncomputable def circAdd [Semiring k] (f : SemiringAlgebra k X) (u : MvPolynomial X ℕ) :
    SemiringAlgebra k X :=
  f.mapDomain (fun w ↦ w + u)

/-- Bilinear extension of semiring addition `∘` to `k Rig[X]`. -/
noncomputable def circMul [Semiring k] (f g : SemiringAlgebra k X) : SemiringAlgebra k X :=
  f.sum fun w₁ c₁ ↦ g.sum fun w₂ c₂ ↦ Finsupp.single (w₁ + w₂) (c₁ * c₂)

/-- The ideal `Id(R)` of `k Rig[X]` generated by `R ⊆ k Rig[X]`, defined as the `k`-linear span
of all `a · r ∘ u` with `r ∈ R`, `a ∈ [X]`, and `u ∈ Rig[X]`. -/
noncomputable def semiringIdeal [CommRing k] (R : Set (SemiringAlgebra k X)) :
    Submodule k (SemiringAlgebra k X) :=
  Submodule.span k
    { g | ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ, g = circAdd (monomialMul a r) u }

/-- The quotient semiring algebra `k Rig[X | R] := k Rig[X] / Id(R)`. -/
public abbrev SemiringAlgebraQuot (k : Type v) (X : Type u) [CommRing k]
    (R : Set (SemiringAlgebra k X)) :=
  SemiringAlgebra k X ⧸ semiringIdeal R

/-- The set of binomial polynomials `u - v ∈ k Rig[X]` associated with a binary relation `r`
on `Rig[X]`. -/
def relPolys (k : Type v) [Ring k] (r : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop) :
    Set (SemiringAlgebra k X) :=
  { f | ∃ u v, r u v ∧ f = Finsupp.single u 1 - Finsupp.single v 1 }

theorem mem_relPolys_iff [Ring k] {r : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop}
    {f : SemiringAlgebra k X} :
    f ∈ relPolys k r ↔ ∃ u v, r u v ∧ f = Finsupp.single u 1 - Finsupp.single v 1 :=
  Iff.rfl

@[simp]
theorem monomialMul_zero [Semiring k] (a : X →₀ ℕ) :
    monomialMul a (0 : SemiringAlgebra k X) = 0 := by
  simp [monomialMul]

@[simp]
theorem monomialMul_single [Semiring k] (a : X →₀ ℕ) (w : MvPolynomial X ℕ) (c : k) :
    monomialMul a (Finsupp.single w c) = Finsupp.single (MvPolynomial.monomial a 1 * w) c := by
  simp [monomialMul]

theorem monomialMul_add [Semiring k] (a : X →₀ ℕ) (f g : SemiringAlgebra k X) :
    monomialMul a (f + g) = monomialMul a f + monomialMul a g := by
  simp [monomialMul, Finsupp.mapDomain_add]

theorem monomialMul_sub [Ring k] (a : X →₀ ℕ) (f g : SemiringAlgebra k X) :
    monomialMul a (f - g) = monomialMul a f - monomialMul a g := by
  simp [monomialMul, Finsupp.mapDomain_sub]

theorem monomialMul_smul [Semiring k] (a : X →₀ ℕ) (c : k) (f : SemiringAlgebra k X) :
    monomialMul a (c • f) = c • monomialMul a f := by
  simp [monomialMul, Finsupp.mapDomain_smul]

theorem monomialMul_zero_exp [Semiring k] (f : SemiringAlgebra k X) :
    monomialMul (0 : X →₀ ℕ) f = f := by
  simp [monomialMul]

theorem monomialMul_monomialMul [Semiring k] (a b : X →₀ ℕ) (f : SemiringAlgebra k X) :
    monomialMul a (monomialMul b f) = monomialMul (a + b) f := by
  unfold monomialMul
  rw [← Finsupp.mapDomain_fun_comp]
  congr 1
  ext w
  rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]

theorem monomialMul_apply [Semiring k] (a : X →₀ ℕ) (f : SemiringAlgebra k X)
    (w : MvPolynomial X ℕ) :
    monomialMul a f (MvPolynomial.monomial a 1 * w) = f w :=
  Finsupp.mapDomain_apply_of_injective (monomial_one_mul_injective a) f w

theorem support_monomialMul [Semiring k] [DecidableEq X] (a : X →₀ ℕ) (f : SemiringAlgebra k X) :
    (monomialMul a f).support = f.support.image (fun w ↦ MvPolynomial.monomial a 1 * w) := by
  classical
  exact Finsupp.mapDomain_support_of_injective (monomial_one_mul_injective a) f

theorem monomialMul_eq_zero_iff [Semiring k] (a : X →₀ ℕ) (f : SemiringAlgebra k X) :
    monomialMul a f = 0 ↔ f = 0 := by
  classical
  rw [← Finsupp.support_eq_empty, ← Finsupp.support_eq_empty, support_monomialMul,
    Finset.image_eq_empty]

theorem monomialMul_ne_zero_iff [Semiring k] (a : X →₀ ℕ) (f : SemiringAlgebra k X) :
    monomialMul a f ≠ 0 ↔ f ≠ 0 :=
  not_congr (monomialMul_eq_zero_iff a f)

@[simp]
theorem circAdd_zero [Semiring k] (u : MvPolynomial X ℕ) :
    circAdd (0 : SemiringAlgebra k X) u = 0 := by
  simp [circAdd]

@[simp]
theorem circAdd_single [Semiring k] (w u : MvPolynomial X ℕ) (c : k) :
    circAdd (Finsupp.single w c) u = Finsupp.single (w + u) c := by
  simp [circAdd]

theorem circAdd_add [Semiring k] (f g : SemiringAlgebra k X) (u : MvPolynomial X ℕ) :
    circAdd (f + g) u = circAdd f u + circAdd g u := by
  simp [circAdd, Finsupp.mapDomain_add]

theorem circAdd_sub [Ring k] (f g : SemiringAlgebra k X) (u : MvPolynomial X ℕ) :
    circAdd (f - g) u = circAdd f u - circAdd g u := by
  simp [circAdd, Finsupp.mapDomain_sub]

theorem circAdd_smul [Semiring k] (c : k) (f : SemiringAlgebra k X) (u : MvPolynomial X ℕ) :
    circAdd (c • f) u = c • circAdd f u := by
  simp [circAdd, Finsupp.mapDomain_smul]

theorem circAdd_zero_right [Semiring k] (f : SemiringAlgebra k X) :
    circAdd f 0 = f := by
  simp [circAdd]

theorem circAdd_circAdd [Semiring k] (f : SemiringAlgebra k X) (u v : MvPolynomial X ℕ) :
    circAdd (circAdd f u) v = circAdd f (u + v) := by
  unfold circAdd
  rw [← Finsupp.mapDomain_fun_comp]
  congr 1
  ext w
  rw [add_assoc]

theorem monomialMul_circAdd [Semiring k] (a : X →₀ ℕ) (f : SemiringAlgebra k X)
    (u : MvPolynomial X ℕ) :
    monomialMul a (circAdd f u) =
      circAdd (monomialMul a f) (MvPolynomial.monomial a 1 * u) := by
  unfold monomialMul circAdd
  rw [← Finsupp.mapDomain_fun_comp, ← Finsupp.mapDomain_fun_comp]
  congr 1
  ext w
  rw [mul_add]

theorem circAdd_apply [Semiring k] (f : SemiringAlgebra k X) (u w : MvPolynomial X ℕ) :
    circAdd f u (w + u) = f w :=
  Finsupp.mapDomain_apply_of_injective (add_left_injective u) f w

theorem support_circAdd [Semiring k] [DecidableEq X] (f : SemiringAlgebra k X)
    (u : MvPolynomial X ℕ) :
    (circAdd f u).support = f.support.image (fun w ↦ w + u) := by
  classical
  exact Finsupp.mapDomain_support_of_injective (add_left_injective u) f

theorem circAdd_eq_zero_iff [Semiring k] (f : SemiringAlgebra k X) (u : MvPolynomial X ℕ) :
    circAdd f u = 0 ↔ f = 0 := by
  classical
  rw [← Finsupp.support_eq_empty, ← Finsupp.support_eq_empty, support_circAdd,
    Finset.image_eq_empty]

theorem circAdd_ne_zero_iff [Semiring k] (f : SemiringAlgebra k X) (u : MvPolynomial X ℕ) :
    circAdd f u ≠ 0 ↔ f ≠ 0 :=
  not_congr (circAdd_eq_zero_iff f u)

theorem circMul_single_right [Semiring k] (f : SemiringAlgebra k X) (u : MvPolynomial X ℕ) :
    circMul f (Finsupp.single u 1) = circAdd f u := by
  unfold circMul circAdd
  rw [Finsupp.mapDomain]
  refine Finsupp.sum_congr fun w _ ↦ ?_
  rw [Finsupp.sum_single_index (by simp), mul_one]

theorem circMul_single_left [Semiring k] (u : MvPolynomial X ℕ) (g : SemiringAlgebra k X) :
    circMul (Finsupp.single u 1) g = circAdd g u := by
  unfold circMul circAdd
  rw [Finsupp.sum_single_index (by simp), Finsupp.mapDomain]
  refine Finsupp.sum_congr fun w _ ↦ ?_
  rw [one_mul, add_comm]

theorem circMul_add_left [Semiring k] (f₁ f₂ g : SemiringAlgebra k X) :
    circMul (f₁ + f₂) g = circMul f₁ g + circMul f₂ g := by
  unfold circMul
  rw [Finsupp.sum_add_index']
  · intro w
    simp
  · intro w c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun w₂ c₂' ↦ ?_
    rw [add_mul, Finsupp.single_add]

theorem circMul_add_right [Semiring k] (f g₁ g₂ : SemiringAlgebra k X) :
    circMul f (g₁ + g₂) = circMul f g₁ + circMul f g₂ := by
  unfold circMul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun w₁ c₁ ↦ ?_
  rw [Finsupp.sum_add_index']
  · intro w
    simp
  · intro w c₂ c₂'
    rw [mul_add, Finsupp.single_add]

theorem circMul_sub_left [Ring k] (f₁ f₂ g : SemiringAlgebra k X) :
    circMul (f₁ - f₂) g = circMul f₁ g - circMul f₂ g := by
  rw [eq_sub_iff_add_eq, ← circMul_add_left, sub_add_cancel]

theorem circMul_sub_right [Ring k] (f g₁ g₂ : SemiringAlgebra k X) :
    circMul f (g₁ - g₂) = circMul f g₁ - circMul f g₂ := by
  rw [eq_sub_iff_add_eq, ← circMul_add_right, sub_add_cancel]

theorem circMul_eq_sum_circAdd_left [Semiring k] (f g : SemiringAlgebra k X) :
    circMul f g = f.sum fun w c ↦ c • circAdd g w := by
  unfold circMul circAdd
  refine Finsupp.sum_congr fun w₁ _ ↦ ?_
  rw [Finsupp.mapDomain, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun w₂ _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul, add_comm]

theorem circMul_eq_sum_circAdd_right [CommSemiring k] (f g : SemiringAlgebra k X) :
    circMul f g = g.sum fun w c ↦ c • circAdd f w := by
  unfold circMul circAdd
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun w₂ _ ↦ ?_
  rw [Finsupp.mapDomain, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun w₁ _ ↦ ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_comm]

theorem generator_mem_semiringIdeal [CommRing k] {R : Set (SemiringAlgebra k X)}
    {r : SemiringAlgebra k X} (hr : r ∈ R) (a : X →₀ ℕ) (u : MvPolynomial X ℕ) :
    circAdd (monomialMul a r) u ∈ semiringIdeal R :=
  Submodule.subset_span ⟨r, hr, a, u, rfl⟩

theorem mem_semiringIdeal_of_mem [CommRing k] {R : Set (SemiringAlgebra k X)}
    {r : SemiringAlgebra k X} (hr : r ∈ R) : r ∈ semiringIdeal R := by
  simpa [monomialMul_zero_exp, circAdd_zero_right] using generator_mem_semiringIdeal hr 0 0

theorem monomialMul_mem_semiringIdeal [CommRing k] {R : Set (SemiringAlgebra k X)}
    (a : X →₀ ℕ) {f : SemiringAlgebra k X} (hf : f ∈ semiringIdeal R) :
    monomialMul a f ∈ semiringIdeal R := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨r, hr, b, u, rfl⟩
    rw [monomialMul_circAdd, monomialMul_monomialMul]
    exact generator_mem_semiringIdeal hr (a + b) (MvPolynomial.monomial a 1 * u)
  · simp
  · intro x y _ _ hx hy
    rw [monomialMul_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [monomialMul_smul]
    exact Submodule.smul_mem _ c hx

theorem circAdd_mem_semiringIdeal [CommRing k] {R : Set (SemiringAlgebra k X)}
    {f : SemiringAlgebra k X} (hf : f ∈ semiringIdeal R) (u : MvPolynomial X ℕ) :
    circAdd f u ∈ semiringIdeal R := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨r, hr, a, v, rfl⟩
    rw [circAdd_circAdd]
    exact generator_mem_semiringIdeal hr a (v + u)
  · simp
  · intro x y _ _ hx hy
    rw [circAdd_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [circAdd_smul]
    exact Submodule.smul_mem _ c hx

theorem semiringIdeal_mono [CommRing k] {R₁ R₂ : Set (SemiringAlgebra k X)} (h : R₁ ⊆ R₂) :
    semiringIdeal R₁ ≤ semiringIdeal R₂ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, hr, a, u, rfl⟩
  exact generator_mem_semiringIdeal (h hr) a u

theorem semiringIdeal_le_iff [CommRing k] {R₁ R₂ : Set (SemiringAlgebra k X)} :
    semiringIdeal R₁ ≤ semiringIdeal R₂ ↔ ∀ r ∈ R₁, r ∈ semiringIdeal R₂ := by
  constructor
  · intro h r hr
    exact h (mem_semiringIdeal_of_mem hr)
  · intro h
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, a, u, rfl⟩
    exact circAdd_mem_semiringIdeal (monomialMul_mem_semiringIdeal a (h r hr)) u

/-- Induction principle for elements of `semiringIdeal R`. -/
theorem semiringIdeal_induction [CommRing k] {R : Set (SemiringAlgebra k X)}
    {p : (x : SemiringAlgebra k X) → x ∈ semiringIdeal R → Prop}
    (mem : ∀ (r : SemiringAlgebra k X) (hr : r ∈ R) (a : X →₀ ℕ) (u : MvPolynomial X ℕ),
      p (circAdd (monomialMul a r) u) (generator_mem_semiringIdeal hr a u))
    (zero : p 0 (Submodule.zero_mem _))
    (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) (Submodule.add_mem _ hx hy))
    (smul : ∀ (c : k) x hx, p x hx → p (c • x) (Submodule.smul_mem _ c hx))
    {f : SemiringAlgebra k X} (hf : f ∈ semiringIdeal R) : p f hf := by
  refine Submodule.span_induction (p := p) ?_ zero add smul hf
  rintro _ ⟨r, hr, a, u, rfl⟩
  exact mem r hr a u

/-- Characterization of `semiringIdeal R` as a `Submodule.span`. -/
theorem semiringIdeal_eq_span [CommRing k] (R : Set (SemiringAlgebra k X)) :
    semiringIdeal R = Submodule.span k
      { g | ∃ r ∈ R, ∃ a : X →₀ ℕ, ∃ u : MvPolynomial X ℕ, g = circAdd (monomialMul a r) u } := by
  rfl

end SemiringAlgebraDefs

/-! ### Correspondence between semiring congruences and ideals of `k Rig[X]` -/

section CongruenceBridge

variable {k : Type v} {X : Type u}

private theorem mul_sub_mem_semiringIdeal [CommRing k] {R : Set (SemiringAlgebra k X)}
    {u v : MvPolynomial X ℕ}
    (huv : Finsupp.single u (1 : k) - Finsupp.single v 1 ∈ semiringIdeal R)
    (w : MvPolynomial X ℕ) :
    Finsupp.single (u * w) (1 : k) - Finsupp.single (v * w) 1 ∈ semiringIdeal R := by
  classical
  induction w using MvPolynomial.induction_on' with
  | monomial a n =>
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have hmn : MvPolynomial.monomial a (n + 1) =
          MvPolynomial.monomial a 1 + MvPolynomial.monomial a n := by
        rw [← map_add, add_comm]
      rw [hmn, mul_add, mul_add]
      have h1 : Finsupp.single (u * MvPolynomial.monomial a 1 + u * MvPolynomial.monomial a n)
          (1 : k) -
          Finsupp.single (v * MvPolynomial.monomial a 1 + u * MvPolynomial.monomial a n) 1 ∈
          semiringIdeal R := by
        have hm := circAdd_mem_semiringIdeal (monomialMul_mem_semiringIdeal a huv)
          (u * MvPolynomial.monomial a n)
        simpa [monomialMul_sub, circAdd_sub, mul_comm] using hm
      have h2 : Finsupp.single (v * MvPolynomial.monomial a 1 + u * MvPolynomial.monomial a n)
          (1 : k) -
          Finsupp.single (v * MvPolynomial.monomial a 1 + v * MvPolynomial.monomial a n) 1 ∈
          semiringIdeal R := by
        have hm := circAdd_mem_semiringIdeal ih (v * MvPolynomial.monomial a 1)
        simpa [circAdd_sub, add_comm] using hm
      have hsum := Submodule.add_mem _ h1 h2
      simpa [sub_add_sub_cancel] using hsum
  | add w₁ w₂ ih₁ ih₂ =>
    rw [mul_add, mul_add]
    have h1 : Finsupp.single (u * w₁ + u * w₂) (1 : k) -
        Finsupp.single (v * w₁ + u * w₂) 1 ∈ semiringIdeal R := by
      have hm := circAdd_mem_semiringIdeal ih₁ (u * w₂)
      simpa [circAdd_sub] using hm
    have h2 : Finsupp.single (v * w₁ + u * w₂) (1 : k) -
        Finsupp.single (v * w₁ + v * w₂) 1 ∈ semiringIdeal R := by
      have hm := circAdd_mem_semiringIdeal ih₂ (v * w₁)
      simpa [circAdd_sub, add_comm] using hm
    have hsum := Submodule.add_mem _ h1 h2
    simpa [sub_add_sub_cancel] using hsum

/-- The semiring congruence on `Rig[X]` induced by an ideal `I = Id(R)` of `k Rig[X]`. -/
noncomputable def idealRingCon [CommRing k] (R : Set (SemiringAlgebra k X)) :
    RingCon (MvPolynomial X ℕ) where
  r u v := Finsupp.single u (1 : k) - Finsupp.single v 1 ∈ semiringIdeal R
  iseqv :=
    { refl := fun u ↦ by simp
      symm := fun {u v} h ↦ by simpa [neg_sub] using Submodule.neg_mem _ h
      trans := fun {u v w} h₁ h₂ ↦ by simpa [sub_add_sub_cancel] using Submodule.add_mem _ h₁ h₂ }
  add' := fun {u₁ v₁ u₂ v₂} h₁ h₂ ↦ by
    have ha : Finsupp.single (u₁ + u₂) (1 : k) - Finsupp.single (v₁ + u₂) 1 ∈ semiringIdeal R := by
      simpa [circAdd_sub] using circAdd_mem_semiringIdeal h₁ u₂
    have hb : Finsupp.single (v₁ + u₂) (1 : k) - Finsupp.single (v₁ + v₂) 1 ∈ semiringIdeal R := by
      simpa [circAdd_sub, add_comm] using circAdd_mem_semiringIdeal h₂ v₁
    simpa [sub_add_sub_cancel] using Submodule.add_mem _ ha hb
  mul' := fun {u₁ v₁ u₂ v₂} h₁ h₂ ↦ by
    have ha := mul_sub_mem_semiringIdeal h₁ u₂
    have hb : Finsupp.single (v₁ * u₂) (1 : k) - Finsupp.single (v₁ * v₂) 1 ∈ semiringIdeal R := by
      simpa [mul_comm] using mul_sub_mem_semiringIdeal h₂ v₁
    simpa [sub_add_sub_cancel] using Submodule.add_mem _ ha hb

/-- The `k`-linear map `k Rig[X] →ₗ[k] k(Rig[X]/c)` extending the canonical quotient map
`Rig[X] → Rig[X]/c`. -/
noncomputable def congrQuotLinearMap [CommRing k] (c : RingCon (MvPolynomial X ℕ)) :
    SemiringAlgebra k X →ₗ[k] (c.Quotient →₀ k) :=
  Finsupp.lmapDomain k k (c.mk' : MvPolynomial X ℕ → c.Quotient)

theorem congrQuotLinearMap_apply [CommRing k] (c : RingCon (MvPolynomial X ℕ))
    (f : SemiringAlgebra k X) :
    congrQuotLinearMap (k := k) c f = Finsupp.mapDomain c.mk' f := by
  rfl

theorem ker_congrQuotLinearMap_eq_semiringIdeal [CommRing k]
    (r : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop) :
    LinearMap.ker (congrQuotLinearMap (k := k) (ringConGen r)) =
      semiringIdeal (relPolys k r) := by
  classical
  apply le_antisymm
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    let c := ringConGen r
    have hsub : ∀ {u v : MvPolynomial X ℕ}, c u v →
        Finsupp.single u (1 : k) - Finsupp.single v 1 ∈ semiringIdeal (relPolys k r) := by
      have hle : c ≤ idealRingCon (k := k) (relPolys k r) := by
        rw [RingCon.ringConGen_le]
        intro u v huv
        exact mem_semiringIdeal_of_mem ⟨u, v, huv, rfl⟩
      intro u v huv
      exact hle huv
    let imgs : Finset c.Quotient := f.support.image c.mk'
    have hf_decomp : f = ∑ q ∈ imgs, ∑ w ∈ f.support.filter (fun w ↦ c.mk' w = q),
        Finsupp.single w (f w) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := f.support) (t := imgs) (g := c.mk')
        (f := fun w ↦ Finsupp.single w (f w)) (fun w hw ↦ Finset.mem_image_of_mem c.mk' hw)
      rw [hfib]
      exact (Finsupp.sum_single f).symm
    rw [hf_decomp]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    obtain ⟨w₀, hw₀_supp, hw₀_eq⟩ := Finset.mem_image.1 hq
    have hcoeff_zero : (∑ w ∈ f.support.filter (fun w ↦ c.mk' w = q), f w) = 0 := by
      have hq0 : congrQuotLinearMap (k := k) c f q = 0 := by
        rw [hf]; rfl
      have hcalc : congrQuotLinearMap (k := k) c f q =
          ∑ w ∈ f.support.filter (fun w ↦ c.mk' w = q), f w := by
        change (Finsupp.mapDomain c.mk' f) q = _
        rw [Finsupp.mapDomain, Finsupp.sum_apply]
        simp only [Finsupp.sum, Finsupp.single_apply]
        rw [Finset.sum_filter]
      rw [← hcalc, hq0]
    have hrewrite : (∑ w ∈ f.support.filter (fun w ↦ c.mk' w = q), Finsupp.single w (f w)) =
        ∑ w ∈ f.support.filter (fun w ↦ c.mk' w = q),
          f w • (Finsupp.single w (1 : k) - Finsupp.single w₀ 1) := by
      simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Finset.sum_sub_distrib]
      have hconst :
          (∑ w ∈ f.support.filter (fun w ↦ c.mk' w = q), Finsupp.single w₀ (f w)) = 0 := by
        change (∑ w ∈ f.support.filter (fun w ↦ c.mk' w = q),
          (Finsupp.singleAddHom w₀ : k →+ SemiringAlgebra k X) (f w)) = 0
        rw [← map_sum, hcoeff_zero, map_zero]
      rw [hconst, sub_zero]
    rw [hrewrite]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    have hcw : c w w₀ := by
      have hq1 : c.mk' w = q := (Finset.mem_filter.1 hw).2
      have heq : (w : c.Quotient) = (w₀ : c.Quotient) := by
        simpa [RingCon.coe_mk'] using hq1.trans hw₀_eq.symm
      exact c.eq.1 heq
    exact Submodule.smul_mem _ (f w) (hsub hcw)
  · rw [semiringIdeal, Submodule.span_le]
    rintro _ ⟨_, ⟨u, v, huv, rfl⟩, a, w, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hrel_uv : (ringConGen r) u v := RingConGen.Rel.of u v huv
    have hrel : (ringConGen r) (MvPolynomial.monomial a 1 * u + w)
        (MvPolynomial.monomial a 1 * v + w) :=
      (ringConGen r).add ((ringConGen r).mul ((ringConGen r).refl _) hrel_uv)
        ((ringConGen r).refl w)
    have hmk : (ringConGen r).mk' (MvPolynomial.monomial a 1 * u + w) =
        (ringConGen r).mk' (MvPolynomial.monomial a 1 * v + w) := by
      simpa [RingCon.coe_mk'] using (ringConGen r).eq.2 hrel
    rw [monomialMul_sub, circAdd_sub, map_sub]
    simp only [congrQuotLinearMap, Finsupp.lmapDomain_apply, monomialMul_single, circAdd_single,
      Finsupp.mapDomain_single, hmk, sub_self]

/-- Two elements of `Rig[X]` are congruent modulo `ringConGen r` if and only if their difference
lies in the semiring-algebra ideal `Id(relPolys k r)`. -/
theorem ringConGen_iff_sub_mem_semiringIdeal [CommRing k] [Nontrivial k]
    (r : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop) (u v : MvPolynomial X ℕ) :
    ringConGen r u v ↔
      Finsupp.single u (1 : k) - Finsupp.single v 1 ∈ semiringIdeal (relPolys k r) := by
  rw [← ker_congrQuotLinearMap_eq_semiringIdeal, LinearMap.mem_ker, map_sub]
  simp only [congrQuotLinearMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, sub_eq_zero]
  constructor
  · intro h
    have hmk : (ringConGen r).mk' u = (ringConGen r).mk' v := by
      simpa [RingCon.coe_mk'] using (ringConGen r).eq.2 h
    rw [hmk]
  · intro h
    have hmk : (ringConGen r).mk' u = (ringConGen r).mk' v := by
      have hv := congrArg (fun g : (ringConGen r).Quotient →₀ k ↦ g ((ringConGen r).mk' u)) h
      rw [Finsupp.single_eq_same] at hv
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at hv
      exact one_ne_zero hv
    exact (ringConGen r).eq.1 (by simpa [RingCon.coe_mk'] using hmk)

/-- Equal semiring congruences generate equal ideals in `k Rig[X]`. -/
theorem semiringIdeal_relPolys_eq_of_ringConGen_eq [CommRing k]
    {r₁ r₂ : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop}
    (h : ringConGen r₁ = ringConGen r₂) :
    semiringIdeal (relPolys k r₁) = semiringIdeal (relPolys k r₂) := by
  rw [← ker_congrQuotLinearMap_eq_semiringIdeal, ← ker_congrQuotLinearMap_eq_semiringIdeal, h]

/-- Canonical `k`-linear equivalence `k Rig[X | r] ≃ₗ[k] k(Rig[X] / ≡_r)`. -/
noncomputable def semiringAlgebraQuotEquivCongr [CommRing k]
    (r : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop) :
    SemiringAlgebraQuot k X (relPolys k r) ≃ₗ[k] ((ringConGen r).Quotient →₀ k) :=
  (Submodule.quotEquivOfEq _ _ (ker_congrQuotLinearMap_eq_semiringIdeal r).symm).trans
    (LinearMap.quotKerEquivOfSurjective (congrQuotLinearMap (k := k) (ringConGen r)) (by
      intro g
      refine g.induction_linear ⟨0, by simp⟩ (fun f₁ f₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦
        ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩) fun q c ↦ ?_
      obtain ⟨w, rfl⟩ := (ringConGen r).mk'_surjective q
      exact ⟨Finsupp.single w c, by simp [congrQuotLinearMap]⟩))

theorem semiringAlgebraQuotEquivCongr_mk_single [CommRing k]
    (r : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop) (w : MvPolynomial X ℕ) (c : k) :
    semiringAlgebraQuotEquivCongr (k := k) r (Submodule.Quotient.mk (Finsupp.single w c)) =
      Finsupp.single ((ringConGen r).mk' w) c := by
  change (congrQuotLinearMap (k := k) (ringConGen r)) (Finsupp.single w c) = _
  simp [congrQuotLinearMap]

end CongruenceBridge

/-! ### Monomial orderings on `Rig[X]` -/

/-- A monomial ordering `<` on `Rig[X] = MvPolynomial X ℕ`: a strict well-ordering compatible
with semiring addition `∘` (`+`) and multiplication by elements of `[X]`. -/
structure SemiringMonomialOrder (X : Type u) where
  /-- Strict comparison relation on `Rig[X]`. -/
  lt : MvPolynomial X ℕ → MvPolynomial X ℕ → Prop
  /-- Strict total order axioms. -/
  isStrictTotalOrder : IsStrictTotalOrder (MvPolynomial X ℕ) lt
  /-- Well-foundedness of `lt`. -/
  wf : WellFounded lt
  /-- Compatibility with semiring addition `∘`. -/
  add_lt_add_right : ∀ {u v : MvPolynomial X ℕ} (w : MvPolynomial X ℕ), lt u v → lt (u + w) (v + w)
  /-- Compatibility with multiplication by monomials in `[X]`. -/
  mul_monomial_lt : ∀ (a : X →₀ ℕ) {u v : MvPolynomial X ℕ}, lt u v →
    lt (MvPolynomial.monomial a 1 * u) (MvPolynomial.monomial a 1 * v)

namespace SemiringMonomialOrder

variable {X : Type u} {k : Type v} (ord : SemiringMonomialOrder X)

private theorem not_wellFounded_of_step {α : Type*} {r : α → α → Prop} (f : ℕ → α)
    (hf : ∀ n, r (f (n + 1)) (f n)) : ¬WellFounded r := by
  intro hwf
  have hfalse : ∀ a : α, ∀ n : ℕ, f n = a → False := fun a ↦
    WellFounded.induction (C := fun a ↦ ∀ n : ℕ, f n = a → False) hwf a
      fun a ih n hna ↦ ih (f (n + 1)) (hna ▸ hf n) (n + 1) rfl
  exact hfalse (f 0) 0 rfl

theorem irrefl (u : MvPolynomial X ℕ) : ¬ord.lt u u :=
  ord.isStrictTotalOrder.toIsStrictOrder.irrefl u

theorem trans {u v w : MvPolynomial X ℕ} (h₁ : ord.lt u v) (h₂ : ord.lt v w) : ord.lt u w :=
  ord.isStrictTotalOrder.toIsStrictOrder.trans _ _ _ h₁ h₂

theorem asymm {u v : MvPolynomial X ℕ} (h : ord.lt u v) : ¬ord.lt v u :=
  fun h' ↦ ord.irrefl u (ord.trans h h')

theorem trichotomous (u v : MvPolynomial X ℕ) : ord.lt u v ∨ u = v ∨ ord.lt v u := by
  by_cases h1 : ord.lt u v
  · exact Or.inl h1
  · by_cases h2 : ord.lt v u
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (ord.isStrictTotalOrder.trichotomous u v h1 h2))

theorem add_lt_add_left (w : MvPolynomial X ℕ) {u v : MvPolynomial X ℕ} (h : ord.lt u v) :
    ord.lt (w + u) (w + v) := by
  simpa [add_comm] using ord.add_lt_add_right w h

theorem zero_lt_of_ne_zero {u : MvPolynomial X ℕ} (hu : u ≠ 0) : ord.lt 0 u := by
  rcases ord.trichotomous 0 u with h | h | h
  · exact h
  · exact (hu h.symm).elim
  · exfalso
    have hchain : ∀ n : ℕ, ord.lt ((n + 1) • u) (n • u) := by
      intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        have h1 : (n + 2) • u = (n + 1) • u + u := succ_nsmul u (n + 1)
        have h2 : (n + 1) • u = n • u + u := succ_nsmul u n
        rw [h1]
        conv_rhs => rw [h2]
        exact ord.add_lt_add_right u ih
    exact not_wellFounded_of_step (fun n ↦ n • u) hchain ord.wf

theorem lt_monomial_mul_of_ne_zero {a : X →₀ ℕ} (ha : a ≠ 0) {v : MvPolynomial X ℕ} (hv : v ≠ 0) :
    ord.lt v (MvPolynomial.monomial a 1 * v) := by
  classical
  have hne : MvPolynomial.monomial a 1 * v ≠ v := by
    intro heq
    obtain ⟨x, hx⟩ : ∃ x, a x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (Finsupp.ext hall)
    have hpos : 0 < a x := Nat.pos_of_ne_zero hx
    have hsupp : v.support.Nonempty := MvPolynomial.support_nonempty.2 hv
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image v.support (fun u ↦ u x) hsupp
    have hm' : a + m ∈ (MvPolynomial.monomial a 1 * v).support :=
      mem_support_monomial_one_mul.2 ⟨m, hm, rfl⟩
    rw [heq] at hm'
    have hle := hmax (a + m) hm'
    rw [Finsupp.add_apply] at hle
    omega
  rcases ord.trichotomous v (MvPolynomial.monomial a 1 * v) with h | h | h
  · exact h
  · exact (hne h.symm).elim
  · exfalso
    have hstep : ∀ n : ℕ,
        ord.lt (MvPolynomial.monomial ((n + 1) • a) 1 * v)
          (MvPolynomial.monomial (n • a) 1 * v) := by
      intro n
      induction n with
      | zero => simpa using h
      | succ n ih =>
        have h1 : MvPolynomial.monomial ((n + 2) • a) (1 : ℕ) * v =
            MvPolynomial.monomial a 1 * (MvPolynomial.monomial ((n + 1) • a) 1 * v) := by
          rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul, succ_nsmul, add_comm]
        have h2 : MvPolynomial.monomial ((n + 1) • a) (1 : ℕ) * v =
            MvPolynomial.monomial a 1 * (MvPolynomial.monomial (n • a) 1 * v) := by
          rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul, succ_nsmul, add_comm]
        rw [h1]
        conv_rhs => rw [h2]
        exact ord.mul_monomial_lt a ih
    exact not_wellFounded_of_step (fun n ↦ MvPolynomial.monomial (n • a) 1 * v) hstep ord.wf

/-- Strict divisibility increases the monomial under any `SemiringMonomialOrder`. -/
theorem lt_of_div_ne {v w : MvPolynomial X ℕ} (a : X →₀ ℕ) (u : MvPolynomial X ℕ)
    (hw : w = MvPolynomial.monomial a 1 * v + u) (hne : v ≠ w) : ord.lt v w := by
  subst hw
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, zero_add] at hne ⊢
    exact ord.zero_lt_of_ne_zero hne.symm
  · by_cases ha : a = 0
    · subst ha
      simp only [MvPolynomial.monomial_zero', map_one, one_mul] at hne ⊢
      have hu : u ≠ 0 := by
        intro h0
        exact hne (by simp [h0])
      simpa using ord.add_lt_add_left v (ord.zero_lt_of_ne_zero hu)
    · have h1 : ord.lt v (MvPolynomial.monomial a 1 * v) := ord.lt_monomial_mul_of_ne_zero ha hv
      by_cases hu : u = 0
      · simpa [hu] using h1
      · exact ord.trans h1 (by simpa using ord.add_lt_add_left _ (ord.zero_lt_of_ne_zero hu))

/-- Predicate asserting that `w` is the unique leading monomial of `f ∈ k Rig[X]`. -/
def IsLeadingMonomial [Semiring k] (f : SemiringAlgebra k X) (w : MvPolynomial X ℕ) : Prop :=
  w ∈ f.support ∧ ∀ u ∈ f.support, u ≠ w → ord.lt u w

theorem isLeadingMonomial_iff [Semiring k] {f : SemiringAlgebra k X} {w : MvPolynomial X ℕ} :
    ord.IsLeadingMonomial f w ↔ w ∈ f.support ∧ ∀ u ∈ f.support, u ≠ w → ord.lt u w :=
  Iff.rfl

theorem exists_isLeadingMonomial [Semiring k] {f : SemiringAlgebra k X} (hf : f ≠ 0) :
    ∃ w, ord.IsLeadingMonomial f w := by
  classical
  have hs : f.support.Nonempty := Finsupp.support_nonempty_iff.2 hf
  suffices ∀ s : Finset (MvPolynomial X ℕ), s.Nonempty →
      ∃ w ∈ s, ∀ u ∈ s, u ≠ w → ord.lt u w from this f.support hs
  intro s
  induction s using Finset.induction_on with
  | empty => rintro ⟨_, h⟩; exact (Finset.notMem_empty _ h).elim
  | @insert x s hx ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨w, hw, hmax⟩ := ih hs
      rcases ord.trichotomous x w with hxw | rfl | hwx
      · refine ⟨w, Finset.mem_insert_of_mem hw, fun u hu hne ↦ ?_⟩
        rcases Finset.mem_insert.1 hu with rfl | hus
        · exact hxw
        · exact hmax u hus hne
      · exact (hx hw).elim
      · refine ⟨x, Finset.mem_insert_self x s, fun u hu hne ↦ ?_⟩
        rcases Finset.mem_insert.1 hu with rfl | hus
        · exact (hne rfl).elim
        · by_cases huw : u = w
          · exact huw ▸ hwx
          · exact ord.trans (hmax u hus huw) hwx
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨x, Finset.mem_singleton_self x, fun u hu hne ↦ (hne (Finset.mem_singleton.1 hu)).elim⟩

/-- The leading monomial `f̄` of a nonzero polynomial `f ∈ k Rig[X]` (defaults to `0` at `f = 0`;
always guard with `f ≠ 0`). -/
noncomputable def leadingMonomial [Semiring k] (f : SemiringAlgebra k X) : MvPolynomial X ℕ := by
  classical
  exact if h : f ≠ 0 then Classical.choose (ord.exists_isLeadingMonomial h) else 0

theorem isLeadingMonomial_leadingMonomial [Semiring k] {f : SemiringAlgebra k X} (hf : f ≠ 0) :
    ord.IsLeadingMonomial f (ord.leadingMonomial f) := by
  classical
  have hdef : ord.leadingMonomial f = Classical.choose (ord.exists_isLeadingMonomial hf) := by
    unfold leadingMonomial
    simp [hf]
  rw [hdef]
  exact Classical.choose_spec (ord.exists_isLeadingMonomial hf)

theorem leadingMonomial_mem_support [Semiring k] {f : SemiringAlgebra k X} (hf : f ≠ 0) :
    ord.leadingMonomial f ∈ f.support :=
  (ord.isLeadingMonomial_leadingMonomial hf).1

theorem coeff_leadingMonomial_ne_zero [Semiring k] {f : SemiringAlgebra k X} (hf : f ≠ 0) :
    f (ord.leadingMonomial f) ≠ 0 :=
  Finsupp.mem_support_iff.1 (ord.leadingMonomial_mem_support hf)

theorem lt_leadingMonomial [Semiring k] {f : SemiringAlgebra k X} {u : MvPolynomial X ℕ}
    (hu : u ∈ f.support) (hne : u ≠ ord.leadingMonomial f) :
    ord.lt u (ord.leadingMonomial f) := by
  have hf : f ≠ 0 := by
    intro h0
    simp [h0] at hu
  exact (ord.isLeadingMonomial_leadingMonomial hf).2 u hu hne

theorem leadingMonomial_eq_of_isLeadingMonomial [Semiring k] {f : SemiringAlgebra k X}
    {w : MvPolynomial X ℕ} (hw : ord.IsLeadingMonomial f w) :
    ord.leadingMonomial f = w := by
  have hf : f ≠ 0 := by
    intro h0
    have := hw.1
    simp [h0] at this
  by_contra hne
  exact ord.asymm (ord.lt_leadingMonomial hw.1 (Ne.symm hne))
    (hw.2 (ord.leadingMonomial f) (ord.leadingMonomial_mem_support hf) hne)

theorem leadingMonomial_single [Semiring k] {w : MvPolynomial X ℕ} {c : k} (hc : c ≠ 0) :
    ord.leadingMonomial (Finsupp.single w c) = w := by
  classical
  apply ord.leadingMonomial_eq_of_isLeadingMonomial
  refine ⟨by simp [hc], fun u hu hne ↦ ?_⟩
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hu
  split_ifs at hu with h
  · exact (hne h.symm).elim
  · exact (hu rfl).elim

/-- A polynomial `f ∈ k Rig[X]` is monic if it is nonzero and its leading coefficient is `1`. -/
def IsMonic [Semiring k] (f : SemiringAlgebra k X) : Prop :=
  f ≠ 0 ∧ f (ord.leadingMonomial f) = 1

theorem isMonic_iff [Semiring k] {f : SemiringAlgebra k X} :
    ord.IsMonic f ↔ f ≠ 0 ∧ f (ord.leadingMonomial f) = 1 :=
  Iff.rfl

theorem IsMonic.ne_zero [Semiring k] {ord : SemiringMonomialOrder X} {f : SemiringAlgebra k X}
    (h : ord.IsMonic f) : f ≠ 0 :=
  h.1

theorem IsMonic.leadingCoeff_eq_one [Semiring k] {ord : SemiringMonomialOrder X}
    {f : SemiringAlgebra k X} (h : ord.IsMonic f) : f (ord.leadingMonomial f) = 1 :=
  h.2

theorem leadingMonomial_sub_single [Ring k] [Nontrivial k] {u v : MvPolynomial X ℕ}
    (h : ord.lt v u) :
    ord.leadingMonomial (Finsupp.single u (1 : k) - Finsupp.single v 1) = u := by
  have hne : u ≠ v := fun heq ↦ ord.irrefl u (heq ▸ h)
  apply ord.leadingMonomial_eq_of_isLeadingMonomial
  constructor
  · rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, sub_zero]
    exact one_ne_zero
  · intro w hw hwu
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_of_ne hwu,
      zero_sub, neg_ne_zero] at hw
    by_cases hwv : w = v
    · exact hwv ▸ h
    · rw [Finsupp.single_eq_of_ne hwv] at hw
      exact (hw rfl).elim

theorem isMonic_sub_single [Ring k] [Nontrivial k] {u v : MvPolynomial X ℕ} (h : ord.lt v u) :
    ord.IsMonic (Finsupp.single u (1 : k) - Finsupp.single v 1) := by
  have hne : u ≠ v := fun heq ↦ ord.irrefl u (heq ▸ h)
  have hlm := ord.leadingMonomial_sub_single (k := k) h
  refine ⟨?_, ?_⟩
  · intro h0
    have := congrArg (fun g : SemiringAlgebra k X ↦ g u) h0
    simp [hne] at this
  · rw [hlm, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero]

theorem leadingMonomial_monomialMul [Semiring k] (a : X →₀ ℕ) {f : SemiringAlgebra k X}
    (hf : f ≠ 0) :
    ord.leadingMonomial (monomialMul a f) = MvPolynomial.monomial a 1 * ord.leadingMonomial f := by
  classical
  apply ord.leadingMonomial_eq_of_isLeadingMonomial
  constructor
  · rw [support_monomialMul]
    exact Finset.mem_image_of_mem _ (ord.leadingMonomial_mem_support hf)
  · intro u hu hne
    rw [support_monomialMul, Finset.mem_image] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    have hwf : w ≠ ord.leadingMonomial f := fun heq ↦ hne (congrArg _ heq)
    exact ord.mul_monomial_lt a (ord.lt_leadingMonomial hw hwf)

theorem leadingMonomial_circAdd [Semiring k] {f : SemiringAlgebra k X} (hf : f ≠ 0)
    (u : MvPolynomial X ℕ) :
    ord.leadingMonomial (circAdd f u) = ord.leadingMonomial f + u := by
  classical
  apply ord.leadingMonomial_eq_of_isLeadingMonomial
  constructor
  · rw [support_circAdd]
    exact Finset.mem_image_of_mem _ (ord.leadingMonomial_mem_support hf)
  · intro v hv hne
    rw [support_circAdd, Finset.mem_image] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    have hwf : w ≠ ord.leadingMonomial f := fun heq ↦ hne (congrArg (· + u) heq)
    exact ord.add_lt_add_right u (ord.lt_leadingMonomial hw hwf)

theorem leadingMonomial_circAdd_monomialMul [Semiring k] (a : X →₀ ℕ) (u : MvPolynomial X ℕ)
    {f : SemiringAlgebra k X} (hf : f ≠ 0) :
    ord.leadingMonomial (circAdd (monomialMul a f) u) =
      MvPolynomial.monomial a 1 * ord.leadingMonomial f + u := by
  rw [ord.leadingMonomial_circAdd ((monomialMul_ne_zero_iff a f).2 hf),
    ord.leadingMonomial_monomialMul a hf]

theorem isMonic_monomialMul [Semiring k] (a : X →₀ ℕ) {f : SemiringAlgebra k X}
    (hf : ord.IsMonic f) : ord.IsMonic (monomialMul a f) := by
  refine ⟨by rw [ne_eq, monomialMul_eq_zero_iff]; exact hf.1, ?_⟩
  rw [ord.leadingMonomial_monomialMul a hf.1, monomialMul_apply, hf.2]

theorem isMonic_circAdd [Semiring k] {f : SemiringAlgebra k X} (hf : ord.IsMonic f)
    (u : MvPolynomial X ℕ) : ord.IsMonic (circAdd f u) := by
  refine ⟨by rw [ne_eq, circAdd_eq_zero_iff]; exact hf.1, ?_⟩
  rw [ord.leadingMonomial_circAdd hf.1 u, circAdd_apply, hf.2]

theorem leadingMonomial_sub_lt [Ring k] {f g : SemiringAlgebra k X}
    (hlm : ord.leadingMonomial f = ord.leadingMonomial g)
    (hlc : f (ord.leadingMonomial f) = g (ord.leadingMonomial g))
    (hsub : f - g ≠ 0) :
    ord.lt (ord.leadingMonomial (f - g)) (ord.leadingMonomial f) := by
  have hmem := ord.leadingMonomial_mem_support hsub
  have hne : ord.leadingMonomial (f - g) ≠ ord.leadingMonomial f := by
    intro heq
    have h0 : (f - g) (ord.leadingMonomial (f - g)) = 0 := by
      rw [heq, Finsupp.sub_apply, hlc, ← hlm, sub_self]
    exact Finsupp.mem_support_iff.1 hmem h0
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hmem
  by_cases h1 : f (ord.leadingMonomial (f - g)) ≠ 0
  · exact ord.lt_leadingMonomial (Finsupp.mem_support_iff.2 h1) hne
  · push Not at h1
    have h2 : g (ord.leadingMonomial (f - g)) ≠ 0 := by
      intro h2
      exact hmem (by simp [h1, h2])
    rw [hlm] at hne ⊢
    exact ord.lt_leadingMonomial (Finsupp.mem_support_iff.2 h2) hne

theorem leadingMonomial_sub_smul_lt [CommRing k] {f g : SemiringAlgebra k X}
    (hf : f ≠ 0) (hg : ord.IsMonic g) (hlm : ord.leadingMonomial g = ord.leadingMonomial f)
    (hsub : f - f (ord.leadingMonomial f) • g ≠ 0) :
    ord.lt (ord.leadingMonomial (f - f (ord.leadingMonomial f) • g)) (ord.leadingMonomial f) := by
  have hc : f (ord.leadingMonomial f) ≠ 0 := ord.coeff_leadingMonomial_ne_zero hf
  have hlm_smul : ord.leadingMonomial (f (ord.leadingMonomial f) • g) = ord.leadingMonomial g := by
    apply ord.leadingMonomial_eq_of_isLeadingMonomial
    refine ⟨?_, fun u hu hne ↦ ?_⟩
    · rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, hg.2, mul_one]
      exact hc
    · have hug : u ∈ g.support := Finsupp.support_smul hu
      exact ord.lt_leadingMonomial hug hne
  apply ord.leadingMonomial_sub_lt (by rw [hlm_smul, hlm])
  · rw [hlm_smul, Finsupp.smul_apply, smul_eq_mul, hg.2, mul_one]
  · exact hsub

end SemiringMonomialOrder

end Papers.arxiv_2401_05731
