module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Dong Hou, Yan-Quan Feng, Dimitri
   Leemans, Hai-Peng Qu, "String C-groups of order $4p^m$", arXiv:2407.10388,
   https://arxiv.org/abs/2407.10388, DOI: https://doi.org/10.1080/00927872.2025.2459858.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.StringCGroup.RankThree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2407_10388.GroupPrelims

import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Canonical Tight Rank-Three String C-Groups of Order $4p^{l_1 + l_2}$

Constructs the canonical tight family `TightStringCGroup p l₁ l₂` of order $4 p^{l_1 + l_2}$ and
Schläfli type $\{2p^{l_1}, p^{l_2}\}$ ($p$ an odd prime, $1 \le l_1 \le l_2$) from Section 4 and
Theorem 2 of Hou, Feng, Leemans, and Qu, *String C-groups of order $4p^m$* (`arXiv:2407.10388`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tightAction`, `tightAction_def`, `tightAction_apply`, `TightStringCGroup`,
  `finite_tightStringCGroup`, `natCard_tightStringCGroup`.
* `tightX`, `tightX_def`, `tightY`, `tightY_def`, `tightRho₀`, `tightRho₀_def`, `tightRho₂`,
  `tightRho₂_def`, `tightRho₁`, `tightRho₁_def`, `tightTuple`, `tightTuple_def`.
* `tightX_pow_nat`, `tightY_pow_nat`, `tightX_pow`, `tightY_pow`, `tightRho₀_sq`, `tightRho₂_sq`,
  `tightRho₁_sq`, `tightRho₀_inv`, `tightRho₂_inv`, `commute_tightX_tightY`,
  `commute_tightRho₀_tightRho₂`, `tightRho₀_mul_tightRho₁_sq`, `tightRho₁_mul_tightRho₂`,
  `tightX_mul_tightY_pow`, `rightConj_tightX_tightRho₀`, `rightConj_tightX_tightRho₂`,
  `rightConj_tightY_tightRho₀`, `rightConj_tightY_tightRho₂`.
* `isStringCGroup_tightTuple`, `schlafliType_tightTuple_zero`, `schlafliType_tightTuple_one`,
  `isTightStringCGroup_tightTuple`, `isNondegenerateStringCGroup_tightTuple`.
* `tightProdAction`, `tightProdAction_def`, `tightProdAction_apply`,
  `tightStringCGroupMulEquivProd`, `tightStringCGroupMulEquivProd_def`,
  `tightStringCGroupMulEquivProd_apply`, `tightStringCGroup_mulEquiv_prod`.

## Source correspondence

* `main.tex` (`arXiv:2407.10388`):
  * `\label{maintheorem2}` (lines 207–218) and `\label{sec4}` (lines 433–455): `tightAction`,
    `TightStringCGroup`, `tightTuple`, `isTightStringCGroup_tightTuple`,
    `isNondegenerateStringCGroup_tightTuple`, `tightStringCGroup_mulEquiv_prod`.

## Formalization Notes

* Uses the consistent Section 4 relations $\rho_1 = x y \rho_2$, $x^{p^{l_2}} = 1$, and
  $y^{p^{l_1}} = 1$ ($1 \le l_1 \le l_2$) for Schläfli type $\{2p^{l_1}, p^{l_2}\}$; concrete
  counterexamples to the swapped indices printed in lines 210–211 are verified in
  `Papers/arxiv_2407_10388/Section4.lean`.
-/

public section

namespace Papers.arxiv_2407_10388

open PaperLib

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private def flipSign (c : ZMod 2) {A : Type*} [AddCommGroup A] (a : A) : A :=
  if c = 0 then a else -a

private lemma flipSign_add {A : Type*} [AddCommGroup A] (c : ZMod 2) (a b : A) :
    flipSign c (a + b) = flipSign c a + flipSign c b := by
  by_cases hc : c = 0 <;> simp [flipSign, hc]; abel

private lemma flipSign_flipSign {A : Type*} [AddCommGroup A] (c₁ c₂ : ZMod 2) (a : A) :
    flipSign c₁ (flipSign c₂ a) = flipSign (c₁ + c₂) a := by
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;>
    simp [flipSign, zmod2_one_add_one]

private lemma flipSign_invol {A : Type*} [AddCommGroup A] (c : ZMod 2) (a : A) :
    flipSign c (flipSign c a) = a := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [flipSign]

/-- Action of $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ on
$\mathbb{Z}/p^{l_2}\mathbb{Z} \times \mathbb{Z}/p^{l_1}\mathbb{Z}$ by coordinatewise sign flips:
$(a_2, b_2) \cdot (a, b) = ((-1)^{b_2} a, (-1)^{a_2 + b_2} b)$. -/
def tightAction (p l₁ l₂ : ℕ) :
    Multiplicative (ZMod 2 × ZMod 2) →*
      MulAut (Multiplicative (ZMod (p ^ l₂) × ZMod (p ^ l₁))) where
  toFun k :=
    { toFun := fun v ↦
        Multiplicative.ofAdd
          (flipSign (Multiplicative.toAdd k).2 (Multiplicative.toAdd v).1,
           flipSign ((Multiplicative.toAdd k).1 + (Multiplicative.toAdd k).2)
             (Multiplicative.toAdd v).2)
      invFun := fun v ↦
        Multiplicative.ofAdd
          (flipSign (Multiplicative.toAdd k).2 (Multiplicative.toAdd v).1,
           flipSign ((Multiplicative.toAdd k).1 + (Multiplicative.toAdd k).2)
             (Multiplicative.toAdd v).2)
      left_inv := fun _ ↦ by ext <;> exact flipSign_invol _ _
      right_inv := fun _ ↦ by ext <;> exact flipSign_invol _ _
      map_mul' := fun _ _ ↦ by ext <;> dsimp <;> exact flipSign_add _ _ _ }
  map_one' := by ext v <;> simp [flipSign]
  map_mul' _ _ := by
    ext v <;> dsimp <;> rw [flipSign_flipSign]; simp [add_left_comm, add_comm]

/-- Definitional unfolding of `tightAction`. -/
theorem tightAction_def (p l₁ l₂ : ℕ) (k : Multiplicative (ZMod 2 × ZMod 2)) :
    ⇑(tightAction p l₁ l₂ k) = fun v ↦
      Multiplicative.ofAdd
        (if (Multiplicative.toAdd k).2 = 0 then (Multiplicative.toAdd v).1
          else -(Multiplicative.toAdd v).1,
         if (Multiplicative.toAdd k).1 + (Multiplicative.toAdd k).2 = 0 then
            (Multiplicative.toAdd v).2
          else -(Multiplicative.toAdd v).2) := by rfl

/-- Coordinatewise evaluation of `tightAction`. -/
@[simp, grind =] theorem tightAction_apply (p l₁ l₂ : ℕ)
    (k : Multiplicative (ZMod 2 × ZMod 2))
    (v : Multiplicative (ZMod (p ^ l₂) × ZMod (p ^ l₁))) :
    tightAction p l₁ l₂ k v =
      Multiplicative.ofAdd
        (if (Multiplicative.toAdd k).2 = 0 then (Multiplicative.toAdd v).1
          else -(Multiplicative.toAdd v).1,
         if (Multiplicative.toAdd k).1 + (Multiplicative.toAdd k).2 = 0 then
            (Multiplicative.toAdd v).2
          else -(Multiplicative.toAdd v).2) := by rfl

/-- The canonical tight group $(\mathbb{Z}/p^{l_2}\mathbb{Z} \times \mathbb{Z}/p^{l_1}\mathbb{Z})
\rtimes (\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$ of order $4p^{l_1 + l_2}$. -/
abbrev TightStringCGroup (p l₁ l₂ : ℕ) : Type :=
  Multiplicative (ZMod (p ^ l₂) × ZMod (p ^ l₁)) ⋊[tightAction p l₁ l₂]
    Multiplicative (ZMod 2 × ZMod 2)

/-- Finiteness of `TightStringCGroup p l₁ l₂` when $p$ is prime. -/
theorem finite_tightStringCGroup (p l₁ l₂ : ℕ) [Fact p.Prime] :
    Finite (TightStringCGroup p l₁ l₂) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- The first normal $p$-group generator $x = ((1, 0), (0, 0))$ of order $p^{l_2}$ in
`TightStringCGroup p l₁ l₂`. -/
def tightX (p l₁ l₂ : ℕ) : TightStringCGroup p l₁ l₂ :=
  SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod (p ^ l₂)), (0 : ZMod (p ^ l₁))))

/-- Definitional unfolding of `tightX`. -/
theorem tightX_def (p l₁ l₂ : ℕ) :
    tightX p l₁ l₂ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod (p ^ l₂)), (0 : ZMod (p ^ l₁)))) := by
  rfl

/-- The second normal $p$-group generator $y = ((0, 1), (0, 0))$ of order $p^{l_1}$ in
`TightStringCGroup p l₁ l₂`. -/
def tightY (p l₁ l₂ : ℕ) : TightStringCGroup p l₁ l₂ :=
  SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod (p ^ l₂)), (1 : ZMod (p ^ l₁))))

/-- Definitional unfolding of `tightY`. -/
theorem tightY_def (p l₁ l₂ : ℕ) :
    tightY p l₁ l₂ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod (p ^ l₂)), (1 : ZMod (p ^ l₁)))) := by
  rfl

/-- The involution $\rho_0 = ((0, 0), (1, 0))$ in `TightStringCGroup p l₁ l₂`. -/
def tightRho₀ (p l₁ l₂ : ℕ) : TightStringCGroup p l₁ l₂ :=
  SemidirectProduct.inr (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))

/-- Definitional unfolding of `tightRho₀`. -/
theorem tightRho₀_def (p l₁ l₂ : ℕ) :
    tightRho₀ p l₁ l₂ =
      SemidirectProduct.inr (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) := by rfl

/-- The involution $\rho_2 = ((0, 0), (0, 1))$ in `TightStringCGroup p l₁ l₂`. -/
def tightRho₂ (p l₁ l₂ : ℕ) : TightStringCGroup p l₁ l₂ :=
  SemidirectProduct.inr (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)))

/-- Definitional unfolding of `tightRho₂`. -/
theorem tightRho₂_def (p l₁ l₂ : ℕ) :
    tightRho₂ p l₁ l₂ =
      SemidirectProduct.inr (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) := by rfl

/-- The middle involution $\rho_1 = x y \rho_2$ in `TightStringCGroup p l₁ l₂`. -/
def tightRho₁ (p l₁ l₂ : ℕ) : TightStringCGroup p l₁ l₂ :=
  tightX p l₁ l₂ * tightY p l₁ l₂ * tightRho₂ p l₁ l₂

/-- Definitional unfolding of `tightRho₁`. -/
theorem tightRho₁_def (p l₁ l₂ : ℕ) :
    tightRho₁ p l₁ l₂ = tightX p l₁ l₂ * tightY p l₁ l₂ * tightRho₂ p l₁ l₂ := by rfl

/-- The canonical rank-$3$ involution triple `![tightRho₀, tightRho₁, tightRho₂]` on
`TightStringCGroup p l₁ l₂`. -/
def tightTuple (p l₁ l₂ : ℕ) : Fin 3 → TightStringCGroup p l₁ l₂ :=
  ![tightRho₀ p l₁ l₂, tightRho₁ p l₁ l₂, tightRho₂ p l₁ l₂]

/-- Definitional unfolding of `tightTuple`. -/
theorem tightTuple_def (p l₁ l₂ : ℕ) :
    tightTuple p l₁ l₂ = ![tightRho₀ p l₁ l₂, tightRho₁ p l₁ l₂, tightRho₂ p l₁ l₂] := by rfl

/-- Zeroth coordinate of `tightTuple`. -/
@[simp, grind =] theorem tightTuple_zero (p l₁ l₂ : ℕ) :
    tightTuple p l₁ l₂ 0 = tightRho₀ p l₁ l₂ := by rfl

/-- First coordinate of `tightTuple`. -/
@[simp, grind =] theorem tightTuple_one (p l₁ l₂ : ℕ) :
    tightTuple p l₁ l₂ 1 = tightRho₁ p l₁ l₂ := by rfl

/-- Second coordinate of `tightTuple`. -/
@[simp, grind =] theorem tightTuple_two (p l₁ l₂ : ℕ) :
    tightTuple p l₁ l₂ 2 = tightRho₂ p l₁ l₂ := by rfl

/-- Cardinality of `TightStringCGroup p l₁ l₂` is $4 p^{l_1 + l_2}$ when $p$ is prime. -/
theorem natCard_tightStringCGroup (p l₁ l₂ : ℕ) [Fact p.Prime] :
    Nat.card (TightStringCGroup p l₁ l₂) = 4 * p ^ (l₁ + l₂) := by
  rw [SemidirectProduct.card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_multiplicative, Fintype.card_prod,
    Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, pow_add]; ring

/-- Explicit formula for `tightX p l₁ l₂ ^ n`. -/
theorem tightX_pow_nat (p l₁ l₂ n : ℕ) :
    tightX p l₁ l₂ ^ n =
      SemidirectProduct.inl (Multiplicative.ofAdd ((n : ZMod (p ^ l₂)), (0 : ZMod (p ^ l₁)))) := by
  induction n with
  | zero => ext <;> simp [tightX_def]
  | succ k ih =>
    rw [pow_succ, ih, tightX_def, ← map_mul]
    congr 1; apply Multiplicative.toAdd.injective; ext <;> simp

/-- Explicit formula for `tightY p l₁ l₂ ^ n`. -/
theorem tightY_pow_nat (p l₁ l₂ n : ℕ) :
    tightY p l₁ l₂ ^ n =
      SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ZMod (p ^ l₂)), (n : ZMod (p ^ l₁)))) := by
  induction n with
  | zero => ext <;> simp [tightY_def]
  | succ k ih =>
    rw [pow_succ, ih, tightY_def, ← map_mul]
    congr 1; apply Multiplicative.toAdd.injective; ext <;> simp

/-- `tightX p l₁ l₂` satisfies $x^{p^{l_2}} = 1$. -/
theorem tightX_pow (p l₁ l₂ : ℕ) : tightX p l₁ l₂ ^ (p ^ l₂) = 1 := by
  rw [tightX_pow_nat, ZMod.natCast_self]; ext <;> simp

/-- `tightY p l₁ l₂` satisfies $y^{p^{l_1}} = 1$. -/
theorem tightY_pow (p l₁ l₂ : ℕ) : tightY p l₁ l₂ ^ (p ^ l₁) = 1 := by
  rw [tightY_pow_nat, ZMod.natCast_self]; ext <;> simp

/-- `tightRho₀ p l₁ l₂` squares to $1$. -/
theorem tightRho₀_sq (p l₁ l₂ : ℕ) : tightRho₀ p l₁ l₂ ^ 2 = 1 := by
  rw [sq, tightRho₀_def]; ext <;> simp [zmod2_one_add_one]

/-- `tightRho₂ p l₁ l₂` squares to $1$. -/
theorem tightRho₂_sq (p l₁ l₂ : ℕ) : tightRho₂ p l₁ l₂ ^ 2 = 1 := by
  rw [sq, tightRho₂_def]; ext <;> simp [zmod2_one_add_one]

/-- `tightX p l₁ l₂` and `tightY p l₁ l₂` commute. -/
theorem commute_tightX_tightY (p l₁ l₂ : ℕ) : Commute (tightX p l₁ l₂) (tightY p l₁ l₂) := by
  rw [commute_iff_eq, tightX_def, tightY_def]; ext <;> simp

/-- `tightRho₀ p l₁ l₂` and `tightRho₂ p l₁ l₂` commute. -/
theorem commute_tightRho₀_tightRho₂ (p l₁ l₂ : ℕ) :
    Commute (tightRho₀ p l₁ l₂) (tightRho₂ p l₁ l₂) := by
  rw [commute_iff_eq, tightRho₀_def, tightRho₂_def]; ext <;> simp [add_comm]

/-- Inverse of the involution `tightRho₀ p l₁ l₂`. -/
theorem tightRho₀_inv (p l₁ l₂ : ℕ) : (tightRho₀ p l₁ l₂)⁻¹ = tightRho₀ p l₁ l₂ :=
  inv_eq_of_mul_eq_one_right (by simpa only [sq] using tightRho₀_sq p l₁ l₂)

/-- Inverse of the involution `tightRho₂ p l₁ l₂`. -/
theorem tightRho₂_inv (p l₁ l₂ : ℕ) : (tightRho₂ p l₁ l₂)⁻¹ = tightRho₂ p l₁ l₂ :=
  inv_eq_of_mul_eq_one_right (by simpa only [sq] using tightRho₂_sq p l₁ l₂)

/-- Right conjugation relation $x^{\rho_0} = x$ in `TightStringCGroup`. -/
theorem rightConj_tightX_tightRho₀ (p l₁ l₂ : ℕ) :
    rightConj (tightX p l₁ l₂) (tightRho₀ p l₁ l₂) = tightX p l₁ l₂ := by
  rw [rightConj_def, tightRho₀_inv, tightRho₀_def, tightX_def]
  ext <;> simp [zmod2_one_add_one]

/-- Right conjugation relation $x^{\rho_2} = x^{-1}$ in `TightStringCGroup`. -/
theorem rightConj_tightX_tightRho₂ (p l₁ l₂ : ℕ) :
    rightConj (tightX p l₁ l₂) (tightRho₂ p l₁ l₂) = (tightX p l₁ l₂)⁻¹ := by
  rw [rightConj_def, tightRho₂_inv, tightRho₂_def, tightX_def]
  ext <;> simp [zmod2_one_add_one]

/-- Right conjugation relation $y^{\rho_0} = y^{-1}$ in `TightStringCGroup`. -/
theorem rightConj_tightY_tightRho₀ (p l₁ l₂ : ℕ) :
    rightConj (tightY p l₁ l₂) (tightRho₀ p l₁ l₂) = (tightY p l₁ l₂)⁻¹ := by
  rw [rightConj_def, tightRho₀_inv, tightRho₀_def, tightY_def]
  ext <;> simp [zmod2_one_add_one]

/-- Right conjugation relation $y^{\rho_2} = y^{-1}$ in `TightStringCGroup`. -/
theorem rightConj_tightY_tightRho₂ (p l₁ l₂ : ℕ) :
    rightConj (tightY p l₁ l₂) (tightRho₂ p l₁ l₂) = (tightY p l₁ l₂)⁻¹ := by
  rw [rightConj_def, tightRho₂_inv, tightRho₂_def, tightY_def]
  ext <;> simp [zmod2_one_add_one]

/-- `tightRho₁ p l₁ l₂` squares to $1$. -/
theorem tightRho₁_sq (p l₁ l₂ : ℕ) : tightRho₁ p l₁ l₂ ^ 2 = 1 := by
  rw [tightRho₁_def, sq]; ext <;> simp [tightX_def, tightY_def, tightRho₂_def, zmod2_one_add_one]

/-- Formula $(\rho_0 \rho_1)^2 = (y^{-1})^2$ in `TightStringCGroup`. -/
theorem tightRho₀_mul_tightRho₁_sq (p l₁ l₂ : ℕ) :
    (tightRho₀ p l₁ l₂ * tightRho₁ p l₁ l₂) ^ 2 = (tightY p l₁ l₂)⁻¹ ^ 2 := by
  rw [sq, sq, tightRho₁_def]
  ext <;> simp [tightX_def, tightY_def, tightRho₀_def, tightRho₂_def, add_comm, zmod2_one_add_one]

/-- Product identity $\rho_1 \rho_2 = x y$ in `TightStringCGroup`. -/
theorem tightRho₁_mul_tightRho₂ (p l₁ l₂ : ℕ) :
    tightRho₁ p l₁ l₂ * tightRho₂ p l₁ l₂ = tightX p l₁ l₂ * tightY p l₁ l₂ := by
  rw [tightRho₁_def, mul_assoc, ← sq, tightRho₂_sq, mul_one]

/-- Explicit formula for $(x y)^n$ in `TightStringCGroup`. -/
theorem tightX_mul_tightY_pow (p l₁ l₂ n : ℕ) :
    (tightX p l₁ l₂ * tightY p l₁ l₂) ^ n =
      SemidirectProduct.inl (Multiplicative.ofAdd ((n : ZMod (p ^ l₂)), (n : ZMod (p ^ l₁)))) := by
  rw [(commute_tightX_tightY p l₁ l₂).mul_pow, tightX_pow_nat, tightY_pow_nat, ← map_mul]
  congr 1; apply Multiplicative.toAdd.injective; ext <;> simp

private lemma orderOf_tightY (p l₁ l₂ : ℕ) [Fact p.Prime] :
    orderOf (tightY p l₁ l₂) = p ^ l₁ := by
  refine (orderOf_eq_iff (pow_pos (Fact.out : p.Prime).pos l₁)).mpr ⟨tightY_pow p l₁ l₂, ?_⟩
  intro m hmlt hm0 hpow; rw [tightY_pow_nat] at hpow
  have h0 : (m : ZMod (p ^ l₁)) = 0 := by
    simpa using congrArg (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.left).2) hpow
  rw [ZMod.natCast_eq_zero_iff] at h0; exact absurd (Nat.le_of_dvd hm0 h0) (not_le_of_gt hmlt)

private lemma orderOf_mul_two_of_sq {G : Type*} [Group G] [Finite G] {g : G} {n : ℕ}
    (hsq : orderOf (g ^ 2) = n) (hne : g ^ n ≠ 1) : orderOf g = 2 * n := by
  have hmul_eq : orderOf g = n * Nat.gcd (orderOf g) 2 := by
    rw [← hsq, orderOf_pow, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  rcases Nat.dvd_prime Nat.prime_two |>.mp (Nat.gcd_dvd_right (orderOf g) 2) with h1 | h2
  · rw [h1, mul_one] at hmul_eq; exact absurd (hmul_eq ▸ pow_orderOf_eq_one g) hne
  · rw [h2, mul_comm] at hmul_eq; exact hmul_eq

private lemma coprime_two_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) : p.Coprime 2 :=
  (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h2 ↦
    absurd ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left
      (Fact.out : p.Prime).ne_one ▸ hp) (by decide)

private lemma orderOf_tightTuple_zero_mul_one {p l₁ l₂ : ℕ} [Fact p.Prime] (hp : Odd p) :
    orderOf (tightTuple p l₁ l₂ 0 * tightTuple p l₁ l₂ 1) = 2 * p ^ l₁ := by
  have _ := finite_tightStringCGroup p l₁ l₂
  rw [tightTuple_zero, tightTuple_one]
  set g := tightRho₀ p l₁ l₂ * tightRho₁ p l₁ l₂
  have hsq : orderOf (g ^ 2) = p ^ l₁ := by
    rw [tightRho₀_mul_tightRho₁_sq, orderOf_pow, orderOf_inv, orderOf_tightY,
      ((coprime_two_of_odd_prime hp).pow_left l₁).gcd_eq_one, Nat.div_one]
  have hne : g ^ (p ^ l₁) ≠ 1 := fun h1 ↦ by
    have hright : g.right = Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)) := by
      dsimp [g]; rw [tightRho₀_def, tightRho₁_def, tightX_def, tightY_def, tightRho₂_def]
      ext <;> simp
    have hr := congrArg (fun x : TightStringCGroup p l₁ l₂ ↦
      (Multiplicative.toAdd (SemidirectProduct.rightHom x)).1) h1
    rw [map_pow, show SemidirectProduct.rightHom g = g.right from rfl, hright, map_one,
      toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.smul_mk, nsmul_eq_mul, mul_one] at hr
    dsimp at hr; rw [ZMod.natCast_eq_zero_iff] at hr
    obtain ⟨k, hk⟩ := hp.pow (n := l₁); omega
  exact orderOf_mul_two_of_sq hsq hne

private lemma orderOf_tightTuple_one_mul_two {p l₁ l₂ : ℕ} [Fact p.Prime] (hl₂ : l₁ ≤ l₂) :
    orderOf (tightTuple p l₁ l₂ 1 * tightTuple p l₁ l₂ 2) = p ^ l₂ := by
  rw [tightTuple_one, tightTuple_two, tightRho₁_mul_tightRho₂]
  refine (orderOf_eq_iff (pow_pos (Fact.out : p.Prime).pos l₂)).mpr ⟨?_, ?_⟩
  · rw [tightX_mul_tightY_pow, ZMod.natCast_self,
      (ZMod.natCast_eq_zero_iff (p ^ l₂) (p ^ l₁)).mpr (Nat.pow_dvd_pow p hl₂)]
    ext <;> simp
  · intro m hmlt hm0 h1; rw [tightX_mul_tightY_pow] at h1
    have h0 : (m : ZMod (p ^ l₂)) = 0 := by
      simpa using congrArg (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.left).1) h1
    rw [ZMod.natCast_eq_zero_iff] at h0; exact absurd (Nat.le_of_dvd hm0 h0) (not_le_of_gt hmlt)

private lemma tight_intersection {p l₁ l₂ : ℕ} (hl₂ : l₁ ≤ l₂) :
    Subgroup.closure ({tightRho₀ p l₁ l₂, tightRho₁ p l₁ l₂} :
        Set (TightStringCGroup p l₁ l₂)) ⊓
      Subgroup.closure {tightRho₁ p l₁ l₂, tightRho₂ p l₁ l₂} =
      Subgroup.closure {tightRho₁ p l₁ l₂} := by
  refine le_antisymm ?_ (le_inf (Subgroup.closure_mono (by simp))
    (Subgroup.closure_mono (by simp)))
  let K₁ : Subgroup (TightStringCGroup p l₁ l₂) :=
    { carrier := {g | (Multiplicative.toAdd g.left).1 =
        if (Multiplicative.toAdd g.right).2 = 0 then (0 : ZMod (p ^ l₂)) else 1}
      one_mem' := by simp
      mul_mem' := fun {g h} hg hh ↦ by
        change (Multiplicative.toAdd g.left).1 = _ at hg
        change (Multiplicative.toAdd h.left).1 = _ at hh
        change (Multiplicative.toAdd (g * h).left).1 = _
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, tightAction_apply, toAdd_ofAdd, hg, hh]
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g.right).2 with h2 | h2 <;>
          rcases zmod2_eq_zero_or_one (Multiplicative.toAdd h.right).2 with h2' | h2' <;>
          simp [h2, h2', zmod2_one_add_one]
      inv_mem' := fun {g} hg ↦ by
        change (Multiplicative.toAdd g.left).1 = _ at hg
        change (Multiplicative.toAdd g⁻¹.left).1 = _
        rw [SemidirectProduct.inv_left, SemidirectProduct.inv_right]
        simp only [tightAction_apply, toAdd_inv, Prod.fst_neg, Prod.snd_neg, toAdd_ofAdd, hg]
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g.right).2 with h2 | h2 <;> simp [h2] }
  let π := ZMod.castHom (Nat.pow_dvd_pow p hl₂) (ZMod (p ^ l₁))
  let K₂ : Subgroup (TightStringCGroup p l₁ l₂) :=
    { carrier := {g | (Multiplicative.toAdd g.right).1 = 0 ∧
        π (Multiplicative.toAdd g.left).1 = (Multiplicative.toAdd g.left).2}
      one_mem' := by simp
      mul_mem' := fun {g h} ⟨hg1, hg2⟩ ⟨hh1, hh2⟩ ↦ by
        refine ⟨by simp [hg1, hh1], ?_⟩
        change π (Multiplicative.toAdd (g * h).left).1 = (Multiplicative.toAdd (g * h).left).2
        rw [SemidirectProduct.mul_left]
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, tightAction_apply, toAdd_ofAdd]
        rw [hg1, zero_add, map_add, hg2]
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g.right).2 with h2 | h2 <;>
          simp [h2, hh2]
      inv_mem' := fun {g} ⟨hg1, hg2⟩ ↦ by
        refine ⟨by simp [hg1], ?_⟩
        change π (Multiplicative.toAdd g⁻¹.left).1 = (Multiplicative.toAdd g⁻¹.left).2
        rw [SemidirectProduct.inv_left]
        simp only [tightAction_apply, toAdd_inv, Prod.fst_neg, Prod.snd_neg, toAdd_ofAdd,
          hg1, neg_zero, zero_add]
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g.right).2 with h2 | h2 <;>
          simp [h2, hg2] }
  have hle₁ : Subgroup.closure ({tightRho₀ p l₁ l₂, tightRho₁ p l₁ l₂} :
      Set (TightStringCGroup p l₁ l₂)) ≤ K₁ := (Subgroup.closure_le _).mpr (by
    rintro g (rfl | rfl)
    · change (Multiplicative.toAdd (tightRho₀ p l₁ l₂).left).1 = _; simp [tightRho₀_def]
    · change (Multiplicative.toAdd (tightRho₁ p l₁ l₂).left).1 = _
      simp [tightRho₁_def, tightX_def, tightY_def, tightRho₂_def])
  have hle₂ : Subgroup.closure ({tightRho₁ p l₁ l₂, tightRho₂ p l₁ l₂} :
      Set (TightStringCGroup p l₁ l₂)) ≤ K₂ := (Subgroup.closure_le _).mpr (by
    rintro g (rfl | rfl)
    · refine ⟨by simp [tightRho₁_def, tightX_def, tightY_def, tightRho₂_def], ?_⟩
      simp [tightRho₁_def, tightX_def, tightY_def, tightRho₂_def]
    · refine ⟨by simp [tightRho₂_def], by simp [tightRho₂_def]⟩)
  intro g ⟨hg01, hg12⟩
  obtain ⟨hgi, hpi⟩ := hle₂ hg12
  have hga := hle₁ hg01
  change (Multiplicative.toAdd g.left).1 = _ at hga
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g.right).2 with hj | hj
  · have hga0 : (Multiplicative.toAdd g.left).1 = 0 := by simpa [hj] using hga
    have hgb0 : (Multiplicative.toAdd g.left).2 = 0 := by rw [← hpi, hga0, map_zero]
    rw [show g = 1 by ext <;> simp [hgi, hga0, hgb0, hj]]; exact Subgroup.one_mem _
  · have hga1 : (Multiplicative.toAdd g.left).1 = 1 := by simpa [hj] using hga
    have hgb1 : (Multiplicative.toAdd g.left).2 = 1 := by rw [← hpi, hga1, map_one]
    rw [show g = tightRho₁ p l₁ l₂ by
      rw [tightRho₁_def, tightX_def, tightY_def, tightRho₂_def]
      ext <;> simp [hgi, hga1, hgb1, hj]]
    exact Subgroup.subset_closure (Set.mem_singleton _)

/-- `tightTuple p l₁ l₂` is a rank-$3$ string C-group when $p$ is an odd prime and
$1 \le l_1 \le l_2$. -/
theorem isStringCGroup_tightTuple {p l₁ l₂ : ℕ} [Fact p.Prime] (hp : Odd p)
    (hl₁ : 1 ≤ l₁) (hl₂ : l₁ ≤ l₂) : Group.IsStringCGroup (tightTuple p l₁ l₂) := by
  have _ : Fact (1 < p ^ l₂) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
  have hinv : Group.IsInvolutionTuple (tightTuple p l₁ l₂) := by
    rw [Group.isInvolutionTuple_iff]
    refine ⟨fun i j heq ↦ ?_, fun i ↦ orderOf_eq_prime
      (by fin_cases i; exacts [tightRho₀_sq p l₁ l₂, tightRho₁_sq p l₁ l₂, tightRho₂_sq p l₁ l₂])
      fun h1 ↦ by
        fin_cases i <;> dsimp at h1
        · have h' := congrArg
            (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.right).1) h1
          rw [tightTuple_zero, tightRho₀_def] at h'; simp at h'
        · have h' := congrArg
            (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.right).2) h1
          rw [tightTuple_one, tightRho₁_def, tightX_def, tightY_def, tightRho₂_def] at h'
          simp at h'
        · have h' := congrArg
            (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.right).2) h1
          rw [tightTuple_two, tightRho₂_def] at h'; simp at h'⟩
    fin_cases i <;> fin_cases j <;> try rfl
    · have h := congrArg (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.right).1) heq
      simp [tightRho₀_def, tightRho₁_def, tightX_def, tightY_def, tightRho₂_def] at h
    · have h := congrArg (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.right).1) heq
      simp [tightRho₀_def, tightRho₂_def] at h
    · have h := congrArg (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.right).1) heq
      simp [tightRho₀_def, tightRho₁_def, tightX_def, tightY_def, tightRho₂_def] at h
    · have h := congrArg (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.left).1) heq
      simp [tightRho₁_def, tightX_def, tightY_def, tightRho₂_def] at h
    · have h := congrArg (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.right).1) heq
      simp [tightRho₀_def, tightRho₂_def] at h
    · have h := congrArg (fun g : TightStringCGroup p l₁ l₂ ↦ (Multiplicative.toAdd g.left).1) heq
      simp [tightRho₁_def, tightX_def, tightY_def, tightRho₂_def] at h
  rw [Group.isStringCGroup_fin_three_iff hinv]
  refine ⟨?_, by simpa using (commute_tightRho₀_tightRho₂ p l₁ l₂).eq, tight_intersection hl₂⟩
  let H := Subgroup.closure ({tightTuple p l₁ l₂ 0, tightTuple p l₁ l₂ 1,
      tightTuple p l₁ l₂ 2} : Set (TightStringCGroup p l₁ l₂))
  have h0 : tightRho₀ p l₁ l₂ ∈ H := Subgroup.subset_closure (by simp)
  have h1 : tightRho₁ p l₁ l₂ ∈ H := Subgroup.subset_closure (by simp)
  have h2 : tightRho₂ p l₁ l₂ ∈ H := Subgroup.subset_closure (by simp)
  have hxy_mem : tightX p l₁ l₂ * tightY p l₁ l₂ ∈ H :=
    tightRho₁_mul_tightRho₂ p l₁ l₂ ▸ H.mul_mem h1 h2
  let u := (p ^ l₁ + 1) / 2
  have hu : 2 * u = p ^ l₁ + 1 := by obtain ⟨k, hk⟩ := hp.pow (n := l₁); omega
  have hyinv_mem : (tightY p l₁ l₂)⁻¹ ∈ H := by
    rw [← show ((tightY p l₁ l₂)⁻¹ ^ 2) ^ u = (tightY p l₁ l₂)⁻¹ by
      rw [← pow_mul, hu, pow_succ, inv_pow, tightY_pow, inv_one, one_mul]]
    exact H.pow_mem (tightRho₀_mul_tightRho₁_sq p l₁ l₂ ▸ H.pow_mem (H.mul_mem h0 h1) 2) u
  have hx_mem : tightX p l₁ l₂ ∈ H :=
    (mul_inv_cancel_right (tightX p l₁ l₂) (tightY p l₁ l₂)).symm ▸ H.mul_mem hxy_mem hyinv_mem
  have hy_mem : tightY p l₁ l₂ ∈ H := by simpa using H.inv_mem hyinv_mem
  rw [Subgroup.eq_top_iff']; intro g
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  have hrep : g = tightX p l₁ l₂ ^ (Multiplicative.toAdd g.left).1.val *
      tightY p l₁ l₂ ^ (Multiplicative.toAdd g.left).2.val *
      tightRho₀ p l₁ l₂ ^ (Multiplicative.toAdd g.right).1.val *
      tightRho₂ p l₁ l₂ ^ (Multiplicative.toAdd g.right).2.val := by
    rw [tightX_pow_nat, tightY_pow_nat]
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g.right).1 with hi | hi <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g.right).2 with hj | hj <;>
      (rw [hi, hj]; simp only [hv0, hv1, pow_zero, pow_one, mul_one];
       ext <;> simp [tightRho₀_def, tightRho₂_def, hi, hj])
  rw [hrep]; exact H.mul_mem (H.mul_mem (H.mul_mem (H.pow_mem hx_mem _) (H.pow_mem hy_mem _))
    (H.pow_mem h0 _)) (H.pow_mem h2 _)

/-- Zeroth Schläfli entry of `tightTuple p l₁ l₂` equals $2 p^{l_1}$. -/
theorem schlafliType_tightTuple_zero {p l₁ l₂ : ℕ} [Fact p.Prime] (hp : Odd p) :
    Group.schlafliType (tightTuple p l₁ l₂) 0 = 2 * p ^ l₁ := by
  rw [Group.schlafliType_three_zero]; exact orderOf_tightTuple_zero_mul_one hp

/-- First Schläfli entry of `tightTuple p l₁ l₂` equals $p^{l_2}$. -/
theorem schlafliType_tightTuple_one {p l₁ l₂ : ℕ} [Fact p.Prime] (hl₂ : l₁ ≤ l₂) :
    Group.schlafliType (tightTuple p l₁ l₂) 1 = p ^ l₂ := by
  rw [Group.schlafliType_three_one]; exact orderOf_tightTuple_one_mul_two hl₂

/-- `tightTuple p l₁ l₂` is a tight rank-$3$ string C-group when $p$ is odd and
$1 \le l_1 \le l_2$. -/
theorem isTightStringCGroup_tightTuple {p l₁ l₂ : ℕ} [Fact p.Prime] (hp : Odd p)
    (hl₁ : 1 ≤ l₁) (hl₂ : l₁ ≤ l₂) : Group.IsTightStringCGroup (tightTuple p l₁ l₂) := by
  have _ := finite_tightStringCGroup p l₁ l₂
  rw [Group.isTightStringCGroup_fin_three_iff]
  refine ⟨isStringCGroup_tightTuple hp hl₁ hl₂, ?_⟩
  rw [natCard_tightStringCGroup, schlafliType_tightTuple_zero hp,
    schlafliType_tightTuple_one hl₂, pow_add]; ring

/-- `tightTuple p l₁ l₂` is a non-degenerate rank-$3$ string C-group when $p$ is odd and
$1 \le l_1 \le l_2$. -/
theorem isNondegenerateStringCGroup_tightTuple {p l₁ l₂ : ℕ} [Fact p.Prime] (hp : Odd p)
    (hl₁ : 1 ≤ l₁) (hl₂ : l₁ ≤ l₂) :
    Group.IsNondegenerateStringCGroup (tightTuple p l₁ l₂) := by
  have _ := finite_tightStringCGroup p l₁ l₂
  rw [Group.isNondegenerateStringCGroup_iff_three_le]
  refine ⟨isStringCGroup_tightTuple hp hl₁ hl₂, fun i ↦ ?_⟩
  have hp3 : 3 ≤ p := (eq_or_lt_of_le (Fact.out : p.Prime).two_le).elim
    (fun h2 ↦ absurd (h2 ▸ hp) (by decide)) id
  fin_cases i <;> dsimp
  · rw [schlafliType_tightTuple_zero hp]
    have : 3 ≤ p ^ l₁ := le_trans hp3 (Nat.le_self_pow (by omega) p); omega
  · rw [schlafliType_tightTuple_one hl₂]; exact le_trans hp3 (Nat.le_self_pow (by omega) p)

/-- Action of $C_2 \times C_2$ on $C_{p^{l_1}} \times C_{p^{l_2}}$ corresponding to `tightAction`
after swapping the two $p$-cyclic factors. -/
def tightProdAction (p l₁ l₂ : ℕ) :
    (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) →*
      MulAut (Multiplicative (ZMod (p ^ l₁)) × Multiplicative (ZMod (p ^ l₂))) where
  toFun k :=
    { toFun := fun v ↦
        (Multiplicative.ofAdd (flipSign (Multiplicative.toAdd k.1 + Multiplicative.toAdd k.2)
            (Multiplicative.toAdd v.1)),
         Multiplicative.ofAdd (flipSign (Multiplicative.toAdd k.2) (Multiplicative.toAdd v.2)))
      invFun := fun v ↦
        (Multiplicative.ofAdd (flipSign (Multiplicative.toAdd k.1 + Multiplicative.toAdd k.2)
            (Multiplicative.toAdd v.1)),
         Multiplicative.ofAdd (flipSign (Multiplicative.toAdd k.2) (Multiplicative.toAdd v.2)))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> exact flipSign_invol _ _
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> exact flipSign_invol _ _
      map_mul' := fun _ _ ↦ by ext <;> dsimp <;> exact flipSign_add _ _ _ }
  map_one' := by ext ⟨_, _⟩ <;> simp [flipSign]
  map_mul' _ _ := by
    ext ⟨_, _⟩ <;> dsimp <;> rw [flipSign_flipSign]; simp [add_left_comm, add_comm]

/-- Definitional unfolding of `tightProdAction`. -/
theorem tightProdAction_def (p l₁ l₂ : ℕ)
    (k : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    ⇑(tightProdAction p l₁ l₂ k) = fun v ↦
      (Multiplicative.ofAdd (if Multiplicative.toAdd k.1 + Multiplicative.toAdd k.2 = 0 then
          Multiplicative.toAdd v.1 else -Multiplicative.toAdd v.1),
       Multiplicative.ofAdd (if Multiplicative.toAdd k.2 = 0 then Multiplicative.toAdd v.2
          else -Multiplicative.toAdd v.2)) := by rfl

/-- Evaluation of `tightProdAction`. -/
@[simp, grind =] theorem tightProdAction_apply (p l₁ l₂ : ℕ)
    (k : Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
    (v : Multiplicative (ZMod (p ^ l₁)) × Multiplicative (ZMod (p ^ l₂))) :
    tightProdAction p l₁ l₂ k v =
      (Multiplicative.ofAdd (if Multiplicative.toAdd k.1 + Multiplicative.toAdd k.2 = 0 then
          Multiplicative.toAdd v.1 else -Multiplicative.toAdd v.1),
       Multiplicative.ofAdd (if Multiplicative.toAdd k.2 = 0 then Multiplicative.toAdd v.2
          else -Multiplicative.toAdd v.2)) := by rfl

/-- Explicit group isomorphism
$\mathrm{TightStringCGroup}(p, l_1, l_2) \simeq^* (C_{p^{l_1}} \times C_{p^{l_2}}) \rtimes
(C_2 \times C_2)$. -/
def tightStringCGroupMulEquivProd (p l₁ l₂ : ℕ) :
    TightStringCGroup p l₁ l₂ ≃*
      ((Multiplicative (ZMod (p ^ l₁)) × Multiplicative (ZMod (p ^ l₂))) ⋊[tightProdAction p l₁ l₂]
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) where
  toFun g :=
    ⟨(Multiplicative.ofAdd (Multiplicative.toAdd g.left).2,
        Multiplicative.ofAdd (Multiplicative.toAdd g.left).1),
     (Multiplicative.ofAdd (Multiplicative.toAdd g.right).1,
        Multiplicative.ofAdd (Multiplicative.toAdd g.right).2)⟩
  invFun g :=
    ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left.2, Multiplicative.toAdd g.left.1),
     Multiplicative.ofAdd (Multiplicative.toAdd g.right.1, Multiplicative.toAdd g.right.2)⟩
  left_inv g := by rcases g with ⟨⟨a, b⟩, ⟨i, j⟩⟩; rfl
  right_inv g := by rcases g with ⟨⟨b, a⟩, ⟨i, j⟩⟩; rfl
  map_mul' g h := by
    rcases g with ⟨⟨ga, gb⟩, ⟨gi, gj⟩⟩; rcases h with ⟨⟨ha, hb⟩, ⟨hi, hj⟩⟩; ext <;> rfl

/-- Definitional unfolding of `tightStringCGroupMulEquivProd`. -/
theorem tightStringCGroupMulEquivProd_def (p l₁ l₂ : ℕ) :
    ⇑(tightStringCGroupMulEquivProd p l₁ l₂) = fun g ↦
      ⟨(Multiplicative.ofAdd (Multiplicative.toAdd g.left).2,
          Multiplicative.ofAdd (Multiplicative.toAdd g.left).1),
       (Multiplicative.ofAdd (Multiplicative.toAdd g.right).1,
          Multiplicative.ofAdd (Multiplicative.toAdd g.right).2)⟩ := by rfl

/-- Evaluation of `tightStringCGroupMulEquivProd`. -/
@[simp, grind =] theorem tightStringCGroupMulEquivProd_apply (p l₁ l₂ : ℕ)
    (g : TightStringCGroup p l₁ l₂) :
    tightStringCGroupMulEquivProd p l₁ l₂ g =
      ⟨(Multiplicative.ofAdd (Multiplicative.toAdd g.left).2,
          Multiplicative.ofAdd (Multiplicative.toAdd g.left).1),
       (Multiplicative.ofAdd (Multiplicative.toAdd g.right).1,
          Multiplicative.ofAdd (Multiplicative.toAdd g.right).2)⟩ := by rfl

/-- `TightStringCGroup p l₁ l₂` is isomorphic to $(C_{p^{l_1}} \times C_{p^{l_2}}) \rtimes
(C_2 \times C_2)$. -/
theorem tightStringCGroup_mulEquiv_prod (p l₁ l₂ : ℕ) :
    Nonempty (TightStringCGroup p l₁ l₂ ≃*
      ((Multiplicative (ZMod (p ^ l₁)) × Multiplicative (ZMod (p ^ l₂))) ⋊[tightProdAction p l₁ l₂]
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))) :=
  ⟨tightStringCGroupMulEquivProd p l₁ l₂⟩

end Papers.arxiv_2407_10388
