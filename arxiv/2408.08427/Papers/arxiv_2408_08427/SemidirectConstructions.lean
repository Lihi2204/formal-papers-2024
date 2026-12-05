module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iulia Cătălina Pleşca, Marius Tărnăuceanu,
   "Almost abelian numbers", arXiv:2408.08427, https://arxiv.org/abs/2408.08427. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2408_08427.Defs

import PaperLib.GroupTheory.SpecificGroups.PrimeCube
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

/-!
# Semidirect Product Constructions and Non-Isomorphic Group Pairs

This module constructs the finite semidirect products and nilpotent group pairs used in the
necessity proofs of Iulia Cătălina Pleşca and Marius Tărnăuceanu, "Almost abelian numbers"
(`arXiv:2408.08427`), under standard Lean axioms: Galois-field affine semidirect products
$(C_p)^d \rtimes C_{q^e}$ and $(C_p)^d \rtimes C_q$, split metacyclic groups
$C_{p^2} \rtimes C_q$, and non-isomorphic nilpotent non-abelian group pairs of any non-cube-free
positive order.

## Main declarations

- `Papers.arxiv_2408_08427.ne_of_dvd_pow_sub_one`, `not_isMulCommutative_prod_left`,
  `not_isMulCommutative_prod_right`, `not_isNilpotent_prod_left`, `not_isNilpotent_prod_right`,
  `natCard_multiplicative_galoisField`, `not_isCyclic_multiplicative_galoisField`: arithmetic,
  direct-product, and Galois-field additive group helpers.
- `Papers.arxiv_2408_08427.fieldPrimeAction`, `fieldPowAction`, `FieldPowSemidirect`,
  `FieldPrimeSemidirect`, `fieldPowSemidirectEquiv`, `fieldPrimeSemidirectEquiv`,
  `fieldPrimeSemidirectEquivPow`, `natCard_fieldPowSemidirect`, `natCard_fieldPrimeSemidirect`,
  `not_isMulCommutative_fieldPowSemidirect`, `not_isNilpotent_fieldPowSemidirect`,
  `not_isMulCommutative_fieldPrimeSemidirect`, `not_isNilpotent_fieldPrimeSemidirect`,
  `exists_orderOf_eq_pow_fieldPowSemidirect`, `pow_mul_eq_one_fieldPrimeSemidirect`,
  `natCard_commutator_fieldPrimeSemidirect`, `center_fieldPrimeSemidirect_eq_bot`,
  `natCard_center_fieldPrimeSemidirect`: $(C_p)^d \rtimes C_{q^e}$ and $(C_p)^d \rtimes C_q$.
- `Papers.arxiv_2408_08427.nonempty_mulEquiv_of_prod_mulEquiv_of_center_eq_bot`,
  `eq_of_fieldPrimeSemidirect_prod_mulEquiv`: direct-product center cancellation and rigidity.
- `Papers.arxiv_2408_08427.cyclicSqAction`, `CyclicSqSemidirect`, `natCard_cyclicSqSemidirect`,
  `not_isMulCommutative_cyclicSqSemidirect`, `not_isNilpotent_cyclicSqSemidirect`,
  `exists_orderOf_eq_sq_cyclicSqSemidirect`,
  `not_nonempty_fieldPrimeSemidirect_two_mulEquiv_cyclicSqSemidirect`: $C_{p^2} \rtimes C_q$.
- `Papers.arxiv_2408_08427.exists_two_nonisomorphic_nonabelian_of_not_cubefree`: two
  non-isomorphic nilpotent non-abelian groups of any non-cube-free positive order.

## Source correspondence

- `paper_Bull._Aust..tex` (`arXiv:2408.08427`):
  - Proof of `\label{theorem}` (L164-166): `exists_two_nonisomorphic_nonabelian_of_not_cubefree`.
  - Proof of `\label{theorem}` (L175-189, L191-198): `FieldPowSemidirect`, `FieldPrimeSemidirect`,
    `CyclicSqSemidirect`, `eq_of_fieldPrimeSemidirect_prod_mulEquiv`,
    `not_nonempty_fieldPrimeSemidirect_two_mulEquiv_cyclicSqSemidirect`.
  - Proof of final theorem (L286-300): `not_isNilpotent_fieldPowSemidirect`,
    `not_isNilpotent_fieldPrimeSemidirect`, `not_isNilpotent_cyclicSqSemidirect`,
    `nonempty_mulEquiv_of_prod_mulEquiv_of_center_eq_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08427

open scoped commutatorElement

/-! ### 1. Prime arithmetic and direct-product helpers -/

/-- If primes `p` and `q` satisfy `q ∣ p ^ d - 1` with `1 ≤ d`, then `p ≠ q`. -/
theorem ne_of_dvd_pow_sub_one {p q d : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : 1 ≤ d)
    (hdiv : q ∣ p ^ d - 1) : p ≠ q := by
  rintro rfl
  have hsub := Nat.dvd_sub (dvd_pow_self p (by omega : d ≠ 0)) hdiv
  rw [Nat.sub_sub_self (Nat.one_le_pow d p hp.pos)] at hsub
  exact hq.not_dvd_one hsub

private lemma eq_and_eq_of_prime_pow_eq {p₁ d₁ p₂ d₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hd₁ : 1 ≤ d₁) (heq : p₁ ^ d₁ = p₂ ^ d₂) : p₁ = p₂ ∧ d₁ = d₂ := by
  have hdvd : p₁ ∣ p₂ ^ d₂ := heq ▸ dvd_pow_self p₁ (by omega)
  obtain rfl : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
  exact ⟨rfl, Nat.pow_right_injective hp₁.one_lt heq⟩

private lemma pow_eq_one_of_natCard_dvd {H : Type*} [Group H] {k : ℕ}
    (hdvd : Nat.card H ∣ k) (x : H) : x ^ k = 1 := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [pow_mul, pow_card_eq_one', one_pow]

private lemma ofAdd_one_pow_zmod (m : ℕ) : (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 :=
  Multiplicative.toAdd.injective (by simp)

/-- If `G` is non-commutative, then `G × H` is non-commutative. -/
theorem not_isMulCommutative_prod_left {G H : Type*} [Group G] [Group H]
    (hG : ¬ IsMulCommutative G) : ¬ IsMulCommutative (G × H) := fun _ ↦
  hG ⟨⟨fun a b ↦ congrArg Prod.fst (mul_comm' (a, (1 : H)) (b, (1 : H)))⟩⟩

/-- If `H` is non-commutative, then `G × H` is non-commutative. -/
theorem not_isMulCommutative_prod_right {G H : Type*} [Group G] [Group H]
    (hH : ¬ IsMulCommutative H) : ¬ IsMulCommutative (G × H) := fun _ ↦
  hH ⟨⟨fun a b ↦ congrArg Prod.snd (mul_comm' ((1 : G), a) ((1 : G), b))⟩⟩

/-- If `G` is non-nilpotent, then `G × H` is non-nilpotent. -/
theorem not_isNilpotent_prod_left {G H : Type*} [Group G] [Group H]
    (hG : ¬ Group.IsNilpotent G) : ¬ Group.IsNilpotent (G × H) := fun _ ↦
  hG (Group.nilpotent_of_mulEquiv
    (MonoidHom.ofInjective (f := MonoidHom.inl G H) fun _ _ h ↦ congrArg Prod.fst h).symm)

/-- If `H` is non-nilpotent, then `G × H` is non-nilpotent. -/
theorem not_isNilpotent_prod_right {G H : Type*} [Group G] [Group H]
    (hH : ¬ Group.IsNilpotent H) : ¬ Group.IsNilpotent (G × H) := fun _ ↦
  hH (Group.nilpotent_of_mulEquiv
    (MonoidHom.ofInjective (f := MonoidHom.inr G H) fun _ _ h ↦ congrArg Prod.snd h).symm)

/-! ### 2. Galois-field semidirect products `(C_p)^d ⋊ C_{q^e}` and `(C_p)^d ⋊ C_q` -/

/-- Cardinality of `Multiplicative (GaloisField p d)` for `1 ≤ d`. -/
theorem natCard_multiplicative_galoisField (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    Nat.card (Multiplicative (GaloisField p d)) = p ^ d :=
  (Nat.card_congr Multiplicative.toAdd).trans (GaloisField.card p d (by omega))

private lemma pow_prime_eq_one_multiplicative_galoisField {p d : ℕ} [Fact p.Prime]
    (x : Multiplicative (GaloisField p d)) : x ^ p = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero (GaloisField p d) p, zero_mul]

/-- For `2 ≤ d`, the elementary abelian group `Multiplicative (GaloisField p d)` is not cyclic. -/
theorem not_isCyclic_multiplicative_galoisField {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    ¬ IsCyclic (Multiplicative (GaloisField p d)) := by
  intro _
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Multiplicative (GaloisField p d))
  have htop : Subgroup.zpowers g = ⊤ := by ext x; simp [hg x]
  have hord : orderOf g = p ^ d := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top,
      natCard_multiplicative_galoisField p d (by omega)]
  have hdvd : p ^ d ∣ p :=
    hord ▸ orderOf_dvd_of_pow_eq_one (pow_prime_eq_one_multiplicative_galoisField g)
  have hle : p ^ 2 ≤ p ^ 1 := (Nat.pow_le_pow_right hp.pos hd).trans
    (by simpa using Nat.le_of_dvd hp.pos hdvd)
  exact absurd ((Nat.pow_le_pow_iff_right hp.one_lt).mp hle) (by omega)

private lemma exists_unit_orderOf_eq_prime (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) : ∃ u : (GaloisField p d)ˣ, orderOf u = q := by
  have hcard : Nat.card (GaloisField p d)ˣ = p ^ d - 1 := by
    rw [Nat.card_units, GaloisField.card p d (by omega)]
  exact exists_prime_orderOf_dvd_card' q (hcard ▸ hdiv)

private noncomputable def fieldUnit (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) : (GaloisField p d)ˣ :=
  (exists_unit_orderOf_eq_prime p d q hd hdiv).choose

private lemma orderOf_fieldUnit (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) : orderOf (fieldUnit p d q hd hdiv) = q :=
  (exists_unit_orderOf_eq_prime p d q hd hdiv).choose_spec

private lemma fieldUnit_pow (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) : (fieldUnit p d q hd hdiv) ^ q = 1 := by
  have hpow := pow_orderOf_eq_one (fieldUnit p d q hd hdiv)
  rwa [orderOf_fieldUnit p d q hd hdiv] at hpow

private lemma coe_fieldUnit_ne_one (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    ((fieldUnit p d q hd hdiv : (GaloisField p d)ˣ) : GaloisField p d) ≠ 1 := fun h1 ↦ by
  have hu1 : fieldUnit p d q hd hdiv = 1 := Units.ext h1
  have hord := orderOf_fieldUnit p d q hd hdiv
  rw [hu1, orderOf_one] at hord
  exact (Fact.out : q.Prime).ne_one hord.symm

/-- Multiplicative action of `Multiplicative (ZMod q)` on `Multiplicative (GaloisField p d)` via
an order-`q` unit of `GaloisField p d` when `q ∣ p ^ d - 1`. -/
noncomputable def fieldPrimeAction (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    Multiplicative (ZMod q) →* MulAut (Multiplicative (GaloisField p d)) :=
  (TauCeti.affineAction (GaloisField p d)).comp
    (ZMod.lift q ⟨zmultiplesHom (Additive (GaloisField p d)ˣ)
      (Additive.ofMul (fieldUnit p d q hd hdiv)), by
        simpa using congrArg Additive.ofMul (fieldUnit_pow p d q hd hdiv)⟩).toMultiplicativeLeft

private lemma fieldPrimeAction_ofAdd_intCast (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) (z : ℤ) (x : GaloisField p d) :
    fieldPrimeAction p d q hd hdiv (Multiplicative.ofAdd (z : ZMod q)) (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd
        ((((fieldUnit p d q hd hdiv) ^ z : (GaloisField p d)ˣ) : GaloisField p d) * x) := by
  let φ : {f : ℤ →+ Additive (GaloisField p d)ˣ // f (q : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive (GaloisField p d)ˣ) (Additive.ofMul (fieldUnit p d q hd hdiv)), by
      simpa using congrArg Additive.ofMul (fieldUnit_pow p d q hd hdiv)⟩
  have hu_eq : (ZMod.lift q φ).toMultiplicativeLeft (Multiplicative.ofAdd (z : ZMod q)) =
      (fieldUnit p d q hd hdiv) ^ z := by
    simpa only [φ, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply, toAdd_ofAdd,
      zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using congrArg Additive.toMul
      (ZMod.lift_coe q φ z)
  apply Multiplicative.toAdd.injective
  change (TauCeti.affineAction (GaloisField p d)
      ((ZMod.lift q φ).toMultiplicativeLeft (Multiplicative.ofAdd (z : ZMod q)))
      (Multiplicative.ofAdd x)).toAdd = _
  rw [hu_eq, TauCeti.affineAction_apply_toAdd, toAdd_ofAdd, toAdd_ofAdd]

/-- Multiplicative action of `Multiplicative (ZMod (q ^ e))` on `Multiplicative (GaloisField p d)`
factoring through `ZMod (q ^ e) →+* ZMod q` and `fieldPrimeAction`. -/
noncomputable def fieldPowAction (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) :
    Multiplicative (ZMod (q ^ e)) →* MulAut (Multiplicative (GaloisField p d)) :=
  (fieldPrimeAction p d q hd hdiv).comp
    (ZMod.castHom (dvd_pow_self q (by omega)) (ZMod q)).toAddMonoidHom.toMultiplicative

private lemma fieldPowAction_ofAdd_one (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) (x : GaloisField p d) :
    fieldPowAction p d q e hd he hdiv (Multiplicative.ofAdd 1) (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd
        (((fieldUnit p d q hd hdiv : (GaloisField p d)ˣ) : GaloisField p d) * x) := by
  change fieldPrimeAction p d q hd hdiv
    (Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self q (by omega)) (ZMod q) 1))
    (Multiplicative.ofAdd x) = _
  rw [map_one]
  simpa using fieldPrimeAction_ofAdd_intCast p d q hd hdiv 1 x

/-- Semidirect product `(C_p)^d ⋊ C_{q^e}` built from `GaloisField p d` and `ZMod (q ^ e)`. -/
abbrev FieldPowSemidirect (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) : Type :=
  Multiplicative (GaloisField p d) ⋊[fieldPowAction p d q e hd he hdiv]
    Multiplicative (ZMod (q ^ e))

/-- Canonical isomorphism identifying `FieldPowSemidirect` with the underlying semidirect
product. -/
noncomputable def fieldPowSemidirectEquiv (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) :
    FieldPowSemidirect p d q e hd he hdiv ≃*
      (Multiplicative (GaloisField p d) ⋊[fieldPowAction p d q e hd he hdiv]
        Multiplicative (ZMod (q ^ e))) := MulEquiv.refl _

/-- Semidirect product `(C_p)^d ⋊ C_q` (`e = 1` specialization of `FieldPowSemidirect`). -/
abbrev FieldPrimeSemidirect (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) : Type :=
  FieldPowSemidirect p d q 1 hd (le_refl 1) hdiv

/-- Canonical isomorphism between `FieldPrimeSemidirect` and `FieldPowSemidirect` at `e = 1`. -/
noncomputable def fieldPrimeSemidirectEquivPow (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    FieldPrimeSemidirect p d q hd hdiv ≃* FieldPowSemidirect p d q 1 hd (le_refl 1) hdiv :=
  MulEquiv.refl _

/-- Canonical isomorphism identifying `FieldPrimeSemidirect` with
`Multiplicative (GaloisField p d) ⋊[fieldPrimeAction p d q hd hdiv] Multiplicative (ZMod q)`. -/
noncomputable def fieldPrimeSemidirectEquiv (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    FieldPrimeSemidirect p d q hd hdiv ≃*
      (Multiplicative (GaloisField p d) ⋊[fieldPrimeAction p d q hd hdiv]
        Multiplicative (ZMod q)) := by
  let re : ZMod (q ^ 1) ≃+* ZMod q := ZMod.ringEquivCongr (pow_one q)
  have hcast : ZMod.castHom (dvd_pow_self q (by omega : 1 ≠ 0)) (ZMod q) = re.toRingHom :=
    RingHom.ext_zmod _ _
  let α : Multiplicative (ZMod (q ^ 1)) ≃* Multiplicative (ZMod q) :=
    re.toAddEquiv.toMultiplicative
  refine
    { toFun := fun g ↦ ⟨g.left, α g.right⟩
      invFun := fun g ↦ ⟨g.left, α.symm g.right⟩
      left_inv := fun g ↦ SemidirectProduct.ext rfl (α.symm_apply_apply g.right)
      right_inv := fun g ↦ SemidirectProduct.ext rfl (α.apply_symm_apply g.right)
      map_mul' := fun g h ↦ SemidirectProduct.ext ?_ (map_mul α g.right h.right) }
  change g.left * fieldPrimeAction p d q hd hdiv
    (Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self q (by omega : 1 ≠ 0)) (ZMod q)
      (Multiplicative.toAdd g.right))) h.left =
    g.left * fieldPrimeAction p d q hd hdiv (α g.right) h.left
  rw [hcast]; rfl

/-- Cardinality of `FieldPowSemidirect p d q e hd he hdiv` is `p ^ d * q ^ e`. -/
theorem natCard_fieldPowSemidirect (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) :
    Nat.card (FieldPowSemidirect p d q e hd he hdiv) = p ^ d * q ^ e := by
  have : NeZero (q ^ e) := ⟨pow_ne_zero e (Fact.out : q.Prime).ne_zero⟩
  rw [SemidirectProduct.card, natCard_multiplicative_galoisField p d hd,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

scoped instance instFiniteFieldPowSemidirect (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) :
    Finite (FieldPowSemidirect p d q e hd he hdiv) :=
  Nat.finite_of_card_ne_zero <| (natCard_fieldPowSemidirect p d q e hd he hdiv).trans_ne <|
    mul_ne_zero (pow_ne_zero d (Fact.out : p.Prime).ne_zero)
      (pow_ne_zero e (Fact.out : q.Prime).ne_zero)

/-- Cardinality of `FieldPrimeSemidirect p d q hd hdiv` is `p ^ d * q`. -/
theorem natCard_fieldPrimeSemidirect (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    Nat.card (FieldPrimeSemidirect p d q hd hdiv) = p ^ d * q :=
  (natCard_fieldPowSemidirect p d q 1 hd (le_refl 1) hdiv).trans (by rw [pow_one])

private lemma conj_inr_one_inl (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) (x : Multiplicative (GaloisField p d)) :
    (SemidirectProduct.inr (Multiplicative.ofAdd 1) : FieldPowSemidirect p d q e hd he hdiv) *
      SemidirectProduct.inl x * (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
      SemidirectProduct.inl (fieldPowAction p d q e hd he hdiv (Multiplicative.ofAdd 1) x) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut]

private lemma not_commute_inr_one_inl_one (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) :
    ¬ Commute
      (SemidirectProduct.inr (Multiplicative.ofAdd 1) : FieldPowSemidirect p d q e hd he hdiv)
      (SemidirectProduct.inl (Multiplicative.ofAdd 1)) := fun hcomm ↦ by
  have hconj : (SemidirectProduct.inr (Multiplicative.ofAdd 1) :
      FieldPowSemidirect p d q e hd he hdiv) * SemidirectProduct.inl (Multiplicative.ofAdd 1) *
      (SemidirectProduct.inr (Multiplicative.ofAdd 1))⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
    rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [conj_inr_one_inl] at hconj
  have hact := SemidirectProduct.inl_injective hconj
  rw [fieldPowAction_ofAdd_one, mul_one] at hact
  exact coe_fieldUnit_ne_one p d q hd hdiv (Multiplicative.ofAdd.injective hact)

/-- `FieldPowSemidirect` is non-commutative. -/
theorem not_isMulCommutative_fieldPowSemidirect (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) :
    ¬ IsMulCommutative (FieldPowSemidirect p d q e hd he hdiv) := fun _ ↦
  not_commute_inr_one_inl_one p d q e hd he hdiv (show Commute _ _ from mul_comm' _ _)

/-- `FieldPowSemidirect` is non-nilpotent. -/
theorem not_isNilpotent_fieldPowSemidirect (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) :
    ¬ Group.IsNilpotent (FieldPowSemidirect p d q e hd he hdiv) := by
  intro _
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hpq : p ≠ q := ne_of_dvd_pow_sub_one hp hq hd hdiv
  let s : FieldPowSemidirect p d q e hd he hdiv := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let a : FieldPowSemidirect p d q e hd he hdiv := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  have hs : s ^ (q ^ e) = 1 := by
    change SemidirectProduct.inr (Multiplicative.ofAdd 1) ^ (q ^ e) = 1
    rw [← map_pow, ofAdd_one_pow_zmod, map_one]
  have ha : a ^ p = 1 := by
    change SemidirectProduct.inl (Multiplicative.ofAdd 1) ^ p = 1
    rw [← map_pow, pow_prime_eq_one_multiplicative_galoisField, map_one]
  have hcop : (orderOf s).Coprime (orderOf a) :=
    ((hq.coprime_iff_not_dvd.mpr fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
      ).pow_left e).coprime_dvd_left (orderOf_dvd_of_pow_eq_one hs) |>.coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one ha)
  exact not_commute_inr_one_inl_one p d q e hd he hdiv
    (Group.IsNilpotent.commute_of_orderOf_coprime hcop)

/-- `FieldPrimeSemidirect` is non-commutative. -/
theorem not_isMulCommutative_fieldPrimeSemidirect (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    ¬ IsMulCommutative (FieldPrimeSemidirect p d q hd hdiv) :=
  not_isMulCommutative_fieldPowSemidirect p d q 1 hd (le_refl 1) hdiv

/-- `FieldPrimeSemidirect` is non-nilpotent. -/
theorem not_isNilpotent_fieldPrimeSemidirect (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    ¬ Group.IsNilpotent (FieldPrimeSemidirect p d q hd hdiv) :=
  not_isNilpotent_fieldPowSemidirect p d q 1 hd (le_refl 1) hdiv

/-- `FieldPowSemidirect` contains an element of order `q ^ e`. -/
theorem exists_orderOf_eq_pow_fieldPowSemidirect (p d q e : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (he : 1 ≤ e) (hdiv : q ∣ p ^ d - 1) :
    ∃ g : FieldPowSemidirect p d q e hd he hdiv, orderOf g = q ^ e := by
  have : NeZero (q ^ e) := ⟨pow_ne_zero e (Fact.out : q.Prime).ne_zero⟩
  refine ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), ?_⟩
  rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
  change addOrderOf (1 : ZMod (q ^ e)) = q ^ e; simp

/-- Every element of `FieldPrimeSemidirect p d q hd hdiv` has order dividing `p * q`. -/
theorem pow_mul_eq_one_fieldPrimeSemidirect {p d q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {hd : 1 ≤ d} {hdiv : q ∣ p ^ d - 1} (g : FieldPrimeSemidirect p d q hd hdiv) :
    g ^ (p * q) = 1 := by
  have : NeZero (q ^ 1) := ⟨pow_ne_zero 1 (Fact.out : q.Prime).ne_zero⟩
  have hcardQ : Nat.card (Multiplicative (ZMod (q ^ 1))) = q := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, pow_one]
  have hright : (g ^ q).right = 1 := by
    change SemidirectProduct.rightHom (g ^ q) = 1
    rw [map_pow]; exact pow_eq_one_of_natCard_dvd (by rw [hcardQ]) g.right
  have hgq : g ^ q = SemidirectProduct.inl (g ^ q).left := SemidirectProduct.ext rfl hright
  rw [mul_comm p q, pow_mul, hgq, ← map_pow, pow_prime_eq_one_multiplicative_galoisField, map_one]

private lemma commutator_fieldPrimeSemidirect_eq_range_inl (p d q : ℕ) [Fact p.Prime]
    [Fact q.Prime] (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    _root_.commutator (FieldPrimeSemidirect p d q hd hdiv) =
      (SemidirectProduct.inl (φ := fieldPowAction p d q 1 hd (le_refl 1) hdiv)).range := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    rintro g - h -
    have hker : SemidirectProduct.rightHom ⁅g, h⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    exact ⟨⁅g, h⁆.left, SemidirectProduct.ext rfl hker.symm⟩
  · rintro g ⟨x, rfl⟩
    let u : GaloisField p d := fieldUnit p d q hd hdiv
    have hu_sub : u - 1 ≠ 0 := sub_ne_zero.mpr (coe_fieldUnit_ne_one p d q hd hdiv)
    let w : GaloisField p d := (u - 1)⁻¹ * Multiplicative.toAdd x
    let s : FieldPrimeSemidirect p d q hd hdiv := SemidirectProduct.inr (Multiplicative.ofAdd 1)
    let b : FieldPrimeSemidirect p d q hd hdiv := SemidirectProduct.inl (Multiplicative.ofAdd w)
    have hcomm_eq : ⁅s, b⁆ = SemidirectProduct.inl x := by
      change s * b * s⁻¹ * b⁻¹ = SemidirectProduct.inl x
      rw [conj_inr_one_inl, ← map_inv, ← map_mul]; congr 1
      rw [fieldPowAction_ofAdd_one]; apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
      calc
        u * w + -w = (u - 1) * ((u - 1)⁻¹ * Multiplicative.toAdd x) := by ring
        _ = Multiplicative.toAdd x := mul_inv_cancel_left₀ hu_sub _
    rw [← hcomm_eq, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top s) (Subgroup.mem_top b)

/-- The commutator subgroup of `FieldPrimeSemidirect p d q hd hdiv` has cardinality `p ^ d`. -/
theorem natCard_commutator_fieldPrimeSemidirect (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    Nat.card (_root_.commutator (FieldPrimeSemidirect p d q hd hdiv)) = p ^ d := by
  rw [commutator_fieldPrimeSemidirect_eq_range_inl]
  have e := MonoidHom.ofInjective
    (SemidirectProduct.inl_injective (φ := fieldPowAction p d q 1 hd (le_refl 1) hdiv))
  rw [← Nat.card_congr e.toEquiv, natCard_multiplicative_galoisField p d hd]

/-- The center of `FieldPrimeSemidirect p d q hd hdiv` is trivial. -/
theorem center_fieldPrimeSemidirect_eq_bot (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    Subgroup.center (FieldPrimeSemidirect p d q hd hdiv) = ⊥ := by
  rw [eq_bot_iff]; intro z hz; rw [Subgroup.mem_bot]; rw [Subgroup.mem_center_iff] at hz
  have hright : z.right = 1 := by
    have hza := congrArg SemidirectProduct.left
      (hz (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply] at hza
    rw [mul_comm (Multiplicative.ofAdd 1) z.left] at hza
    let y : ZMod q := ZMod.castHom (dvd_pow_self q (by omega : 1 ≠ 0)) (ZMod q)
      (Multiplicative.toAdd z.right)
    have hy_act : fieldPrimeAction p d q hd hdiv (Multiplicative.ofAdd y)
        (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
      simpa [fieldPowAction, y] using mul_left_cancel hza.symm
    have hy_u : (((fieldUnit p d q hd hdiv) ^ (y.val : ℤ) : (GaloisField p d)ˣ) :
        GaloisField p d) = 1 := by
      have h1 := fieldPrimeAction_ofAdd_intCast p d q hd hdiv (y.val : ℤ) 1
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, hy_act, mul_one] at h1
      exact Multiplicative.ofAdd.injective h1.symm
    have hpow : (fieldUnit p d q hd hdiv) ^ y.val = 1 :=
      Units.ext ((congrArg Units.val (zpow_natCast _ y.val)).symm.trans hy_u)
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [orderOf_fieldUnit p d q hd hdiv] at hdvd
    have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
    have hy_zero : y = 0 :=
      (ZMod.val_eq_zero y).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt y))
    let re : ZMod (q ^ 1) ≃+* ZMod q := ZMod.ringEquivCongr (pow_one q)
    have hcast : ZMod.castHom (dvd_pow_self q (by omega : 1 ≠ 0)) (ZMod q) = re.toRingHom :=
      RingHom.ext_zmod _ _
    refine Multiplicative.toAdd.injective (re.injective ?_)
    rw [toAdd_one, map_zero]; change re.toRingHom (Multiplicative.toAdd z.right) = 0
    rwa [← hcast]
  have hz_inl : z = SemidirectProduct.inl z.left := SemidirectProduct.ext rfl hright
  have hleft : z.left = 1 := by
    let s : FieldPrimeSemidirect p d q hd hdiv := SemidirectProduct.inr (Multiplicative.ofAdd 1)
    have hsz : s * z * s⁻¹ = z := by rw [hz s, mul_assoc, mul_inv_cancel, mul_one]
    rw [hz_inl, conj_inr_one_inl] at hsz
    have hfix := SemidirectProduct.inl_injective hsz
    rw [← ofAdd_toAdd z.left, fieldPowAction_ofAdd_one] at hfix
    have hsub : (((fieldUnit p d q hd hdiv : (GaloisField p d)ˣ) : GaloisField p d) - 1) *
        Multiplicative.toAdd z.left = 0 := by
      linear_combination Multiplicative.ofAdd.injective hfix
    exact Multiplicative.toAdd.injective <|
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (coe_fieldUnit_ne_one p d q hd hdiv))
  exact SemidirectProduct.ext hleft hright

/-- The center of `FieldPrimeSemidirect p d q hd hdiv` has cardinality `1`. -/
theorem natCard_center_fieldPrimeSemidirect (p d q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hd : 1 ≤ d) (hdiv : q ∣ p ^ d - 1) :
    Nat.card (Subgroup.center (FieldPrimeSemidirect p d q hd hdiv)) = 1 := by
  rw [center_fieldPrimeSemidirect_eq_bot, Subgroup.card_bot]

private def mulEquivCenter {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Subgroup.center G₁ ≃* Subgroup.center G₂ where
  toFun x := ⟨e x.1, Subgroup.mem_center_iff.mpr fun g ↦ by
    simpa using congrArg e (Subgroup.mem_center_iff.mp x.2 (e.symm g))⟩
  invFun y := ⟨e.symm y.1, Subgroup.mem_center_iff.mpr fun g ↦ by
    simpa using congrArg e.symm (Subgroup.mem_center_iff.mp y.2 (e g))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)

private def mulEquivCommutator {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    _root_.commutator G₁ ≃* _root_.commutator G₂ := by
  have hmap : (_root_.commutator G₁).map e.toMonoidHom = _root_.commutator G₂ := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective e.toMonoidHom e.surjective]
  exact (e.subgroupMap (_root_.commutator G₁)).trans (MulEquiv.subgroupCongr hmap)

private def centerProdEquivRight (G A : Type*) [Group G] [CommGroup A]
    (hZ : Subgroup.center G = ⊥) : Subgroup.center (G × A) ≃* A where
  toFun x := x.1.2
  invFun a := ⟨(1, a), Subgroup.center_prod (G := G) (H := A) ▸
    Subgroup.mem_prod.mpr ⟨one_mem _, Subgroup.mem_center_iff.mpr fun b ↦ mul_comm b a⟩⟩
  left_inv x := Subtype.ext <| Prod.ext
    (by
      have hmem : (x : G × A) ∈ (Subgroup.center G).prod (Subgroup.center A) :=
        Subgroup.center_prod (G := G) (H := A) ▸ x.2
      have hx := (Subgroup.mem_prod.mp hmem).1
      rw [hZ, Subgroup.mem_bot] at hx
      exact hx.symm)
    rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- If `G₁` and `G₂` have trivial centers and `A₁, A₂` are commutative groups with
`(G₁ × A₁) ≃* (G₂ × A₂)`, then `A₁ ≃* A₂`. -/
theorem nonempty_mulEquiv_of_prod_mulEquiv_of_center_eq_bot
    {G₁ G₂ A₁ A₂ : Type*} [Group G₁] [Group G₂] [CommGroup A₁] [CommGroup A₂]
    (hZ₁ : Subgroup.center G₁ = ⊥) (hZ₂ : Subgroup.center G₂ = ⊥)
    (hiso : Nonempty ((G₁ × A₁) ≃* (G₂ × A₂))) : Nonempty (A₁ ≃* A₂) := by
  obtain ⟨e⟩ := hiso
  exact ⟨(centerProdEquivRight G₁ A₁ hZ₁).symm.trans
    ((mulEquivCenter e).trans (centerProdEquivRight G₂ A₂ hZ₂))⟩

private lemma natCard_commutator_prod_commGroup (G A : Type*) [Group G] [CommGroup A] :
    Nat.card (_root_.commutator (G × A)) = Nat.card (_root_.commutator G) := by
  have hprod : _root_.commutator (G × A) = (_root_.commutator G).prod (⊥ : Subgroup A) := by
    have htop : (⊤ : Subgroup (G × A)) = (⊤ : Subgroup G).prod (⊤ : Subgroup A) := by ext; simp
    have hcommA : _root_.commutator A = ⊥ := eq_bot_iff.mpr <| commutator_def A ▸
      Subgroup.commutator_le.mpr fun a _ b _ ↦ Subgroup.mem_bot.mpr <|
        commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a b)
    rw [commutator_def, htop, Subgroup.commutator_prod_prod, ← commutator_def, ← commutator_def,
      hcommA]
  let eqv : _root_.commutator G ≃ _root_.commutator (G × A) :=
    { toFun := fun x ↦ ⟨(x.1, 1), hprod ▸ Subgroup.mem_prod.mpr ⟨x.2, one_mem _⟩⟩
      invFun := fun y ↦ ⟨y.1.1, by
        have hy : (y : G × A) ∈ (_root_.commutator G).prod (⊥ : Subgroup A) := hprod ▸ y.2
        exact (Subgroup.mem_prod.mp hy).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        have hy : (y : G × A) ∈ (_root_.commutator G).prod (⊥ : Subgroup A) := hprod ▸ y.2
        exact Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hy).2).symm) }
  exact (Nat.card_congr eqv).symm

/-- Parameter rigidity for direct products of `FieldPrimeSemidirect` with finite cyclic groups:
if `(FieldPrimeSemidirect p₁ d₁ q₁ × C_{m₁}) ≃* (FieldPrimeSemidirect p₂ d₂ q₂ × C_{m₂})` for
positive `m₁, m₂`, then `p₁ = p₂`, `d₁ = d₂`, and `q₁ = q₂`. -/
theorem eq_of_fieldPrimeSemidirect_prod_mulEquiv {p₁ d₁ q₁ m₁ p₂ d₂ q₂ m₂ : ℕ}
    [Fact p₁.Prime] [Fact q₁.Prime] [Fact p₂.Prime] [Fact q₂.Prime]
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hdiv₁ : q₁ ∣ p₁ ^ d₁ - 1) (hdiv₂ : q₂ ∣ p₂ ^ d₂ - 1)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hiso : Nonempty
      ((FieldPrimeSemidirect p₁ d₁ q₁ hd₁ hdiv₁ × Multiplicative (ZMod m₁)) ≃*
       (FieldPrimeSemidirect p₂ d₂ q₂ hd₂ hdiv₂ × Multiplicative (ZMod m₂)))) :
    p₁ = p₂ ∧ d₁ = d₂ ∧ q₁ = q₂ := by
  have : NeZero m₁ := ⟨hm₁.ne'⟩
  have : NeZero m₂ := ⟨hm₂.ne'⟩
  obtain ⟨e⟩ := hiso
  have hcomm_card : p₁ ^ d₁ = p₂ ^ d₂ := by
    have hc := Nat.card_congr (mulEquivCommutator e).toEquiv
    rwa [natCard_commutator_prod_commGroup, natCard_commutator_prod_commGroup,
      natCard_commutator_fieldPrimeSemidirect, natCard_commutator_fieldPrimeSemidirect] at hc
  obtain ⟨rfl, rfl⟩ :=
    eq_and_eq_of_prime_pow_eq (Fact.out : p₁.Prime) (Fact.out : p₂.Prime) hd₁ hcomm_card
  obtain ⟨eZ⟩ := nonempty_mulEquiv_of_prod_mulEquiv_of_center_eq_bot
    (center_fieldPrimeSemidirect_eq_bot p₁ d₁ q₁ hd₁ hdiv₁)
    (center_fieldPrimeSemidirect_eq_bot p₁ d₁ q₂ hd₂ hdiv₂) ⟨e⟩
  obtain rfl : m₁ = m₂ := by simpa [Nat.card_eq_fintype_card] using Nat.card_congr eZ.toEquiv
  have hct := Nat.card_congr e.toEquiv
  rw [Nat.card_prod, Nat.card_prod, natCard_fieldPrimeSemidirect,
    natCard_fieldPrimeSemidirect] at hct
  have htot : p₁ ^ d₁ * q₁ * m₁ = p₁ ^ d₁ * q₂ * m₁ := by
    simpa [Nat.card_eq_fintype_card] using hct
  have hpos : 0 < p₁ ^ d₁ * m₁ := Nat.mul_pos (pow_pos (Fact.out : p₁.Prime).pos d₁) hm₁
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left hpos (by linarith)⟩

/-! ### 3. Cyclic-$p^2$ semidirect product `C_{p^2} ⋊ C_q` when `q ∣ p - 1` -/

private lemma exists_zmod_sq_unit_orderOf_eq_prime (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hdiv : q ∣ p - 1) : ∃ u : (ZMod (p ^ 2))ˣ, orderOf u = q := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcard : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by decide : 0 < 2), pow_one]
  exact exists_prime_orderOf_dvd_card q (hcard ▸ dvd_mul_of_dvd_right hdiv p)

private noncomputable def cyclicSqUnit (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hdiv : q ∣ p - 1) : (ZMod (p ^ 2))ˣ :=
  (exists_zmod_sq_unit_orderOf_eq_prime p q hdiv).choose

private lemma orderOf_cyclicSqUnit (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hdiv : q ∣ p - 1) :
    orderOf (cyclicSqUnit p q hdiv) = q :=
  (exists_zmod_sq_unit_orderOf_eq_prime p q hdiv).choose_spec

private lemma cyclicSqUnit_pow (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hdiv : q ∣ p - 1) :
    (cyclicSqUnit p q hdiv) ^ q = 1 := by
  have hpow := pow_orderOf_eq_one (cyclicSqUnit p q hdiv)
  rwa [orderOf_cyclicSqUnit p q hdiv] at hpow

private lemma cyclicSqUnit_ne_one (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hdiv : q ∣ p - 1) :
    cyclicSqUnit p q hdiv ≠ 1 := fun h1 ↦ by
  have hord := orderOf_cyclicSqUnit p q hdiv
  rw [h1, orderOf_one] at hord
  exact (Fact.out : q.Prime).ne_one hord.symm

/-- Action of `Multiplicative (ZMod q)` on `Multiplicative (ZMod (p ^ 2))` via an order-`q` unit
when `q ∣ p - 1`. -/
noncomputable def cyclicSqAction (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hdiv : q ∣ p - 1) :
    Multiplicative (ZMod q) →* MulAut (Multiplicative (ZMod (p ^ 2))) :=
  SplitMetacyclicGroup.action (p ^ 2) q (cyclicSqUnit p q hdiv) (cyclicSqUnit_pow p q hdiv)

/-- Non-abelian split metacyclic group `C_{p^2} ⋊ C_q` when `q ∣ p - 1`. -/
abbrev CyclicSqSemidirect (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hdiv : q ∣ p - 1) : Type :=
  Multiplicative (ZMod (p ^ 2)) ⋊[cyclicSqAction p q hdiv] Multiplicative (ZMod q)

/-- Cardinality of `CyclicSqSemidirect p q hdiv` is `p ^ 2 * q`. -/
theorem natCard_cyclicSqSemidirect (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hdiv : q ∣ p - 1) :
    Nat.card (CyclicSqSemidirect p q hdiv) = p ^ 2 * q :=
  SplitMetacyclicGroup.nat_card (p ^ 2) q (cyclicSqUnit p q hdiv) (cyclicSqUnit_pow p q hdiv)

scoped instance instFiniteCyclicSqSemidirect (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hdiv : q ∣ p - 1) : Finite (CyclicSqSemidirect p q hdiv) :=
  Nat.finite_of_card_ne_zero <| (natCard_cyclicSqSemidirect p q hdiv).trans_ne <|
    mul_ne_zero (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero) (Fact.out : q.Prime).ne_zero

/-- `CyclicSqSemidirect p q hdiv` is non-commutative. -/
theorem not_isMulCommutative_cyclicSqSemidirect (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hdiv : q ∣ p - 1) : ¬ IsMulCommutative (CyclicSqSemidirect p q hdiv) :=
  (SplitMetacyclicGroup.isMulCommutative_iff (p ^ 2) q (cyclicSqUnit p q hdiv)
    (cyclicSqUnit_pow p q hdiv)).not.mpr (cyclicSqUnit_ne_one p q hdiv)

/-- `CyclicSqSemidirect p q hdiv` is non-nilpotent. -/
theorem not_isNilpotent_cyclicSqSemidirect (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hdiv : q ∣ p - 1) : ¬ Group.IsNilpotent (CyclicSqSemidirect p q hdiv) := by
  intro _
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hpq : p ≠ q := ne_of_dvd_pow_sub_one hp hq (le_refl 1) (by simpa using hdiv)
  let a : CyclicSqSemidirect p q hdiv := SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let s : CyclicSqSemidirect p q hdiv := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have ha : a ^ (p ^ 2) = 1 := by
    change SemidirectProduct.inl (Multiplicative.ofAdd 1) ^ (p ^ 2) = 1
    rw [← map_pow, ofAdd_one_pow_zmod, map_one]
  have hs : s ^ q = 1 := by
    change SemidirectProduct.inr (Multiplicative.ofAdd 1) ^ q = 1
    rw [← map_pow, ofAdd_one_pow_zmod, map_one]
  have hcop : (orderOf s).Coprime (orderOf a) :=
    ((hq.coprime_iff_not_dvd.mpr fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
      ).pow_right 2).coprime_dvd_left (orderOf_dvd_of_pow_eq_one hs) |>.coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one ha)
  have hcomm : Commute s a := Group.IsNilpotent.commute_of_orderOf_coprime hcop
  have hconj : s * a * s⁻¹ = a := by rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
  have heval : s * a * s⁻¹ = SemidirectProduct.inl
      (Multiplicative.ofAdd ((cyclicSqUnit p q hdiv : ZMod (p ^ 2)) * 1)) :=
    SplitMetacyclicGroup.conj_s_inl (p ^ 2) q _ _ 1
  rw [heval, mul_one] at hconj
  exact cyclicSqUnit_ne_one p q hdiv <|
    Units.ext (Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective hconj))

/-- `CyclicSqSemidirect p q hdiv` contains an element of order `p ^ 2`. -/
theorem exists_orderOf_eq_sq_cyclicSqSemidirect (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hdiv : q ∣ p - 1) : ∃ g : CyclicSqSemidirect p q hdiv, orderOf g = p ^ 2 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1), ?_⟩
  rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  change addOrderOf (1 : ZMod (p ^ 2)) = p ^ 2
  simp

/-- When `q ∣ p - 1` (and hence `q ∣ p ^ 2 - 1`), `(C_p)^2 ⋊ C_q` and `C_{p^2} ⋊ C_q` are not
isomorphic. -/
theorem not_nonempty_fieldPrimeSemidirect_two_mulEquiv_cyclicSqSemidirect
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hdiv : q ∣ p - 1) (hdiv2 : q ∣ p ^ 2 - 1) :
    ¬ Nonempty (FieldPrimeSemidirect p 2 q (by decide) hdiv2 ≃* CyclicSqSemidirect p q hdiv) := by
  rintro ⟨e⟩
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hpq : p ≠ q := ne_of_dvd_pow_sub_one hp hq (le_refl 1) (by simpa using hdiv)
  obtain ⟨g, hg⟩ := exists_orderOf_eq_sq_cyclicSqSemidirect p q hdiv
  have hpow : g ^ (p * q) = 1 := by
    rw [← e.apply_symm_apply g, ← map_pow, pow_mul_eq_one_fieldPrimeSemidirect, map_one]
  have hdvd : p * p ∣ p * q := sq p ▸ hg ▸ orderOf_dvd_of_pow_eq_one hpow
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd))

/-! ### 4. Two non-isomorphic nilpotent non-abelian groups when `¬ CubeFree n` -/

private lemma quat_comm_of_sq_eq_one :
    ∀ x y : QuaternionGroup 2, x ^ 2 = 1 → y ^ 2 = 1 → x * y = y * x := by decide

private lemma dihedralFour_not_isMulCommutative : ¬ IsMulCommutative (DihedralGroup 4) := by
  intro _
  have h : (DihedralGroup.sr 0 : DihedralGroup 4) * DihedralGroup.sr 1 =
      DihedralGroup.sr 1 * DihedralGroup.sr 0 := mul_comm' _ _
  revert h; decide

private lemma quaternionTwo_not_isMulCommutative : ¬ IsMulCommutative (QuaternionGroup 2) := by
  intro _
  have h : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 =
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := mul_comm' _ _
  revert h; decide

private lemma heisenberg_not_isMulCommutative (p : ℕ) [Fact p.Prime] :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod p)) := by
  intro _
  have h : TauCeti.HeisenbergGroup.genV p * TauCeti.HeisenbergGroup.genU p =
      TauCeti.HeisenbergGroup.genU p * TauCeti.HeisenbergGroup.genV p := mul_comm' _ _
  rw [TauCeti.HeisenbergGroup.genV_mul_genU] at h
  have hz := congrArg TauCeti.HeisenbergGroup.z (mul_left_cancel (h.trans (mul_one _).symm))
  rw [TauCeti.HeisenbergGroup.genW_z, TauCeti.HeisenbergGroup.one_z] at hz
  exact one_ne_zero hz

private lemma isNilpotent_prod {G H : Type*} [Group G] [Group H]
    [Group.IsNilpotent G] [Group.IsNilpotent H] : Group.IsNilpotent (G × H) := inferInstance

/-- Every positive integer `n` that is not cube-free admits two non-isomorphic nilpotent
non-abelian groups of order `n`. -/
theorem exists_two_nonisomorphic_nonabelian_of_not_cubefree {n : ℕ} (hn : 0 < n)
    (hncf : ¬ n.Cubefree) :
    ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂),
      Nat.card G₁ = n ∧ Nat.card G₂ = n ∧
      ¬ IsMulCommutative G₁ ∧ ¬ IsMulCommutative G₂ ∧
      Group.IsNilpotent G₁ ∧ Group.IsNilpotent G₂ ∧
      ¬ Nonempty (G₁ ≃* G₂) := by
  rw [cubefree_iff_pos_and_factorization_le_two, not_and_or] at hncf
  obtain ⟨p, hp_mem, he⟩ : ∃ p ∈ n.primeFactors, 3 ≤ n.factorization p := by
    rcases hncf with h | h; · exact absurd hn h
    push Not at h; exact h
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  set e := n.factorization p
  have hdvd : p ^ e ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  set m := n / p ^ e
  have hm_mul : p ^ e * m = n := Nat.mul_div_cancel' hdvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hm_mul; omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hp_not_dvd_m : ¬ (p ∣ m) := fun hpm ↦ by
    have hle := (hp.pow_dvd_iff_le_factorization hn.ne').mp
      (pow_succ p e ▸ hm_mul ▸ mul_dvd_mul_left (p ^ e) hpm)
    omega
  let A : Type := (Fin (e - 3) → Multiplicative (ZMod p)) × Multiplicative (ZMod m)
  have hcardA : Nat.card A = p ^ (e - 3) * m := by simp [A, Nat.card_eq_fintype_card]
  have hnilA : Group.IsNilpotent A := CommGroup.isNilpotent
  have hcard_prod : p ^ 3 * Nat.card A = n := by
    rw [hcardA, ← mul_assoc, ← pow_add, show 3 + (e - 3) = e by omega, hm_mul]
  by_cases hp2 : p = 2
  · subst hp2
    have hcardD : Nat.card (DihedralGroup 4) = 2 ^ 3 := by rw [DihedralGroup.nat_card]; rfl
    have hcardQ : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
    have hnilD : Group.IsNilpotent (DihedralGroup 4) := (IsPGroup.of_card hcardD).isNilpotent
    have hnilQ : Group.IsNilpotent (QuaternionGroup 2) := (IsPGroup.of_card hcardQ).isNilpotent
    refine ⟨DihedralGroup 4 × A, QuaternionGroup 2 × A, inferInstance, inferInstance,
      by rw [Nat.card_prod, hcardD, hcard_prod], by rw [Nat.card_prod, hcardQ, hcard_prod],
      not_isMulCommutative_prod_left dihedralFour_not_isMulCommutative,
      not_isMulCommutative_prod_left quaternionTwo_not_isMulCommutative,
      isNilpotent_prod, isNilpotent_prod, ?_⟩
    rintro ⟨iso⟩
    let x : DihedralGroup 4 × A := (DihedralGroup.sr 0, 1)
    let y : DihedralGroup 4 × A := (DihedralGroup.sr 1, 1)
    have hsr0 : (DihedralGroup.sr 0 : DihedralGroup 4) ^ 2 = 1 := by decide
    have hsr1 : (DihedralGroup.sr 1 : DihedralGroup 4) ^ 2 = 1 := by decide
    have hx2 : x ^ 2 = 1 := Prod.ext hsr0 (one_pow 2)
    have hy2 : y ^ 2 = 1 := Prod.ext hsr1 (one_pow 2)
    have hex2 : (iso x) ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
    have hey2 : (iso y) ^ 2 = 1 := by rw [← map_pow, hy2, map_one]
    have hcommQ : iso x * iso y = iso y * iso x := Prod.ext
      (quat_comm_of_sq_eq_one (iso x).1 (iso y).1
        (congrArg Prod.fst hex2) (congrArg Prod.fst hey2))
      (mul_comm (iso x).2 (iso y).2)
    have hcommD : x * y = y * x := by
      apply iso.injective
      simpa [map_mul] using hcommQ
    have hsr : (DihedralGroup.sr 0 : DihedralGroup 4) * DihedralGroup.sr 1 =
        DihedralGroup.sr 1 * DihedralGroup.sr 0 := congrArg Prod.fst hcommD
    revert hsr; decide
  · have hcardH : Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 := by
      rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_eq_fintype_card, ZMod.card]
    have hcardM : Nat.card (ModularMaximalCyclicGroup p 0) = p ^ 3 :=
      ModularMaximalCyclicGroup.nat_card p 0
    have hnilH : Group.IsNilpotent (TauCeti.HeisenbergGroup (ZMod p)) :=
      (TauCeti.HeisenbergGroup.isPGroup_zmod p).isNilpotent
    refine ⟨TauCeti.HeisenbergGroup (ZMod p) × A, ModularMaximalCyclicGroup p 0 × A,
      inferInstance, inferInstance,
      by rw [Nat.card_prod, hcardH, hcard_prod], by rw [Nat.card_prod, hcardM, hcard_prod],
      not_isMulCommutative_prod_left (heisenberg_not_isMulCommutative p),
      not_isMulCommutative_prod_left (ModularMaximalCyclicGroup.not_isMulCommutative hp 0),
      isNilpotent_prod, isNilpotent_prod, ?_⟩
    rintro ⟨iso⟩
    have hcp : Nat.card (Multiplicative (ZMod p)) = p := by simp [Nat.card_eq_fintype_card]
    have hcm : Nat.card (Multiplicative (ZMod m)) = m := by simp [Nat.card_eq_fintype_card]
    have hpowG₁ : ∀ g : TauCeti.HeisenbergGroup (ZMod p) × A, g ^ (p * m) = 1 := by
      rintro ⟨h, f, z⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change h ^ (p * m) = 1
        rw [pow_mul, TauCeti.HeisenbergGroup.pow_eq_one_of_odd (hp.odd_of_ne_two hp2), one_pow]
      · funext i
        exact pow_eq_one_of_natCard_dvd (by rw [hcp]; exact dvd_mul_right p m) (f i)
      · exact pow_eq_one_of_natCard_dvd (by rw [hcm]; exact dvd_mul_left m p) z
    let y : ModularMaximalCyclicGroup p 0 × A := (ModularMaximalCyclicGroup.genU p, 1)
    have hy : y ^ (p * m) = 1 := by rw [← iso.apply_symm_apply y, ← map_pow, hpowG₁, map_one]
    have hdvd_pm : p * p ∣ p * m := sq p ▸ ModularMaximalCyclicGroup.orderOf_genU (p := p) ▸
      orderOf_dvd_of_pow_eq_one (congrArg Prod.fst hy)
    exact hp_not_dvd_m (Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd_pm)

end Papers.arxiv_2408_08427

end
