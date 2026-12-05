module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Dietrich, Willem A. de Graaf, "A
   computational approach to almost-inner derivations", arXiv:2403.05905 (v1),
   https://arxiv.org/abs/2403.05905v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05905.Defs
public import PaperLib.GroupTheory.Commutator.RestrictedLowerCentral
public import PaperLib.GroupTheory.Commutator.GradedLie
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Sah's Finite $p$-Group $G_p = (R, +) \rtimes U_1(R)$ and $p$-Central Series Filtration

This module formalizes Sah's family of finite $p$-groups $G_p$ of order $p^{15}$ and nilpotency
class $3$, together with its restricted lower $p$-central series filtration and associated graded
$\mathbb{F}_p$-Lie algebra $\mathfrak{g}_p$, used in Section 4 to construct a Lie algebra whose
Tate–Shafarevich algebra $\Sha(\mathfrak{g}_3)$ is non-abelian.

## Main declarations

* `Papers.arxiv_2403_05905.SahField`: the finite field $F = \mathbb{F}_{p^3}$ of order $p^3$.
* `Papers.arxiv_2403_05905.SahRing`: the $3$-dimensional $F$-vector space
  $R = F \oplus F\pi \oplus F\pi^2$ of cardinality $p^9$, equipped with the non-commutative ring
  multiplication induced by $\pi f = f^p \pi$ and $\pi^3 = 0$.
* `Papers.arxiv_2403_05905.SahUnitGroup`: the multiplicative group $U_1(R) = 1 + R\pi$ of
  cardinality $p^6$, its embedding into $R^\times$, non-commutativity, and center
  $Z(U_1(R)) = 1 + F\pi^2$ of cardinality $p^3$.
* `Papers.arxiv_2403_05905.SahGroup`: the semidirect product
  $G_p = (R, +) \rtimes U_1(R)$ of cardinality $p^{15}$.
* `Papers.arxiv_2403_05905.restrictedLowerPCentralSeries_sahGroup_four`,
  `Papers.arxiv_2403_05905.restrictedLowerPCentralSeries_sahGroup_two_ne_bot`,
  `Papers.arxiv_2403_05905.restrictedLowerPCentralSeries_sahGroup_three_ne_bot`: the
  restricted lower $p$-central series $G_p = \Gamma_1(G_p) > \Gamma_2(G_p) > \Gamma_3(G_p) >
  \Gamma_4(G_p) = 1$.
* `Papers.arxiv_2403_05905.SahAssociatedGradedLieRing`,
  `Papers.arxiv_2403_05905.SahTateShafarevichAlgebra`: the associated graded
  $\mathbb{F}_p$-Lie algebra $\mathfrak{g}_p$ and its Tate–Shafarevich Lie algebra.
* `Papers.arxiv_2403_05905.sahLiteralTwist_comm`: counterexample showing that the literal
  exponent $q = p^3$ in $\pi f = f^q \pi$ collapses $U_1(R)$ to a commutative group.

## Source correspondence

In `main.tex` (`arXiv:2403.05905v1`):
* Section 4 (`\label{secsha}`, lines 391–413, citing Sah, *Automorphisms of finite groups*,
  J. Algebra 10 (1968), Theorem, p. 67): `SahField`, `SahRing`, `SahUnitGroup`,
  `mem_center_sahUnitGroup_iff`, `SahGroup`, `sahGroup_card`,
  `restrictedLowerPCentralSeries_sahGroup_four`, `SahAssociatedGradedLieRing`,
  `SahTateShafarevichAlgebra`.

## Formalization Notes

* In `main.tex:391`, the left $F$-multiplication on $R$ is written $\pi f = f^q \pi$ with
  $q = p^3$. Since $f^{p^3} = f$ for every $f \in \mathbb{F}_{p^3}$, that exponent makes $R$ and
  $U_1(R)$ commutative (`sahLiteralTwist_comm`), contradicting $Z(U_1(R)) \cong
  (\mathbb{Z}/p\mathbb{Z})^3$ and $|G_p| = p^{15}$ of class $3$. As in Sah (1968, p. 67), the
  Frobenius twist is $\pi f = f^p \pi$.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_05905

open scoped commutatorElement

/-! ### 1. The Finite Field $F = \mathbb{F}_{p^3}$ -/

section Field

/-- The finite field $F = \mathbb{F}_{p^3}$ of cardinality $p^3$. -/
abbrev SahField (p : ℕ) [Fact p.Prime] :=
  GaloisField p 3

/-- `SahField p` has cardinality $p^3$. -/
theorem sahField_card (p : ℕ) [Fact p.Prime] : Nat.card (SahField p) = p ^ 3 :=
  GaloisField.card p 3 (by decide)

/-- Every element $x \in \mathbb{F}_{p^3}$ satisfies $x^{p^3} = x$. -/
theorem sahField_pow_cube (p : ℕ) [Fact p.Prime] (x : SahField p) : x ^ (p ^ 3) = x := by
  have : Fintype (SahField p) := Fintype.ofFinite (SahField p)
  have hcard : Fintype.card (SahField p) = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card, sahField_card]
  rw [← hcard]
  exact FiniteField.pow_card x

/-- Because $|\mathbb{F}_{p^3}| = p^3 > p$ while $X^p - X$ has at most $p$ roots, there exists
$c \in \mathbb{F}_{p^3}$ with $c^p \ne c$. -/
theorem sahField_exists_pow_ne_self (p : ℕ) [Fact p.Prime] : ∃ c : SahField p, c ^ p ≠ c := by
  classical
  have : Fintype (SahField p) := Fintype.ofFinite (SahField p)
  have hp : p.Prime := Fact.out
  by_contra h
  push Not at h
  let f : Polynomial (SahField p) := Polynomial.X ^ p - Polynomial.X
  have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hp.one_lt
  have hsub : (Finset.univ : Finset (SahField p)).val ≤ f.roots := by
    rw [Multiset.le_iff_count]
    intro a
    have hmem : a ∈ f.roots := (Polynomial.mem_roots hf_ne).mpr (by simp [f, h a])
    exact (Multiset.nodup_iff_count_le_one.mp (Finset.univ : Finset (SahField p)).nodup a).trans
      (Multiset.count_pos.mpr hmem)
  have hle_card : Fintype.card (SahField p) ≤ p :=
    calc
      Fintype.card (SahField p) = (Finset.univ : Finset (SahField p)).val.card := rfl
      _ ≤ f.roots.card := Multiset.card_le_card hsub
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = p := Polynomial.natDegree_X_pow_sub_X hp.one_lt
  have hcard : Fintype.card (SahField p) = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card, sahField_card]
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : p < p ^ 3 :=
    calc
      p = p * 1 := (mul_one p).symm
      _ < p * p ^ 2 := Nat.mul_lt_mul_of_pos_left (by nlinarith) hp.pos
      _ = p ^ 3 := by ring
  omega

end Field

/-! ### 2. Sah's Frobenius-Twisted Local Ring $R = F \oplus F\pi \oplus F\pi^2$ -/

section Ring

/-- Sah's ring $R = F \oplus F\pi \oplus F\pi^2$ of order $p^9$, with elements
$c_0 + c_1 \pi + c_2 \pi^2$ multiplied via $\pi f = f^p \pi$ and $\pi^3 = 0$. -/
@[ext]
structure SahRing (p : ℕ) [Fact p.Prime] where
  /-- Coefficient of $1$. -/
  c0 : SahField p
  /-- Coefficient of $\pi$. -/
  c1 : SahField p
  /-- Coefficient of $\pi^2$. -/
  c2 : SahField p

variable {p : ℕ} [Fact p.Prime]

instance : Zero (SahRing p) := ⟨⟨0, 0, 0⟩⟩
instance : One (SahRing p) := ⟨⟨1, 0, 0⟩⟩
instance : Add (SahRing p) := ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
instance : Neg (SahRing p) := ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.c2⟩⟩
instance : Sub (SahRing p) := ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
instance : Mul (SahRing p) :=
  ⟨fun a b ↦ ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0 ^ p,
    a.c0 * b.c2 + a.c1 * b.c1 ^ p + a.c2 * b.c0 ^ (p ^ 2)⟩⟩

@[simp] theorem sahRing_zero_c0 : (0 : SahRing p).c0 = 0 := (rfl)
@[simp] theorem sahRing_zero_c1 : (0 : SahRing p).c1 = 0 := (rfl)
@[simp] theorem sahRing_zero_c2 : (0 : SahRing p).c2 = 0 := (rfl)
@[simp] theorem sahRing_one_c0 : (1 : SahRing p).c0 = 1 := (rfl)
@[simp] theorem sahRing_one_c1 : (1 : SahRing p).c1 = 0 := (rfl)
@[simp] theorem sahRing_one_c2 : (1 : SahRing p).c2 = 0 := (rfl)
@[simp] theorem sahRing_add_c0 (a b : SahRing p) : (a + b).c0 = a.c0 + b.c0 := (rfl)
@[simp] theorem sahRing_add_c1 (a b : SahRing p) : (a + b).c1 = a.c1 + b.c1 := (rfl)
@[simp] theorem sahRing_add_c2 (a b : SahRing p) : (a + b).c2 = a.c2 + b.c2 := (rfl)
@[simp] theorem sahRing_neg_c0 (a : SahRing p) : (-a).c0 = -a.c0 := (rfl)
@[simp] theorem sahRing_neg_c1 (a : SahRing p) : (-a).c1 = -a.c1 := (rfl)
@[simp] theorem sahRing_neg_c2 (a : SahRing p) : (-a).c2 = -a.c2 := (rfl)
@[simp] theorem sahRing_sub_c0 (a b : SahRing p) : (a - b).c0 = a.c0 - b.c0 := (rfl)
@[simp] theorem sahRing_sub_c1 (a b : SahRing p) : (a - b).c1 = a.c1 - b.c1 := (rfl)
@[simp] theorem sahRing_sub_c2 (a b : SahRing p) : (a - b).c2 = a.c2 - b.c2 := (rfl)
@[simp] theorem sahRing_mul_c0 (a b : SahRing p) : (a * b).c0 = a.c0 * b.c0 := (rfl)
@[simp] theorem sahRing_mul_c1 (a b : SahRing p) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 ^ p := (rfl)
@[simp] theorem sahRing_mul_c2 (a b : SahRing p) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 ^ p + a.c2 * b.c0 ^ (p ^ 2) := (rfl)

private lemma frob_add_pow (x y : SahField p) : (x + y) ^ p = x ^ p + y ^ p :=
  add_pow_char x y p

private lemma frob_add_pow_sq (x y : SahField p) :
    (x + y) ^ (p ^ 2) = x ^ (p ^ 2) + y ^ (p ^ 2) := by
  rw [pow_two, pow_mul, frob_add_pow, frob_add_pow, ← pow_mul, ← pow_mul]

private lemma frob_zero_pow : (0 : SahField p) ^ p = 0 :=
  zero_pow (Fact.out : p.Prime).ne_zero

private lemma frob_zero_pow_sq : (0 : SahField p) ^ (p ^ 2) = 0 :=
  zero_pow (pow_ne_zero 2 (Fact.out : p.Prime).ne_zero)

private lemma frob_neg_pow (x : SahField p) : (-x) ^ p = -(x ^ p) := by
  have h := frob_add_pow (-x) x
  rw [neg_add_cancel, frob_zero_pow] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma frob_neg_pow_sq (x : SahField p) : (-x) ^ (p ^ 2) = -(x ^ (p ^ 2)) := by
  rw [pow_two, pow_mul, frob_neg_pow, frob_neg_pow, ← pow_mul, ← pow_two]

instance instRingSahRing : Ring (SahRing p) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by
    ext
    · simp [mul_add]
    · simp only [sahRing_mul_c1, sahRing_add_c0, sahRing_add_c1, frob_add_pow]; ring
    · simp only [sahRing_mul_c2, sahRing_add_c0, sahRing_add_c1, sahRing_add_c2,
        frob_add_pow, frob_add_pow_sq]; ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp [frob_zero_pow, frob_zero_pow_sq]
  mul_assoc a b c := by
    ext
    · simp [mul_assoc]
    · simp only [sahRing_mul_c0, sahRing_mul_c1, mul_pow]; ring
    · simp only [sahRing_mul_c0, sahRing_mul_c1, sahRing_mul_c2, frob_add_pow, mul_pow]
      have hpow : (c.c0 ^ p) ^ p = c.c0 ^ (p ^ 2) := by rw [← pow_mul, ← pow_two]
      rw [hpow]; ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp [frob_zero_pow]

variable (p)

/-- The nilpotent generator $\pi = (0, 1, 0) \in R$. -/
def sahPi : SahRing p := ⟨0, 1, 0⟩

/-- Scalar inclusion $F \to R$, $f \mapsto (f, 0, 0)$. -/
def sahScalar (f : SahField p) : SahRing p := ⟨f, 0, 0⟩

/-- In $R$, $\pi^2 = (0, 0, 1)$. -/
theorem sahPi_sq : sahPi p ^ 2 = ⟨0, 0, 1⟩ := by
  rw [sq]
  ext
  · exact mul_zero _
  · simp [sahPi, (Fact.out : p.Prime).ne_zero]
  · simp [sahPi, frob_zero_pow_sq]

/-- In $R$, $\pi^3 = 0$. -/
theorem sahPi_cube : sahPi p ^ 3 = 0 := by
  rw [pow_succ, sahPi_sq]
  ext
  · exact mul_zero _
  · simp [sahPi]
  · simp [sahPi, frob_zero_pow_sq]

/-- The Frobenius twist relation $\pi f = f^p \pi$ in $R$. -/
theorem sahPi_mul_sahScalar (f : SahField p) :
    sahPi p * sahScalar p f = sahScalar p (f ^ p) * sahPi p := by
  ext
  · simp [sahPi, sahScalar]
  · simp [sahPi, sahScalar]
  · simp [sahPi, sahScalar, frob_zero_pow, frob_zero_pow_sq]

/-- Basis expansion $r = c_0 + c_1 \pi + c_2 \pi^2$ in $R$. -/
theorem sahRing_eq_sum_powers (r : SahRing p) :
    r = sahScalar p r.c0 + sahScalar p r.c1 * sahPi p + sahScalar p r.c2 * sahPi p ^ 2 := by
  rw [sahPi_sq]
  ext
  · simp [sahScalar, sahPi]
  · simp [sahScalar, sahPi]
  · simp [sahScalar, sahPi, frob_zero_pow, frob_zero_pow_sq]

/-- Coordinate equivalence $R \simeq F \times F \times F$. -/
def sahRingEquivProd : SahRing p ≃ SahField p × SahField p × SahField p where
  toFun r := (r.c0, r.c1, r.c2)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Sah's ring $R$ has cardinality $p^9$. -/
theorem sahRing_card : Nat.card (SahRing p) = p ^ 9 := by
  rw [Nat.card_congr (sahRingEquivProd p), Nat.card_prod, Nat.card_prod, sahField_card]; ring

end Ring

/-! ### 3. The Unit Subgroup $U_1(R) = 1 + R\pi$ -/

section UnitGroup

/-- The multiplicative group $U_1(R) = 1 + R\pi$ of units of $R$ with constant coefficient $1$,
parameterized by pairs $(u_1, u_2) \in F^2$ representing $1 + u_1 \pi + u_2 \pi^2$. -/
@[ext]
structure SahUnitGroup (p : ℕ) [Fact p.Prime] where
  /-- Coefficient of $\pi$. -/
  u1 : SahField p
  /-- Coefficient of $\pi^2$. -/
  u2 : SahField p

variable {p : ℕ} [Fact p.Prime]

instance : One (SahUnitGroup p) := ⟨⟨0, 0⟩⟩
instance : Mul (SahUnitGroup p) := ⟨fun a b ↦ ⟨a.u1 + b.u1, a.u2 + b.u2 + a.u1 * b.u1 ^ p⟩⟩
instance : Inv (SahUnitGroup p) := ⟨fun a ↦ ⟨-a.u1, -a.u2 + a.u1 * a.u1 ^ p⟩⟩

@[simp] theorem sahUnitGroup_one_u1 : (1 : SahUnitGroup p).u1 = 0 := (rfl)
@[simp] theorem sahUnitGroup_one_u2 : (1 : SahUnitGroup p).u2 = 0 := (rfl)
@[simp] theorem sahUnitGroup_mul_u1 (a b : SahUnitGroup p) : (a * b).u1 = a.u1 + b.u1 := (rfl)
@[simp] theorem sahUnitGroup_mul_u2 (a b : SahUnitGroup p) :
    (a * b).u2 = a.u2 + b.u2 + a.u1 * b.u1 ^ p := (rfl)
@[simp] theorem sahUnitGroup_inv_u1 (a : SahUnitGroup p) : a⁻¹.u1 = -a.u1 := (rfl)
@[simp] theorem sahUnitGroup_inv_u2 (a : SahUnitGroup p) :
    a⁻¹.u2 = -a.u2 + a.u1 * a.u1 ^ p := (rfl)

instance instGroupSahUnitGroup : Group (SahUnitGroup p) where
  mul_assoc a b c := by
    ext
    · simp [add_assoc]
    · simp only [sahUnitGroup_mul_u1, sahUnitGroup_mul_u2, frob_add_pow]; ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp [frob_zero_pow]
  inv_mul_cancel a := by
    ext
    · simp
    · simp only [sahUnitGroup_mul_u2, sahUnitGroup_inv_u1, sahUnitGroup_inv_u2, sahUnitGroup_one_u2]
      ring

variable (p)

/-- Underlying ring element $1 + u_1 \pi + u_2 \pi^2 \in R$ of $u \in U_1(R)$. -/
def sahUnitVal (u : SahUnitGroup p) : SahRing p := ⟨1, u.u1, u.u2⟩

theorem sahUnitVal_one : sahUnitVal p 1 = 1 := (rfl)

theorem sahUnitVal_mul (u v : SahUnitGroup p) :
    sahUnitVal p (u * v) = sahUnitVal p u * sahUnitVal p v := by
  ext <;> simp [sahUnitVal, add_comm, add_assoc]

/-- Canonical group monomorphism $U_1(R) \hookrightarrow R^\times$. -/
def sahUnitToRing : SahUnitGroup p →* (SahRing p)ˣ where
  toFun u :=
    { val := sahUnitVal p u
      inv := sahUnitVal p u⁻¹
      val_inv := (sahUnitVal_mul p u u⁻¹).symm.trans (by rw [mul_inv_cancel]; rfl)
      inv_val := (sahUnitVal_mul p u⁻¹ u).symm.trans (by rw [inv_mul_cancel]; rfl) }
  map_one' := Units.ext rfl
  map_mul' u v := Units.ext (sahUnitVal_mul p u v)

/-- The embedding $U_1(R) \hookrightarrow R^\times$ is injective. -/
theorem sahUnitToRing_injective : Function.Injective (sahUnitToRing p) := by
  intro u v h
  have hval : sahUnitVal p u = sahUnitVal p v := congrArg Units.val h
  exact SahUnitGroup.ext (congrArg SahRing.c1 hval) (congrArg SahRing.c2 hval)

/-- Coordinate equivalence $U_1(R) \simeq F \times F$. -/
def sahUnitGroupEquivProd : SahUnitGroup p ≃ SahField p × SahField p where
  toFun u := (u.u1, u.u2)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The unit subgroup $U_1(R)$ has cardinality $p^6$. -/
theorem sahUnitGroup_card : Nat.card (SahUnitGroup p) = p ^ 6 := by
  rw [Nat.card_congr (sahUnitGroupEquivProd p), Nat.card_prod, sahField_card]; ring

/-- The center of $U_1(R)$ consists precisely of elements with $u_1 = 0$, i.e., $1 + F\pi^2$. -/
theorem mem_center_sahUnitGroup_iff (u : SahUnitGroup p) :
    u ∈ Subgroup.center (SahUnitGroup p) ↔ u.u1 = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hcomm
    have h1 : (⟨1, 0⟩ : SahUnitGroup p) * u = u * ⟨1, 0⟩ := hcomm ⟨1, 0⟩
    have hu1 : u.u1 ^ p = u.u1 := by
      have := congrArg SahUnitGroup.u2 h1
      simp only [sahUnitGroup_mul_u2, zero_add, add_zero, one_mul, one_pow, mul_one] at this
      exact add_left_cancel this
    obtain ⟨c, hc⟩ := sahField_exists_pow_ne_self p
    have hc_comm : (⟨c, 0⟩ : SahUnitGroup p) * u = u * ⟨c, 0⟩ := hcomm ⟨c, 0⟩
    have hc2 : c * u.u1 ^ p = u.u1 * c ^ p := by
      have := congrArg SahUnitGroup.u2 hc_comm
      simp only [sahUnitGroup_mul_u2, zero_add, add_zero] at this
      exact add_left_cancel this
    rw [hu1] at hc2
    have hprod : u.u1 * (c ^ p - c) = 0 := by
      rw [mul_sub, ← hc2, mul_comm c u.u1, sub_self]
    rcases mul_eq_zero.mp hprod with h0 | hdiff
    · exact h0
    · exact False.elim (hc (sub_eq_zero.mp hdiff))
  · intro hu1 v
    ext
    · simp [add_comm]
    · simp [hu1, frob_zero_pow, add_comm]

/-- Equivalence between $Z(U_1(R))$ and $F$. -/
def centerSahUnitGroupEquiv : Subgroup.center (SahUnitGroup p) ≃ SahField p where
  toFun z := z.1.u2
  invFun x := ⟨⟨0, x⟩, (mem_center_sahUnitGroup_iff p ⟨0, x⟩).mpr rfl⟩
  left_inv z := Subtype.ext (SahUnitGroup.ext ((mem_center_sahUnitGroup_iff p z.1).mp z.2).symm rfl)
  right_inv _ := rfl

/-- The center $Z(U_1(R))$ has cardinality $p^3$. -/
theorem center_sahUnitGroup_card : Nat.card (Subgroup.center (SahUnitGroup p)) = p ^ 3 := by
  rw [Nat.card_congr (centerSahUnitGroupEquiv p), sahField_card]

/-- $U_1(R)$ is non-abelian for every prime $p$. -/
theorem sahUnitGroup_exists_not_comm : ∃ u v : SahUnitGroup p, u * v ≠ v * u := by
  obtain ⟨c, hc⟩ := sahField_exists_pow_ne_self p
  refine ⟨⟨1, 0⟩, ⟨c, 0⟩, fun h ↦ hc ?_⟩
  have := congrArg SahUnitGroup.u2 h
  simp only [sahUnitGroup_mul_u2, zero_add, add_zero, one_mul, one_pow, mul_one] at this
  exact this

end UnitGroup

/-! ### 4. Sah's Semidirect Product $G_p = (R, +) \rtimes U_1(R)$ -/

section Group

/-- Left multiplication action of $U_1(R)$ on $(R, +)$ as an automorphism group homomorphism. -/
def sahMulAction (p : ℕ) [Fact p.Prime] :
    SahUnitGroup p →* MulAut (Multiplicative (SahRing p)) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd (sahUnitVal p u * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (sahUnitVal p u⁻¹ * Multiplicative.toAdd x)
      left_inv := fun x ↦ by
        simp [← mul_assoc, ← sahUnitVal_mul, sahUnitVal_one]
      right_inv := fun x ↦ by
        simp [← mul_assoc, ← sahUnitVal_mul, sahUnitVal_one]
      map_mul' := fun x y ↦ by simp [mul_add, ofAdd_add] }
  map_one' := MulEquiv.ext fun x ↦ by simp [sahUnitVal_one]
  map_mul' u v := MulEquiv.ext fun x ↦ by simp [sahUnitVal_mul, mul_assoc]

@[simp]
theorem sahMulAction_apply (p : ℕ) [Fact p.Prime] (u : SahUnitGroup p)
    (x : Multiplicative (SahRing p)) :
    sahMulAction p u x = Multiplicative.ofAdd (sahUnitVal p u * Multiplicative.toAdd x) :=
  (rfl)

@[simp]
theorem sahMulAction_symm_apply (p : ℕ) [Fact p.Prime] (u : SahUnitGroup p)
    (x : Multiplicative (SahRing p)) :
    (sahMulAction p u).symm x =
      Multiplicative.ofAdd (sahUnitVal p u⁻¹ * Multiplicative.toAdd x) :=
  (rfl)

/-- Sah's finite $p$-group $G_p = (R, +) \rtimes U_1(R)$. -/
abbrev SahGroup (p : ℕ) [Fact p.Prime] :=
  Multiplicative (SahRing p) ⋊[sahMulAction p] SahUnitGroup p

/-- Sah's group $G_p$ has order $p^{15}$. -/
theorem sahGroup_card (p : ℕ) [Fact p.Prime] : Nat.card (SahGroup p) = p ^ 15 := by
  rw [Nat.card_congr (SemidirectProduct.equivProd), Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, sahRing_card, sahUnitGroup_card]; ring

/-- $G_p$ is non-abelian for every prime $p$. -/
theorem sahGroup_exists_not_comm (p : ℕ) [Fact p.Prime] :
    ∃ g h : SahGroup p, g * h ≠ h * g := by
  obtain ⟨u, v, huv⟩ := sahUnitGroup_exists_not_comm p
  refine ⟨SemidirectProduct.inr u, SemidirectProduct.inr v, fun h ↦ huv ?_⟩
  have := congrArg SemidirectProduct.right h
  simpa using this

end Group

/-! ### 5. Restricted Lower $p$-Central Series and Associated Graded $\mathbb{F}_p$-Lie Algebra -/

section PCentralSeries

variable (p : ℕ) [Fact p.Prime]

/-- Second filtration subgroup $F_2 \le G_p$, defined by $c_0 = 0$ and $u_1 = 0$
(order $p^9$, elementary abelian of exponent $p$). -/
def sahFiltrationTwo : Subgroup (SahGroup p) where
  carrier := {g | (Multiplicative.toAdd g.left).c0 = 0 ∧ g.right.u1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {a b} ha hb := ⟨by simp [sahUnitVal, ha.1, hb.1], by simp [ha.2, hb.2]⟩
  inv_mem' {a} ha := ⟨by simp [sahUnitVal, ha.1], by simp [ha.2]⟩

/-- Third filtration subgroup $F_3 \le G_p$, defined by $c_0 = c_1 = 0$ and $u_1 = u_2 = 0$
(central in $G_p$, order $p^3$). -/
def sahFiltrationThree : Subgroup (SahGroup p) where
  carrier := {g | (Multiplicative.toAdd g.left).c0 = 0 ∧ (Multiplicative.toAdd g.left).c1 = 0 ∧
    g.right.u1 = 0 ∧ g.right.u2 = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' {a b} ha hb :=
    ⟨by simp [sahUnitVal, ha.1, hb.1],
     by simp [sahUnitVal, ha.2.1, ha.2.2.1, hb.1, hb.2.1],
     by simp [ha.2.2.1, hb.2.2.1],
     by simp [ha.2.2.1, ha.2.2.2, hb.2.2.2]⟩
  inv_mem' {a} ha :=
    ⟨by simp [sahUnitVal, ha.1],
     by simp [sahUnitVal, ha.1, ha.2.1, ha.2.2.1],
     by simp [ha.2.2.1],
     by simp [ha.2.2.1, ha.2.2.2]⟩

/-- Upper-bound filtration $F_0 = F_1 = \top \ge F_2 \ge F_3 \ge F_s = \bot$ ($s \ge 4$) for the
restricted lower $p$-central series of $G_p$. -/
def sahFiltration : ℕ → Subgroup (SahGroup p)
  | 0 => ⊤
  | 1 => ⊤
  | 2 => sahFiltrationTwo p
  | 3 => sahFiltrationThree p
  | _ + 4 => ⊥

private lemma sahFiltration_antitone : Antitone (sahFiltration p) := by
  intro m n hmn
  rcases m with _ | _ | _ | _ | m <;> rcases n with _ | _ | _ | _ | n <;>
    first | omega | exact le_rfl | exact le_top | exact bot_le | exact fun _ h ↦ ⟨h.1, h.2.2.1⟩

private lemma sahUnitGroup_pow (u : SahUnitGroup p) (k : ℕ) :
    u ^ k = ⟨k • u.u1, k • u.u2 + (k.choose 2) • (u.u1 * u.u1 ^ p)⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · simp; ring
    · simp only [sahUnitGroup_mul_u2, Nat.choose_succ_succ, Nat.choose_one_right, add_nsmul,
        succ_nsmul]; ring

private lemma sahGroup_pow_components (r : SahRing p) (u : SahUnitGroup p) (k : ℕ) :
    (⟨Multiplicative.ofAdd r, u⟩ : SahGroup p) ^ k =
      ⟨Multiplicative.ofAdd ⟨k • r.c0,
        k • r.c1 + (k.choose 2) • (u.u1 * r.c0 ^ p),
        k • r.c2 + (k.choose 2) • (u.u1 * r.c1 ^ p + u.u2 * r.c0 ^ (p ^ 2)) +
          (k.choose 3) • (u.u1 * u.u1 ^ p * r.c0 ^ (p ^ 2))⟩,
       u ^ k⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    refine SemidirectProduct.ext ?_ (pow_succ u k).symm
    ext
    · simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, sahMulAction_apply,
        sahUnitVal, sahRing_add_c0, sahRing_mul_c0, one_mul, succ_nsmul, nsmul_eq_mul]
    · simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, sahMulAction_apply,
        sahUnitVal, sahUnitGroup_pow, sahRing_add_c1, sahRing_mul_c1, one_mul,
        Nat.choose_succ_succ, Nat.choose_one_right, succ_nsmul, nsmul_eq_mul, Nat.cast_add]
      ring
    · simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, sahMulAction_apply,
        sahUnitVal, sahUnitGroup_pow, sahRing_add_c2, sahRing_mul_c2, one_mul,
        Nat.choose_succ_succ, Nat.choose_one_right, succ_nsmul, nsmul_eq_mul, Nat.cast_add]
      ring

private lemma sahField_nsmul_prime (x : SahField p) : p • x = 0 := by
  rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

private lemma sahGroup_pow_prime_eq (g : SahGroup p) :
    let r := Multiplicative.toAdd g.left
    let u := g.right
    g ^ p =
      ⟨Multiplicative.ofAdd ⟨0,
        (p.choose 2) • (u.u1 * r.c0 ^ p),
        (p.choose 2) • (u.u1 * r.c1 ^ p + u.u2 * r.c0 ^ (p ^ 2)) +
          (p.choose 3) • (u.u1 * u.u1 ^ p * r.c0 ^ (p ^ 2))⟩,
       ⟨0, (p.choose 2) • (u.u1 * u.u1 ^ p)⟩⟩ := by
  obtain ⟨x, u⟩ := g
  have h := sahGroup_pow_components p (Multiplicative.toAdd x) u p
  simp only [ofAdd_toAdd] at h
  simp only [h, sahUnitGroup_pow, sahField_nsmul_prime, zero_add]

private lemma sahGroup_pow_prime_mem_two (g : SahGroup p) : g ^ p ∈ sahFiltrationTwo p := by
  rw [sahGroup_pow_prime_eq]; exact ⟨rfl, rfl⟩

private lemma sahGroup_pow_prime_mem_three_of_ne_two (hp2 : p ≠ 2) (g : SahGroup p) :
    g ^ p ∈ sahFiltrationThree p := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨q2, hq2⟩ := hp.dvd_choose_self (by omega : 2 ≠ 0) (by omega : 2 < p)
  rw [sahGroup_pow_prime_eq]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · change (p.choose 2) • (g.right.u1 * (Multiplicative.toAdd g.left).c0 ^ p) = 0
    simp only [hq2, mul_nsmul, sahField_nsmul_prime, smul_zero]
  · change (p.choose 2) • (g.right.u1 * g.right.u1 ^ p) = 0
    simp only [hq2, mul_nsmul, sahField_nsmul_prime, smul_zero]

private lemma sahGroup_pow_prime_eq_one_of_five_le (hp5 : 5 ≤ p) (g : SahGroup p) :
    g ^ p = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨q2, hq2⟩ := hp.dvd_choose_self (by omega : 2 ≠ 0) (by omega : 2 < p)
  obtain ⟨q3, hq3⟩ := hp.dvd_choose_self (by omega : 3 ≠ 0) (by omega : 3 < p)
  rw [sahGroup_pow_prime_eq]
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    ext <;> simp only [SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one, sahRing_zero_c0,
      sahRing_zero_c1, sahRing_zero_c2, hq2, hq3, mul_nsmul, sahField_nsmul_prime, smul_zero,
      add_zero]
  · ext <;> simp only [SemidirectProduct.one_right, sahUnitGroup_one_u1, sahUnitGroup_one_u2,
      hq2, mul_nsmul, sahField_nsmul_prime, smul_zero]

private lemma sahFiltrationTwo_pow_prime_eq_one {g : SahGroup p} (hg : g ∈ sahFiltrationTwo p) :
    g ^ p = 1 := by
  have hx0 : (Multiplicative.toAdd g.left).c0 = 0 := hg.1
  have hu1 : g.right.u1 = 0 := hg.2
  rw [sahGroup_pow_prime_eq]
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    ext <;> simp [hx0, hu1, frob_zero_pow_sq]
  · ext <;> simp [hu1]

private lemma commutator_mem_sahFiltrationTwo (g h : SahGroup p) :
    ⁅g, h⁆ ∈ sahFiltrationTwo p := by
  refine ⟨?_, ?_⟩
  · change (Multiplicative.toAdd (g * h * g⁻¹ * h⁻¹).left).c0 = 0
    simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, sahMulAction, sahUnitVal]
  · change (g * h * g⁻¹ * h⁻¹).right.u1 = 0
    simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right]

private lemma commutator_mem_sahFiltrationThree (g : SahGroup p) {x : SahGroup p}
    (hx : x ∈ sahFiltrationTwo p) : ⁅g, x⁆ ∈ sahFiltrationThree p := by
  have hx0 : (Multiplicative.toAdd x.left).c0 = 0 := hx.1
  have hxu1 : x.right.u1 = 0 := hx.2
  have h1 := commutator_mem_sahFiltrationTwo p g x
  refine ⟨h1.1, ?_, h1.2, ?_⟩
  · change (Multiplicative.toAdd (g * x * g⁻¹ * x⁻¹).left).c1 = 0
    simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, sahMulAction, sahUnitVal,
      hx0, hxu1, frob_zero_pow]
  · change (g * x * g⁻¹ * x⁻¹).right.u2 = 0
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, sahUnitGroup_mul_u1,
      sahUnitGroup_mul_u2, sahUnitGroup_inv_u1, sahUnitGroup_inv_u2, hxu1, frob_zero_pow,
      frob_neg_pow]
    ring

private lemma commutator_eq_one_of_mem_sahFiltrationThree (g : SahGroup p) {x : SahGroup p}
    (hx : x ∈ sahFiltrationThree p) : ⁅g, x⁆ = 1 := by
  have hx0 : (Multiplicative.toAdd x.left).c0 = 0 := hx.1
  have hx1 : (Multiplicative.toAdd x.left).c1 = 0 := hx.2.1
  have hxu1 : x.right.u1 = 0 := hx.2.2.1
  have hxu2 : x.right.u2 = 0 := hx.2.2.2
  rw [commutatorElement_def]
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    ext
    · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, sahMulAction, sahUnitVal, hx0]
    · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, sahMulAction, sahUnitVal,
        hx0, hx1, hxu1, frob_zero_pow]
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
        SemidirectProduct.mul_right, SemidirectProduct.inv_right, SemidirectProduct.one_left,
        sahMulAction_apply, sahUnitVal, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one,
        sahRing_zero_c2, sahRing_add_c2, sahRing_neg_c0, sahRing_neg_c1, sahRing_neg_c2,
        sahRing_mul_c0, sahRing_mul_c1, sahRing_mul_c2, sahUnitGroup_mul_u1, sahUnitGroup_mul_u2,
        sahUnitGroup_inv_u1, sahUnitGroup_inv_u2, hx0, hx1, hxu1, hxu2, frob_zero_pow,
        frob_zero_pow_sq, frob_add_pow, frob_neg_pow, frob_neg_pow_sq, mul_pow, add_zero,
        mul_zero, one_mul, neg_zero]
      have hpow : ((Multiplicative.toAdd g.left).c0 ^ p) ^ p =
          (Multiplicative.toAdd g.left).c0 ^ (p ^ 2) := by rw [← pow_mul, ← pow_two]
      rw [hpow]; ring
  · ext
    · simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hxu1]
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
        SemidirectProduct.one_right, sahUnitGroup_mul_u1, sahUnitGroup_mul_u2,
        sahUnitGroup_inv_u1, sahUnitGroup_inv_u2, sahUnitGroup_one_u2, hxu1, hxu2, frob_zero_pow,
        frob_neg_pow]
      ring

private lemma sahFiltration_add_four (n : ℕ) : sahFiltration p (n + 4) = ⊥ :=
  (rfl)

private lemma iteratedCommutator_mem_sahFiltration :
    ∀ (l : List (SahGroup p)), 1 ≤ l.length →
      Group.iteratedCommutator l ∈ sahFiltration p l.length
  | [], hl => by simp at hl
  | [_], _ => trivial
  | [x, y], _ => by
    rw [Group.iteratedCommutator_pair]
    exact commutator_mem_sahFiltrationTwo p x y
  | [x, y, z], _ => by
    rw [Group.iteratedCommutator_cons_cons, Group.iteratedCommutator_pair]
    exact commutator_mem_sahFiltrationThree p x (commutator_mem_sahFiltrationTwo p y z)
  | [x, y, z, w], _ => by
    rw [Group.iteratedCommutator_cons_cons, Group.iteratedCommutator_cons_cons,
      Group.iteratedCommutator_pair,
      commutator_eq_one_of_mem_sahFiltrationThree p x
        (commutator_mem_sahFiltrationThree p y (commutator_mem_sahFiltrationTwo p z w))]
    exact Subgroup.one_mem _
  | x :: y :: z :: w :: v :: vs, _ => by
    have hrec := iteratedCommutator_mem_sahFiltration (y :: z :: w :: v :: vs) (by simp)
    have hlen : (y :: z :: w :: v :: vs).length = vs.length + 4 := by simp
    rw [hlen, sahFiltration_add_four] at hrec
    have hbot : Group.iteratedCommutator (y :: z :: w :: v :: vs) = 1 := Subgroup.mem_bot.mp hrec
    rw [Group.iteratedCommutator_cons_cons, hbot, commutatorElement_one_right]
    exact Subgroup.one_mem _

/-- Every term $\Gamma_s(G_p)$ of the restricted lower $p$-central series of $G_p$ is contained in
`sahFiltration p s`. -/
theorem restrictedLowerPCentralSeries_sahGroup_le (s : ℕ) :
    Subgroup.restrictedLowerPCentralSeries p (SahGroup p) s ≤ sahFiltration p s := by
  have hp : p.Prime := Fact.out
  rw [Subgroup.restrictedLowerPCentralSeries_def, Subgroup.closure_le]
  rintro _ ⟨l, t, hl, hs, rfl⟩
  have hcomm := iteratedCommutator_mem_sahFiltration p l hl
  rcases t with _ | _ | t
  · rw [pow_zero, mul_one] at hs
    rw [pow_zero, pow_one]
    exact sahFiltration_antitone p hs hcomm
  · rw [pow_one] at hs ⊢
    by_cases hl1 : l.length = 1
    · rw [hl1, one_mul] at hs
      by_cases hp2 : p = 2
      · subst hp2; exact sahFiltration_antitone 2 hs (sahGroup_pow_prime_mem_two 2 _)
      · by_cases hp3 : p = 3
        · subst hp3
          exact sahFiltration_antitone 3 hs
            (sahGroup_pow_prime_mem_three_of_ne_two 3 (by decide) _)
        · have hp5 : 5 ≤ p := by
            rcases hp.eq_two_or_odd with rfl | _
            · contradiction
            · have := hp.two_le; omega
          rw [sahGroup_pow_prime_eq_one_of_five_le p hp5]; exact Subgroup.one_mem _
    · have hlen2 : 2 ≤ l.length := by
        match l with
        | [] => simp at hl
        | [_] => simp at hl1
        | _ :: _ :: _ => simp
      rw [sahFiltrationTwo_pow_prime_eq_one p (sahFiltration_antitone p hlen2 hcomm)]
      exact Subgroup.one_mem _
  · have h1 := sahFiltrationTwo_pow_prime_eq_one p
      (sahGroup_pow_prime_mem_two p (Group.iteratedCommutator l))
    rw [pow_succ, mul_comm, pow_mul, pow_succ', pow_mul, h1, one_pow]
    exact Subgroup.one_mem _

/-- The restricted lower $p$-central series of $G_p$ terminates at step $4$: $\Gamma_4(G_p) = 1$
(`main.tex:407`). -/
theorem restrictedLowerPCentralSeries_sahGroup_four :
    Subgroup.restrictedLowerPCentralSeries p (SahGroup p) 4 = ⊥ :=
  le_bot_iff.mp (restrictedLowerPCentralSeries_sahGroup_le p 4)

private def sahGen1 : SahGroup p := ⟨1, ⟨1, 0⟩⟩
private def sahGen2 : SahGroup p := ⟨Multiplicative.ofAdd ⟨1, 0, 0⟩, 1⟩

private lemma sahGroup_comm_gen1_gen2 :
    ⁅sahGen1 p, sahGen2 p⁆ = ⟨Multiplicative.ofAdd ⟨0, 1, 0⟩, 1⟩ := by
  rw [commutatorElement_def]
  ext <;> simp [sahGen1, sahGen2, sahUnitVal, (Fact.out : p.Prime).ne_zero]

private lemma sahGroup_iteratedComm_gen1_gen2 :
    ⁅sahGen1 p, ⁅sahGen1 p, sahGen2 p⁆⁆ = ⟨Multiplicative.ofAdd ⟨0, 0, 1⟩, 1⟩ := by
  rw [sahGroup_comm_gen1_gen2, commutatorElement_def]
  ext <;> simp [sahGen1, sahUnitVal, frob_zero_pow]

/-- Non-triviality at step $2$: $\Gamma_2(G_p) \ne 1$. -/
theorem restrictedLowerPCentralSeries_sahGroup_two_ne_bot :
    Subgroup.restrictedLowerPCentralSeries p (SahGroup p) 2 ≠ ⊥ := by
  intro hbot
  have hmem : ⁅sahGen1 p, sahGen2 p⁆ ∈ Subgroup.restrictedLowerPCentralSeries p (SahGroup p) 2 := by
    simpa [Group.iteratedCommutator_pair] using
      Subgroup.generator_pow_mem_restrictedLowerPCentralSeries p (s := 2)
        (l := [sahGen1 p, sahGen2 p]) (t := 0) (by simp) (by simp)
  rw [hbot, Subgroup.mem_bot, sahGroup_comm_gen1_gen2] at hmem
  have hc1 := congrArg (fun g : SahGroup p ↦ (Multiplicative.toAdd g.left).c1) hmem
  simp at hc1

/-- Non-triviality at step $3$: $\Gamma_3(G_p) \ne 1$, so $G_p$ has exact $p$-central length $3$. -/
theorem restrictedLowerPCentralSeries_sahGroup_three_ne_bot :
    Subgroup.restrictedLowerPCentralSeries p (SahGroup p) 3 ≠ ⊥ := by
  intro hbot
  have hmem : ⁅sahGen1 p, ⁅sahGen1 p, sahGen2 p⁆⁆ ∈
      Subgroup.restrictedLowerPCentralSeries p (SahGroup p) 3 := by
    simpa [Group.iteratedCommutator_cons_cons, Group.iteratedCommutator_pair] using
      Subgroup.generator_pow_mem_restrictedLowerPCentralSeries p (s := 3)
        (l := [sahGen1 p, sahGen1 p, sahGen2 p]) (t := 0) (by simp) (by simp)
  rw [hbot, Subgroup.mem_bot, sahGroup_iteratedComm_gen1_gen2] at hmem
  have hc2 := congrArg (fun g : SahGroup p ↦ (Multiplicative.toAdd g.left).c2) hmem
  simp at hc2

/-- The associated graded Lie ring $\mathfrak{g}_p = \bigoplus_{m \ge 0}
(\Gamma_{m + 1}(G_p) / \Gamma_{m + 2}(G_p))_{\mathrm{add}}$ of Sah's group $G_p$ with respect to
its restricted lower $p$-central series (`main.tex:407–410`). -/
abbrev SahAssociatedGradedLieRing :=
  (Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
    (Fact.out : p.Prime) (SahGroup p)).AssociatedGraded

/-- All graded pieces $\mathrm{gr}_m(\mathfrak{g}_p)$ vanish for $m \ge 3$ because
$\Gamma_4(G_p) = 1$. -/
theorem subsingleton_sahGradedPiece_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    Subsingleton ((Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
      (Fact.out : p.Prime) (SahGroup p)).GradedPiece m) := by
  rw [(Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
    (Fact.out : p.Prime) (SahGroup p)).subsingleton_gradedPiece_iff]
  have h1 : Subgroup.restrictedLowerPCentralSeries p (SahGroup p) (m + 1) = ⊥ :=
    le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p (SahGroup p)
      (by omega : 4 ≤ m + 1)).trans_eq (restrictedLowerPCentralSeries_sahGroup_four p))
  have h2 : Subgroup.restrictedLowerPCentralSeries p (SahGroup p) (m + 1 + 1) = ⊥ :=
    le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p (SahGroup p)
      (by omega : 4 ≤ m + 1 + 1)).trans_eq (restrictedLowerPCentralSeries_sahGroup_four p))
  exact h1.trans h2.symm

/-- Every element of $\mathfrak{g}_p$ is annihilated by $p$, reflecting that the quotients
$\Gamma_{m + 1}(G_p) / \Gamma_{m + 2}(G_p)$ are elementary abelian $p$-groups (`main.tex:407`). -/
theorem nsmul_prime_eq_zero_sahAssociatedGradedLieRing (x : SahAssociatedGradedLieRing p) :
    p • x = 0 := by
  let hF := Subgroup.isStronglyCentralFiltration_restrictedLowerPCentralSeries
    (Fact.out : p.Prime) (SahGroup p)
  change p • (x : hF.AssociatedGraded) = 0
  induction x using PaperLib.Subgroup.IsStronglyCentralFiltration.induction_on with
  | zero => rw [smul_zero]
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  | of m u =>
    rw [← map_nsmul]
    have hu : p • u = 0 := by
      obtain ⟨g, rfl⟩ := hF.gradedSymbol_surjective m u
      have hpow_sym : p • hF.gradedSymbol m g = hF.gradedSymbol m (g ^ p) := by
        apply Multiplicative.ofAdd.injective
        calc
          Multiplicative.ofAdd (p • hF.gradedSymbol m g) =
              Multiplicative.ofAdd (hF.gradedSymbol m g) ^ p := ofAdd_nsmul _ _
          _ = hF.gradedSymbolHom m g ^ p := by rw [hF.gradedSymbolHom_def]
          _ = hF.gradedSymbolHom m (g ^ p) := (map_pow (hF.gradedSymbolHom m) g p).symm
          _ = Multiplicative.ofAdd (hF.gradedSymbol m (g ^ p)) :=
            hF.gradedSymbolHom_def m (g ^ p)
      have h1 : hF.gradedSymbol m 1 = 0 := by
        apply Multiplicative.ofAdd.injective
        rw [← hF.gradedSymbolHom_def, map_one, ofAdd_zero]
      rw [hpow_sym, ← h1, hF.gradedSymbol_eq_gradedSymbol_iff]
      have hpow := Subgroup.pow_prime_mem_restrictedLowerPCentralSeries (Fact.out : p.Prime) g.2
      have hmem : (g : SahGroup p) ^ p ∈
          Subgroup.restrictedLowerPCentralSeries p (SahGroup p) (m + 1 + 1) :=
        Subgroup.restrictedLowerPCentralSeries_antitone p (SahGroup p)
          (by have := (Fact.out : p.Prime).two_le; nlinarith) hpow
      simpa using Subgroup.inv_mem _ hmem
    rw [hu, map_zero]

/-- Canonical $\mathbb{F}_p$-vector space structure on $\mathfrak{g}_p$ (`main.tex:408`). -/
instance instModuleZModSahAssociatedGradedLieRing :
    Module (ZMod p) (SahAssociatedGradedLieRing p) :=
  AddCommGroup.zmodModule (nsmul_prime_eq_zero_sahAssociatedGradedLieRing p)

/-- Canonical $\mathbb{F}_p$-Lie algebra structure on $\mathfrak{g}_p$ (`main.tex:408–410`). -/
instance instLieAlgebraZModSahAssociatedGradedLieRing :
    LieAlgebra (ZMod p) (SahAssociatedGradedLieRing p) where
  lie_smul c x y := by
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, lie_nsmul]

/-- The Tate–Shafarevich $\mathbb{F}_p$-Lie algebra $\Sha(\mathfrak{g}_p) =
\mathrm{AID}(\mathfrak{g}_p) / \mathrm{Inn}(\mathfrak{g}_p)$ attached to Sah's group $G_p$. -/
abbrev SahTateShafarevichAlgebra :=
  TateShafarevichAlgebra (ZMod p) (SahAssociatedGradedLieRing p)

end PCentralSeries

/-! ### 6. Erratum Counterexample for the Literal Exponent $q = p^3$ -/

section Erratum

/-- Erratum counterexample (`main.tex:391`): if one uses the literal exponent $q = p^3$ in the
twist $\pi f = f^q \pi$ over $F = \mathbb{F}_{p^3}$, then $f^{p^3} = f$ for every $f \in F$,
so the induced multiplication on $U_1(R)$ is commutative. -/
theorem sahLiteralTwist_comm (p : ℕ) [Fact p.Prime] (a1 a2 b1 b2 : SahField p) :
    a2 + b2 + a1 * b1 ^ (p ^ 3) = b2 + a2 + b1 * a1 ^ (p ^ 3) := by
  rw [sahField_pow_cube, sahField_pow_cube]
  ring

end Erratum

end Papers.arxiv_2403_05905
