module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Hiram H. López,
   Eliseo Sarmiento, Ivan Soprunov, "On the affine permutation group of certain decreasing
   Cartesian codes", arXiv:2405.08112, https://arxiv.org/abs/2405.08112. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08112.Defs
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.SpecificDegree

/-!
# Affine Permutations of Decreasing Cartesian Codes over Additive Subgroups

This module formalizes Section V ("Additive groups") of Camps-Moreno, López, Sarmiento, and
Soprunov (`arXiv:2405.08112`, `ISIT.tex:462-578`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, including exact repairs to the minor omissions and index transpositions
found in the source text.

## Main declarations

* Proposition `\label{Prop.add}`: `stabilizerSubfield`, `le_stabilizerSubfield_iff_isSubspace`,
  `stabilizerSubfield_eq_image_mul`, `prop19_bij_addSubgroup`, `prop19_bij_addSubgroup_iff`.
* $\mathbb{F}_{16}$ and repaired Example 20: `f16Poly`, `F16`, `α16`, `isPrimitiveRoot_α16`,
  `example20SubfieldF4`, `example20G`, `example20_repaired_bij_iff`.
* Corollary `\label{25.01.24}` and Theorem `\label{T:same-G}`:
  `cor21_affine_fix_addSubgroup_pow_iff`, `theorem22_addSubgroup_pow_isAffinePermutation`.
* Mixed additive subgroups, corrected `\eqref{24.01.29}`, Example `\label{24.01.24-ex1}`, and
  repaired Example 24: `addPairStabilizer`, `eq24_corrected_entry_mem_addPairStabilizer`,
  `ex23G`, `example24_repaired_isAffinePermutation_iff`.

## Source correspondence

* `ISIT.tex` (`arXiv:2405.08112`):
  Prop `\label{Prop.add}` (`510-517`), Ex 20 (`519-521`), Cor `\label{25.01.24}` (`525-534`),
  Thm `\label{T:same-G}` (`538-544`), `\eqref{24.01.29}` (`549-556`),
  Ex `\label{24.01.24-ex1}` (`558-567`), Ex 24 (`569-577`).

## Formalization Notes

* Example 20 omits $a \ne 0$; `\eqref{24.01.29}` swaps indices ($A_{ji} \in H_{ij}$);
  Example `\label{24.01.24-ex1}` prints $(H_{ji})$; Example 24 has typo $T(x_1^3)$, writes
  char-$0$ cross terms, and omits nontrivial $d \in \mathbb{F}_4^*$ on the diagonal.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08112

open CodingTheory Finset MvPolynomial Submodule
open scoped BigOperators Matrix

/-! ### 1. Stabilizer subfield and Proposition `\label{Prop.add}` -/

section StabilizerSubfield

/-- The **stabilizer subfield** of an additive subgroup $G$ of a finite field $F$, consisting of
all scalars $a \in F$ such that $a G \subseteq G$. -/
def stabilizerSubfield {F : Type*} [Field F] [Fintype F] (G : AddSubgroup F) : Subfield F where
  carrier := {a : F | ∀ g ∈ G, a * g ∈ G}
  zero_mem' g _ := by simp
  one_mem' g hg := by simpa using hg
  add_mem' {a b} ha hb g hg := by rw [add_mul]; exact G.add_mem (ha g hg) (hb g hg)
  neg_mem' {a} ha g hg := by rw [neg_mul]; exact G.neg_mem (ha g hg)
  mul_mem' {a b} ha hb g hg := by rw [mul_assoc]; exact ha (b * g) (hb g hg)
  inv_mem' {a} ha g hg := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have _ : Finite Fˣ := Finite.of_injective Units.val Units.val_injective
      let u : Fˣ := Units.mk0 a ha0
      have hpos : 0 < orderOf u := (isOfFinOrder_of_finite u).orderOf_pos
      have hpow_a : a ^ orderOf u = 1 := by
        simpa only [u, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
          congrArg Units.val (pow_orderOf_eq_one u)
      have hinv : a⁻¹ = a ^ (orderOf u - 1) := by
        apply mul_left_cancel₀ ha0
        rw [mul_inv_cancel₀ ha0, ← pow_succ', Nat.sub_add_cancel hpos, hpow_a]
      have hpow_mem : ∀ n : ℕ, ∀ x ∈ G, a ^ n * x ∈ G := fun n ↦ by
        induction n with
        | zero => intro x hx; simpa using hx
        | succ n ih =>
          intro x hx; rw [pow_succ', mul_assoc]; exact ha (a ^ n * x) (ih x hx)
      rw [hinv]
      exact hpow_mem (orderOf u - 1) g hg

/-- Definitional carrier formula for `stabilizerSubfield`. -/
theorem stabilizerSubfield_def {F : Type*} [Field F] [Fintype F] (G : AddSubgroup F) :
    (stabilizerSubfield G : Set F) = {a : F | ∀ g ∈ G, a * g ∈ G} :=
  (rfl)

/-- Membership in `stabilizerSubfield G`. -/
@[simp]
theorem mem_stabilizerSubfield_iff {F : Type*} [Field F] [Fintype F]
    {G : AddSubgroup F} {a : F} :
    a ∈ stabilizerSubfield G ↔ ∀ g ∈ G, a * g ∈ G :=
  Iff.rfl

/-- `stabilizerSubfield G` is the largest subfield $K \le F$ over which $G$ is a $K$-vector
subspace. -/
theorem le_stabilizerSubfield_iff_isSubspace {F : Type*} [Field F] [Fintype F]
    (G : AddSubgroup F) (K : Subfield F) :
    K ≤ stabilizerSubfield G ↔ ∀ a ∈ K, ∀ g ∈ G, a * g ∈ G :=
  Iff.rfl

/-- When $G \ne \perp$, the set of scalars $a \in F$ satisfying $a G = G$ is precisely
`(stabilizerSubfield G : Set F) \ {0}`. -/
theorem stabilizerSubfield_eq_image_mul {F : Type*} [Field F] [Fintype F]
    {G : AddSubgroup F} (hG : G ≠ ⊥) :
    {a : F | (fun g ↦ a * g) '' (G : Set F) = (G : Set F)} =
      (stabilizerSubfield G : Set F) \ {0} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe,
    mem_stabilizerSubfield_iff]
  constructor
  · intro himg
    refine ⟨fun g hg ↦ ?_, fun ha0 ↦ ?_⟩
    · rw [← SetLike.mem_coe, ← himg]; exact ⟨g, hg, rfl⟩
    · subst ha0
      obtain ⟨g, hg0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hG
      obtain ⟨x, _, hx⟩ := himg.symm.subset g.2
      simp only [zero_mul] at hx
      exact hg0 (Subtype.ext hx.symm)
  · rintro ⟨ha, ha0⟩
    refine Set.Subset.antisymm (fun _ ⟨g, hg, h⟩ ↦ h ▸ ha g hg) fun h hh ↦ ?_
    exact ⟨a⁻¹ * h, (stabilizerSubfield G).inv_mem ha h hh, mul_inv_cancel_left₀ ha0 h⟩

/-- Over a field, $T(G) = G$ holds if and only if $T$ is bijective on $G$ (`Set.BijOn`). -/
theorem image_affine_eq_iff_bijOn {F : Type*} [Field F]
    (G : AddSubgroup F) (a b : F) :
    (fun x ↦ a * x + b) '' (G : Set F) = (G : Set F) ↔
      Set.BijOn (fun x ↦ a * x + b) (G : Set F) (G : Set F) := by
  constructor
  · intro himg
    refine ⟨fun x hx ↦ himg ▸ ⟨x, hx, rfl⟩, fun x hx y hy hxy ↦ ?_,
      fun y hy ↦ himg.symm.subset hy⟩
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨_, _, rfl⟩ := himg.symm.subset hx
      obtain ⟨_, _, rfl⟩ := himg.symm.subset hy
      simp
    · exact mul_left_cancel₀ ha0 (add_right_cancel hxy)
  · exact Set.BijOn.image_eq

/-- Proposition `\label{Prop.add}`: if $T(x) = ax + b$ satisfies $T(G) = G$, then $b \in G$ and
$a$ lies in `stabilizerSubfield G`. -/
theorem prop19_bij_addSubgroup {F : Type*} [Field F] [Fintype F]
    {G : AddSubgroup F} {a b : F}
    (himg : (fun x ↦ a * x + b) '' (G : Set F) = (G : Set F)) :
    b ∈ G ∧ a ∈ stabilizerSubfield G := by
  have hb : b ∈ G := by
    have h0 : a * 0 + b ∈ (fun x ↦ a * x + b) '' (G : Set F) := ⟨0, G.zero_mem, rfl⟩
    rw [himg, mul_zero, zero_add] at h0
    exact h0
  refine ⟨hb, fun g hg ↦ ?_⟩
  have hmem : a * g + b ∈ (G : Set F) := himg ▸ ⟨g, hg, rfl⟩
  simpa [add_sub_cancel_right] using G.sub_mem hmem hb

/-- `Set.BijOn` version of Proposition `\label{Prop.add}`. -/
theorem prop19_bijOn_addSubgroup {F : Type*} [Field F] [Fintype F]
    {G : AddSubgroup F} {a b : F}
    (hbij : Set.BijOn (fun x ↦ a * x + b) (G : Set F) (G : Set F)) :
    b ∈ G ∧ a ∈ stabilizerSubfield G :=
  prop19_bij_addSubgroup ((image_affine_eq_iff_bijOn G a b).mpr hbij)

/-- If $G \ne \perp$ and $T(x) = ax + b$ satisfies $T(G) = G$, then $a \ne 0$. -/
theorem prop19_ne_zero_of_ne_bot {F : Type*} [Field F]
    {G : AddSubgroup F} (hG : G ≠ ⊥) {a b : F}
    (himg : (fun x ↦ a * x + b) '' (G : Set F) = (G : Set F)) :
    a ≠ 0 := by
  intro ha0
  subst ha0
  obtain ⟨g, hg0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hG
  obtain ⟨x, _, hx⟩ := himg.symm.subset g.2
  obtain ⟨y, _, hy⟩ := himg.symm.subset G.zero_mem
  simp only [zero_mul, zero_add] at hx hy
  exact hg0 (Subtype.ext (hx.symm.trans hy))

/-- Full characterization of affine bijections of a nontrivial additive subgroup $G \le F$:
$T(G) = G$ if and only if $b \in G$, $a \in \mathrm{stabilizerSubfield}\, G$, and $a \ne 0$. -/
theorem prop19_bij_addSubgroup_iff {F : Type*} [Field F] [Fintype F]
    {G : AddSubgroup F} (hG : G ≠ ⊥) (a b : F) :
    (fun x ↦ a * x + b) '' (G : Set F) = (G : Set F) ↔
      b ∈ G ∧ a ∈ stabilizerSubfield G ∧ a ≠ 0 := by
  constructor
  · intro himg
    obtain ⟨hb, ha⟩ := prop19_bij_addSubgroup himg
    exact ⟨hb, ha, prop19_ne_zero_of_ne_bot hG himg⟩
  · rintro ⟨hb, ha, ha0⟩
    have hmul : (fun g ↦ a * g) '' (G : Set F) = (G : Set F) := by
      have ha_mem : a ∈ (stabilizerSubfield G : Set F) \ {0} := ⟨ha, ha0⟩
      rw [← stabilizerSubfield_eq_image_mul hG] at ha_mem
      exact ha_mem
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact G.add_mem (ha x hx) hb
    · intro y hy
      have hyb : y - b ∈ (G : Set F) := G.sub_mem hy hb
      rw [← hmul] at hyb
      obtain ⟨x, hx, hax⟩ := hyb
      dsimp only at hax
      exact ⟨x, hx, by dsimp only; rw [hax, sub_add_cancel]⟩

/-- `Set.BijOn` characterization of affine bijections of a nontrivial additive subgroup $G$. -/
theorem prop19_bijOn_addSubgroup_iff {F : Type*} [Field F] [Fintype F]
    {G : AddSubgroup F} (hG : G ≠ ⊥) (a b : F) :
    Set.BijOn (fun x ↦ a * x + b) (G : Set F) (G : Set F) ↔
      b ∈ G ∧ a ∈ stabilizerSubfield G ∧ a ≠ 0 :=
  (image_affine_eq_iff_bijOn G a b).symm.trans (prop19_bij_addSubgroup_iff hG a b)

end StabilizerSubfield

/-! ### 2. Canonical $\mathbb{F}_{16}$ and repaired Example 20 -/

section F16AndExample20

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The primitive irreducible polynomial $X^4 + X + 1 \in \mathbb{F}_2[X]$ defining
$\mathbb{F}_{16}$. -/
def f16Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 4 + Polynomial.X + 1

private lemma f16Poly_deg_lt :
    (Polynomial.X + 1 : Polynomial (ZMod 2)).degree <
      (Polynomial.X ^ 4 : Polynomial (ZMod 2)).degree := by
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
  rw [Polynomial.degree_X_pow]
  exact max_lt (by rw [Polynomial.degree_X]; decide) (by rw [Polynomial.degree_one]; decide)

private lemma f16Poly_monic : f16Poly.Monic := by
  rw [f16Poly, add_assoc]
  exact (Polynomial.monic_X_pow 4).add_of_left f16Poly_deg_lt

private lemma f16Poly_natDegree : f16Poly.natDegree = 4 := by
  rw [f16Poly, add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt f16Poly_deg_lt,
    Polynomial.natDegree_X_pow]

/-- `f16Poly` is irreducible over `ZMod 2`. -/
theorem irreducible_f16Poly : Irreducible f16Poly := by
  refine Polynomial.Monic.irreducible_of_degree_le_five_of_not_isRoot_of_not_quadratic_dvd
    f16Poly_monic (by rw [f16Poly_natDegree]; decide) ?_ ?_
  · intro x hx
    rw [Polynomial.IsRoot, f16Poly] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    fin_cases x <;> revert hx <;> decide
  · intro a b hdvd
    have hpoly : f16Poly =
        Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X +
          Polynomial.C 1 := by
      simp [f16Poly]
    rw [hpoly, Polynomial.X_sq_add_C_mul_X_add_C_dvd_X_pow_four_add_iff] at hdvd
    fin_cases a <;> fin_cases b <;> revert hdvd <;> decide

/-- `Fact (Irreducible f16Poly)` enabling the field instance on `F16`. -/
instance instIrreducibleF16Poly : Fact (Irreducible f16Poly) :=
  ⟨irreducible_f16Poly⟩

/-- The finite field $\mathbb{F}_{16} = \mathbb{F}_2[X] / (X^4 + X + 1)$. -/
abbrev F16 := AdjoinRoot f16Poly

/-- Field instance on `F16`. -/
instance instFieldF16 : Field F16 :=
  AdjoinRoot.instField

/-- Primitive element $\alpha \in \mathbb{F}_{16}$ satisfying $\alpha^4 + \alpha + 1 = 0$. -/
def α16 : F16 := AdjoinRoot.root f16Poly

private lemma f16Poly_ne_zero : f16Poly ≠ 0 :=
  f16Poly_monic.ne_zero

/-- Explicit `ZMod 2`-linear coordinate equivalence `F16 ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)` via the
power basis `1, α16, α16 ^ 2, α16 ^ 3`. -/
def f16EquivFin4 : F16 ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  let pb := AdjoinRoot.powerBasis f16Poly_ne_zero
  let hdim : pb.dim = 4 := by
    rw [AdjoinRoot.powerBasis_dim, f16Poly_natDegree]
  pb.basis.equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hdim).symm)

/-- Finite type instance on `F16`. -/
instance instFintypeF16 : Fintype F16 :=
  Fintype.ofEquiv (Fin 4 → ZMod 2) f16EquivFin4.symm.toEquiv

/-- `Fintype.card F16 = 16`. -/
theorem card_F16 : Fintype.card F16 = 16 := by
  rw [Fintype.card_congr f16EquivFin4.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rfl

/-- `Module.finrank (ZMod 2) F16 = 4`. -/
theorem finrank_F16 : Module.finrank (ZMod 2) F16 = 4 := by
  rw [LinearEquiv.finrank_eq f16EquivFin4, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma charP_F16 : CharP F16 2 := by
  have _ : Function.Injective (algebraMap (ZMod 2) F16) := by
    rw [AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.of.injective_of_monic_of_degree_pos f16Poly_monic
      (by rw [Polynomial.degree_eq_natDegree f16Poly_ne_zero, f16Poly_natDegree]; decide)
  exact (RingHom.charP_iff_charP (algebraMap (ZMod 2) F16) 2).mp (ZMod.charP 2)

/-- `ringChar F16 = 2`. -/
theorem ringChar_F16 : ringChar F16 = 2 :=
  ringChar.eq_iff.mpr charP_F16

private lemma two_eq_zero_F16 : (2 : F16) = 0 := by
  simpa using (@CharP.cast_eq_zero_iff F16 _ 2 charP_F16 2).mpr dvd_rfl

private lemma add_self_F16 (x : F16) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_F16, zero_mul]

private lemma neg_eq_self_F16 (x : F16) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, add_self_F16]

/-- The defining relation $\alpha_{16}^4 + \alpha_{16} + 1 = 0$ in $\mathbb{F}_{16}$. -/
theorem α16_pow_four : α16 ^ 4 + α16 + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root f16Poly
  change Polynomial.eval₂ (AdjoinRoot.of f16Poly) α16 (Polynomial.X ^ 4 + Polynomial.X + 1) = 0 at h
  simpa using h

private lemma α16_pow_4 : α16 ^ 4 = α16 + 1 := by
  have h := α16_pow_four
  calc α16 ^ 4 = α16 ^ 4 + ((α16 + 1) + (α16 + 1)) := by rw [add_self_F16, add_zero]
    _ = (α16 ^ 4 + α16 + 1) + (α16 + 1) := by ring
    _ = α16 + 1 := by rw [h, zero_add]

private lemma α16_pow_5 : α16 ^ 5 = α16 ^ 2 + α16 := by
  calc α16 ^ 5 = α16 * α16 ^ 4 := by ring
    _ = α16 * (α16 + 1) := by rw [α16_pow_4]
    _ = α16 ^ 2 + α16 := by ring

private lemma α16_pow_6 : α16 ^ 6 = α16 ^ 3 + α16 ^ 2 := by
  calc α16 ^ 6 = α16 * α16 ^ 5 := by ring
    _ = α16 * (α16 ^ 2 + α16) := by rw [α16_pow_5]
    _ = α16 ^ 3 + α16 ^ 2 := by ring

private lemma α16_pow_7 : α16 ^ 7 = α16 ^ 3 + α16 + 1 := by
  calc α16 ^ 7 = α16 * α16 ^ 6 := by ring
    _ = α16 * (α16 ^ 3 + α16 ^ 2) := by rw [α16_pow_6]
    _ = α16 ^ 4 + α16 ^ 3 := by ring
    _ = α16 ^ 3 + α16 + 1 := by rw [α16_pow_4]; ring

private lemma α16_pow_10 : α16 ^ 10 = α16 ^ 2 + α16 + 1 := by
  calc α16 ^ 10 = (α16 ^ 5) ^ 2 := by ring
    _ = (α16 ^ 2 + α16) ^ 2 := by rw [α16_pow_5]
    _ = α16 ^ 4 + 2 * α16 ^ 3 + α16 ^ 2 := by ring
    _ = α16 ^ 2 + α16 + 1 := by rw [α16_pow_4, two_eq_zero_F16, zero_mul, add_zero]; ring

private lemma α16_pow_11 : α16 ^ 11 = α16 ^ 3 + α16 ^ 2 + α16 := by
  calc α16 ^ 11 = α16 * α16 ^ 10 := by ring
    _ = α16 ^ 3 + α16 ^ 2 + α16 := by rw [α16_pow_10]; ring

private lemma α16_pow_14 : α16 ^ 14 = α16 ^ 3 + 1 := by
  calc α16 ^ 14 = α16 ^ 4 * α16 ^ 10 := by ring
    _ = (α16 + 1) * (α16 ^ 2 + α16 + 1) := by rw [α16_pow_4, α16_pow_10]
    _ = α16 ^ 3 + (α16 ^ 2 + α16 ^ 2) + (α16 + α16) + 1 := by ring
    _ = α16 ^ 3 + 1 := by rw [add_self_F16, add_self_F16, add_zero, add_zero]

private lemma α16_pow_fifteen : α16 ^ 15 = 1 := by
  calc α16 ^ 15 = α16 * α16 ^ 14 := by ring
    _ = α16 ^ 4 + α16 := by rw [α16_pow_14]; ring
    _ = 1 + (α16 + α16) := by rw [α16_pow_4]; ring
    _ = 1 := by rw [add_self_F16, add_zero]

private lemma f16EquivFin4_α16_pow (k : ℕ) (hk : k < 4) :
    f16EquivFin4 (α16 ^ k) = Pi.single ⟨k, hk⟩ 1 := by
  have hdim : (AdjoinRoot.powerBasis f16Poly_ne_zero).dim = 4 := by
    rw [AdjoinRoot.powerBasis_dim, f16Poly_natDegree]
  have hk_dim : k < (AdjoinRoot.powerBasis f16Poly_ne_zero).dim := hdim ▸ hk
  have hbasis : (AdjoinRoot.powerBasis f16Poly_ne_zero).basis ⟨k, hk_dim⟩ = α16 ^ k := by
    rw [PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis_gen]; rfl
  ext i
  rw [f16EquivFin4, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, ← hbasis,
    (AdjoinRoot.powerBasis f16Poly_ne_zero).basis.equivFun_self]
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [finCongr, Fin.ext_iff]

private lemma f16EquivFin4_one : f16EquivFin4 1 = ![1, 0, 0, 0] := by
  ext i; rw [← pow_zero α16, f16EquivFin4_α16_pow 0 (by decide)]; fin_cases i <;> decide

private lemma f16EquivFin4_α16 : f16EquivFin4 α16 = ![0, 1, 0, 0] := by
  ext i; rw [← pow_one α16, f16EquivFin4_α16_pow 1 (by decide)]; fin_cases i <;> decide

private lemma f16EquivFin4_α16_sq : f16EquivFin4 (α16 ^ 2) = ![0, 0, 1, 0] := by
  ext i; rw [f16EquivFin4_α16_pow 2 (by decide)]; fin_cases i <;> decide

private lemma f16EquivFin4_α16_cube : f16EquivFin4 (α16 ^ 3) = ![0, 0, 0, 1] := by
  ext i; rw [f16EquivFin4_α16_pow 3 (by decide)]; fin_cases i <;> decide

private lemma f16EquivFin4_symm_eq (c : Fin 4 → ZMod 2) :
    f16EquivFin4.symm c =
      c 0 • 1 + c 1 • α16 + c 2 • α16 ^ 2 + c 3 • α16 ^ 3 := by
  apply f16EquivFin4.injective
  rw [LinearEquiv.apply_symm_apply, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    map_smul, f16EquivFin4_one, f16EquivFin4_α16, f16EquivFin4_α16_sq, f16EquivFin4_α16_cube]
  ext i; fin_cases i <;> simp

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> first | left; rfl | right; rfl

private lemma α16_ne_zero : α16 ≠ 0 := by
  intro h
  have h0 := congrArg f16EquivFin4 h
  rw [f16EquivFin4_α16, map_zero] at h0
  revert h0; decide

private lemma α16_inv_eq : α16⁻¹ = α16 ^ 14 := by
  apply mul_left_cancel₀ α16_ne_zero
  rw [mul_inv_cancel₀ α16_ne_zero, ← pow_succ', α16_pow_fifteen]

private lemma α16_pow_three_ne_one : α16 ^ 3 ≠ 1 := by
  intro h
  have hc := congrArg f16EquivFin4 h
  rw [f16EquivFin4_α16_cube, f16EquivFin4_one] at hc
  revert hc; decide

private lemma α16_pow_five_ne_one : α16 ^ 5 ≠ 1 := by
  intro h
  have hc := congrArg f16EquivFin4 h
  rw [α16_pow_5, map_add, f16EquivFin4_α16_sq, f16EquivFin4_α16, f16EquivFin4_one] at hc
  revert hc; decide

/-- $\alpha_{16}$ is a primitive $15$-th root of unity in $\mathbb{F}_{16}$ (hence generates
$\mathbb{F}_{16}^\times$). -/
theorem isPrimitiveRoot_α16 : IsPrimitiveRoot α16 15 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  have hdvd : orderOf α16 ∣ 15 := orderOf_dvd_of_pow_eq_one α16_pow_fifteen
  have hmem : orderOf α16 ∈ Nat.divisors 15 := Nat.mem_divisors.mpr ⟨hdvd, by decide⟩
  have hdiv : Nat.divisors 15 = {1, 3, 5, 15} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h3 | h5 | h15
  · exfalso
    have hp1 : α16 ^ 1 = 1 := h1 ▸ pow_orderOf_eq_one α16
    exact α16_pow_three_ne_one (by rw [show α16 ^ 3 = (α16 ^ 1) ^ 3 by ring, hp1, one_pow])
  · exfalso; exact α16_pow_three_ne_one (h3 ▸ pow_orderOf_eq_one α16)
  · exfalso; exact α16_pow_five_ne_one (h5 ▸ pow_orderOf_eq_one α16)
  · exact h15

private lemma α16_pow_add_α16_pow_11 : α16 ^ 6 + α16 ^ 11 = α16 := by
  rw [α16_pow_6, α16_pow_11]
  calc (α16 ^ 3 + α16 ^ 2) + (α16 ^ 3 + α16 ^ 2 + α16) =
        (α16 ^ 3 + α16 ^ 3) + (α16 ^ 2 + α16 ^ 2) + α16 := by ring
    _ = α16 := by rw [add_self_F16, add_self_F16, zero_add, zero_add]

/-- The canonical subfield $\mathbb{F}_4 = \{0, 1, \alpha_{16}^5, \alpha_{16}^{10}\}$ of
$\mathbb{F}_{16}$. -/
def example20SubfieldF4 : Subfield F16 where
  carrier := {0, 1, α16 ^ 5, α16 ^ 10}
  zero_mem' := Or.inl rfl
  one_mem' := Or.inr (Or.inl rfl)
  neg_mem' {x} hx := by rwa [neg_eq_self_F16]
  add_mem' {x y} hx hy := by
    have h15 : (1 : F16) + α16 ^ 5 = α16 ^ 10 := by rw [α16_pow_5, α16_pow_10]; ring
    have h110 : (1 : F16) + α16 ^ 10 = α16 ^ 5 := by
      rw [α16_pow_10, α16_pow_5]
      calc 1 + (α16 ^ 2 + α16 + 1) = (1 + 1) + (α16 ^ 2 + α16) := by ring
        _ = α16 ^ 2 + α16 := by rw [add_self_F16, zero_add]
    have h510 : α16 ^ 5 + α16 ^ 10 = 1 := by
      rw [α16_pow_5, α16_pow_10]
      calc (α16 ^ 2 + α16) + (α16 ^ 2 + α16 + 1) =
            (α16 ^ 2 + α16 ^ 2) + (α16 + α16) + 1 := by ring
        _ = 1 := by rw [add_self_F16, add_self_F16, zero_add, zero_add]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [add_self_F16, h15, h110, h510, add_comm (α16 ^ 5) 1, add_comm (α16 ^ 10) 1,
        add_comm (α16 ^ 10) (α16 ^ 5)]
  mul_mem' {x y} hx hy := by
    have h55 : α16 ^ 5 * α16 ^ 5 = α16 ^ 10 := by ring
    have h510 : α16 ^ 5 * α16 ^ 10 = 1 := by rw [← pow_add, α16_pow_fifteen]
    have h1010 : α16 ^ 10 * α16 ^ 10 = α16 ^ 5 := by
      calc α16 ^ 10 * α16 ^ 10 = α16 ^ 15 * α16 ^ 5 := by ring
        _ = α16 ^ 5 := by rw [α16_pow_fifteen, one_mul]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [h55, h510, h1010, mul_comm (α16 ^ 10) (α16 ^ 5)]
  inv_mem' {x} hx := by
    have h5inv : (α16 ^ 5)⁻¹ = α16 ^ 10 := mul_left_cancel₀ (pow_ne_zero 5 α16_ne_zero)
      (by rw [mul_inv_cancel₀ (pow_ne_zero 5 α16_ne_zero), ← pow_add, α16_pow_fifteen])
    have h10inv : (α16 ^ 10)⁻¹ = α16 ^ 5 := mul_left_cancel₀ (pow_ne_zero 10 α16_ne_zero)
      (by rw [mul_inv_cancel₀ (pow_ne_zero 10 α16_ne_zero), ← pow_add, α16_pow_fifteen])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h5inv, h10inv]

/-- Definitional carrier formula for `example20SubfieldF4`. -/
theorem example20SubfieldF4_def :
    (example20SubfieldF4 : Set F16) = {0, 1, α16 ^ 5, α16 ^ 10} :=
  (rfl)

/-- Membership in `example20SubfieldF4`. -/
@[simp]
theorem mem_example20SubfieldF4_iff {x : F16} :
    x ∈ example20SubfieldF4 ↔ x = 0 ∨ x = 1 ∨ x = α16 ^ 5 ∨ x = α16 ^ 10 :=
  Iff.rfl

/-- Finite type instance on `example20SubfieldF4`. -/
instance instFintypeExample20SubfieldF4 : Fintype example20SubfieldF4 :=
  Fintype.ofFinite example20SubfieldF4

/-- `Fintype.card example20SubfieldF4 = 4`. -/
theorem card_example20SubfieldF4 : Fintype.card example20SubfieldF4 = 4 := by
  classical
  let S : Finset F16 := {0, 1, α16 ^ 5, α16 ^ 10}
  have h110 : (1 : F16) ≠ α16 ^ 10 := fun h ↦ by
    have hc := congrArg f16EquivFin4 h
    rw [f16EquivFin4_one, α16_pow_10, map_add, map_add, f16EquivFin4_α16_sq,
      f16EquivFin4_α16, f16EquivFin4_one] at hc
    revert hc; decide
  have h510 : α16 ^ 5 ≠ α16 ^ 10 := fun h ↦ by
    have hc := congrArg f16EquivFin4 h
    rw [α16_pow_5, α16_pow_10, map_add, map_add, map_add, f16EquivFin4_α16_sq,
      f16EquivFin4_α16, f16EquivFin4_one] at hc
    revert hc; decide
  have hcard : #S = 4 := by
    simp [S, zero_ne_one, (pow_ne_zero 5 α16_ne_zero).symm, (pow_ne_zero 10 α16_ne_zero).symm,
      α16_pow_five_ne_one.symm, h110, h510]
  exact (Fintype.card_of_subtype S fun x ↦ by simp [S, mem_example20SubfieldF4_iff]).trans hcard

/-- The additive subgroup $G = \alpha_{16}^6 \mathbb{F}_2 + \alpha_{16}^{11} \mathbb{F}_2 \le
\mathbb{F}_{16}$ of Example 20. -/
def example20G : AddSubgroup F16 :=
  AddSubgroup.zmultiples (α16 ^ 6) ⊔ AddSubgroup.zmultiples (α16 ^ 11)

private lemma mem_zmultiples_F16_iff {x y : F16} :
    x ∈ AddSubgroup.zmultiples y ↔ x = 0 ∨ x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : (2 : ℤ) • y = 0 := by rw [two_zsmul, add_self_F16]
    have hk_eq : k = (k / 2) * 2 + k % 2 := by omega
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    have hmod : k • y = (k % 2) • y := by
      conv_lhs => rw [hk_eq, add_zsmul, mul_zsmul, h2, smul_zero, zero_add]
    change k • y = 0 ∨ k • y = y
    rw [hmod]
    rcases hk with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])
  · rintro (rfl | rfl)
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.mem_zmultiples x

/-- Explicit $4$-element characterization of `example20G`:
$G = \{0, \alpha_{16}, \alpha_{16}^6, \alpha_{16}^{11}\}$. -/
theorem mem_example20G_iff {x : F16} :
    x ∈ example20G ↔ x = 0 ∨ x = α16 ∨ x = α16 ^ 6 ∨ x = α16 ^ 11 := by
  rw [example20G, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [mem_zmultiples_F16_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl (zero_add 0)
    · exact Or.inr (Or.inr (Or.inr (zero_add _)))
    · exact Or.inr (Or.inr (Or.inl (add_zero _)))
    · exact Or.inr (Or.inl α16_pow_add_α16_pow_11)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, AddSubgroup.zero_mem _, 0, AddSubgroup.zero_mem _, zero_add 0⟩
    · exact ⟨α16 ^ 6, AddSubgroup.mem_zmultiples _, α16 ^ 11, AddSubgroup.mem_zmultiples _,
        α16_pow_add_α16_pow_11⟩
    · exact ⟨α16 ^ 6, AddSubgroup.mem_zmultiples _, 0, AddSubgroup.zero_mem _, add_zero _⟩
    · exact ⟨0, AddSubgroup.zero_mem _, α16 ^ 11, AddSubgroup.mem_zmultiples _, zero_add _⟩

/-- In Example 20, $G = \alpha_{16} \mathbb{F}_4$. -/
theorem example20G_eq_mul_F4 :
    (example20G : Set F16) = (fun x ↦ α16 * x) '' (example20SubfieldF4 : Set F16) := by
  ext x
  simp only [SetLike.mem_coe, mem_example20G_iff, Set.mem_image, mem_example20SubfieldF4_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, mul_zero _⟩
    · exact ⟨1, Or.inr (Or.inl rfl), mul_one _⟩
    · exact ⟨α16 ^ 5, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
    · exact ⟨α16 ^ 10, Or.inr (Or.inr (Or.inr rfl)), by ring⟩
  · rintro ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl | rfl | rfl
    · exact Or.inl (mul_zero _)
    · exact Or.inr (Or.inl (mul_one _))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))

/-- Finite type instance on `example20G`. -/
instance instFintypeExample20G : Fintype example20G :=
  Fintype.ofFinite example20G

/-- `Fintype.card example20G = 4`. -/
theorem card_example20G : Fintype.card example20G = 4 := by
  let e : example20SubfieldF4 ≃ example20G :=
    { toFun := fun x ↦ ⟨α16 * x.1, by
        rw [← SetLike.mem_coe, example20G_eq_mul_F4]; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun g ↦ ⟨α16⁻¹ * g.1, by
        have hg : g.1 ∈ (example20G : Set F16) := g.2
        rw [example20G_eq_mul_F4] at hg
        obtain ⟨x, hx, hax⟩ := hg
        simpa [← hax, inv_mul_cancel_left₀ α16_ne_zero] using hx⟩
      left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left₀ α16_ne_zero x.1)
      right_inv := fun g ↦ Subtype.ext (mul_inv_cancel_left₀ α16_ne_zero g.1) }
  rw [← Fintype.card_congr e, card_example20SubfieldF4]

/-- `example20G` is nontrivial (`≠ ⊥`). -/
theorem example20G_ne_bot : example20G ≠ ⊥ := by
  rw [AddSubgroup.ne_bot_iff_exists_ne_zero]
  exact ⟨⟨α16, mem_example20G_iff.mpr (Or.inr (Or.inl rfl))⟩,
    fun h ↦ α16_ne_zero (congrArg Subtype.val h)⟩

/-- The stabilizer subfield of `example20G` is `example20SubfieldF4` ($\mathbb{F}_4$). -/
theorem stabilizerSubfield_example20G :
    stabilizerSubfield example20G = example20SubfieldF4 := by
  ext a
  rw [mem_stabilizerSubfield_iff]
  constructor
  · intro ha
    have hα : a * α16 ∈ (example20G : Set F16) :=
      ha α16 (mem_example20G_iff.mpr (Or.inr (Or.inl rfl)))
    rw [example20G_eq_mul_F4] at hα
    obtain ⟨x, hx, hax⟩ := hα
    rwa [mul_right_cancel₀ α16_ne_zero (hax.symm.trans (mul_comm α16 x))]
  · intro ha g hg
    have hg' : g ∈ (example20G : Set F16) := hg
    rw [example20G_eq_mul_F4] at hg'
    obtain ⟨x, hx, rfl⟩ := hg'
    rw [← SetLike.mem_coe, example20G_eq_mul_F4]
    exact ⟨a * x, example20SubfieldF4.mul_mem ha hx, by ring⟩

/-- Repaired Example 20: $T(x) = ax + b$ is a bijection of `example20G` if and only if
$b \in \mathrm{example20G}$, $a \in \mathbb{F}_4$, and $a \ne 0$. -/
theorem example20_repaired_bij_iff (a b : F16) :
    (fun x ↦ a * x + b) '' (example20G : Set F16) = (example20G : Set F16) ↔
      b ∈ example20G ∧ a ∈ example20SubfieldF4 ∧ a ≠ 0 := by
  rw [prop19_bij_addSubgroup_iff example20G_ne_bot, stabilizerSubfield_example20G]

/-- `example20G` viewed as a `ZMod 2`-subspace of `F16`. -/
def example20GSubmoduleZMod2 : Submodule (ZMod 2) F16 where
  __ := example20G.toAddSubmonoid
  smul_mem' c x hx := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> [simp; simpa using hx]

/-- `example20G` has dimension $2$ over $\mathbb{F}_2$. -/
theorem finrank_example20GSubmoduleZMod2 :
    Module.finrank (ZMod 2) example20GSubmoduleZMod2 = 2 := by
  let _ : Fintype example20GSubmoduleZMod2 := Fintype.ofFinite _
  have hcard : Fintype.card example20GSubmoduleZMod2 = 4 := by
    simpa [example20GSubmoduleZMod2] using card_example20G
  have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := example20GSubmoduleZMod2)
  rw [hcard, ZMod.card] at hpow
  exact Nat.pow_right_injective (a := 2) (by decide) (by simpa using hpow.symm)

/-- `example20G` viewed as an `example20SubfieldF4`-subspace of `F16`. -/
def example20GSubmoduleF4 : Submodule example20SubfieldF4 F16 where
  __ := example20G.toAddSubmonoid
  smul_mem' c x hx := by
    have hc : c.1 ∈ stabilizerSubfield example20G := by
      rw [stabilizerSubfield_example20G]; exact c.2
    exact hc x hx

/-- `example20G` has dimension $1$ over $\mathbb{F}_4$. -/
theorem finrank_example20GSubmoduleF4 :
    Module.finrank example20SubfieldF4 example20GSubmoduleF4 = 1 := by
  let _ : Fintype example20GSubmoduleF4 := Fintype.ofFinite _
  have hcard_G : Fintype.card example20GSubmoduleF4 = 4 := by
    simpa [example20GSubmoduleF4] using card_example20G
  have hpow := Module.card_eq_pow_finrank (K := example20SubfieldF4) (V := example20GSubmoduleF4)
  rw [hcard_G, card_example20SubfieldF4] at hpow
  exact Nat.pow_right_injective (a := 4) (by decide) (by simpa using hpow.symm)

end F16AndExample20

/-! ### 3. Corollary `\label{25.01.24}` and Theorem `\label{T:same-G}` -/

section HomogeneousPower

/-- Corollary `\label{25.01.24}`: for $\mathcal{A} = G^m$ with $G \ne \perp$ an additive
subgroup of a finite field $F$, an affine map $T(x) = Ax + b$ satisfies $T(\mathcal{A}) =
\mathcal{A}$ if and only if every $b_i \in G$, every entry $A_{ij}$ lies in
`stabilizerSubfield G`, and $\det A$ is a unit. -/
theorem cor21_affine_fix_addSubgroup_pow_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {G : AddSubgroup F} (hG : G ≠ ⊥) (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    affineVec A b '' cartesianSet (fun _ : Fin m ↦ (G : Set F)) =
        cartesianSet (fun _ : Fin m ↦ (G : Set F)) ↔
      (∀ i, b i ∈ G) ∧ (∀ i j, A i j ∈ stabilizerSubfield G) ∧ IsUnit A.det := by
  classical
  let Gset : Fin m → Set F := fun _ ↦ (G : Set F)
  constructor
  · intro himg
    have hb : ∀ i, b i ∈ G := by
      have h0 : (0 : Fin m → F) ∈ cartesianSet Gset :=
        mem_cartesianSet_iff.mpr fun _ ↦ G.zero_mem
      have hb_mem : affineVec A b 0 ∈ cartesianSet Gset := himg ▸ ⟨0, h0, rfl⟩
      intro i
      simpa [Gset, affineVec_apply] using mem_cartesianSet_iff.mp hb_mem i
    have hA_sub : ∀ i j, A i j ∈ stabilizerSubfield G := by
      intro i j g hg
      let v : Fin m → F := Pi.single j g
      have hv : v ∈ cartesianSet Gset := mem_cartesianSet_iff.mpr fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [v, Gset, hg]
        · simp [v, Gset, hkj, G.zero_mem]
      have hTv : affineVec A b v ∈ cartesianSet Gset := himg ▸ ⟨v, hv, rfl⟩
      have hi := mem_cartesianSet_iff.mp hTv i
      have hsum : affineVec A b v i = A i j * g + b i := by
        rw [affineVec_apply]
        congr 1
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [v, hkj])
          fun hj ↦ absurd (Finset.mem_univ j) hj]
        simp [v]
      rw [hsum] at hi
      simpa [Gset, add_sub_cancel_right] using G.sub_mem hi (hb i)
    have hcard : ∀ i : Fin m, (Gset i).Nontrivial := fun _ ↦ by
      obtain ⟨g, hg0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hG
      exact ⟨0, G.zero_mem, g.1, g.2, fun h ↦ hg0 (Subtype.ext h.symm)⟩
    exact ⟨hb, hA_sub, isUnit_det_of_image_cartesianSet_eq Gset hcard himg⟩
  · rintro ⟨hb, hA_sub, hdet⟩
    have hmaps : Set.MapsTo (affineVec A b) (cartesianSet Gset) (cartesianSet Gset) :=
      fun P hP ↦ mem_cartesianSet_iff.mpr fun i ↦ by
        rw [affineVec_apply]
        exact G.add_mem (G.sum_mem fun j _ ↦ hA_sub i j (P j) (mem_cartesianSet_iff.mp hP j)) (hb i)
    have hinj : Function.Injective (affineVec A b) := ((affineVec_bijective_iff A b).mpr hdet).1
    let φ : ↥(cartesianSet Gset) → ↥(cartesianSet Gset) := fun P ↦ ⟨affineVec A b P.1, hmaps P.2⟩
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp fun P Q hPQ ↦
      Subtype.ext (hinj (congrArg Subtype.val hPQ))
    refine Set.Subset.antisymm (fun _ ⟨P, hP, hPQ⟩ ↦ hPQ ▸ hmaps hP) fun Q hQ ↦ ?_
    obtain ⟨P, hPQ⟩ := hφ_surj ⟨Q, hQ⟩
    exact ⟨P.1, P.2, congrArg Subtype.val hPQ⟩

/-- Theorem `\label{T:same-G}`: for $\mathcal{A} = G^m$ ($G \ne \perp$), if $L(\mathcal{A})$ is
a decreasing code with the Borel property, $b \in G^m$, and $A$ is a nonsingular lower triangular
matrix with entries in `stabilizerSubfield G`, then $T(x) = Ax + b$ is an affine permutation of
$L(\mathcal{A})$. -/
theorem theorem22_addSubgroup_pow_isAffinePermutation {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {G : AddSubgroup F} [Fintype ↥(G : Set F)] (hG : G ≠ ⊥) {L : Set (Fin m → ℕ)}
    (hL : L ⊆ cartesianReducedExponents (fun _ : Fin m ↦ (G : Set F)))
    (hdec : IsDivisibilityClosed L) (hB : HasBorelProperty L)
    {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F}
    (hb : ∀ i, b i ∈ G) (hA_sub : ∀ i j, A i j ∈ stabilizerSubfield G)
    (hA_tri : Matrix.IsLowerTriangular A) (hA_det : IsUnit A.det) :
    IsAffinePermutation (fun _ : Fin m ↦ (G : Set F)) L A b :=
  isAffinePermutation_of_span hL ((cor21_affine_fix_addSubgroup_pow_iff hG A b).mpr
    ⟨hb, hA_sub, hA_det⟩) fun _ hν ↦ lower_triangular_affinePoly_mem_span hdec hB hA_tri b hν

end HomogeneousPower

/-! ### 4. Pair stabilizers, corrected `\eqref{24.01.29}`, and repaired Examples 23 and 24 -/

section MixedSubgroups

/-- The **pair stabilizer additive subgroup** $H(G_1, G_2) = \{a \in F \mid a G_1 \subseteq G_2\}$
associated to two additive subgroups $G_1, G_2$ of a ring $F$. -/
def addPairStabilizer {F : Type*} [Ring F] (G₁ G₂ : AddSubgroup F) : AddSubgroup F where
  carrier := {a : F | ∀ g ∈ G₁, a * g ∈ G₂}
  zero_mem' g _ := by simp
  add_mem' {a b} ha hb g hg := by rw [add_mul]; exact G₂.add_mem (ha g hg) (hb g hg)
  neg_mem' {a} ha g hg := by rw [neg_mul]; exact G₂.neg_mem (ha g hg)

/-- Definitional carrier formula for `addPairStabilizer`. -/
theorem addPairStabilizer_def {F : Type*} [Ring F] (G₁ G₂ : AddSubgroup F) :
    (addPairStabilizer G₁ G₂ : Set F) = {a : F | ∀ g ∈ G₁, a * g ∈ G₂} :=
  (rfl)

/-- Membership in `addPairStabilizer G₁ G₂`. -/
@[simp]
theorem mem_addPairStabilizer_iff {F : Type*} [Ring F] {G₁ G₂ : AddSubgroup F} {a : F} :
    a ∈ addPairStabilizer G₁ G₂ ↔ ∀ g ∈ G₁, a * g ∈ G₂ :=
  Iff.rfl

/-- Corrected `\eqref{24.01.29}`: if $T(x) = Ax + b$ fixes $\mathcal{A} = \prod_{i} G_i$, then
$b_i \in G_i$ for all $i$ and $A_{ji} \in H_{ij} = \mathrm{addPairStabilizer}(G_i, G_j)$ for all
$i, j$ (note the transposed matrix entry $A_{ji}$ relative to the paper's $A_{ij}$). -/
theorem eq24_corrected_entry_mem_addPairStabilizer {F : Type*} [CommRing F] {m : ℕ}
    {G : Fin m → AddSubgroup F} {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F}
    (himg : affineVec A b '' cartesianSet (fun i ↦ (G i : Set F)) =
      cartesianSet (fun i ↦ (G i : Set F))) :
    (∀ i, b i ∈ G i) ∧ ∀ i j, A j i ∈ addPairStabilizer (G i) (G j) := by
  classical
  let Gset : Fin m → Set F := fun i ↦ (G i : Set F)
  have hb : ∀ i, b i ∈ G i := fun i ↦ by
    have h0 : (0 : Fin m → F) ∈ cartesianSet Gset :=
      mem_cartesianSet_iff.mpr fun j ↦ (G j).zero_mem
    have hb_mem : affineVec A b 0 ∈ cartesianSet Gset := himg ▸ ⟨0, h0, rfl⟩
    simpa [Gset, affineVec_apply] using mem_cartesianSet_iff.mp hb_mem i
  refine ⟨hb, fun i j g hg ↦ ?_⟩
  let v : Fin m → F := Pi.single i g
  have hv : v ∈ cartesianSet Gset := mem_cartesianSet_iff.mpr fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [v, Gset, hg]
    · simp [v, Gset, hki, (G k).zero_mem]
  have hTv : affineVec A b v ∈ cartesianSet Gset := himg ▸ ⟨v, hv, rfl⟩
  have hj := mem_cartesianSet_iff.mp hTv j
  have hsum : affineVec A b v j = A j i * g + b j := by
    rw [affineVec_apply]
    congr 1
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [v, hki])
      fun hi ↦ absurd (Finset.mem_univ i) hi]
    simp [v]
  rw [hsum] at hj
  simpa [Gset, add_sub_cancel_right] using (G j).sub_mem hj (hb j)

/-- Row-column transposed formulation of corrected `\eqref{24.01.29}`:
$A_{ij} \in H_{ji} = \mathrm{addPairStabilizer}(G_j, G_i)$. -/
theorem eq24_corrected_entry_mem_addPairStabilizer' {F : Type*} [CommRing F] {m : ℕ}
    {G : Fin m → AddSubgroup F} {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F}
    (himg : affineVec A b '' cartesianSet (fun i ↦ (G i : Set F)) =
      cartesianSet (fun i ↦ (G i : Set F))) :
    (∀ i, b i ∈ G i) ∧ ∀ i j, A i j ∈ addPairStabilizer (G j) (G i) :=
  let h := eq24_corrected_entry_mem_addPairStabilizer himg
  ⟨h.1, fun i j ↦ h.2 j i⟩

/-- For identical subgroups $G_1 = G_2 = G$, `addPairStabilizer G G` coincides with the underlying
additive group of `stabilizerSubfield G`. -/
theorem addPairStabilizer_self_eq_stabilizerSubfield {F : Type*} [Field F] [Fintype F]
    (G : AddSubgroup F) :
    addPairStabilizer G G = (stabilizerSubfield G).toAddSubgroup := by
  ext a; simp

/-- If $\lvert G_2 \rvert < \lvert G_1 \rvert$ over a field $F$, then
`addPairStabilizer G₁ G₂ = ⊥`. -/
theorem addPairStabilizer_eq_bot_of_card_lt {F : Type*} [Field F]
    {G₁ G₂ : AddSubgroup F} [Fintype G₁] [Fintype G₂]
    (hcard : Fintype.card G₂ < Fintype.card G₁) :
    addPairStabilizer G₁ G₂ = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [AddSubgroup.mem_bot]
  by_contra ha0
  have hle := Fintype.card_le_of_injective (fun g : G₁ ↦ (⟨a * g.1, ha g.1 g.2⟩ : G₂))
    fun g₁ g₂ h ↦ Subtype.ext (mul_left_cancel₀ ha0 (congrArg Subtype.val h))
  omega

/-- Membership in the prime subfield `(⊥ : Subfield F16)`: `(⊥ : Subfield F16) = {0, 1}`. -/
theorem mem_bot_subfield_F16_iff {x : F16} :
    x ∈ (⊥ : Subfield F16) ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro hx
    let S : Subfield F16 :=
      { carrier := {0, 1}
        zero_mem' := Or.inl rfl
        one_mem' := Or.inr rfl
        neg_mem' := fun {y} hy ↦ by rwa [neg_eq_self_F16]
        add_mem' := fun {y z} hy hz ↦ by
          rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [add_self_F16]
        mul_mem' := fun {y z} hy hz ↦ by
          rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp
        inv_mem' := fun {y} hy ↦ by rcases hy with rfl | rfl <;> simp }
    exact (bot_le : (⊥ : Subfield F16) ≤ S) hx
  · rintro (rfl | rfl) <;> [exact (⊥ : Subfield F16).zero_mem; exact (⊥ : Subfield F16).one_mem]

/-- The additive group of `(⊥ : Subfield F16)` equals `AddSubgroup.zmultiples (1 : F16)`. -/
theorem bot_subfield_F16_toAddSubgroup :
    (⊥ : Subfield F16).toAddSubgroup = AddSubgroup.zmultiples (1 : F16) := by
  ext x; rw [Subfield.mem_toAddSubgroup, mem_bot_subfield_F16_iff, mem_zmultiples_F16_iff]

/-- The three additive subgroups of $\mathbb{F}_{16}$ in Example `\label{24.01.24-ex1}`:
$G_0 = \mathbb{F}_2 + \alpha \mathbb{F}_2 + \alpha^2 \mathbb{F}_2$,
$G_1 = \alpha \mathbb{F}_4 = \mathrm{example20G}$, and $G_2 = \mathbb{F}_2$. -/
def ex23G : Fin 3 → AddSubgroup F16
  | 0 => AddSubgroup.zmultiples (1 : F16) ⊔ AddSubgroup.zmultiples α16 ⊔
      AddSubgroup.zmultiples (α16 ^ 2)
  | 1 => example20G
  | 2 => (⊥ : Subfield F16).toAddSubgroup

/-- Membership in `ex23G 0` is vanishing of the $\alpha_{16}^3$-coordinate in `f16EquivFin4`. -/
theorem mem_ex23G_zero_iff {x : F16} :
    x ∈ ex23G 0 ↔ f16EquivFin4 x 3 = 0 := by
  constructor
  · intro hx
    rw [ex23G, AddSubgroup.mem_sup] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [AddSubgroup.mem_sup] at hu
    obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := hu
    rw [mem_zmultiples_F16_iff] at hu₀ hu₁ hv
    rw [map_add, map_add]
    have h0 : f16EquivFin4 u₀ 3 = 0 := by
      rcases hu₀ with rfl | rfl <;> [simp; (rw [f16EquivFin4_one]; decide)]
    have h1 : f16EquivFin4 u₁ 3 = 0 := by
      rcases hu₁ with rfl | rfl <;> [simp; (rw [f16EquivFin4_α16]; decide)]
    have h2 : f16EquivFin4 v 3 = 0 := by
      rcases hv with rfl | rfl <;> [simp; (rw [f16EquivFin4_α16_sq]; decide)]
    simp [h0, h1, h2]
  · intro hx3
    let c := f16EquivFin4 x
    have hx_eq : x = c 0 • 1 + c 1 • α16 + c 2 • α16 ^ 2 := by
      have hsymm := f16EquivFin4_symm_eq c
      have hc3 : c 3 = 0 := hx3
      rw [LinearEquiv.symm_apply_apply] at hsymm
      rw [hsymm, hc3, zero_smul, add_zero]
    have hmem_z : ∀ (b : ZMod 2) (y : F16), b • y ∈ AddSubgroup.zmultiples y := fun b y ↦ by
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        [exact (zero_smul (ZMod 2) y).symm ▸ AddSubgroup.zero_mem _;
         exact (one_smul (ZMod 2) y).symm ▸ AddSubgroup.mem_zmultiples y]
    rw [hx_eq, ex23G]
    exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left (hmem_z (c 0) 1)))
      (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (hmem_z (c 1) α16))))
      (AddSubgroup.mem_sup_right (hmem_z (c 2) (α16 ^ 2)))

/-- Explicit membership in `ex23G 1`. -/
theorem mem_ex23G_one_iff {x : F16} :
    x ∈ ex23G 1 ↔ x = 0 ∨ x = α16 ∨ x = α16 ^ 6 ∨ x = α16 ^ 11 :=
  mem_example20G_iff

/-- Explicit membership in `ex23G 2`. -/
theorem mem_ex23G_two_iff {x : F16} :
    x ∈ ex23G 2 ↔ x = 0 ∨ x = 1 :=
  mem_bot_subfield_F16_iff

/-- Finite type instance on each coordinate subset `(ex23G i : Set F16)`. -/
instance instFintypeEx23GSet : ∀ i : Fin 3, Fintype ↥(ex23G i : Set F16)
  | 0 => Fintype.ofFinite _
  | 1 => Fintype.ofFinite _
  | 2 => Fintype.ofFinite _

/-- Cardinality of `ex23G 0` is $8$. -/
theorem card_ex23G_zero : Fintype.card ↥(ex23G 0 : Set F16) = 8 := by
  let e : ↥(ex23G 0 : Set F16) ≃ (Fin 3 → ZMod 2) :=
    { toFun := fun x i ↦ f16EquivFin4 x.1 ⟨i.1, by omega⟩
      invFun := fun v ↦ ⟨f16EquivFin4.symm ![v 0, v 1, v 2, 0], by
        rw [SetLike.mem_coe, mem_ex23G_zero_iff, LinearEquiv.apply_symm_apply]; rfl⟩
      left_inv := fun x ↦ Subtype.ext (f16EquivFin4.injective (by
        rw [LinearEquiv.apply_symm_apply]
        have hx3 := mem_ex23G_zero_iff.mp x.2
        ext i; fin_cases i <;> simp [hx3]))
      right_inv := fun v ↦ by
        ext i; simp only [LinearEquiv.apply_symm_apply]; fin_cases i <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]; rfl

/-- Cardinality of `ex23G 1` is $4$. -/
theorem card_ex23G_one : Fintype.card ↥(ex23G 1 : Set F16) = 4 := by
  let e : ↥(ex23G 1 : Set F16) ≃ example20G := Equiv.refl _
  rw [Fintype.card_congr e, card_example20G]

/-- Cardinality of `ex23G 2` is $2$. -/
theorem card_ex23G_two : Fintype.card ↥(ex23G 2 : Set F16) = 2 := by
  classical
  let S : Finset F16 := {0, 1}
  have hcard : #S = 2 := by simp [S, zero_ne_one]
  exact (Fintype.card_of_subtype S fun x ↦ by simp [S, mem_ex23G_two_iff]).trans hcard

/-- $H_{00} = \mathbb{F}_2$ in Example `\label{24.01.24-ex1}`. -/
theorem addPairStabilizer_ex23G_00 :
    addPairStabilizer (ex23G 0) (ex23G 0) = (⊥ : Subfield F16).toAddSubgroup := by
  ext a
  rw [mem_addPairStabilizer_iff, Subfield.mem_toAddSubgroup, mem_bot_subfield_F16_iff]
  constructor
  · intro ha
    have h1m : (1 : F16) ∈ ex23G 0 := by rw [mem_ex23G_zero_iff, f16EquivFin4_one]; decide
    have hαm : α16 ∈ ex23G 0 := by rw [mem_ex23G_zero_iff, f16EquivFin4_α16]; decide
    have hα2m : α16 ^ 2 ∈ ex23G 0 := by rw [mem_ex23G_zero_iff, f16EquivFin4_α16_sq]; decide
    have ha0 : (f16EquivFin4 a) 3 = 0 := mem_ex23G_zero_iff.mp (by simpa using ha 1 h1m)
    have ha1 := mem_ex23G_zero_iff.mp (ha α16 hαm)
    have ha2 := mem_ex23G_zero_iff.mp (ha (α16 ^ 2) hα2m)
    let c := f16EquivFin4 a
    have ha_eq : a = c 0 • 1 + c 1 • α16 + c 2 • α16 ^ 2 := by
      have hsymm := f16EquivFin4_symm_eq c
      have hc3 : c 3 = 0 := ha0
      rw [LinearEquiv.symm_apply_apply] at hsymm
      rw [hsymm, hc3, zero_smul, add_zero]
    have hsm : ∀ (k : ZMod 2) (x y : F16), (k • x) * y = k • (x * y) := fun k x y ↦ by
      rcases zmod2_eq_zero_or_one k with rfl | rfl <;> simp
    have ha1_eq : a * α16 = c 0 • α16 + c 1 • α16 ^ 2 + c 2 • α16 ^ 3 := by
      rw [ha_eq, add_mul, add_mul, hsm, hsm, hsm, one_mul,
        show α16 * α16 = α16 ^ 2 by ring, show α16 ^ 2 * α16 = α16 ^ 3 by ring]
    have ha2_eq : a * α16 ^ 2 = c 0 • α16 ^ 2 + c 1 • α16 ^ 3 + c 2 • (α16 + 1) := by
      rw [ha_eq, add_mul, add_mul, hsm, hsm, hsm, one_mul,
        show α16 * α16 ^ 2 = α16 ^ 3 by ring, show α16 ^ 2 * α16 ^ 2 = α16 ^ 4 by ring, α16_pow_4]
    rw [ha1_eq, map_add, map_add, map_smul, map_smul, map_smul, f16EquivFin4_α16,
      f16EquivFin4_α16_sq, f16EquivFin4_α16_cube] at ha1
    have hc2 : c 2 = 0 := by simpa using ha1
    rw [ha2_eq, hc2, zero_smul, add_zero, map_add, map_smul, map_smul, f16EquivFin4_α16_sq,
      f16EquivFin4_α16_cube] at ha2
    have hc1 : c 1 = 0 := by simpa using ha2
    simp only [ha_eq, hc1, hc2, zero_smul, add_zero]
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h1'
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1'])
  · rintro (rfl | rfl) g hg <;> [simp; simpa using hg]

/-- `stabilizerSubfield (ex23G 0) = ⊥`. -/
theorem stabilizerSubfield_ex23G_zero : stabilizerSubfield (ex23G 0) = ⊥ := by
  apply SetLike.ext
  intro a
  rw [← Subfield.mem_toAddSubgroup, ← addPairStabilizer_self_eq_stabilizerSubfield,
    addPairStabilizer_ex23G_00, Subfield.mem_toAddSubgroup]

private lemma ex23G_bot_of_card_lt {i j : Fin 3}
    (hlt : Fintype.card ↥(ex23G j : Set F16) < Fintype.card ↥(ex23G i : Set F16)) :
    addPairStabilizer (ex23G i) (ex23G j) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [AddSubgroup.mem_bot]
  by_contra ha0
  have hle : Fintype.card ↥(ex23G i : Set F16) ≤ Fintype.card ↥(ex23G j : Set F16) := by
    convert Fintype.card_le_of_injective
      (fun g : ↥(ex23G i : Set F16) ↦ (⟨a * g.1, ha g.1 g.2⟩ : ↥(ex23G j : Set F16)))
      fun g₁ g₂ h ↦ Subtype.ext (mul_left_cancel₀ ha0 (congrArg Subtype.val h))
  omega

/-- $H_{01} = \{0\}$ in Example `\label{24.01.24-ex1}`. -/
theorem addPairStabilizer_ex23G_01 : addPairStabilizer (ex23G 0) (ex23G 1) = ⊥ :=
  ex23G_bot_of_card_lt (by rw [card_ex23G_zero, card_ex23G_one]; decide)

/-- $H_{02} = \{0\}$ in Example `\label{24.01.24-ex1}`. -/
theorem addPairStabilizer_ex23G_02 : addPairStabilizer (ex23G 0) (ex23G 2) = ⊥ :=
  ex23G_bot_of_card_lt (by rw [card_ex23G_zero, card_ex23G_two]; decide)

/-- $H_{10} = \alpha_{16}^{-1} \mathbb{F}_4$ as a subgroup of `F16`. -/
theorem addPairStabilizer_ex23G_10 :
    addPairStabilizer (ex23G 1) (ex23G 0) =
      AddSubgroup.map (AddMonoidHom.mulLeft α16⁻¹) example20SubfieldF4.toAddSubgroup := by
  ext a
  rw [mem_addPairStabilizer_iff, AddSubgroup.mem_map]
  constructor
  · intro ha
    let b := a * α16
    let c := f16EquivFin4 b
    have hb_3 : c 3 = 0 :=
      mem_ex23G_zero_iff.mp (ha α16 (mem_ex23G_one_iff.mpr (Or.inr (Or.inl rfl))))
    have hb_eq : b = c 0 • 1 + c 1 • α16 + c 2 • α16 ^ 2 := by
      have hsymm := f16EquivFin4_symm_eq c
      rw [LinearEquiv.symm_apply_apply] at hsymm
      rw [hsymm, hb_3, zero_smul, add_zero]
    have hb5 : b * α16 ^ 5 ∈ ex23G 0 := by
      rw [show b * α16 ^ 5 = a * α16 ^ 6 by dsimp [b]; ring]
      exact ha (α16 ^ 6) (mem_ex23G_one_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
    rw [mem_ex23G_zero_iff] at hb5
    have hsm : ∀ (k : ZMod 2) (x y : F16), (k • x) * y = k • (x * y) := fun k x y ↦ by
      rcases zmod2_eq_zero_or_one k with rfl | rfl <;> simp
    have hprod : b * α16 ^ 5 =
        c 0 • (α16 ^ 2 + α16) + c 1 • (α16 ^ 3 + α16 ^ 2) + c 2 • (α16 ^ 3 + α16 + 1) := by
      rw [hb_eq, add_mul, add_mul, hsm, hsm, hsm, one_mul, show α16 * α16 ^ 5 = α16 ^ 6 by ring,
        show α16 ^ 2 * α16 ^ 5 = α16 ^ 7 by ring, α16_pow_5, α16_pow_6, α16_pow_7]
    rw [hprod, map_add, map_add, map_smul, map_smul, map_smul, map_add, map_add, map_add,
      map_add, f16EquivFin4_α16_sq, f16EquivFin4_α16, f16EquivFin4_α16_cube,
      f16EquivFin4_one] at hb5
    have hc12 : c 1 + c 2 = 0 := by simpa using hb5
    have hc1_eq : c 1 = c 2 := by
      rcases zmod2_eq_zero_or_one (c 1) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (c 2) with h2 | h2 <;> simp_all
    have hb_mem_F4 : b ∈ example20SubfieldF4 := by
      rw [hb_eq, hc1_eq, mem_example20SubfieldF4_iff]
      rcases zmod2_eq_zero_or_one (c 0) with h0' | h0' <;>
        rcases zmod2_eq_zero_or_one (c 2) with h2' | h2'
      · left; simp [h0', h2']
      · right; right; left; simp [h0', h2', α16_pow_5, add_comm]
      · right; left; simp [h0', h2']
      · right; right; right; simp [h0', h2', α16_pow_10]; ring
    exact ⟨b, hb_mem_F4, by
      change α16⁻¹ * (a * α16) = a; rw [mul_comm a α16, inv_mul_cancel_left₀ α16_ne_zero]⟩
  · rintro ⟨u, hu, rfl⟩ g hg
    have hg' : g ∈ (example20G : Set F16) := hg
    rw [example20G_eq_mul_F4] at hg'
    obtain ⟨v, hv, rfl⟩ := hg'
    have huv : AddMonoidHom.mulLeft α16⁻¹ u * (α16 * v) = u * v := by
      change (α16⁻¹ * u) * (α16 * v) = u * v
      rw [mul_assoc, mul_left_comm u α16 v, inv_mul_cancel_left₀ α16_ne_zero]
    rw [huv, mem_ex23G_zero_iff]
    have hF4 := example20SubfieldF4.mul_mem hu hv
    rw [mem_example20SubfieldF4_iff] at hF4
    rcases hF4 with h | h | h | h <;> rw [h]
    · simp
    · rw [f16EquivFin4_one]; decide
    · rw [α16_pow_5, map_add, f16EquivFin4_α16_sq, f16EquivFin4_α16]; decide
    · rw [α16_pow_10, map_add, map_add, f16EquivFin4_α16_sq, f16EquivFin4_α16,
        f16EquivFin4_one]; decide

/-- Set image form of $H_{10} = \alpha_{16}^{-1} \mathbb{F}_4$. -/
theorem coe_addPairStabilizer_ex23G_10 :
    (addPairStabilizer (ex23G 1) (ex23G 0) : Set F16) =
      (fun x ↦ α16⁻¹ * x) '' (example20SubfieldF4 : Set F16) := by
  rw [addPairStabilizer_ex23G_10, AddSubgroup.coe_map]; rfl

/-- $H_{11} = \mathbb{F}_4$ in Example `\label{24.01.24-ex1}`. -/
theorem addPairStabilizer_ex23G_11 :
    addPairStabilizer (ex23G 1) (ex23G 1) = example20SubfieldF4.toAddSubgroup := by
  rw [ex23G, addPairStabilizer_self_eq_stabilizerSubfield, stabilizerSubfield_example20G]

/-- $H_{12} = \{0\}$ in Example `\label{24.01.24-ex1}`. -/
theorem addPairStabilizer_ex23G_12 : addPairStabilizer (ex23G 1) (ex23G 2) = ⊥ :=
  ex23G_bot_of_card_lt (by rw [card_ex23G_one, card_ex23G_two]; decide)

private lemma addPairStabilizer_ex23G_two (H : AddSubgroup F16) :
    addPairStabilizer (ex23G 2) H = H := by
  ext a
  rw [mem_addPairStabilizer_iff]
  refine ⟨fun ha ↦ by simpa using ha 1 (mem_ex23G_two_iff.mpr (Or.inr rfl)), fun ha g hg ↦ ?_⟩
  rcases mem_ex23G_two_iff.mp hg with rfl | rfl <;> simp [ha]

/-- $H_{20} = G_0$ in Example `\label{24.01.24-ex1}`. -/
theorem addPairStabilizer_ex23G_20 :
    addPairStabilizer (ex23G 2) (ex23G 0) = ex23G 0 :=
  addPairStabilizer_ex23G_two _

/-- $H_{21} = G_1$ in Example `\label{24.01.24-ex1}`. -/
theorem addPairStabilizer_ex23G_21 :
    addPairStabilizer (ex23G 2) (ex23G 1) = ex23G 1 :=
  addPairStabilizer_ex23G_two _

/-- $H_{22} = G_2$ in Example `\label{24.01.24-ex1}`. -/
theorem addPairStabilizer_ex23G_22 :
    addPairStabilizer (ex23G 2) (ex23G 2) = ex23G 2 :=
  addPairStabilizer_ex23G_two _

/-- Line 556 property 1: $H_{10} = \alpha_{16}^{-1} \mathbb{F}_4$ is not closed under
multiplication ($\alpha_{16}^{-1} \in H_{10}$ while $\alpha_{16}^{-1} \cdot \alpha_{16}^{-1} \notin
H_{10}$). -/
theorem addPairStabilizer_ex23G_10_not_mul_closed :
    α16⁻¹ ∈ addPairStabilizer (ex23G 1) (ex23G 0) ∧
      α16⁻¹ * α16⁻¹ ∉ addPairStabilizer (ex23G 1) (ex23G 0) := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rw [← SetLike.mem_coe, coe_addPairStabilizer_ex23G_10]
    exact ⟨1, example20SubfieldF4.one_mem, mul_one _⟩
  · have hprod : (α16⁻¹ * α16⁻¹) * α16 ∈ ex23G 0 :=
      mem_addPairStabilizer_iff.mp hmem α16 (mem_ex23G_one_iff.mpr (Or.inr (Or.inl rfl)))
    rw [mul_assoc, inv_mul_cancel₀ α16_ne_zero, mul_one, α16_inv_eq, α16_pow_14,
      mem_ex23G_zero_iff, map_add, f16EquivFin4_α16_cube, f16EquivFin4_one] at hprod
    revert hprod; decide

/-- Line 556 property 2: even though $G_2 \subsetneq G_0$, the pair stabilizer $H_{20} = G_0$ is
strictly larger than `stabilizerSubfield (ex23G 0) = ⊥` ($\mathbb{F}_2$). -/
theorem ex23G_two_lt_zero_and_stabilizer_lt_pair :
    ex23G 2 < ex23G 0 ∧
      (stabilizerSubfield (ex23G 0)).toAddSubgroup < addPairStabilizer (ex23G 2) (ex23G 0) := by
  have hle : ex23G 2 ≤ ex23G 0 := fun x hx ↦ by
    rw [mem_ex23G_two_iff] at hx; rw [mem_ex23G_zero_iff]
    rcases hx with rfl | rfl <;> [simp; (rw [f16EquivFin4_one]; decide)]
  have hα0 : α16 ∈ ex23G 0 := by rw [mem_ex23G_zero_iff, f16EquivFin4_α16]; decide
  have hα2 : α16 ∉ ex23G 2 := by
    rw [mem_ex23G_two_iff]
    rintro (h0 | h1)
    · exact α16_ne_zero h0
    · have hc := congrArg f16EquivFin4 h1
      rw [f16EquivFin4_α16, f16EquivFin4_one] at hc; revert hc; decide
  have hlt1 : ex23G 2 < ex23G 0 := lt_of_le_of_ne hle fun heq ↦ hα2 (heq ▸ hα0)
  rw [stabilizerSubfield_ex23G_zero, addPairStabilizer_ex23G_20]
  exact ⟨hlt1, hlt1⟩

/-- The monomial exponent set $L = \{x_0^2, x_0 x_1, x_0, x_1, 1\}$ of Example 24. -/
def ex24L : Set (Fin 3 → ℕ) :=
  ({![2, 0, 0], ![1, 1, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 0]} : Finset (Fin 3 → ℕ))

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i ↦ by fin_cases i <;> assumption

/-- Every exponent in `ex24L` is reduced for `ex23G`. -/
theorem ex24L_subset :
    ex24L ⊆ cartesianReducedExponents (fun i ↦ (ex23G i : Set F16)) := by
  intro ν hν
  simp only [ex24L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hν
  rw [Finset.mem_coe, mem_cartesianReducedExponents_iff]
  refine forall_fin3 ?_ ?_ ?_
  · rw [card_ex23G_zero]
    rcases hν with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [card_ex23G_one]
    rcases hν with rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [card_ex23G_two]
    rcases hν with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Explicit arithmetic characterization of membership in `ex24L`. -/
theorem mem_ex24L_iff {v : Fin 3 → ℕ} :
    v ∈ ex24L ↔ v 0 + v 1 ≤ 2 ∧ v 1 ≤ 1 ∧ v 2 = 0 := by
  simp only [ex24L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> decide
  · rintro ⟨h01, h1, h2⟩
    have hv_eq : ∀ a b c : ℕ, v 0 = a → v 1 = b → v 2 = c → v = ![a, b, c] := by
      rintro a b c rfl rfl rfl; ext i; fin_cases i <;> rfl
    rcases (by omega : v 1 = 0 ∨ v 1 = 1) with hb | hb
    · rcases (by omega : v 0 = 0 ∨ v 0 = 1 ∨ v 0 = 2) with ha | ha | ha <;>
        [exact Or.inr (Or.inr (Or.inr (Or.inr (hv_eq 0 0 0 ha hb h2))));
         exact Or.inr (Or.inr (Or.inl (hv_eq 1 0 0 ha hb h2)));
         exact Or.inl (hv_eq 2 0 0 ha hb h2)]
    · rcases (by omega : v 0 = 0 ∨ v 0 = 1) with ha | ha <;>
        [exact Or.inr (Or.inr (Or.inr (Or.inl (hv_eq 0 1 0 ha hb h2))));
         exact Or.inr (Or.inl (hv_eq 1 1 0 ha hb h2))]

/-- `ex24L` is divisibility-closed (`IsDivisibilityClosed ex24L`). -/
theorem ex24L_isDivisibilityClosed : IsDivisibilityClosed ex24L := by
  rw [isDivisibilityClosed_iff]
  intro u v hu hvu
  rw [mem_ex24L_iff] at hu ⊢
  have hv0 := hvu 0; have hv1 := hvu 1; have hv2 := hvu 2
  omega

/-- `ex24L` satisfies the Borel property (`HasBorelProperty ex24L`). -/
theorem ex24L_hasBorelProperty : HasBorelProperty ex24L := by
  rw [hasBorelProperty_iff]
  intro u hu i j hji hui
  rw [mem_ex24L_iff] at hu ⊢
  have hcases : (i = 1 ∧ j = 0) ∨ i = 2 := by omega
  rcases hcases with ⟨rfl, rfl⟩ | rfl
  · have h0 : borelMove u 1 0 0 = u 0 + 1 := by rw [borelMove_apply]; simp
    have h1 : borelMove u 1 0 1 = u 1 - 1 := by
      rw [borelMove_apply]; simp [show (1 : Fin 3) ≠ 0 by decide]
    have h2 : borelMove u 1 0 2 = u 2 := by
      rw [borelMove_apply]
      simp [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    rw [h0, h1, h2]
    omega
  · omega

private lemma mvPoly_two_eq_zero : (2 : MvPolynomial (Fin 3) F16) = 0 := by
  rw [← map_ofNat (MvPolynomial.C : F16 →+* MvPolynomial (Fin 3) F16) 2, two_eq_zero_F16, map_zero]

private lemma mvPoly_C_mul_eq_smul (c : F16) (p : MvPolynomial (Fin 3) F16) :
    MvPolynomial.C c * p = c • p := by
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Characteristic-$2$ expansion of $T(x_0^2)$ in $\mathbb{F}_{16}[x_0, x_1, x_2]$. -/
theorem ex24_affinePoly_X0_sq (A : Matrix (Fin 3) (Fin 3) F16) (b : Fin 3 → F16) :
    affinePoly A b ((MvPolynomial.X (0 : Fin 3)) ^ 2) =
      MvPolynomial.C (A 0 0 ^ 2) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (A 0 1 ^ 2) * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (A 0 2 ^ 2) * MvPolynomial.X 2 ^ 2 +
        MvPolynomial.C (b 0 ^ 2) := by
  rw [map_pow, affinePoly_X, Fin.sum_univ_three]
  have h2 := mvPoly_two_eq_zero
  have hsq : ∀ u v : MvPolynomial (Fin 3) F16, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
    calc (u + v) ^ 2 = (u ^ 2 + v ^ 2) + 2 * (u * v) := by ring
      _ = u ^ 2 + v ^ 2 := by rw [h2, zero_mul, add_zero]
  rw [hsq, hsq, hsq, mul_pow, mul_pow, mul_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow]

private lemma cartesianMonomial_fin3_eq (a b c : ℕ) :
    cartesianMonomial F16 ![a, b, c] =
      (MvPolynomial.X 0 : MvPolynomial (Fin 3) F16) ^ a *
        MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
  rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin 3) F16) ^ e)
      (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  rfl

private lemma C_mul_monomial_mem_ex24_redSpan (c : F16) (μ : Fin 3 → ℕ)
    (h0 : μ 0 < 8) (h1 : μ 1 < 4) (h2 : μ 2 < 2) :
    MvPolynomial.C c * cartesianMonomial F16 μ ∈ cartesianSpanOfExponents F16
      (cartesianReducedExponents (fun i ↦ (ex23G i : Set F16)) : Set (Fin 3 → ℕ)) := by
  rw [mvPoly_C_mul_eq_smul, cartesianSpanOfExponents_def]
  refine Submodule.smul_mem _ c (Submodule.subset_span ⟨μ, ?_, rfl⟩)
  rw [Finset.mem_coe, mem_cartesianReducedExponents_iff]
  refine forall_fin3 ?_ ?_ ?_
  · rwa [card_ex23G_zero]
  · rwa [card_ex23G_one]
  · rwa [card_ex23G_two]

/-- Canonical reduced form of $T(x_0^2)$ modulo $I_{\mathcal{A}}$ in Example 24: since
$G_2 = \mathbb{F}_2$, $x_2^2$ reduces to $x_2$. -/
theorem ex24_cartesianReduce_affinePoly_X0_sq
    (A : Matrix (Fin 3) (Fin 3) F16) (b : Fin 3 → F16) :
    cartesianReduce (fun i ↦ (ex23G i : Set F16)) (affinePoly A b (MvPolynomial.X 0 ^ 2)) =
      MvPolynomial.C (A 0 0 ^ 2) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (A 0 1 ^ 2) * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (A 0 2 ^ 2) * MvPolynomial.X 2 +
        MvPolynomial.C (b 0 ^ 2) := by
  let Aset : Fin 3 → Set F16 := fun i ↦ (ex23G i : Set F16)
  let r : MvPolynomial (Fin 3) F16 :=
    MvPolynomial.C (A 0 0 ^ 2) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (A 0 1 ^ 2) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (A 0 2 ^ 2) * MvPolynomial.X 2 +
      MvPolynomial.C (b 0 ^ 2)
  have hmem_span : r ∈ cartesianSpanOfExponents F16
      (cartesianReducedExponents Aset : Set (Fin 3 → ℕ)) := by
    have hr : r = MvPolynomial.C (A 0 0 ^ 2) * cartesianMonomial F16 ![2, 0, 0] +
        MvPolynomial.C (A 0 1 ^ 2) * cartesianMonomial F16 ![0, 2, 0] +
        MvPolynomial.C (A 0 2 ^ 2) * cartesianMonomial F16 ![0, 0, 1] +
        MvPolynomial.C (b 0 ^ 2) * cartesianMonomial F16 ![0, 0, 0] := by
      simp [r, cartesianMonomial_fin3_eq]
    rw [hr]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact C_mul_monomial_mem_ex24_redSpan _ _ (by decide) (by decide) (by decide)
  have hsub_van : affinePoly A b (MvPolynomial.X 0 ^ 2) - r ∈
      MvPolynomial.vanishingIdeal F16 (cartesianSet Aset) := by
    rw [← eval_eq_iff_sub_mem_vanishingIdeal]
    ext P
    have hP2 : P.1 2 ∈ ex23G 2 := mem_cartesianSet_iff.mp P.2 2
    rw [mem_ex23G_two_iff] at hP2
    have hsq : P.1 2 ^ 2 = P.1 2 := by rcases hP2 with h | h <;> simp [h]
    rw [cartesianEvalLinearMap_apply, cartesianEvalLinearMap_apply, ex24_affinePoly_X0_sq]
    simp only [r, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, hsq]
  exact cartesianReduce_eq_of_mem_span_of_sub_mem Aset hmem_span hsub_van

private lemma coeff_eq_zero_of_mem_cartesianSpanOfExponents {F : Type*} [CommRing F] {m : ℕ}
    {L : Set (Fin m → ℕ)} {p : MvPolynomial (Fin m) F}
    (hp : p ∈ cartesianSpanOfExponents F L) {ν : Fin m → ℕ} (hν : ν ∉ L) :
    p.coeff (Finsupp.equivFunOnFinite.symm ν) = 0 := by
  classical
  rw [cartesianSpanOfExponents_def] at hp
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun c x _ hx ↦ by simp [hx]) hp
  rintro _ ⟨μ, hμ, rfl⟩
  rw [cartesianMonomial_def, MvPolynomial.coeff_monomial]
  have hne : Finsupp.equivFunOnFinite.symm μ ≠ Finsupp.equivFunOnFinite.symm ν := fun h ↦
    hν ((Finsupp.equivFunOnFinite.symm.injective h) ▸ hμ)
  simp [hne]

private lemma coeff_C_mul_monomial_fin3 (c : F16) (μ ν : Fin 3 → ℕ) :
    (MvPolynomial.C c * cartesianMonomial F16 μ).coeff (Finsupp.equivFunOnFinite.symm ν) =
      if μ = ν then c else 0 := by
  classical
  rw [cartesianMonomial_def, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  simp [Finsupp.equivFunOnFinite.symm.injective.eq_iff]

private lemma ex24_forward_diag (A : Matrix (Fin 3) (Fin 3) F16) (b : Fin 3 → F16)
    (hperm : IsAffinePermutation (fun i ↦ (ex23G i : Set F16)) ex24L A b) :
    (∀ i, b i ∈ ex23G i) ∧ ∃ d ∈ example20SubfieldF4, d ≠ 0 ∧ A = Matrix.diagonal ![1, d, 1] := by
  let Gset : Fin 3 → Set F16 := fun i ↦ (ex23G i : Set F16)
  obtain ⟨himg, hspan⟩ := (isAffinePermutation_iff).mp hperm
  obtain ⟨hb, hA⟩ := eq24_corrected_entry_mem_addPairStabilizer himg
  have hA10 : A 1 0 = 0 := by simpa [addPairStabilizer_ex23G_01] using hA 0 1
  have hA20 : A 2 0 = 0 := by simpa [addPairStabilizer_ex23G_02] using hA 0 2
  have hA21 : A 2 1 = 0 := by simpa [addPairStabilizer_ex23G_12] using hA 1 2
  have hcard : ∀ i : Fin 3, (Gset i).Nontrivial := fun i ↦ by
    fin_cases i <;> dsimp [Gset]
    · exact ⟨0, (ex23G 0).zero_mem, 1,
        by rw [SetLike.mem_coe, mem_ex23G_zero_iff, f16EquivFin4_one]; decide, zero_ne_one⟩
    · exact ⟨0, (ex23G 1).zero_mem, α16, mem_ex23G_one_iff.mpr (Or.inr (Or.inl rfl)),
        α16_ne_zero.symm⟩
    · exact ⟨0, (ex23G 2).zero_mem, 1, mem_ex23G_two_iff.mpr (Or.inr rfl), zero_ne_one⟩
  have hdet_ne : A.det ≠ 0 := (isUnit_det_of_image_cartesianSet_eq Gset hcard himg).ne_zero
  rw [Matrix.det_fin_three, hA10, hA20, hA21] at hdet_ne
  have hdet_mul : A 0 0 * A 1 1 * A 2 2 ≠ 0 := by simpa [mul_assoc] using hdet_ne
  have h00_ne : A 0 0 ≠ 0 := fun h ↦ hdet_mul (by simp [h])
  have h11_ne : A 1 1 ≠ 0 := fun h ↦ hdet_mul (by simp [h])
  have h22_ne : A 2 2 ≠ 0 := fun h ↦ hdet_mul (by simp [h])
  have hA00 : A 0 0 = 1 :=
    (mem_bot_subfield_F16_iff.mp (by
      simpa [addPairStabilizer_ex23G_00] using hA 0 0)).resolve_left h00_ne
  have hA22 : A 2 2 = 1 :=
    (mem_ex23G_two_iff.mp (by
      simpa [addPairStabilizer_ex23G_22] using hA 2 2)).resolve_left h22_ne
  have hA11 : A 1 1 ∈ example20SubfieldF4 := by
    simpa [addPairStabilizer_ex23G_11] using hA 1 1
  have hX02 : MvPolynomial.C (A 0 0 ^ 2) * cartesianMonomial F16 ![2, 0, 0] +
      MvPolynomial.C (A 0 1 ^ 2) * cartesianMonomial F16 ![0, 2, 0] +
      MvPolynomial.C (A 0 2 ^ 2) * cartesianMonomial F16 ![0, 0, 1] +
      MvPolynomial.C (b 0 ^ 2) * cartesianMonomial F16 ![0, 0, 0] ∈
      cartesianSpanOfExponents F16 ex24L := by
    have h := hspan ![2, 0, 0] (by simp [ex24L])
    simp only [cartesianMonomial_fin3_eq, pow_zero, mul_one] at h
    rw [ex24_cartesianReduce_affinePoly_X0_sq] at h
    simpa [cartesianMonomial_fin3_eq] using h
  have hc020 := coeff_eq_zero_of_mem_cartesianSpanOfExponents hX02 (ν := ![0, 2, 0]) (by
    simp only [ex24L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; decide)
  have hc001 := coeff_eq_zero_of_mem_cartesianSpanOfExponents hX02 (ν := ![0, 0, 1]) (by
    simp only [ex24L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; decide)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_C_mul_monomial_fin3] at hc020 hc001
  have hA01 : A 0 1 = 0 := by simpa using hc020
  have hA02 : A 0 2 = 0 := by simpa using hc001
  have hX01 : cartesianReduce Gset (affinePoly A b (MvPolynomial.X 0 * MvPolynomial.X 1)) ∈
      cartesianSpanOfExponents F16 ex24L := by
    simpa [cartesianMonomial_fin3_eq] using hspan ![1, 1, 0] (by simp [ex24L])
  have hT01_eq : affinePoly A b (MvPolynomial.X 0 * MvPolynomial.X 1) =
      MvPolynomial.C (A 1 1) * cartesianMonomial F16 ![1, 1, 0] +
        MvPolynomial.C (A 1 2) * cartesianMonomial F16 ![1, 0, 1] +
        MvPolynomial.C (b 1) * cartesianMonomial F16 ![1, 0, 0] +
        MvPolynomial.C (b 0 * A 1 1) * cartesianMonomial F16 ![0, 1, 0] +
        MvPolynomial.C (b 0 * A 1 2) * cartesianMonomial F16 ![0, 0, 1] +
        MvPolynomial.C (b 0 * b 1) * cartesianMonomial F16 ![0, 0, 0] := by
    simp only [map_mul, affinePoly_X, Fin.sum_univ_three, hA00, hA01, hA02, hA10, map_one,
      map_zero, zero_mul, add_zero, zero_add, one_mul, cartesianMonomial_fin3_eq, pow_one,
      pow_zero, mul_one]
    ring
  have hT01_red : affinePoly A b (MvPolynomial.X 0 * MvPolynomial.X 1) ∈
      cartesianSpanOfExponents F16 (cartesianReducedExponents Gset : Set (Fin 3 → ℕ)) := by
    rw [hT01_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;>
      exact C_mul_monomial_mem_ex24_redSpan _ _ (by decide) (by decide) (by decide)
  rw [cartesianReduce_eq_self_of_mem Gset hT01_red, hT01_eq] at hX01
  have hc101 := coeff_eq_zero_of_mem_cartesianSpanOfExponents hX01 (ν := ![1, 0, 1]) (by
    simp only [ex24L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; decide)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_C_mul_monomial_fin3] at hc101
  have hA12 : A 1 2 = 0 := by simpa using hc101
  refine ⟨hb, A 1 1, hA11, h11_ne, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA00, hA01, hA02, hA10, hA12, hA20, hA21, hA22]

private lemma monomial_mem_ex24_span (a b c : ℕ) (h : ![a, b, c] ∈ ex24L) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 3) F16) ^ a *
        MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c ∈
      Submodule.span F16 (cartesianMonomial F16 '' ex24L) := by
  rw [← cartesianMonomial_fin3_eq a b c]
  exact Submodule.subset_span ⟨![a, b, c], h, rfl⟩

private lemma ex24_backward_diag (d : F16) (b : Fin 3 → F16)
    (hb : ∀ i, b i ∈ ex23G i) (hd : d ∈ example20SubfieldF4) (hd0 : d ≠ 0) :
    IsAffinePermutation (fun i ↦ (ex23G i : Set F16)) ex24L (Matrix.diagonal ![1, d, 1]) b := by
  classical
  let Gset : Fin 3 → Set F16 := fun i ↦ (ex23G i : Set F16)
  let A : Matrix (Fin 3) (Fin 3) F16 := Matrix.diagonal ![1, d, 1]
  have hmaps : Set.MapsTo (affineVec A b) (cartesianSet Gset) (cartesianSet Gset) := by
    intro P hP
    rw [mem_cartesianSet_iff] at hP ⊢
    intro i
    fin_cases i <;> dsimp [Gset, A] <;>
      simp only [affineVec_apply, Fin.sum_univ_three, Matrix.diagonal_apply]
    · simpa using (ex23G 0).add_mem (hP 0) (hb 0)
    · have hd_stab : d ∈ stabilizerSubfield (ex23G 1) := by
        rw [ex23G, stabilizerSubfield_example20G]; exact hd
      simpa using (ex23G 1).add_mem (hd_stab (P 1) (hP 1)) (hb 1)
    · simpa using (ex23G 2).add_mem (hP 2) (hb 2)
  have hdet : IsUnit A.det := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; simpa using hd0
  have hinj : Function.Injective (affineVec A b) := ((affineVec_bijective_iff A b).mpr hdet).1
  let φ : ↥(cartesianSet Gset) → ↥(cartesianSet Gset) := fun P ↦ ⟨affineVec A b P.1, hmaps P.2⟩
  have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp fun P Q hPQ ↦
    Subtype.ext (hinj (congrArg Subtype.val hPQ))
  have himg : affineVec A b '' cartesianSet Gset = cartesianSet Gset := by
    refine Set.Subset.antisymm (fun _ ⟨P, hP, hPQ⟩ ↦ hPQ ▸ hmaps hP) fun Q hQ ↦ ?_
    obtain ⟨P, hPQ⟩ := hφ_surj ⟨Q, hQ⟩
    exact ⟨P.1, P.2, congrArg Subtype.val hPQ⟩
  refine isAffinePermutation_of_span ex24L_subset himg fun ν hν ↦ ?_
  rw [cartesianSpanOfExponents_def]
  let S := Submodule.span F16 (cartesianMonomial F16 '' ex24L)
  have m200 : MvPolynomial.X 0 ^ 2 ∈ S := by
    simpa [pow_zero, mul_one] using monomial_mem_ex24_span 2 0 0 (by simp [ex24L])
  have m110 : MvPolynomial.X 0 * MvPolynomial.X 1 ∈ S := by
    simpa [pow_zero, pow_one, mul_one] using monomial_mem_ex24_span 1 1 0 (by simp [ex24L])
  have m100 : MvPolynomial.X 0 ∈ S := by
    simpa [pow_zero, pow_one, mul_one] using monomial_mem_ex24_span 1 0 0 (by simp [ex24L])
  have m010 : MvPolynomial.X 1 ∈ S := by
    simpa [pow_zero, pow_one, one_mul, mul_one] using monomial_mem_ex24_span 0 1 0 (by simp [ex24L])
  have m000 : (1 : MvPolynomial (Fin 3) F16) ∈ S := by
    simpa [pow_zero, mul_one] using monomial_mem_ex24_span 0 0 0 (by simp [ex24L])
  have hAX0 : affinePoly (Matrix.diagonal ![1, d, 1]) b (MvPolynomial.X 0) =
      MvPolynomial.X 0 + MvPolynomial.C (b 0) := by
    rw [affinePoly_X, Fin.sum_univ_three]; simp
  have hAX1 : affinePoly (Matrix.diagonal ![1, d, 1]) b (MvPolynomial.X 1) =
      MvPolynomial.C d * MvPolynomial.X 1 + MvPolynomial.C (b 1) := by
    rw [affinePoly_X, Fin.sum_univ_three]; simp
  simp only [ex24L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hν
  rcases hν with rfl | rfl | rfl | rfl | rfl
  · simp only [cartesianMonomial_fin3_eq, pow_zero, mul_one]
    rw [map_pow, hAX0]
    have hsq : (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C (b 0)) ^ 2 =
        MvPolynomial.X 0 ^ 2 + b 0 ^ 2 • (1 : MvPolynomial (Fin 3) F16) := by
      have h2 := mvPoly_two_eq_zero
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one, map_pow]
      calc (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C (b 0)) ^ 2 =
            MvPolynomial.X (0 : Fin 3) ^ 2 + MvPolynomial.C (b 0) ^ 2 +
              (2 : MvPolynomial (Fin 3) F16) * (MvPolynomial.X 0 * MvPolynomial.C (b 0)) := by ring
        _ = MvPolynomial.X 0 ^ 2 + MvPolynomial.C (b 0) ^ 2 := by rw [h2, zero_mul, add_zero]
    rw [hsq]
    exact Submodule.add_mem _ m200 (Submodule.smul_mem _ _ m000)
  · simp only [cartesianMonomial_fin3_eq, pow_zero, pow_one, mul_one]
    rw [map_mul, hAX0, hAX1]
    rw [show (MvPolynomial.X 0 + MvPolynomial.C (b 0)) *
          (MvPolynomial.C d * MvPolynomial.X 1 + MvPolynomial.C (b 1)) =
        d • (MvPolynomial.X 0 * MvPolynomial.X 1) + b 1 • MvPolynomial.X 0 +
          (b 0 * d) • MvPolynomial.X 1 + (b 0 * b 1) • (1 : MvPolynomial (Fin 3) F16) by
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ m110) (Submodule.smul_mem _ _ m100))
      (Submodule.smul_mem _ _ m010)) (Submodule.smul_mem _ _ m000)
  · simp only [cartesianMonomial_fin3_eq, pow_zero, pow_one, mul_one]
    rw [hAX0, ← mul_one (MvPolynomial.C (b 0)), mvPoly_C_mul_eq_smul]
    exact Submodule.add_mem _ m100 (Submodule.smul_mem _ _ m000)
  · simp only [cartesianMonomial_fin3_eq, pow_zero, pow_one, one_mul, mul_one]
    rw [hAX1, mvPoly_C_mul_eq_smul, ← mul_one (MvPolynomial.C (b 1)), mvPoly_C_mul_eq_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ m010) (Submodule.smul_mem _ _ m000)
  · simp only [cartesianMonomial_fin3_eq, pow_zero, mul_one, map_one]; exact m000

/-- Repaired Example 24: for $\mathcal{A} = G_0 \times G_1 \times G_2$ and $L = \{x_0^2, x_0 x_1,
x_0, x_1, 1\}$, an affine transformation $T(x) = Ax + b$ is an affine permutation of
$L(\mathcal{A})$ if and only if $b \in \mathcal{A}$ and $A = \mathrm{diag}(1, d, 1)$ for some
$d \in \mathbb{F}_4 \setminus \{0\}$. -/
theorem example24_repaired_isAffinePermutation_iff
    (A : Matrix (Fin 3) (Fin 3) F16) (b : Fin 3 → F16) :
    IsAffinePermutation (fun i ↦ (ex23G i : Set F16)) ex24L A b ↔
      (∀ i, b i ∈ ex23G i) ∧ ∃ d ∈ example20SubfieldF4, d ≠ 0 ∧ A = Matrix.diagonal ![1, d, 1] :=
  ⟨ex24_forward_diag A b, fun ⟨hb, d, hd, hd0, hA⟩ ↦ hA ▸ ex24_backward_diag d b hb hd hd0⟩

end MixedSubgroups

end Papers.arxiv_2405_08112
