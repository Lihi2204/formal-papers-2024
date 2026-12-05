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
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Affine Permutations of Decreasing Cartesian Codes on Multiplicative Subgroups

This module formalizes Section IV of Camps-Moreno, López, Sarmiento, and Soprunov
(`arXiv:2405.08112`), characterizing affine transformations preserving products of multiplicative
subgroups and copies of the finite field $\mathbb{F}_q$, together with the resulting affine
permutation families of decreasing monomial Cartesian codes with the Borel property.

## Main declarations

* `Papers.arxiv_2405_08112.multSubgroupSet`, `remark10_mem_iff_pow_eq_one`,
  `remark10_sum_eq_zero`, `remark10_cyclic_subgroup_form`: canonical subset embedding of a
  multiplicative subgroup $G \le \mathbb{F}_q^\times$, its polynomial root characterization
  $x^{|G|} = 1$, vanishing sum for $|G| > 1$, and cyclic generator form $\langle \beta^t \rangle$.
* `Papers.arxiv_2405_08112.lemma11_affine_image_ne`,
  `Papers.arxiv_2405_08112.lemma12_repaired_dot_not_mem`: non-preservation of nontrivial
  multiplicative subgroups under nontrivial translations $a G_1 + b$ ($b \neq 0$) and repaired
  inner-product escape lemma requiring $|G_i| \le |G_j|$ for some nonzero entry $a_j$.
* `Papers.arxiv_2405_08112.prop13_affine_fix_multSubgroups_iff`,
  `Papers.arxiv_2405_08112.torusSet`,
  `Papers.arxiv_2405_08112.cor14_affine_fix_torus_iff`: exact characterization of affine maps
  fixing $\prod_{i=1}^m G_i$ and the algebraic torus $(\mathbb{F}_q^*)^m$.
* `Papers.arxiv_2405_08112.mixedTorusSet`,
  `Papers.arxiv_2405_08112.prop15_affine_fix_mixedTorus_iff`,
  `Papers.arxiv_2405_08112.cor16_repaired_mixedTorus_isAffinePermutation`: affine invariance of
  $\mathbb{F}_q^s \times (\mathbb{F}_q^*)^{m-s}$ and repaired affine permutation criterion.
* `Papers.arxiv_2405_08112.blockGroupIndex`,
  `Papers.arxiv_2405_08112.blockSubgroupCoord`,
  `Papers.arxiv_2405_08112.blockTorusSet`,
  `Papers.arxiv_2405_08112.prop17_affine_fix_blockTorus_iff`,
  `Papers.arxiv_2405_08112.theorem18_repaired_blockTorus_isAffinePermutation`,
  `Papers.arxiv_2405_08112.theorem18_zmod5_witness`: affine invariance of
  $\mathbb{F}_q^{m_0} \times \prod_{k=1}^l G_k^{m_k}$, repaired main theorem, and a concrete
  non-vacuity witness over $\mathbb{F}_5$.

## Source correspondence

* `ISIT.tex` (`arXiv:2405.08112`): Section IV (`ISIT.tex:292-441`),
  Remark `\label{24.01.21}` (`ISIT.tex:297-300`), Lemma `\label{L0}` (`ISIT.tex:302-307`),
  Lemma `\label{LA}` (`ISIT.tex:318-324`), Proposition `\label{Prop:multisub}` (`ISIT.tex:348-359`),
  Corollary 14 (`ISIT.tex:361-365`), Proposition `\label{24.01.24}` (`ISIT.tex:369-375`),
  Corollary `\label{24.01.24-2}` (`ISIT.tex:388-396`), Proposition `\label{24.01.24-1}`
  (`ISIT.tex:402-412`), and Theorem 18 (`ISIT.tex:428-437`).

## Formalization Notes

* Lemma `\label{LA}` (`ISIT.tex:318-324`) omits the cardinality hypothesis $|G_i| \le |G_j|$ for
  some nonzero entry $a_j$; formalized with the sharp condition `ha_card` in
  `lemma12_repaired_dot_not_mem`.
* Corollary `\label{24.01.24-2}` (`ISIT.tex:388-396`) and Theorem 18 (`ISIT.tex:428-437`) omit
  nonsingularity of the upper-left lower triangular block ($A_1$ resp. $A_0$); formalized with
  `IsUnit A₁.det` and `IsUnit A₀.det` in `cor16_repaired_mixedTorus_isAffinePermutation` and
  `theorem18_repaired_blockTorus_isAffinePermutation`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08112

open CodingTheory Finset Submodule TauCeti
open scoped BigOperators Matrix

/-! ### 1. Multiplicative subgroup locus and cyclic characterizations -/

section MultiplicativeSubgroupLocus

/-- The subset of `F` obtained by embedding a subgroup `G : Subgroup Fˣ` via `Units.val`. -/
def multSubgroupSet {F : Type*} [GroupWithZero F] (G : Subgroup Fˣ) : Set F :=
  Units.val '' (G : Set Fˣ)

/-- Definitional image characterization of `multSubgroupSet`. -/
theorem multSubgroupSet_def {F : Type*} [GroupWithZero F] (G : Subgroup Fˣ) :
    multSubgroupSet G = Units.val '' (G : Set Fˣ) := (rfl)

/-- Membership in `multSubgroupSet G` in terms of `Units.mk0`. -/
@[simp]
theorem mem_multSubgroupSet_iff {F : Type*} [GroupWithZero F] {G : Subgroup Fˣ} {x : F} :
    x ∈ multSubgroupSet G ↔ ∃ hx : x ≠ 0, Units.mk0 x hx ∈ G :=
  ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨u.ne_zero, by simpa using hu⟩,
   fun ⟨hx, hu⟩ ↦ ⟨Units.mk0 x hx, hu, rfl⟩⟩

/-- Membership of a coerced unit in `multSubgroupSet G`. -/
theorem coe_mem_multSubgroupSet_iff {F : Type*} [GroupWithZero F] {G : Subgroup Fˣ} {u : Fˣ} :
    (u : F) ∈ multSubgroupSet G ↔ u ∈ G := by simp

/-- The multiplicative identity `1` belongs to `multSubgroupSet G`. -/
theorem one_mem_multSubgroupSet {F : Type*} [GroupWithZero F] (G : Subgroup Fˣ) :
    (1 : F) ∈ multSubgroupSet G := by simp

/-- Zero never belongs to `multSubgroupSet G`. -/
theorem zero_notMem_multSubgroupSet {F : Type*} [GroupWithZero F] (G : Subgroup Fˣ) :
    (0 : F) ∉ multSubgroupSet G := by simp

/-- `multSubgroupSet G` is closed under multiplication. -/
theorem mul_mem_multSubgroupSet {F : Type*} [GroupWithZero F] {G : Subgroup Fˣ} {x y : F}
    (hx : x ∈ multSubgroupSet G) (hy : y ∈ multSubgroupSet G) :
    x * y ∈ multSubgroupSet G := by
  obtain ⟨hx0, hux⟩ := mem_multSubgroupSet_iff.mp hx
  obtain ⟨hy0, huy⟩ := mem_multSubgroupSet_iff.mp hy
  refine mem_multSubgroupSet_iff.mpr ⟨mul_ne_zero hx0 hy0, ?_⟩
  exact (by ext; rfl : Units.mk0 (x * y) (mul_ne_zero hx0 hy0) =
    Units.mk0 x hx0 * Units.mk0 y hy0) ▸ G.mul_mem hux huy

/-- `multSubgroupSet G` is closed under multiplicative inversion. -/
theorem inv_mem_multSubgroupSet {F : Type*} [GroupWithZero F] {G : Subgroup Fˣ} {x : F}
    (hx : x ∈ multSubgroupSet G) :
    x⁻¹ ∈ multSubgroupSet G := by
  obtain ⟨hx0, hux⟩ := mem_multSubgroupSet_iff.mp hx
  refine mem_multSubgroupSet_iff.mpr ⟨inv_ne_zero hx0, ?_⟩
  exact (by ext; simp : Units.mk0 x⁻¹ (inv_ne_zero hx0) = (Units.mk0 x hx0)⁻¹) ▸ G.inv_mem hux

/-- Canonical equivalence between a subgroup `G : Subgroup Fˣ` and `↥(multSubgroupSet G)`. -/
def multSubgroupSetEquiv {F : Type*} [GroupWithZero F] (G : Subgroup Fˣ) :
    G ≃ ↥(multSubgroupSet G) where
  toFun g := ⟨(g.1 : F), coe_mem_multSubgroupSet_iff.mpr g.2⟩
  invFun x := ⟨Units.mk0 x.1 (mem_multSubgroupSet_iff.mp x.2).1,
    (mem_multSubgroupSet_iff.mp x.2).2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Evaluation of `multSubgroupSetEquiv`. -/
@[simp]
theorem multSubgroupSetEquiv_apply {F : Type*} [GroupWithZero F] (G : Subgroup Fˣ) (g : G) :
    (multSubgroupSetEquiv G g : F) = (g.1 : F) := by simp [multSubgroupSetEquiv]

/-- `Fintype` instance on `↥(multSubgroupSet G)` inherited from `Fintype G`. -/
instance instFintypeMultSubgroupSet {F : Type*} [GroupWithZero F] (G : Subgroup Fˣ) [Fintype G] :
    Fintype ↥(multSubgroupSet G) :=
  Fintype.ofEquiv G (multSubgroupSetEquiv G)

/-- `multSubgroupSet G` is finite whenever `G` is finite. -/
theorem finite_multSubgroupSet {F : Type*} [GroupWithZero F] (G : Subgroup Fˣ) [Finite G] :
    (multSubgroupSet G).Finite :=
  Set.Finite.image Units.val (Set.toFinite (G : Set Fˣ))

/-- Cardinality of `multSubgroupSet G` equals `Fintype.card G`. -/
theorem card_multSubgroupSet {F : Type*} [GroupWithZero F] (G : Subgroup Fˣ)
    [Fintype G] [Fintype ↥(multSubgroupSet G)] :
    Fintype.card ↥(multSubgroupSet G) = Fintype.card G :=
  Fintype.card_congr (multSubgroupSetEquiv G).symm

/-- Any subgroup `G` with `1 < Fintype.card G` yields a nontrivial subset `multSubgroupSet G`. -/
theorem nontrivial_multSubgroupSet_of_one_lt_card {F : Type*} [GroupWithZero F]
    {G : Subgroup Fˣ} [Fintype G] (hG : 1 < Fintype.card G) :
    (multSubgroupSet G).Nontrivial := by
  let _ : Fintype ↥(multSubgroupSet G) := instFintypeMultSubgroupSet G
  have : Nontrivial ↥(multSubgroupSet G) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rwa [card_multSubgroupSet])
  obtain ⟨x, hx⟩ := exists_ne (⟨1, one_mem_multSubgroupSet G⟩ : ↥(multSubgroupSet G))
  exact (Set.nontrivial_iff_exists_ne (one_mem_multSubgroupSet G)).mpr
    ⟨x.1, x.2, fun h ↦ hx (Subtype.ext h)⟩

/-- Over a field, a finite subgroup `G ≤ Fˣ` of size `s` consists exactly of the roots of
`X ^ s - 1`. -/
theorem remark10_mem_iff_pow_eq_one {F : Type*} [Field F] (G : Subgroup Fˣ) [Fintype G] (x : F) :
    x ∈ multSubgroupSet G ↔ x ^ Fintype.card G = 1 := by
  classical
  constructor
  · intro hx
    obtain ⟨hx0, hu⟩ := mem_multSubgroupSet_iff.mp hx
    simpa only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, Units.val_mk0,
      OneMemClass.coe_one, Units.val_one] using
      congrArg (fun g : G ↦ ((g : Fˣ) : F)) (pow_card_eq_one (x := (⟨Units.mk0 x hx0, hu⟩ : G)))
  · intro hxpow; by_contra hnot
    let s : ℕ := Fintype.card G
    let p : Polynomial F := Polynomial.X ^ s - 1
    have hp_ne : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero Fintype.card_pos (1 : F)
    let S : Finset F := Finset.univ.image (fun g : G ↦ (g.1 : F))
    have hS_card : S.card = s := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (Units.val_injective h),
        Finset.card_univ]
    have hx_not_S : x ∉ S := fun hxS ↦ by
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hxS
      exact hnot (coe_mem_multSubgroupSet_iff.mpr g.2)
    have hsub : insert x S ⊆ p.roots.toFinset := fun y hy ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
      simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, sub_eq_zero]
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hxpow
      · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hyS
        simpa only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one,
          Units.val_one] using congrArg (fun z : G ↦ ((z : Fˣ) : F)) (pow_card_eq_one (x := g))
    have hle := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
    have hdeg : p.natDegree = s := by
      simpa [p] using Polynomial.natDegree_X_pow_sub_C (n := s) (a := (1 : F))
    rw [Finset.card_insert_of_notMem hx_not_S, hS_card, hdeg] at hle; omega

/-- The sum of the elements of any finite nontrivial multiplicative subgroup `G ≤ Fˣ` is zero. -/
theorem remark10_sum_eq_zero {F : Type*} [Field F] {G : Subgroup Fˣ} [Fintype G]
    (hG : 1 < Fintype.card G) :
    ∑ g : G, (g.1 : F) = 0 := by
  have hne : G ≠ ⊥ := by intro hbot; subst hbot; simp at hG
  exact FiniteField.sum_subgroup_units_eq_zero hne

/-- Any subgroup of `Fˣ` over a finite field has the cyclic generator form
`Subgroup.zpowers (β ^ t)` for a generator `β` of `Fˣ` and `t ∣ Fintype.card F - 1`. -/
theorem remark10_cyclic_subgroup_form {F : Type*} [Field F] [Fintype F] (G : Subgroup Fˣ) :
    ∃ (β : Fˣ) (t : ℕ), Subgroup.zpowers β = ⊤ ∧ t ∣ (Fintype.card F - 1) ∧
      G = Subgroup.zpowers (β ^ t) := by
  obtain ⟨β, hβ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have htop : Subgroup.zpowers β = ⊤ := (Subgroup.eq_top_iff' (Subgroup.zpowers β)).mpr hβ
  obtain ⟨k, hk⟩ := (Subgroup.le_zpowers_iff β G).mp (htop ▸ le_top)
  let t : ℕ := Nat.gcd k (Fintype.card F - 1)
  have hord : orderOf β = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top htop, Nat.card_units, Nat.card_eq_fintype_card]
  refine ⟨β, t, htop, Nat.gcd_dvd_right k (Fintype.card F - 1), hk ▸ le_antisymm ?_ ?_⟩ <;>
    · rw [← zpow_natCast β k, ← zpow_natCast β t, Subgroup.zpowers_le_zpowers_iff, hord]; simp [t]

end MultiplicativeSubgroupLocus

/-! ### 2. Affine images of subgroups and inner-product escape -/

section AffineImagesAndDotProducts

/-- An affine map `x ↦ a * x + b` with `b ≠ 0` cannot map a finite nontrivial multiplicative
subgroup `G₁` onto a finite nontrivial multiplicative subgroup `G₂`. -/
theorem lemma11_affine_image_ne {F : Type*} [Field F]
    {G₁ G₂ : Subgroup Fˣ} [Fintype G₁] [Fintype G₂]
    (hG₁ : 1 < Fintype.card G₁) (hG₂ : 1 < Fintype.card G₂)
    (a b : F) (hb : b ≠ 0) :
    (fun x ↦ a * x + b) '' multSubgroupSet G₁ ≠ multSubgroupSet G₂ := by
  classical
  intro himg
  rcases eq_or_ne a 0 with rfl | ha
  · have hsub : multSubgroupSet G₂ = {b} := by
      rw [← himg]; ext y
      simp only [Set.mem_image, zero_mul, zero_add, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨1, one_mem_multSubgroupSet G₁, h.symm⟩⟩
    exact Set.not_nontrivial_singleton (hsub ▸ nontrivial_multSubgroupSet_of_one_lt_card hG₂)
  · have hinj : Function.Injective (fun x : F ↦ a * x + b) := fun _ _ hxy ↦
      mul_left_cancel₀ ha (add_right_cancel hxy)
    let _ : Fintype ↥(multSubgroupSet G₂) := instFintypeMultSubgroupSet G₂
    have hS₂ : (multSubgroupSet G₂).toFinset = Finset.univ.image (fun g : G₂ ↦ (g.1 : F)) := by
      ext y; rw [Set.mem_toFinset, Finset.mem_image]
      exact ⟨fun hy ↦ let ⟨hy0, huy⟩ := mem_multSubgroupSet_iff.mp hy
        ⟨⟨Units.mk0 y hy0, huy⟩, Finset.mem_univ _, rfl⟩,
        fun ⟨g, _, h⟩ ↦ h ▸ coe_mem_multSubgroupSet_iff.mpr g.2⟩
    have hS₁ : (multSubgroupSet G₂).toFinset =
        Finset.univ.image (fun g : G₁ ↦ a * (g.1 : F) + b) := by
      ext y; rw [Set.mem_toFinset, ← himg, Set.mem_image, Finset.mem_image]
      exact ⟨fun ⟨x, hx, h⟩ ↦ let ⟨hx0, hux⟩ := mem_multSubgroupSet_iff.mp hx
        ⟨⟨Units.mk0 x hx0, hux⟩, Finset.mem_univ _, h⟩,
        fun ⟨g, _, h⟩ ↦ ⟨(g.1 : F), coe_mem_multSubgroupSet_iff.mpr g.2, h⟩⟩
    have hsum₂ : ∑ y ∈ (multSubgroupSet G₂).toFinset, y = 0 := by
      rw [hS₂, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext (Units.val_injective h))]
      exact remark10_sum_eq_zero hG₂
    have hsum₁ : ∑ y ∈ (multSubgroupSet G₂).toFinset, y = (Fintype.card G₁ : F) * b := by
      rw [hS₁, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext (Units.val_injective (hinj h)))]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, remark10_sum_eq_zero hG₁, mul_zero, zero_add]
    exact absurd (hsum₁.symm.trans hsum₂)
      (mul_ne_zero (FiniteField.card_cast_subgroup_card_ne_zero G₁) hb)

/-- Repaired inner-product escape lemma: for finite nontrivial subgroups `(G k)` of `Fˣ`, if `a`
has weight at least two and some nonzero coordinate `a j` satisfies
`Fintype.card (G i) ≤ Fintype.card (G j)`, then there is `g ∈ ∏ k, G k` with
`a ⬝ᵥ g + b ∉ G i`. -/
theorem lemma12_repaired_dot_not_mem {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (G : Fin m → Subgroup Fˣ) [∀ k, Fintype (G k)]
    (hG : ∀ k, 1 < Fintype.card (G k)) (i : Fin m) (a : Fin m → F)
    (ha_wt : 2 ≤ #{k : Fin m | a k ≠ 0})
    (ha_card : ∃ j : Fin m, a j ≠ 0 ∧ Fintype.card (G i) ≤ Fintype.card (G j)) (b : F) :
    ∃ g ∈ cartesianSet (fun k ↦ multSubgroupSet (G k)),
      (∑ k, a k * g k) + b ∉ multSubgroupSet (G i) := by
  classical
  obtain ⟨j₁, haj₁, hj₁_card⟩ := ha_card
  have hj₁_mem : j₁ ∈ Finset.univ.filter (fun k : Fin m ↦ a k ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, haj₁⟩
  have herase_pos : 0 < ((Finset.univ.filter (fun k : Fin m ↦ a k ≠ 0)).erase j₁).card := by
    rw [Finset.card_erase_of_mem hj₁_mem]; omega
  obtain ⟨j₂, hj₂_mem⟩ := Finset.card_pos.mp herase_pos
  have hj₂_ne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_mem).1
  have haj₂ : a j₂ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj₂_mem).2).2
  let S : F := (∑ k ∈ Finset.univ.erase j₁, a k * 1) + b
  have hex_rest : ∃ g_rest : Fin m → F, (∀ k, g_rest k ∈ multSubgroupSet (G k)) ∧
      (∑ k ∈ Finset.univ.erase j₁, a k * g_rest k) + b ≠ 0 := by
    by_cases hS : S = 0
    · obtain ⟨u, huG, v, hvG, huv⟩ := nontrivial_multSubgroupSet_of_one_lt_card (hG j₂)
      obtain ⟨z, hzG, hz1⟩ : ∃ z ∈ multSubgroupSet (G j₂), z ≠ 1 := by
        by_cases hu1 : u = 1
        · subst hu1; exact ⟨v, hvG, huv.symm⟩
        · exact ⟨u, huG, hu1⟩
      refine ⟨Function.update (fun _ ↦ 1) j₂ z, fun k ↦ ?_, ?_⟩
      · by_cases hkj : k = j₂ <;> simp [hkj, hzG]
      · have hj₂_erase : j₂ ∈ Finset.univ.erase j₁ :=
          Finset.mem_erase.mpr ⟨hj₂_ne, Finset.mem_univ j₂⟩
        have hsum_eq :
            (∑ k ∈ Finset.univ.erase j₁, a k * Function.update (fun _ ↦ (1 : F)) j₂ z k) + b =
              S + a j₂ * (z - 1) := by
          rw [← Finset.add_sum_erase _ _ hj₂_erase, Function.update_self]
          have hrest : ∑ k ∈ (Finset.univ.erase j₁).erase j₂,
                a k * Function.update (fun _ ↦ (1 : F)) j₂ z k =
              ∑ k ∈ (Finset.univ.erase j₁).erase j₂, a k * 1 :=
            Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
          have hS_split : S = a j₂ * 1 + ∑ k ∈ (Finset.univ.erase j₁).erase j₂, a k * 1 + b := by
            dsimp only [S]; rw [← Finset.add_sum_erase _ _ hj₂_erase, add_assoc]
          rw [hrest, hS_split]; ring
        rw [hsum_eq, hS, zero_add]; exact mul_ne_zero haj₂ (sub_ne_zero.mpr hz1)
    · exact ⟨fun _ ↦ 1, fun k ↦ one_mem_multSubgroupSet (G k), hS⟩
  obtain ⟨g_rest, hg_rest, hd⟩ := hex_rest
  let d : F := (∑ k ∈ Finset.univ.erase j₁, a k * g_rest k) + b
  have hne_img := lemma11_affine_image_ne (hG j₁) (hG i) (a j₁) d hd
  have hnot_sub : ¬ ((fun x ↦ a j₁ * x + d) '' multSubgroupSet (G j₁) ⊆
      multSubgroupSet (G i)) := by
    intro hsub
    have hinj : Function.Injective (fun x : F ↦ a j₁ * x + d) := fun _ _ hxy ↦
      mul_left_cancel₀ haj₁ (add_right_cancel hxy)
    let _ : Fintype ↥(multSubgroupSet (G j₁)) := instFintypeMultSubgroupSet (G j₁)
    let _ : Fintype ↥(multSubgroupSet (G i)) := instFintypeMultSubgroupSet (G i)
    let _ : Fintype ↥((fun x ↦ a j₁ * x + d) '' multSubgroupSet (G j₁)) :=
      ((finite_multSubgroupSet (G j₁)).image _).fintype
    have hcard_le : (multSubgroupSet (G i)).toFinset.card ≤
        ((fun x ↦ a j₁ * x + d) '' multSubgroupSet (G j₁)).toFinset.card := by
      rw [Set.toFinset_card, Set.toFinset_card, card_multSubgroupSet (G i),
        Fintype.card_congr
          (Equiv.Set.image (fun x : F ↦ a j₁ * x + d) (multSubgroupSet (G j₁)) hinj).symm,
        card_multSubgroupSet (G j₁)]
      exact hj₁_card
    have heq := Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hsub) hcard_le
    exact hne_img (by
      rw [← Set.coe_toFinset ((fun x ↦ a j₁ * x + d) '' multSubgroupSet (G j₁)),
        ← Set.coe_toFinset (multSubgroupSet (G i)), heq])
  obtain ⟨y, ⟨x, hx, rfl⟩, hy_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨Function.update g_rest j₁ x, mem_cartesianSet_iff.mpr fun k ↦ ?_, ?_⟩
  · by_cases hkj : k = j₁ <;> simp [hkj, hx, hg_rest]
  · have hsum_split : (∑ k : Fin m, a k * Function.update g_rest j₁ x k) + b = a j₁ * x + d := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), Function.update_self]
      rw [Finset.sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]]
      dsimp only [d]; ring
    rwa [hsum_split]

end AffineImagesAndDotProducts

/-! ### 3. Affine invariance on products of subgroups and the algebraic torus -/

section SubgroupCartesianInvariance

private lemma permMatrix_mul_diagonal_apply {F : Type*} [CommRing F] {m : ℕ} [DecidableEq (Fin m)]
    (σ : Equiv.Perm (Fin m)) (d : Fin m → F) (i j : Fin m) :
    (σ.permMatrix F * Matrix.diagonal d) i j = if σ i = j then d (σ i) else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq,
    Matrix.diagonal_apply]

private lemma permMatrix_mul_diagonal_mulVec {F : Type*} [CommRing F] {m : ℕ}
    [DecidableEq (Fin m)] (σ : Equiv.Perm (Fin m)) (d v : Fin m → F) (i : Fin m) :
    ((σ.permMatrix F * Matrix.diagonal d) *ᵥ v) i = d (σ i) * v (σ i) := by
  rw [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]; simp [Matrix.mulVec_diagonal]

private lemma inj_mulVec_of_isUnit_det {F : Type*} [Field F] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (hdet : IsUnit A.det) :
    Function.Injective A.mulVec := fun _ _ hxy ↦
  ((affineVec_bijective_iff A 0).mpr hdet).1 (by simp [affineVec_def, hxy])

private lemma inj_vecMul_of_isUnit_det {F : Type*} [Field F] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (hdet : IsUnit A.det) :
    Function.Injective A.vecMul := by
  have hinjT := inj_mulVec_of_isUnit_det (by rwa [Matrix.det_transpose] : IsUnit Aᵀ.det)
  exact fun _ _ hxy ↦ hinjT (by rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose])

private lemma eq_of_unique_nonzero_col {F : Type*} [Field F] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) F} (hdet : IsUnit A.det) {i₁ i₂ j : Fin m}
    (hj₁ : ∀ k, A i₁ k ≠ 0 ↔ k = j) (hj₂ : ∀ k, A i₂ k ≠ 0 ↔ k = j) :
    i₁ = i₂ := by
  classical
  by_contra hne
  let v : Fin m → F := A i₂ j • Pi.single i₁ 1 - A i₁ j • Pi.single i₂ 1
  have hv_zero : v ᵥ* A = 0 := by
    ext k; dsimp only [v]
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, Pi.sub_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.zero_apply]
    have hmul : ∀ r : Fin m, (Pi.single r (1 : F) ᵥ* A) k = A r k := fun r ↦ by
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [hmul i₁, hmul i₂]
    by_cases hkj : k = j
    · subst hkj; ring
    · rw [not_not.mp ((hj₁ k).not.mpr hkj), not_not.mp ((hj₂ k).not.mpr hkj)]; ring
  have hv0 : v = 0 :=
    inj_vecMul_of_isUnit_det hdet (show v ᵥ* A = 0 ᵥ* A by rw [hv_zero, Matrix.zero_vecMul])
  have hvi₁ := congrFun hv0 i₁
  simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne hne, mul_one, mul_zero, sub_zero, Pi.zero_apply] at hvi₁
  exact (hj₂ j).mpr rfl hvi₁

private lemma prop13_induction_step {F : Type*} [Field F] {m : ℕ}
    (G : Fin m → Subgroup Fˣ) [∀ i, Fintype (G i)] (hG : ∀ i, 1 < Fintype.card (G i))
    {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F} (hdet : IsUnit A.det)
    (himg : affineVec A b '' cartesianSet (fun i ↦ multSubgroupSet (G i)) =
      cartesianSet (fun i ↦ multSubgroupSet (G i))) :
    ∀ s : ℕ, ∀ i : Fin m, Fintype.card (G i) < s →
      ∃ j : Fin m, (∀ k, A i k ≠ 0 ↔ k = j) ∧ b i = 0 ∧ G j = G i ∧
        A i j ∈ multSubgroupSet (G i) := by
  classical
  intro s
  induction s with
  | zero => intro i hi; omega
  | succ s ih =>
    intro i his
    by_cases hlt : Fintype.card (G i) < s
    · exact ih i hlt
    have his_eq : Fintype.card (G i) = s := by omega
    have hex_ge : ∃ j : Fin m, A i j ≠ 0 ∧ Fintype.card (G i) ≤ Fintype.card (G j) := by
      by_contra hno; push Not at hno
      let J : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ A i j ≠ 0)
      have hJ_lt : ∀ j ∈ J, Fintype.card (G j) < s := fun j hj ↦
        his_eq ▸ hno j (Finset.mem_filter.mp hj).2
      let subType := {k : Fin m // Fintype.card (G k) < s}
      have hmap : ∀ r : subType, ∃ j : subType, ∀ k, A r.1 k ≠ 0 ↔ k = j.1 := fun r ↦ by
        obtain ⟨j, hj_uniq, _, hjG, _⟩ := ih r.1 r.2
        have hj_card : Fintype.card (G j) < s := by
          have : Fintype.card (G j) = Fintype.card (G r.1) := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hjG]
          omega
        exact ⟨⟨j, hj_card⟩, hj_uniq⟩
      choose φ hφ using hmap
      have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp fun r₁ r₂ hrr ↦
        Subtype.ext (eq_of_unique_nonzero_col hdet
          (fun k ↦ (hφ r₁ k).trans (by rw [congrArg Subtype.val hrr])) (hφ r₂))
      have hpre : ∀ j ∈ J, ∃ r : Fin m, Fintype.card (G r) < s ∧
          (∀ k, A r k ≠ 0 ↔ k = j) := fun j hj ↦ by
        obtain ⟨r, hr⟩ := hφ_surj ⟨j, hJ_lt j hj⟩
        exact ⟨r.1, r.2, fun k ↦ by simpa [hr] using hφ r k⟩
      choose row_of hrow_lt hrow_uniq using hpre
      let c : Fin m → F := Pi.single i 1 -
        ∑ j ∈ J.attach, (A i j.1 / A (row_of j.1 j.2) j.1) • Pi.single (row_of j.1 j.2) 1
      have hc_zero : c ᵥ* A = 0 := by
        ext k; dsimp only [c]
        rw [Matrix.sub_vecMul, Matrix.sum_vecMul, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply]
        have hmul : ∀ r : Fin m, (Pi.single r (1 : F) ᵥ* A) k = A r k := fun r ↦ by
          simp [Matrix.vecMul, dotProduct, Pi.single_apply]
        rw [hmul i, Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, hmul]]
        by_cases hkJ : k ∈ J
        · rw [Finset.sum_eq_single ⟨k, hkJ⟩ (fun j _ hjk ↦ by
            rw [not_not.mp ((hrow_uniq j.1 j.2 k).not.mpr fun h ↦ hjk (Subtype.ext h.symm)),
              mul_zero]) (fun hm ↦ (hm (Finset.mem_attach J ⟨k, hkJ⟩)).elim),
            div_mul_cancel₀ _ ((hrow_uniq k hkJ k).mpr rfl), sub_self]
        · have hAik : A i k = 0 := by
            by_contra hne; exact hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          have hsum0 : ∑ j ∈ J.attach, (A i j.1 / A (row_of j.1 j.2) j.1) *
              A (row_of j.1 j.2) k = 0 := Finset.sum_eq_zero fun j _ ↦ by
            rw [not_not.mp ((hrow_uniq j.1 j.2 k).not.mpr fun h ↦ hkJ (h ▸ j.2)), mul_zero]
          rw [hAik, hsum0, sub_zero]
      have hci := congrFun (inj_vecMul_of_isUnit_det hdet
        (show c ᵥ* A = 0 ᵥ* A by rw [hc_zero, Matrix.zero_vecMul])) i
      simp only [c, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.zero_apply] at hci
      have hsum0 : ∑ j ∈ J.attach, (A i j.1 / A (row_of j.1 j.2) j.1) *
          (Pi.single (row_of j.1 j.2) (1 : F) : Fin m → F) i = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hne : i ≠ row_of j.1 j.2 := fun h ↦ by
            have := hrow_lt j.1 j.2; rw [← h, his_eq] at this; omega
          rw [Pi.single_eq_of_ne hne, mul_zero]
      rw [hsum0, sub_zero] at hci; exact one_ne_zero hci
    obtain ⟨j, hAij_ne, hj_card⟩ := hex_ge
    have hwt_le : #{k : Fin m | A i k ≠ 0} ≤ 1 := by
      by_contra hgt
      obtain ⟨g, hg_mem, hg_not⟩ := lemma12_repaired_dot_not_mem G hG i (fun k ↦ A i k)
        (by omega) ⟨j, hAij_ne, hj_card⟩ (b i)
      have hi_mem := mem_cartesianSet_iff.mp (himg ▸ Set.mem_image_of_mem _ hg_mem) i
      rw [affineVec_apply] at hi_mem; exact hg_not hi_mem
    have huniq : ∀ k, A i k ≠ 0 ↔ k = j := fun k ↦ ⟨fun hAk ↦ by
      by_contra hkj
      have hsub : ({k, j} : Finset (Fin m)) ⊆ Finset.univ.filter (fun r ↦ A i r ≠ 0) :=
        fun r hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl <;> simp [hAk, hAij_ne]
      have := Finset.card_le_card hsub; rw [Finset.card_pair hkj] at this; omega,
      fun h ↦ h ▸ hAij_ne⟩
    have himg_row : (fun x ↦ A i j * x + b i) '' multSubgroupSet (G j) =
        multSubgroupSet (G i) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        let g : Fin m → F := Function.update (fun _ ↦ 1) j x
        have hg_mem : g ∈ cartesianSet (fun k ↦ multSubgroupSet (G k)) :=
          mem_cartesianSet_iff.mpr fun k ↦ by by_cases hkj : k = j <;> simp [g, hkj, hx]
        have hi_mem := mem_cartesianSet_iff.mp (himg ▸ Set.mem_image_of_mem _ hg_mem) i
        have hval : affineVec A b g i = A i j * x + b i := by
          rw [affineVec_apply, Finset.sum_eq_single j]
          · simp [g]
          · intro k _ hkj; simp [not_not.mp ((huniq k).not.mpr hkj)]
          · intro hm; exact (hm (Finset.mem_univ j)).elim
        dsimp only; rwa [← hval]
      · intro hy
        have hmem : Function.update (fun _ ↦ (1 : F)) i y ∈
            cartesianSet (fun k ↦ multSubgroupSet (G k)) :=
          mem_cartesianSet_iff.mpr fun k ↦ by by_cases hki : k = i <;> simp [hki, hy]
        rw [← himg] at hmem; obtain ⟨g, hg_mem, hg_eq⟩ := hmem
        refine ⟨g j, mem_cartesianSet_iff.mp hg_mem j, ?_⟩; dsimp only
        rw [← (by simpa using congrFun hg_eq i : affineVec A b g i = y), affineVec_apply,
          Finset.sum_eq_single j (fun k _ hkj ↦ by simp [not_not.mp ((huniq k).not.mpr hkj)])
            (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
    have hbi : b i = 0 := by
      by_contra hbne
      exact lemma11_affine_image_ne (hG j) (hG i) (A i j) (b i) hbne himg_row
    have hAij_mem : A i j ∈ multSubgroupSet (G i) :=
      himg_row ▸ ⟨1, one_mem_multSubgroupSet (G j), by simp [hbi]⟩
    have hG_eq : G j = G i := by
      obtain ⟨hA0, hu⟩ := mem_multSubgroupSet_iff.mp hAij_mem
      let u : Fˣ := Units.mk0 (A i j) hA0
      have hu_Gi : u ∈ G i := hu
      have hu_Gj : u ∈ G j := by
        obtain ⟨x, hx, hx1⟩ := himg_row.symm ▸ one_mem_multSubgroupSet (G i)
        obtain ⟨hx0, hux⟩ := mem_multSubgroupSet_iff.mp hx
        have hinv : u⁻¹ = Units.mk0 x hx0 :=
          mul_left_cancel (a := u) (by ext; simpa [u, hbi] using hx1.symm)
        simpa using (G j).inv_mem (hinv ▸ hux : u⁻¹ ∈ G j)
      refine le_antisymm (fun g hg ↦ ?_) (fun h hh ↦ ?_)
      · have hmul : (u * g : F) ∈ multSubgroupSet (G i) :=
          himg_row ▸ ⟨(g : F), coe_mem_multSubgroupSet_iff.mpr hg, by simp [u, hbi]⟩
        rw [← Units.val_mul, coe_mem_multSubgroupSet_iff] at hmul
        simpa using (G i).mul_mem ((G i).inv_mem hu_Gi) hmul
      · obtain ⟨x, hx, hxh⟩ := himg_row.symm ▸ coe_mem_multSubgroupSet_iff.mpr hh
        obtain ⟨hx0, hv⟩ := mem_multSubgroupSet_iff.mp hx
        exact (by ext; simpa [u, hbi] using hxh.symm : h = u * Units.mk0 x hx0) ▸
          (G j).mul_mem hu_Gj hv
    exact ⟨j, huniq, hbi, hG_eq, hAij_mem⟩

/-- An affine map `T(x) = A x + b` fixes `∏ i, G i` (where each `G i ≤ Fˣ` is finite and
nontrivial) if and only if `b = 0` and `A = σ.permMatrix F * Matrix.diagonal d` with
`G (σ i) = G i` and `d i ∈ G i` for all `i`. -/
theorem prop13_affine_fix_multSubgroups_iff {F : Type*} [Field F] {m : ℕ}
    (G : Fin m → Subgroup Fˣ) [∀ i, Fintype (G i)]
    (hG : ∀ i, 1 < Fintype.card (G i))
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    affineVec A b '' cartesianSet (fun i ↦ multSubgroupSet (G i)) =
        cartesianSet (fun i ↦ multSubgroupSet (G i)) ↔
      b = 0 ∧ ∃ (σ : Equiv.Perm (Fin m)) (d : Fin m → F),
        (∀ i, G (σ i) = G i) ∧ (∀ i, d i ∈ multSubgroupSet (G i)) ∧
          A = σ.permMatrix F * Matrix.diagonal d := by
  classical
  constructor
  · intro himg
    have hdet : IsUnit A.det := isUnit_det_of_image_cartesianSet_eq
      (fun i ↦ multSubgroupSet (G i))
      (fun i ↦ nontrivial_multSubgroupSet_of_one_lt_card (hG i)) himg
    let sSup : ℕ := 1 + Finset.sup Finset.univ (fun i : Fin m ↦ Fintype.card (G i))
    have hstep : ∀ i : Fin m, ∃ j : Fin m, (∀ k, A i k ≠ 0 ↔ k = j) ∧ b i = 0 ∧
        G j = G i ∧ A i j ∈ multSubgroupSet (G i) := fun i ↦ by
      have hle := Finset.le_sup (f := fun k : Fin m ↦ Fintype.card (G k)) (Finset.mem_univ i)
      exact prop13_induction_step G hG hdet himg sSup i (by omega)
    choose σ_fun hσ_uniq hbi hσG hA_mem using hstep
    have hσ_inj : Function.Injective σ_fun := fun i₁ i₂ h ↦
      eq_of_unique_nonzero_col hdet (hσ_uniq i₁) (by simpa [h] using hσ_uniq i₂)
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
    let d : Fin m → F := fun k ↦ A (σ.symm k) k
    refine ⟨funext hbi, σ, d, hσG, fun k ↦ ?_, ?_⟩
    · have hk : σ_fun (σ.symm k) = k := σ.apply_symm_apply k
      have hGeq : G k = G (σ.symm k) := by simpa [hk] using hσG (σ.symm k)
      rw [hGeq]; dsimp only [d]; simpa [hk] using hA_mem (σ.symm k)
    · ext i j
      rw [permMatrix_mul_diagonal_apply]
      by_cases hij : σ i = j
      · subst hij; simp [d]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        exact not_not.mp ((hσ_uniq i j).not.mpr fun h ↦ hij h.symm)
  · rintro ⟨rfl, σ, d, hσG, hd_mem, rfl⟩
    ext Q; constructor
    · rintro ⟨P, hP, rfl⟩
      rw [mem_cartesianSet_iff] at hP ⊢; intro i
      rw [affineVec_def, Pi.add_apply, Pi.zero_apply, add_zero, permMatrix_mul_diagonal_mulVec]
      exact mul_mem_multSubgroupSet (hσG i ▸ hd_mem (σ i)) (hσG i ▸ hP (σ i))
    · intro hQ
      rw [mem_cartesianSet_iff] at hQ
      let P : Fin m → F := fun k ↦ (d k)⁻¹ * Q (σ.symm k)
      have hP : P ∈ cartesianSet (fun i ↦ multSubgroupSet (G i)) :=
        mem_cartesianSet_iff.mpr fun k ↦ by
          have heq : G (σ.symm k) = G k := by
            simpa [σ.apply_symm_apply k] using (hσG (σ.symm k)).symm
          exact mul_mem_multSubgroupSet (inv_mem_multSubgroupSet (hd_mem k))
            (heq ▸ hQ (σ.symm k))
      refine ⟨P, hP, ?_⟩
      ext i
      rw [affineVec_def, Pi.add_apply, Pi.zero_apply, add_zero, permMatrix_mul_diagonal_mulVec]
      have hd_ne : d (σ i) ≠ 0 := (mem_multSubgroupSet_iff.mp (hd_mem (σ i))).1
      simp [P, mul_inv_cancel_left₀ hd_ne]

/-- The $m$-dimensional algebraic torus $(\mathbb{F}_q^*)^m$ represented as a Cartesian family. -/
def torusSet (F : Type*) [Field F] (m : ℕ) : Fin m → Set F :=
  fun _ ↦ multSubgroupSet (⊤ : Subgroup Fˣ)

/-- Definitional formula for `torusSet`. -/
theorem torusSet_def (F : Type*) [Field F] (m : ℕ) :
    torusSet F m = fun _ ↦ multSubgroupSet (⊤ : Subgroup Fˣ) := (rfl)

/-- Coordinate evaluation of `torusSet`. -/
@[simp]
theorem torusSet_apply (F : Type*) [Field F] (m : ℕ) (i : Fin m) :
    torusSet F m i = multSubgroupSet (⊤ : Subgroup Fˣ) := (rfl)

/-- Membership in `torusSet F m i` is equivalent to being nonzero. -/
theorem mem_torusSet_iff {F : Type*} [Field F] {m : ℕ} {i : Fin m} {x : F} :
    x ∈ torusSet F m i ↔ x ≠ 0 := by simp

/-- When `3 ≤ Fintype.card F`, an affine map `T(x) = A x + b` preserves the algebraic torus
`(Fˣ)^m` if and only if `b = 0` and `A = σ.permMatrix F * Matrix.diagonal d` with `d i ≠ 0` for
all `i`. -/
theorem cor14_affine_fix_torus_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    affineVec A b '' cartesianSet (torusSet F m) = cartesianSet (torusSet F m) ↔
      b = 0 ∧ ∃ (σ : Equiv.Perm (Fin m)) (d : Fin m → F),
        (∀ i, d i ≠ 0) ∧ A = σ.permMatrix F * Matrix.diagonal d := by
  classical
  have hcard : 1 < Fintype.card (⊤ : Subgroup Fˣ) := by
    rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card]
    omega
  simpa [torusSet_def] using
    prop13_affine_fix_multSubgroups_iff (F := F) (fun _ : Fin m ↦ (⊤ : Subgroup Fˣ))
      (fun _ ↦ hcard) A b

end SubgroupCartesianInvariance

/-! ### 4. Shared block-Cartesian invariance lemma and mixed affine-torus codes -/

section BlockCartesianHelper

private def blockPair {α : Type*} {m₀ n : ℕ} (u : Fin m₀ → α) (v : Fin n → α) :
    Fin (m₀ + n) → α :=
  fun idx ↦ match finSumFinEquiv.symm idx with | Sum.inl i => u i | Sum.inr r => v r

@[simp]
private lemma blockPair_castAdd {α : Type*} {m₀ n : ℕ} (u : Fin m₀ → α) (v : Fin n → α)
    (i : Fin m₀) : blockPair u v (Fin.castAdd n i) = u i := by simp [blockPair]

@[simp]
private lemma blockPair_natAdd {α : Type*} {m₀ n : ℕ} (u : Fin m₀ → α) (v : Fin n → α)
    (r : Fin n) : blockPair u v (Fin.natAdd m₀ r) = v r := by simp [blockPair]

@[elab_as_elim]
private lemma fin_add_cases {m₀ n : ℕ} {P : Fin (m₀ + n) → Prop} (idx : Fin (m₀ + n))
    (h1 : ∀ i : Fin m₀, P (Fin.castAdd n i)) (h2 : ∀ r : Fin n, P (Fin.natAdd m₀ r)) :
    P idx := by
  rcases h : finSumFinEquiv.symm idx with i | r
  · rw [(by simpa using finSumFinEquiv.symm_apply_eq.mp h : idx = Fin.castAdd n i)]; exact h1 i
  · rw [(by simpa using finSumFinEquiv.symm_apply_eq.mp h : idx = Fin.natAdd m₀ r)]; exact h2 r

private lemma blockPair_mem_cartesianSet {F : Type*} [GroupWithZero F] {m₀ n : ℕ}
    {S : Fin n → Subgroup Fˣ} (u : Fin m₀ → F) {v : Fin n → F}
    (hv : ∀ r, v r ∈ multSubgroupSet (S r)) :
    blockPair u v ∈
      cartesianSet (blockPair (fun _ : Fin m₀ ↦ (Set.univ : Set F))
        (fun r ↦ multSubgroupSet (S r))) :=
  mem_cartesianSet_iff.mpr fun idx ↦
    fin_add_cases idx (fun _ ↦ by simp) (fun r ↦ by simp [hv r])

private lemma block_multSubgroup_affine_fix_iff {F : Type*} [Field F]
    (m₀ : ℕ) {n : ℕ} (S : Fin n → Subgroup Fˣ) [∀ r, Fintype (S r)]
    (hS : ∀ r, 1 < Fintype.card (S r))
    (A : Matrix (Fin (m₀ + n)) (Fin (m₀ + n)) F) (b : Fin (m₀ + n) → F) :
    affineVec A b '' cartesianSet
        (blockPair (fun _ : Fin m₀ ↦ (Set.univ : Set F)) (fun r ↦ multSubgroupSet (S r))) =
      cartesianSet
        (blockPair (fun _ : Fin m₀ ↦ (Set.univ : Set F)) (fun r ↦ multSubgroupSet (S r))) ↔
      (∀ r : Fin n, b (Fin.natAdd m₀ r) = 0) ∧
      (∀ (r : Fin n) (j : Fin m₀), A (Fin.natAdd m₀ r) (Fin.castAdd n j) = 0) ∧
      (∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → F),
        (∀ r, S (σ r) = S r) ∧ (∀ r, d r ∈ multSubgroupSet (S r)) ∧
        (Matrix.of fun r₁ r₂ : Fin n ↦ A (Fin.natAdd m₀ r₁) (Fin.natAdd m₀ r₂)) =
          σ.permMatrix F * Matrix.diagonal d) ∧
      IsUnit (Matrix.of fun i j : Fin m₀ ↦ A (Fin.castAdd n i) (Fin.castAdd n j)).det := by
  classical
  let M : Fin (m₀ + n) → Set F :=
    blockPair (fun _ : Fin m₀ ↦ (Set.univ : Set F)) (fun r ↦ multSubgroupSet (S r))
  let A₀ : Matrix (Fin m₀) (Fin m₀) F :=
    Matrix.of fun i j : Fin m₀ ↦ A (Fin.castAdd n i) (Fin.castAdd n j)
  let A' : Matrix (Fin n) (Fin n) F :=
    Matrix.of fun r₁ r₂ : Fin n ↦ A (Fin.natAdd m₀ r₁) (Fin.natAdd m₀ r₂)
  let b' : Fin n → F := fun r ↦ b (Fin.natAdd m₀ r)
  have hsum_split : ∀ f : Fin (m₀ + n) → F,
      ∑ idx : Fin (m₀ + n), f idx =
        (∑ i : Fin m₀, f (Fin.castAdd n i)) + (∑ r : Fin n, f (Fin.natAdd m₀ r)) := fun f ↦ by
    rw [← Fintype.sum_equiv finSumFinEquiv (fun x ↦ f (finSumFinEquiv x)) f (fun _ ↦ rfl),
      Fintype.sum_sum_type]; rfl
  constructor
  · intro himg
    have hA_bot : ∀ (r : Fin n) (j : Fin m₀), A (Fin.natAdd m₀ r) (Fin.castAdd n j) = 0 := by
      intro r j; by_contra hAij
      let P₀ : Fin (m₀ + n) → F := blockPair (fun _ ↦ 0) (fun _ ↦ 1)
      have hP₀ : P₀ ∈ cartesianSet M :=
        blockPair_mem_cartesianSet _ fun _ ↦ one_mem_multSubgroupSet _
      let c : F := affineVec A b P₀ (Fin.natAdd m₀ r)
      let P : Fin (m₀ + n) → F := Function.update P₀ (Fin.castAdd n j)
        (-c / A (Fin.natAdd m₀ r) (Fin.castAdd n j))
      have hP : P ∈ cartesianSet M := mem_cartesianSet_iff.mpr fun idx ↦ by
        by_cases hidx : idx = Fin.castAdd n j
        · subst hidx; simp [M]
        · simpa [P, hidx] using mem_cartesianSet_iff.mp hP₀ idx
      have hval : affineVec A b P (Fin.natAdd m₀ r) = 0 := by
        rw [affineVec_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.castAdd n j))]
        have hrest : ∑ q ∈ Finset.univ.erase (Fin.castAdd n j), A (Fin.natAdd m₀ r) q * P q =
            ∑ q ∈ Finset.univ.erase (Fin.castAdd n j), A (Fin.natAdd m₀ r) q * P₀ q :=
          Finset.sum_congr rfl fun q hq ↦ by simp [P, (Finset.mem_erase.mp hq).1]
        have hc_eq : c = (∑ q ∈ Finset.univ.erase (Fin.castAdd n j),
            A (Fin.natAdd m₀ r) q * P₀ q) + b (Fin.natAdd m₀ r) := by
          dsimp only [c]
          rw [affineVec_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.castAdd n j))]
          simp [P₀]
        have hPj : P (Fin.castAdd n j) = -c / A (Fin.natAdd m₀ r) (Fin.castAdd n j) :=
          Function.update_self _ _ P₀
        rw [hrest, hPj, mul_div_cancel₀ _ hAij, add_assoc, ← hc_eq, neg_add_cancel]
      have himg_r := mem_cartesianSet_iff.mp (himg ▸ Set.mem_image_of_mem _ hP) (Fin.natAdd m₀ r)
      simp only [blockPair_natAdd, hval] at himg_r
      exact zero_notMem_multSubgroupSet _ himg_r
    have hbot_formula : ∀ (P : Fin (m₀ + n) → F) (r : Fin n),
        affineVec A b P (Fin.natAdd m₀ r) = affineVec A' b' (fun q ↦ P (Fin.natAdd m₀ q)) r :=
      fun P r ↦ by
        rw [affineVec_apply, affineVec_apply, hsum_split]
        have htop0 : ∑ j : Fin m₀, A (Fin.natAdd m₀ r) (Fin.castAdd n j) *
            P (Fin.castAdd n j) = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hA_bot r j, zero_mul]
        rw [htop0, zero_add]; rfl
    have hsub_img : affineVec A' b' '' cartesianSet (fun r ↦ multSubgroupSet (S r)) =
        cartesianSet (fun r ↦ multSubgroupSet (S r)) := by
      ext w; constructor
      · rintro ⟨v, hv, rfl⟩
        let P := blockPair (fun _ : Fin m₀ ↦ (0 : F)) v
        have hP : P ∈ cartesianSet M :=
          blockPair_mem_cartesianSet _ fun r ↦ mem_cartesianSet_iff.mp hv r
        refine mem_cartesianSet_iff.mpr fun r ↦ ?_
        have hr := mem_cartesianSet_iff.mp (himg ▸ Set.mem_image_of_mem _ hP) (Fin.natAdd m₀ r)
        simp only [blockPair_natAdd] at hr
        rwa [← (by ext q; simp [P] : (fun q : Fin n ↦ P (Fin.natAdd m₀ q)) = v),
          ← hbot_formula P r]
      · intro hw
        let Q := blockPair (fun _ : Fin m₀ ↦ (0 : F)) w
        have hQ : Q ∈ cartesianSet M :=
          blockPair_mem_cartesianSet _ fun r ↦ mem_cartesianSet_iff.mp hw r
        rw [← himg] at hQ; obtain ⟨P, hP, hPQ⟩ := hQ
        refine ⟨fun q ↦ P (Fin.natAdd m₀ q), mem_cartesianSet_iff.mpr fun q ↦ by
          simpa [M] using mem_cartesianSet_iff.mp hP (Fin.natAdd m₀ q), ?_⟩
        ext r; rw [← hbot_formula P r, hPQ]; simp [Q]
    obtain ⟨hb', σ, d, hσS, hd_mem, hA'_form⟩ :=
      (prop13_affine_fix_multSubgroups_iff S hS A' b').mp hsub_img
    have hM_nt : ∀ idx : Fin (m₀ + n), (M idx).Nontrivial := fun idx ↦
      fin_add_cases idx (fun _ ↦ by simpa [M] using Set.nontrivial_univ)
        (fun r ↦ by simpa [M] using nontrivial_multSubgroupSet_of_one_lt_card (hS r))
    have hdet : IsUnit A.det := isUnit_det_of_image_cartesianSet_eq M hM_nt himg
    let A'₁ : Matrix (Fin m₀) (Fin n) F :=
      Matrix.of fun i r ↦ A (Fin.castAdd n i) (Fin.natAdd m₀ r)
    have hblk : A.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
        Matrix.fromBlocks A₀ A'₁ 0 A' := by
      ext (i | r) (j | q) <;>
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, A₀, A'₁, A', hA_bot]
    have hdet_mul : A.det = A₀.det * A'.det := by
      rw [← Matrix.det_reindex_self finSumFinEquiv.symm A, hblk, Matrix.det_fromBlocks_zero₂₁]
    exact ⟨fun r ↦ congrFun hb' r, hA_bot, ⟨σ, d, hσS, hd_mem, hA'_form⟩,
      isUnit_of_mul_isUnit_left (hdet_mul ▸ hdet)⟩
  · rintro ⟨hb_ge, hA_bot, ⟨σ, d, hσS, hd_mem, hA'_form⟩, hunit₀⟩
    ext Q; constructor
    · rintro ⟨P, hP, rfl⟩
      rw [mem_cartesianSet_iff] at hP ⊢; intro idx
      refine fin_add_cases idx (fun i ↦ by simp) (fun r ↦ ?_)
      simp only [blockPair_natAdd, affineVec_apply, hsum_split]
      have htop0 : ∑ j : Fin m₀, A (Fin.natAdd m₀ r) (Fin.castAdd n j) *
          P (Fin.castAdd n j) = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hA_bot r j, zero_mul]
      have hbot_eq : ∑ q : Fin n, A (Fin.natAdd m₀ r) (Fin.natAdd m₀ q) * P (Fin.natAdd m₀ q) =
          ((σ.permMatrix F * Matrix.diagonal d) *ᵥ (fun q ↦ P (Fin.natAdd m₀ q))) r := by
        rw [← hA'_form]; simp [Matrix.mulVec, dotProduct]
      rw [htop0, zero_add, hbot_eq, hb_ge r, add_zero, permMatrix_mul_diagonal_mulVec]
      exact mul_mem_multSubgroupSet (hσS r ▸ hd_mem (σ r))
        (by simpa [M, hσS r] using hP (Fin.natAdd m₀ (σ r)))
    · intro hQ
      rw [mem_cartesianSet_iff] at hQ
      let P_bot : Fin n → F := fun r ↦ (d r)⁻¹ * Q (Fin.natAdd m₀ (σ.symm r))
      let A₀₁ : Matrix (Fin m₀) (Fin n) F :=
        Matrix.of fun i r ↦ A (Fin.castAdd n i) (Fin.natAdd m₀ r)
      let b₀ : Fin m₀ → F := fun i ↦ b (Fin.castAdd n i)
      let Q₀ : Fin m₀ → F := fun i ↦ Q (Fin.castAdd n i)
      let P_top : Fin m₀ → F := A₀⁻¹ *ᵥ (Q₀ - A₀₁ *ᵥ P_bot - b₀)
      let P := blockPair P_top P_bot
      have hP : P ∈ cartesianSet M := blockPair_mem_cartesianSet _ fun r ↦ by
        have heq : S (σ.symm r) = S r := by
          simpa [σ.apply_symm_apply r] using (hσS (σ.symm r)).symm
        exact mul_mem_multSubgroupSet (inv_mem_multSubgroupSet (hd_mem r))
          (by simpa [M, heq] using hQ (Fin.natAdd m₀ (σ.symm r)))
      refine ⟨P, hP, ?_⟩
      ext idx
      refine fin_add_cases idx (fun i ↦ ?_) (fun r ↦ ?_)
      · rw [affineVec_apply, hsum_split]
        have htop_val : (∑ j : Fin m₀, A (Fin.castAdd n i) (Fin.castAdd n j) *
              P (Fin.castAdd n j)) = (A₀ *ᵥ P_top) i := by simp [A₀, Matrix.mulVec, dotProduct, P]
        have hbot_val : (∑ r : Fin n, A (Fin.castAdd n i) (Fin.natAdd m₀ r) *
              P (Fin.natAdd m₀ r)) = (A₀₁ *ᵥ P_bot) i := by
          simp [A₀₁, Matrix.mulVec, dotProduct, P]
        have hmul_inv : A₀ *ᵥ P_top = Q₀ - A₀₁ *ᵥ P_bot - b₀ := by
          dsimp only [P_top]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A₀ hunit₀, Matrix.one_mulVec]
        rw [htop_val, hbot_val, hmul_inv]
        change (Q₀ - A₀₁ *ᵥ P_bot - b₀) i + (A₀₁ *ᵥ P_bot) i + b₀ i = Q (Fin.castAdd n i)
        simp only [Pi.sub_apply, Q₀]; ring
      · rw [affineVec_apply, hsum_split]
        have htop0 : ∑ j : Fin m₀, A (Fin.natAdd m₀ r) (Fin.castAdd n j) *
            P (Fin.castAdd n j) = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hA_bot r j, zero_mul]
        have hbot_eq : ∑ q : Fin n, A (Fin.natAdd m₀ r) (Fin.natAdd m₀ q) * P (Fin.natAdd m₀ q) =
            ((σ.permMatrix F * Matrix.diagonal d) *ᵥ P_bot) r := by
          rw [← hA'_form]; simp [Matrix.mulVec, dotProduct, P]
        rw [htop0, zero_add, hbot_eq, hb_ge r, add_zero, permMatrix_mul_diagonal_mulVec]
        have hd_ne : d (σ r) ≠ 0 := (mem_multSubgroupSet_iff.mp (hd_mem (σ r))).1
        simp [P_bot, σ.symm_apply_apply, mul_inv_cancel_left₀ hd_ne]

private lemma affineVec_image_cartesianSet_imp {F : Type*} [CommRing F] {m n : ℕ}
    (e : Fin n ≃ Fin m) (M : Fin m → Set F) (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F)
    (himg : affineVec A b '' cartesianSet M = cartesianSet M) :
    affineVec (A.reindex e.symm e.symm) (b ∘ e) '' cartesianSet (M ∘ e) =
      cartesianSet (M ∘ e) := by
  have he : ∀ (P : Fin n → F) (i : Fin n),
      affineVec (A.reindex e.symm e.symm) (b ∘ e) P i = affineVec A b (P ∘ e.symm) (e i) :=
    fun P i ↦ by
      rw [affineVec_apply, affineVec_apply]; congr 1
      exact Fintype.sum_equiv e _ _ fun j ↦ by simp
  ext Q; constructor
  · rintro ⟨P, hP, rfl⟩
    have himg_P : affineVec A b (P ∘ e.symm) ∈ cartesianSet M := himg ▸
      Set.mem_image_of_mem _ (mem_cartesianSet_iff.mpr fun j ↦ by
        simpa using mem_cartesianSet_iff.mp hP (e.symm j))
    exact mem_cartesianSet_iff.mpr fun i ↦ (he P i).symm ▸ mem_cartesianSet_iff.mp himg_P (e i)
  · intro hQ
    have hQe : Q ∘ e.symm ∈ cartesianSet M :=
      mem_cartesianSet_iff.mpr fun j ↦ by simpa using mem_cartesianSet_iff.mp hQ (e.symm j)
    rw [← himg] at hQe; obtain ⟨P', hP', hP'Q⟩ := hQe
    refine ⟨P' ∘ e, mem_cartesianSet_iff.mpr fun i ↦ mem_cartesianSet_iff.mp hP' (e i), ?_⟩
    ext i; rw [he (P' ∘ e) i, (by ext j; simp : (P' ∘ e) ∘ e.symm = P'), hP'Q]; simp

private lemma affineVec_image_cartesianSet_congr {F : Type*} [CommRing F] {m n : ℕ}
    (e : Fin n ≃ Fin m) (M : Fin m → Set F) (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    affineVec A b '' cartesianSet M = cartesianSet M ↔
      affineVec (A.reindex e.symm e.symm) (b ∘ e) '' cartesianSet (M ∘ e) =
        cartesianSet (M ∘ e) := by
  refine ⟨affineVec_image_cartesianSet_imp e M A b, fun himg ↦ ?_⟩
  have h := affineVec_image_cartesianSet_imp e.symm (M ∘ e) (A.reindex e.symm e.symm) (b ∘ e) himg
  rwa [(by ext i j; simp [Matrix.reindex_apply] :
      (A.reindex e.symm e.symm).reindex e.symm.symm e.symm.symm = A),
    (by ext i; simp : (b ∘ e) ∘ e.symm = b), (by ext i; simp : (M ∘ e) ∘ e.symm = M)] at h

end BlockCartesianHelper

section MixedTorusInvariance

/-- The mixed Cartesian family $\mathbb{F}_q^s \times (\mathbb{F}_q^*)^{m-s}$: the first `s`
coordinates are `Set.univ` and the remaining coordinates are `Fˣ`. -/
def mixedTorusSet (F : Type*) [Field F] (s m : ℕ) : Fin m → Set F :=
  fun i ↦ if i.1 < s then Set.univ else multSubgroupSet (⊤ : Subgroup Fˣ)

/-- Definitional formula for `mixedTorusSet`. -/
theorem mixedTorusSet_def (F : Type*) [Field F] (s m : ℕ) :
    mixedTorusSet F s m = fun i ↦ if i.1 < s then Set.univ else multSubgroupSet (⊤ : Subgroup Fˣ) :=
  (rfl)

/-- For coordinates `i < s`, `mixedTorusSet F s m i` is `Set.univ`. -/
theorem mixedTorusSet_of_lt {F : Type*} [Field F] {s m : ℕ} {i : Fin m} (hi : i.1 < s) :
    mixedTorusSet F s m i = Set.univ :=
  ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- For coordinates `s ≤ i`, `mixedTorusSet F s m i` is `multSubgroupSet ⊤`. -/
theorem mixedTorusSet_of_le {F : Type*} [Field F] {s m : ℕ} {i : Fin m} (hi : s ≤ i.1) :
    mixedTorusSet F s m i = multSubgroupSet (⊤ : Subgroup Fˣ) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hi)

/-- Membership characterization for `mixedTorusSet`. -/
@[simp]
theorem mem_mixedTorusSet_iff {F : Type*} [Field F] {s m : ℕ} {i : Fin m} {x : F} :
    x ∈ mixedTorusSet F s m i ↔ i.1 < s ∨ x ≠ 0 := by
  dsimp only [mixedTorusSet]; split_ifs with hi <;> simp [hi]

/-- `Fintype` instance on `↥(mixedTorusSet F s m i)` when `F` is finite with decidable equality. -/
instance instFintypeMixedTorusSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s m : ℕ) (i : Fin m) : Fintype ↥(mixedTorusSet F s m i) := by
  by_cases hi : i.1 < s
  · exact Fintype.ofEquiv F
      { toFun := fun x ↦ ⟨x, mem_mixedTorusSet_iff.mpr (Or.inl hi)⟩
        invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  · exact Fintype.ofEquiv Fˣ
      { toFun := fun u ↦ ⟨u.1, mem_mixedTorusSet_iff.mpr (Or.inr u.ne_zero)⟩
        invFun := fun x ↦ Units.mk0 x.1 ((mem_mixedTorusSet_iff.mp x.2).resolve_left hi)
        left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl }

/-- Exact characterization of affine maps preserving $\mathbb{F}_q^s \times (\mathbb{F}_q^*)^{m-s}$.
-/
theorem prop15_affine_fix_mixedTorus_iff {F : Type*} [Field F] [Fintype F] {s m : ℕ}
    (hs : s ≤ m) (hq : s < m → 3 ≤ Fintype.card F)
    (A : Matrix (Fin m) (Fin m) F) (b : Fin m → F) :
    affineVec A b '' cartesianSet (mixedTorusSet F s m) = cartesianSet (mixedTorusSet F s m) ↔
      (∀ i : Fin m, s ≤ i.1 → b i = 0) ∧
      (∀ i j : Fin m, s ≤ i.1 → j.1 < s → A i j = 0) ∧
      (∃ (σ : Equiv.Perm (Fin (m - s))) (d : Fin (m - s) → F),
        (∀ k, d k ≠ 0) ∧
        (Matrix.of fun k l : Fin (m - s) ↦ A ⟨s + k.1, by omega⟩ ⟨s + l.1, by omega⟩) =
          σ.permMatrix F * Matrix.diagonal d) ∧
      IsUnit (Matrix.of fun i j : Fin s ↦ A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).det := by
  classical
  let e : Fin (s + (m - s)) ≃ Fin m := finCongr (Nat.add_sub_cancel' hs)
  have he_cast : ∀ i : Fin s, e (Fin.castAdd (m - s) i) = ⟨i.1, lt_of_lt_of_le i.2 hs⟩ :=
    fun _ ↦ Fin.ext rfl
  have he_nat : ∀ k : Fin (m - s), e (Fin.natAdd s k) = ⟨s + k.1, by omega⟩ :=
    fun _ ↦ Fin.ext rfl
  have hM_eq : mixedTorusSet F s m ∘ e =
      blockPair (fun _ : Fin s ↦ (Set.univ : Set F))
        (fun _ : Fin (m - s) ↦ multSubgroupSet (⊤ : Subgroup Fˣ)) := by
    ext idx x
    refine fin_add_cases idx (fun i ↦ ?_) (fun k ↦ ?_)
    · rw [Function.comp_apply, he_cast, blockPair_castAdd, mem_mixedTorusSet_iff]; simp [i.2]
    · rw [Function.comp_apply, he_nat, blockPair_natAdd, mem_mixedTorusSet_iff]; simp
  have hnt : ∀ r : Fin (m - s), 1 < Fintype.card (⊤ : Subgroup Fˣ) := fun r ↦ by
    have hq3 := hq (by have := r.isLt; omega)
    rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card]
    omega
  rw [affineVec_image_cartesianSet_congr e, hM_eq]
  refine (block_multSubgroup_affine_fix_iff s (fun _ : Fin (m - s) ↦ (⊤ : Subgroup Fˣ))
    hnt (A.reindex e.symm e.symm) (b ∘ e)).trans ?_
  have h1 : (∀ r : Fin (m - s), (b ∘ e) (Fin.natAdd s r) = 0) ↔
      ∀ i : Fin m, s ≤ i.1 → b i = 0 := ⟨fun hb i hi ↦ by
    have hieq : i = ⟨s + (i.1 - s), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hieq, ← he_nat ⟨i.1 - s, by omega⟩]; exact hb ⟨i.1 - s, by omega⟩,
    fun hb r ↦ by rw [Function.comp_apply, he_nat]; exact hb _ (by simp)⟩
  have h2 : (∀ (r : Fin (m - s)) (j : Fin s),
        (A.reindex e.symm e.symm) (Fin.natAdd s r) (Fin.castAdd (m - s) j) = 0) ↔
      ∀ i j : Fin m, s ≤ i.1 → j.1 < s → A i j = 0 := ⟨fun hA i j hi hj ↦ by
    have h := hA ⟨i.1 - s, by omega⟩ ⟨j.1, hj⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he_nat, he_cast] at h
    exact (Fin.ext (by dsimp; omega) : (⟨s + (i.1 - s), by omega⟩ : Fin m) = i) ▸ h,
    fun hA r j ↦ by
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, he_nat, he_cast]
      exact hA _ _ (by simp) j.2⟩
  have h3 : (∃ (σ : Equiv.Perm (Fin (m - s))) (d : Fin (m - s) → F),
        (∀ _ : Fin (m - s), (⊤ : Subgroup Fˣ) = ⊤) ∧
        (∀ r, d r ∈ multSubgroupSet (⊤ : Subgroup Fˣ)) ∧
        (Matrix.of fun r₁ r₂ : Fin (m - s) ↦
          (A.reindex e.symm e.symm) (Fin.natAdd s r₁) (Fin.natAdd s r₂)) =
          σ.permMatrix F * Matrix.diagonal d) ↔
      ∃ (σ : Equiv.Perm (Fin (m - s))) (d : Fin (m - s) → F),
        (∀ k, d k ≠ 0) ∧
        (Matrix.of fun k l : Fin (m - s) ↦ A ⟨s + k.1, by omega⟩ ⟨s + l.1, by omega⟩) =
          σ.permMatrix F * Matrix.diagonal d :=
    exists_congr fun σ ↦ exists_congr fun d ↦ by
      simp [Matrix.reindex_apply, he_nat, mem_multSubgroupSet_iff]
  have h4 : (Matrix.of fun i j : Fin s ↦
        (A.reindex e.symm e.symm) (Fin.castAdd (m - s) i) (Fin.castAdd (m - s) j)) =
      Matrix.of fun i j : Fin s ↦ A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
    ext i j; simp [Matrix.reindex_apply, he_cast]
  rw [h1, h2, h3, h4]

/-- Repaired affine-permutation criterion for decreasing Borel codes on
$\mathbb{F}_q^s \times (\mathbb{F}_q^*)^{m-s}$: if `A = diag(A₁, I_{m-s})` with `A₁` lower
triangular and nonsingular (`IsUnit A₁.det`), and `b i = 0` for `s ≤ i`, then `T(x) = A x + b`
is an affine permutation of `L(mixedTorusSet F s m)`. -/
theorem cor16_repaired_mixedTorus_isAffinePermutation {F : Type*} [Field F] [Fintype F]
    {s m : ℕ} [∀ i, Fintype ↥(mixedTorusSet F s m i)]
    (hs : s ≤ m) (hq : s < m → 3 ≤ Fintype.card F)
    {L : Set (Fin m → ℕ)} (hL : L ⊆ cartesianReducedExponents (mixedTorusSet F s m))
    (hdec : IsDivisibilityClosed L) (hB : HasBorelProperty L)
    {A : Matrix (Fin m) (Fin m) F} {b : Fin m → F}
    (hb : ∀ i : Fin m, s ≤ i.1 → b i = 0)
    (hA_top : ∀ i j : Fin m, i.1 < s → s ≤ j.1 → A i j = 0)
    (hA_bot : ∀ i j : Fin m, s ≤ i.1 → j.1 < s → A i j = 0)
    (hA_id : ∀ i j : Fin m, s ≤ i.1 → s ≤ j.1 → A i j = if i = j then 1 else 0)
    (hA₁_lt : Matrix.IsLowerTriangular
      (Matrix.of fun i j : Fin s ↦ A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩))
    (hA₁_unit : IsUnit
      (Matrix.of fun i j : Fin s ↦ A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).det) :
    IsAffinePermutation (mixedTorusSet F s m) L A b := by
  have himg : affineVec A b '' cartesianSet (mixedTorusSet F s m) =
      cartesianSet (mixedTorusSet F s m) := by
    refine (prop15_affine_fix_mixedTorus_iff hs hq A b).mpr ⟨hb, hA_bot, ?_, hA₁_unit⟩
    refine ⟨1, 1, fun _ ↦ one_ne_zero, ?_⟩
    rw [Matrix.permMatrix_one, Matrix.one_mul]
    ext k l; simp only [Matrix.of_apply, Matrix.diagonal_apply, Pi.one_apply]
    rw [hA_id _ _ (by simp) (by simp)]
    simp [(by simp [Fin.ext_iff] : (⟨s + k.1, by omega⟩ : Fin m) = ⟨s + l.1, by omega⟩ ↔ k = l)]
  have hA_lt : Matrix.IsLowerTriangular A := by
    intro i j (hij : i < j)
    by_cases hj : j.1 < s
    · exact hA₁_lt (i := ⟨i.1, lt_trans hij hj⟩) (j := ⟨j.1, hj⟩) hij
    · by_cases hi : i.1 < s
      · exact hA_top i j hi (le_of_not_gt hj)
      · rw [hA_id i j (le_of_not_gt hi) (le_of_not_gt hj),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne)]
  exact isAffinePermutation_of_span hL himg fun ν hν ↦
    lower_triangular_affinePoly_mem_span hdec hB hA_lt b hν

end MixedTorusInvariance

/-! ### 5. Block multiplicative-subgroup Cartesian sets -/

section BlockTorusInvariance

/-- Canonical bijection decomposing a total block index `Fin (∑ k, m_block k)` into a block index
`k : Fin l` and an intra-block offset `Fin (m_block k)`. -/
def blockGroupIndex {l : ℕ} (m_block : Fin l → ℕ) :
    Fin (∑ k : Fin l, m_block k) ≃ Σ k : Fin l, Fin (m_block k) :=
  finSigmaFinEquiv.symm

/-- Definitional formula for `blockGroupIndex`. -/
theorem blockGroupIndex_def {l : ℕ} (m_block : Fin l → ℕ) :
    blockGroupIndex m_block = finSigmaFinEquiv.symm := (rfl)

/-- Applying `blockGroupIndex` after `finSigmaFinEquiv` yields the identity. -/
@[simp]
theorem blockGroupIndex_finSigmaFinEquiv {l : ℕ} (m_block : Fin l → ℕ)
    (x : Σ k : Fin l, Fin (m_block k)) :
    blockGroupIndex m_block (finSigmaFinEquiv x) = x :=
  finSigmaFinEquiv.symm_apply_apply x

/-- Applying `finSigmaFinEquiv` after `blockGroupIndex` yields the identity. -/
@[simp]
theorem finSigmaFinEquiv_blockGroupIndex {l : ℕ} (m_block : Fin l → ℕ)
    (r : Fin (∑ k : Fin l, m_block k)) :
    finSigmaFinEquiv (blockGroupIndex m_block r) = r :=
  finSigmaFinEquiv.apply_symm_apply r

/-- Inverse action of `blockGroupIndex`. -/
theorem blockGroupIndex_symm_apply {l : ℕ} (m_block : Fin l → ℕ)
    (x : Σ k : Fin l, Fin (m_block k)) :
    (blockGroupIndex m_block).symm x = finSigmaFinEquiv x := (rfl)

/-- Maps a coordinate index `i : Fin (m₀ + ∑ k, m_block k)` to `none` when `i < m₀` and to
`some k` when `i` lies in the `k`-th subgroup block. -/
def blockSubgroupCoord (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ)
    (i : Fin (m₀ + ∑ k : Fin l, m_block k)) : Option (Fin l) :=
  match finSumFinEquiv.symm i with
  | Sum.inl _ => none
  | Sum.inr r => some (blockGroupIndex m_block r).1

/-- Definitional formula for `blockSubgroupCoord`. -/
theorem blockSubgroupCoord_def (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ)
    (i : Fin (m₀ + ∑ k : Fin l, m_block k)) :
    blockSubgroupCoord m₀ m_block i =
      match finSumFinEquiv.symm i with
      | Sum.inl _ => none
      | Sum.inr r => some (blockGroupIndex m_block r).1 :=
  (rfl)

/-- Coordinates in the initial `Fin m₀` block map to `none`. -/
@[simp]
theorem blockSubgroupCoord_castAdd (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ) (j : Fin m₀) :
    blockSubgroupCoord m₀ m_block (Fin.castAdd (∑ k : Fin l, m_block k) j) = none := by
  simp [blockSubgroupCoord_def]

/-- Coordinates in the subgroup tail `Fin (∑ k, m_block k)` map to `some k`. -/
@[simp]
theorem blockSubgroupCoord_natAdd (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ)
    (r : Fin (∑ k : Fin l, m_block k)) :
    blockSubgroupCoord m₀ m_block (Fin.natAdd m₀ r) = some (blockGroupIndex m_block r).1 := by
  simp [blockSubgroupCoord_def]

private lemma sigma_fin_ext {l : ℕ} {m_block : Fin l → ℕ}
    {x y : Σ k : Fin l, Fin (m_block k)}
    (h1 : x.1 = y.1) (h2 : (x.2 : ℕ) = (y.2 : ℕ)) : x = y := by
  rcases x with ⟨k₁, t₁⟩; rcases y with ⟨k₂, t₂⟩
  dsimp only at h1 h2; subst h1; congr 1; exact Fin.ext h2

/-- Characterization of coordinates mapped to `none` by `blockSubgroupCoord`. -/
theorem blockSubgroupCoord_eq_none_iff (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ)
    (i : Fin (m₀ + ∑ k : Fin l, m_block k)) :
    blockSubgroupCoord m₀ m_block i = none ↔ i.1 < m₀ :=
  fin_add_cases i (fun j ↦ by simp [j.2]) (fun r ↦ by simp)

/-- Characterization of coordinates mapped to `some k` by `blockSubgroupCoord`. -/
theorem blockSubgroupCoord_eq_some_iff (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ)
    (i : Fin (m₀ + ∑ k : Fin l, m_block k)) (k : Fin l) :
    blockSubgroupCoord m₀ m_block i = some k ↔
      ∃ t : Fin (m_block k), i = Fin.natAdd m₀ (finSigmaFinEquiv ⟨k, t⟩) := by
  constructor
  · intro hsome
    rcases h : finSumFinEquiv.symm i with j | r
    · simp [blockSubgroupCoord_def, h] at hsome
    · have hi : i = Fin.natAdd m₀ r := by simpa using finSumFinEquiv.symm_apply_eq.mp h
      have hk : (blockGroupIndex m_block r).1 = k := by
        simpa [blockSubgroupCoord_def, h] using hsome
      refine ⟨(blockGroupIndex m_block r).2.cast (by rw [hk]), ?_⟩
      rw [hi]; congr 1
      have hpair : (⟨k, (blockGroupIndex m_block r).2.cast (by rw [hk])⟩ :
          Σ k' : Fin l, Fin (m_block k')) = blockGroupIndex m_block r :=
        sigma_fin_ext hk.symm rfl
      rw [hpair, finSigmaFinEquiv_blockGroupIndex]
  · rintro ⟨t, rfl⟩; simp

/-- The Cartesian factor family $\mathbb{F}_q^{m_0} \times \prod_{k=1}^l G_k^{m_k}$. -/
def blockTorusSet (F : Type*) [Field F] (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ)
    (G : Fin l → Subgroup Fˣ) : Fin (m₀ + ∑ k : Fin l, m_block k) → Set F :=
  fun i ↦ match blockSubgroupCoord m₀ m_block i with
    | none => Set.univ
    | some k => multSubgroupSet (G k)

/-- Definitional formula for `blockTorusSet`. -/
theorem blockTorusSet_def (F : Type*) [Field F] (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ)
    (G : Fin l → Subgroup Fˣ) (i : Fin (m₀ + ∑ k : Fin l, m_block k)) :
    blockTorusSet F m₀ m_block G i =
      match blockSubgroupCoord m₀ m_block i with
      | none => Set.univ
      | some k => multSubgroupSet (G k) :=
  (rfl)

/-- Coordinates in the initial `Fin m₀` block evaluate to `Set.univ`. -/
@[simp]
theorem blockTorusSet_castAdd (F : Type*) [Field F] (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ)
    (G : Fin l → Subgroup Fˣ) (j : Fin m₀) :
    blockTorusSet F m₀ m_block G (Fin.castAdd (∑ k : Fin l, m_block k) j) = Set.univ := by
  simp [blockTorusSet_def]

/-- Coordinates in the subgroup tail evaluate to `multSubgroupSet (G k)` for their block `k`. -/
@[simp]
theorem blockTorusSet_natAdd (F : Type*) [Field F] (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ)
    (G : Fin l → Subgroup Fˣ) (r : Fin (∑ k : Fin l, m_block k)) :
    blockTorusSet F m₀ m_block G (Fin.natAdd m₀ r) =
      multSubgroupSet (G (blockGroupIndex m_block r).1) := by simp [blockTorusSet_def]

/-- Coordinates with `i.1 < m₀` evaluate to `Set.univ`. -/
theorem blockTorusSet_of_lt {F : Type*} [Field F] {m₀ l : ℕ} {m_block : Fin l → ℕ}
    {G : Fin l → Subgroup Fˣ} {i : Fin (m₀ + ∑ k : Fin l, m_block k)} (hi : i.1 < m₀) :
    blockTorusSet F m₀ m_block G i = Set.univ :=
  (by ext; rfl : i = Fin.castAdd (∑ k : Fin l, m_block k) ⟨i.1, hi⟩) ▸
    blockTorusSet_castAdd F m₀ m_block G ⟨i.1, hi⟩

/-- Coordinate evaluation at `(k, t)` within the `k`-th subgroup block. -/
theorem blockTorusSet_natAdd_finSigmaFinEquiv (F : Type*) [Field F] (m₀ : ℕ) {l : ℕ}
    (m_block : Fin l → ℕ) (G : Fin l → Subgroup Fˣ) (k : Fin l) (t : Fin (m_block k)) :
    blockTorusSet F m₀ m_block G (Fin.natAdd m₀ (finSigmaFinEquiv ⟨k, t⟩)) =
      multSubgroupSet (G k) := by simp

/-- `Fintype` instance on `↥(blockTorusSet F m₀ m_block G i)` from `[Fintype F]` and
`[∀ k, Fintype (G k)]`. -/
instance instFintypeBlockTorusSet {F : Type*} [Field F] [Fintype F]
    (m₀ : ℕ) {l : ℕ} (m_block : Fin l → ℕ) (G : Fin l → Subgroup Fˣ) [∀ k, Fintype (G k)]
    (i : Fin (m₀ + ∑ k : Fin l, m_block k)) :
    Fintype ↥(blockTorusSet F m₀ m_block G i) := by
  rcases hcoord : blockSubgroupCoord m₀ m_block i with _ | k
  · exact Fintype.ofEquiv F
      { toFun := fun x ↦ ⟨x, by simp [blockTorusSet_def, hcoord]⟩
        invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  · have hmem : ∀ {x : F}, x ∈ blockTorusSet F m₀ m_block G i ↔
        ∃ hx : x ≠ 0, Units.mk0 x hx ∈ G k := fun {x} ↦ by
      simp [blockTorusSet_def, hcoord, mem_multSubgroupSet_iff]
    exact Fintype.ofEquiv (G k)
      { toFun := fun g ↦ ⟨(g.1 : F), hmem.mpr ⟨g.1.ne_zero, by simp⟩⟩
        invFun := fun x ↦ ⟨Units.mk0 x.1 (hmem.mp x.2).1, (hmem.mp x.2).2⟩
        left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl }

/-- Exact characterization of affine maps preserving $\mathbb{F}_q^{m_0} \times
\prod_{k=1}^l G_k^{m_k}$ for distinct nontrivial finite subgroups $G_k \le \mathbb{F}_q^\times$. -/
theorem prop17_affine_fix_blockTorus_iff {F : Type*} [Field F]
    {m₀ l : ℕ} {m_block : Fin l → ℕ} {G : Fin l → Subgroup Fˣ} [∀ k, Fintype (G k)]
    (hG_inj : Function.Injective G) (hG_nt : ∀ k, 1 < Fintype.card (G k))
    (A : Matrix (Fin (m₀ + ∑ k : Fin l, m_block k))
      (Fin (m₀ + ∑ k : Fin l, m_block k)) F)
    (b : Fin (m₀ + ∑ k : Fin l, m_block k) → F) :
    affineVec A b '' cartesianSet (blockTorusSet F m₀ m_block G) =
        cartesianSet (blockTorusSet F m₀ m_block G) ↔
      (∀ i : Fin (m₀ + ∑ k : Fin l, m_block k), m₀ ≤ i.1 → b i = 0) ∧
      (∀ i j : Fin (m₀ + ∑ k : Fin l, m_block k), m₀ ≤ i.1 →
        (j.1 < m₀ ∨ blockSubgroupCoord m₀ m_block i ≠ blockSubgroupCoord m₀ m_block j) →
          A i j = 0) ∧
      (∀ k : Fin l, ∃ (σ : Equiv.Perm (Fin (m_block k))) (d : Fin (m_block k) → F),
        (∀ t, d t ∈ multSubgroupSet (G k)) ∧
        (Matrix.of fun t₁ t₂ : Fin (m_block k) ↦
          A (Fin.natAdd m₀ (finSigmaFinEquiv ⟨k, t₁⟩))
            (Fin.natAdd m₀ (finSigmaFinEquiv ⟨k, t₂⟩))) =
          σ.permMatrix F * Matrix.diagonal d) ∧
      IsUnit (Matrix.of fun i j : Fin m₀ ↦
        A (Fin.castAdd (∑ k : Fin l, m_block k) i)
          (Fin.castAdd (∑ k : Fin l, m_block k) j)).det := by
  classical
  let n : ℕ := ∑ k : Fin l, m_block k
  let S : Fin n → Subgroup Fˣ := fun r ↦ G (blockGroupIndex m_block r).1
  have hM_eq : blockTorusSet F m₀ m_block G =
      blockPair (fun _ : Fin m₀ ↦ (Set.univ : Set F)) (fun r ↦ multSubgroupSet (S r)) := by
    ext idx
    refine fin_add_cases (n := n) idx (fun j ↦ ?_) (fun r ↦ ?_)
    · rw [blockTorusSet_castAdd, blockPair_castAdd]
    · rw [blockTorusSet_natAdd, blockPair_natAdd]
  rw [hM_eq]
  refine (block_multSubgroup_affine_fix_iff m₀ S (fun r ↦ hG_nt _) A b).trans ?_
  constructor
  · rintro ⟨hb', hA_bot, ⟨σ', d', hσ'S, hd'_mem, hA'_form⟩, hunit₀⟩
    have hσ'_block : ∀ r : Fin n,
        (blockGroupIndex m_block (σ' r)).1 = (blockGroupIndex m_block r).1 :=
      fun r ↦ hG_inj (hσ'S r)
    refine ⟨fun i hi ↦ ?_, fun i j hi hcond ↦ ?_, fun k ↦ ?_, hunit₀⟩
    · rw [(Fin.ext (by dsimp; omega) : i = Fin.natAdd m₀ ⟨i.1 - m₀, by omega⟩)]
      exact hb' ⟨i.1 - m₀, by omega⟩
    · have hbot_case : ∀ hj : j.1 < m₀, A i j = 0 := fun hj ↦ by
        rw [(Fin.ext (by dsimp; omega) : i = Fin.natAdd m₀ ⟨i.1 - m₀, by omega⟩),
          (Fin.ext rfl : j = Fin.castAdd n ⟨j.1, hj⟩)]
        exact hA_bot ⟨i.1 - m₀, by omega⟩ ⟨j.1, hj⟩
      rcases hcond with hj | hblk
      · exact hbot_case hj
      · by_cases hj : j.1 < m₀
        · exact hbot_case hj
        · let r₁ : Fin n := ⟨i.1 - m₀, by omega⟩
          let r₂ : Fin n := ⟨j.1 - m₀, by omega⟩
          rw [(Fin.ext (by dsimp [r₁]; omega) : i = Fin.natAdd m₀ r₁),
            (Fin.ext (by dsimp [r₂]; omega) : j = Fin.natAdd m₀ r₂)] at hblk ⊢
          simp only [blockSubgroupCoord_natAdd, ne_eq, Option.some.injEq] at hblk
          have hentry := congrFun (congrFun hA'_form r₁) r₂
          simp only [Matrix.of_apply, permMatrix_mul_diagonal_apply] at hentry
          rw [hentry]
          exact ite_eq_right_iff.mpr fun hσ ↦ False.elim <| hblk (by rw [← hσ, hσ'_block r₁])
    · let f_k : Fin (m_block k) → Fin (m_block k) := fun t ↦
        (blockGroupIndex m_block (σ' (finSigmaFinEquiv ⟨k, t⟩))).2.cast (by
          have hk := hσ'_block (finSigmaFinEquiv ⟨k, t⟩)
          simp only [blockGroupIndex_finSigmaFinEquiv] at hk; rw [hk])
      have hf_inj : Function.Injective f_k := fun t₁ t₂ htt ↦ by
        have h1 : (blockGroupIndex m_block (σ' (finSigmaFinEquiv ⟨k, t₁⟩))).1 = k := by
          simpa using hσ'_block (finSigmaFinEquiv ⟨k, t₁⟩)
        have h2 : (blockGroupIndex m_block (σ' (finSigmaFinEquiv ⟨k, t₂⟩))).1 = k := by
          simpa using hσ'_block (finSigmaFinEquiv ⟨k, t₂⟩)
        have hpair := sigma_fin_ext (h1.trans h2.symm) (by simpa [f_k] using congrArg Fin.val htt)
        have hσeq := σ'.injective ((blockGroupIndex m_block).injective hpair)
        exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective hσeq)).2
      let σ_k : Equiv.Perm (Fin (m_block k)) :=
        Equiv.ofBijective f_k (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨σ_k, fun t ↦ d' (finSigmaFinEquiv ⟨k, t⟩), fun t ↦ by
        simpa [S] using hd'_mem (finSigmaFinEquiv ⟨k, t⟩), ?_⟩
      ext t₁ t₂; rw [Matrix.of_apply, permMatrix_mul_diagonal_apply]
      have hentry := congrFun (congrFun hA'_form (finSigmaFinEquiv ⟨k, t₁⟩))
        (finSigmaFinEquiv ⟨k, t₂⟩)
      simp only [Matrix.of_apply, permMatrix_mul_diagonal_apply] at hentry; rw [hentry]
      have hcond : σ' (finSigmaFinEquiv ⟨k, t₁⟩) = finSigmaFinEquiv ⟨k, t₂⟩ ↔ σ_k t₁ = t₂ := by
        constructor
        · intro h; apply Fin.ext
          have h1 := congrArg (blockGroupIndex m_block) h
          rw [blockGroupIndex_finSigmaFinEquiv] at h1
          simpa [σ_k, f_k] using congrArg (fun x : Σ j : Fin l, Fin (m_block j) ↦ x.2.1) h1
        · intro h
          have h1 : (blockGroupIndex m_block (σ' (finSigmaFinEquiv ⟨k, t₁⟩))).1 = k := by
            simpa using hσ'_block (finSigmaFinEquiv ⟨k, t₁⟩)
          have hpair : blockGroupIndex m_block (σ' (finSigmaFinEquiv ⟨k, t₁⟩)) = ⟨k, t₂⟩ :=
            sigma_fin_ext h1 (by simpa [σ_k, f_k] using congrArg Fin.val h)
          simpa [blockGroupIndex_symm_apply] using congrArg (blockGroupIndex m_block).symm hpair
      by_cases h1 : σ' (finSigmaFinEquiv ⟨k, t₁⟩) = finSigmaFinEquiv ⟨k, t₂⟩
      · simp [h1, hcond.mp h1]
      · have h2 : σ_k t₁ ≠ t₂ := fun h ↦ h1 (hcond.mpr h)
        simp [h1, h2]
  · rintro ⟨hb_ge, hA_off, hblocks, hunit₀⟩
    choose σ_blk d_blk hd_blk hA_blk using hblocks
    let σ' : Equiv.Perm (Fin n) := (blockGroupIndex m_block).trans
      ((Equiv.sigmaCongrRight σ_blk).trans (blockGroupIndex m_block).symm)
    let d' : Fin n → F := fun r ↦ d_blk (blockGroupIndex m_block r).1 (blockGroupIndex m_block r).2
    have hσ'_fst : ∀ r : Fin n,
        (blockGroupIndex m_block (σ' r)).1 = (blockGroupIndex m_block r).1 := fun r ↦ by
      dsimp only [σ']
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
        Equiv.sigmaCongrRight_apply]
    have hd'_eval : ∀ (k : Fin l) (t : Fin (m_block k)),
        d' (finSigmaFinEquiv ⟨k, t⟩) = d_blk k t := fun k t ↦ by
      dsimp only [d']
      generalize hx : blockGroupIndex m_block (finSigmaFinEquiv ⟨k, t⟩) = x
      rw [blockGroupIndex_finSigmaFinEquiv] at hx; subst hx; rfl
    refine ⟨fun r ↦ hb_ge _ (by simp), fun r j ↦ hA_off _ _ (by simp) (Or.inl j.2),
        ⟨σ', d', fun r ↦ by simp [S, hσ'_fst r], fun r ↦ hd_blk _ _, ?_⟩, hunit₀⟩
    ext r₁ r₂; rw [Matrix.of_apply, permMatrix_mul_diagonal_apply]
    let k₁ := (blockGroupIndex m_block r₁).1; let t₁ := (blockGroupIndex m_block r₁).2
    let k₂ := (blockGroupIndex m_block r₂).1; let t₂ := (blockGroupIndex m_block r₂).2
    have hr₁ : r₁ = finSigmaFinEquiv ⟨k₁, t₁⟩ := (finSigmaFinEquiv_blockGroupIndex m_block r₁).symm
    have hr₂ : r₂ = finSigmaFinEquiv ⟨k₂, t₂⟩ := (finSigmaFinEquiv_blockGroupIndex m_block r₂).symm
    by_cases hkeq : k₁ = k₂
    · have hpair₂ : (⟨k₂, t₂⟩ : Σ j : Fin l, Fin (m_block j)) = ⟨k₁, t₂.cast (by rw [hkeq])⟩ :=
        sigma_fin_ext hkeq.symm rfl
      rw [hr₁, hr₂, hpair₂]
      have hblk := congrFun (congrFun (hA_blk k₁) t₁) (t₂.cast (by rw [hkeq]))
      simp only [Matrix.of_apply, permMatrix_mul_diagonal_apply] at hblk; rw [hblk]
      have hcond : σ' (finSigmaFinEquiv ⟨k₁, t₁⟩) =
          finSigmaFinEquiv ⟨k₁, t₂.cast (by rw [hkeq])⟩ ↔
          σ_blk k₁ t₁ = t₂.cast (by rw [hkeq]) := by
        have hL : σ' (finSigmaFinEquiv ⟨k₁, t₁⟩) = finSigmaFinEquiv ⟨k₁, σ_blk k₁ t₁⟩ := by
          dsimp only [σ']
          rw [Equiv.trans_apply, Equiv.trans_apply, blockGroupIndex_finSigmaFinEquiv,
            Equiv.sigmaCongrRight_apply, blockGroupIndex_symm_apply]
        rw [hL]
        exact ⟨fun h ↦ eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2,
          fun h ↦ by rw [h]⟩
      by_cases hσt : σ_blk k₁ t₁ = t₂.cast (by rw [hkeq])
      · have hσ' : σ' (finSigmaFinEquiv ⟨k₁, t₁⟩) =
            finSigmaFinEquiv ⟨k₁, t₂.cast (by rw [hkeq])⟩ := hcond.mpr hσt
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hσt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hσ' h), hσt, hσ', hd'_eval]
      · have hσ' : σ' (finSigmaFinEquiv ⟨k₁, t₁⟩) ≠
            finSigmaFinEquiv ⟨k₁, t₂.cast (by rw [hkeq])⟩ := fun h ↦ hσt (hcond.mp h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hσt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hσ')]
    · have h0 := hA_off (Fin.natAdd m₀ r₁) (Fin.natAdd m₀ r₂) (by simp)
        (Or.inr (by simp [blockSubgroupCoord_natAdd, k₁, k₂, hkeq]))
      have hne : σ' r₁ ≠ r₂ := fun h ↦ hkeq (by
        simpa [hσ'_fst r₁] using congrArg (fun r ↦ (blockGroupIndex m_block r).1) h)
      rw [h0, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Repaired main theorem for block multiplicative subgroups: for decreasing Borel codes on
$\mathbb{F}_q^{m_0} \times \prod_{k=1}^l G_k^{m_k}$, an affine map `T(x) = A x + b` with
`A = diag(A₀, I_{m₁}, ..., I_{m_l})`, `A₀` lower triangular and nonsingular (`IsUnit A₀.det`), and
`b i = 0` for `m₀ ≤ i` is an affine permutation of `L(blockTorusSet F m₀ m_block G)`. -/
theorem theorem18_repaired_blockTorus_isAffinePermutation {F : Type*} [Field F]
    {m₀ l : ℕ} {m_block : Fin l → ℕ} {G : Fin l → Subgroup Fˣ} [∀ k, Fintype (G k)]
    [∀ i, Fintype ↥(blockTorusSet F m₀ m_block G i)]
    (hG_inj : Function.Injective G) (hG_nt : ∀ k, 1 < Fintype.card (G k))
    {L : Set (Fin (m₀ + ∑ k : Fin l, m_block k) → ℕ)}
    (hL : L ⊆ cartesianReducedExponents (blockTorusSet F m₀ m_block G))
    (hdec : IsDivisibilityClosed L) (hB : HasBorelProperty L)
    {A : Matrix (Fin (m₀ + ∑ k : Fin l, m_block k)) (Fin (m₀ + ∑ k : Fin l, m_block k)) F}
    {b : Fin (m₀ + ∑ k : Fin l, m_block k) → F}
    (hb : ∀ i : Fin (m₀ + ∑ k : Fin l, m_block k), m₀ ≤ i.1 → b i = 0)
    (hA_top : ∀ i j : Fin (m₀ + ∑ k : Fin l, m_block k), i.1 < m₀ → m₀ ≤ j.1 → A i j = 0)
    (hA_bot : ∀ i j : Fin (m₀ + ∑ k : Fin l, m_block k), m₀ ≤ i.1 → j.1 < m₀ → A i j = 0)
    (hA_id : ∀ i j : Fin (m₀ + ∑ k : Fin l, m_block k),
      m₀ ≤ i.1 → m₀ ≤ j.1 → A i j = if i = j then 1 else 0)
    (hA₀_lt : Matrix.IsLowerTriangular (Matrix.of fun i j : Fin m₀ ↦
      A (Fin.castAdd (∑ k : Fin l, m_block k) i) (Fin.castAdd (∑ k : Fin l, m_block k) j)))
    (hA₀_unit : IsUnit (Matrix.of fun i j : Fin m₀ ↦
      A (Fin.castAdd (∑ k : Fin l, m_block k) i) (Fin.castAdd (∑ k : Fin l, m_block k) j)).det) :
    IsAffinePermutation (blockTorusSet F m₀ m_block G) L A b := by
  have himg : affineVec A b '' cartesianSet (blockTorusSet F m₀ m_block G) =
      cartesianSet (blockTorusSet F m₀ m_block G) := by
    refine (prop17_affine_fix_blockTorus_iff hG_inj hG_nt A b).mpr ⟨hb, ?_, ?_, hA₀_unit⟩
    · intro i j hi hcond
      rcases hcond with hj | hblk
      · exact hA_bot i j hi hj
      · by_cases hj : j.1 < m₀
        · exact hA_bot i j hi hj
        · rw [hA_id i j hi (le_of_not_gt hj),
            ite_eq_right_iff.mpr (fun h ↦ absurd h fun h' ↦ hblk (by rw [h']))]
    · intro k
      refine ⟨1, 1, fun _ ↦ one_mem_multSubgroupSet (G k), ?_⟩
      rw [Matrix.permMatrix_one, Matrix.one_mul]
      ext t₁ t₂; simp only [Matrix.of_apply, Matrix.diagonal_apply, Pi.one_apply]
      rw [hA_id _ _ (by simp) (by simp)]
      have heq : Fin.natAdd m₀ (finSigmaFinEquiv (n := m_block) ⟨k, t₁⟩) =
          Fin.natAdd m₀ (finSigmaFinEquiv (n := m_block) ⟨k, t₂⟩) ↔ t₁ = t₂ :=
        ⟨fun h ↦ eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective
          (Fin.ext (by simpa [Fin.val_natAdd] using congrArg Fin.val h) :
            finSigmaFinEquiv (n := m_block) ⟨k, t₁⟩ =
              finSigmaFinEquiv (n := m_block) ⟨k, t₂⟩))).2, fun h ↦ by rw [h]⟩
      simp [heq]
  have hA_lt : Matrix.IsLowerTriangular A := by
    intro i j (hij : i < j)
    by_cases hj : j.1 < m₀
    · exact hA₀_lt (i := ⟨i.1, lt_trans hij hj⟩) (j := ⟨j.1, hj⟩) hij
    · by_cases hi : i.1 < m₀
      · exact hA_top i j hi (le_of_not_gt hj)
      · rw [hA_id i j (le_of_not_gt hi) (le_of_not_gt hj),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne)]
  exact isAffinePermutation_of_span hL himg fun ν hν ↦
    lower_triangular_affinePoly_mem_span hdec hB hA_lt b hν

section Witness

local instance instFactPrimeFiveMult : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete non-vacuity witness over $\mathbb{F}_5$ for
`theorem18_repaired_blockTorus_isAffinePermutation`, with $m_0 = 2$, $l = 2$,
$G_0 = \{1, 4\} \neq G_1 = \mathbb{F}_5^*$, a non-diagonal lower triangular invertible block $A_0$,
nonzero translation on the affine coordinates, and code dimension $5 > 1$. -/
theorem theorem18_zmod5_witness :
    ∃ (m₀ l : ℕ) (m_block : Fin l → ℕ) (G : Fin l → Subgroup (ZMod 5)ˣ)
      (_ : ∀ k, Fintype (G k))
      (_ : ∀ i, Fintype ↥(blockTorusSet (ZMod 5) m₀ m_block G i))
      (L : Set (Fin (m₀ + ∑ k, m_block k) → ℕ))
      (A : Matrix (Fin (m₀ + ∑ k, m_block k)) (Fin (m₀ + ∑ k, m_block k)) (ZMod 5))
      (b : Fin (m₀ + ∑ k, m_block k) → ZMod 5),
      1 < m₀ ∧ 1 < l ∧ Function.Injective G ∧ (∀ k, 1 < Fintype.card (G k)) ∧
      L ⊆ cartesianReducedExponents (blockTorusSet (ZMod 5) m₀ m_block G) ∧
      IsDivisibilityClosed L ∧ HasBorelProperty L ∧
      IsAffinePermutation (blockTorusSet (ZMod 5) m₀ m_block G) L A b ∧
      1 < Module.finrank (ZMod 5)
        (cartesianCode (blockTorusSet (ZMod 5) m₀ m_block G) L) := by
  classical
  let m₀ : ℕ := 2; let l : ℕ := 2; let m_block : Fin l → ℕ := ![1, 1]
  let G : Fin l → Subgroup (ZMod 5)ˣ := ![Subgroup.zpowers (-1 : (ZMod 5)ˣ), ⊤]
  let instFG : ∀ k, Fintype (G k) := fun k ↦ Fintype.ofFinite (G k)
  let instFB : ∀ i, Fintype ↥(blockTorusSet (ZMod 5) m₀ m_block G i) :=
    fun i ↦ instFintypeBlockTorusSet m₀ m_block G i
  have hord : orderOf (-1 : (ZMod 5)ˣ) = 2 := by
    have h1 := (Nat.dvd_prime Nat.prime_two).mp
      (orderOf_dvd_iff_pow_eq_one.mpr (by decide : (-1 : (ZMod 5)ˣ) ^ 2 = 1))
    rcases h1 with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) (by decide : (-1 : (ZMod 5)ˣ) ≠ 1)
    · exact h2
  have hcard0 : Nat.card (G 0) = 2 := by
    have hG0 : G 0 = Subgroup.zpowers (-1 : (ZMod 5)ˣ) := rfl
    rw [congrArg (fun H : Subgroup (ZMod 5)ˣ ↦ Nat.card H) hG0,
      Nat.card_eq_fintype_card, Fintype.card_zpowers, hord]
  have hcard1 : Nat.card (G 1) = 4 := by
    have hG1 : G 1 = (⊤ : Subgroup (ZMod 5)ˣ) := rfl
    rw [congrArg (fun H : Subgroup (ZMod 5)ˣ ↦ Nat.card H) hG1,
      Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  have hG_inj : Function.Injective G := fun k₁ k₂ h ↦ by
    have hc : Nat.card (G k₁) = Nat.card (G k₂) := congrArg (fun H : Subgroup _ ↦ Nat.card H) h
    fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | (dsimp at hc; omega)
  have hG_nt : ∀ k, 1 < Fintype.card (G k) := fun k ↦ by
    rw [Fintype.card_eq_nat_card]; fin_cases k <;> dsimp <;> omega
  let L : Set (Fin (m₀ + ∑ k, m_block k) → ℕ) := {ν | ∑ i, ν i ≤ 1}
  let A : Matrix (Fin (m₀ + ∑ k, m_block k)) (Fin (m₀ + ∑ k, m_block k)) (ZMod 5) :=
    Matrix.of ![![2, 0, 0, 0], ![3, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let b : Fin (m₀ + ∑ k, m_block k) → ZMod 5 := ![1, 2, 0, 0]
  have hL : L ⊆ cartesianReducedExponents (blockTorusSet (ZMod 5) m₀ m_block G) := by
    intro ν hν; rw [Finset.mem_coe, mem_cartesianReducedExponents_iff]; intro i
    have hνi := (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ν j)) (Finset.mem_univ i)).trans hν
    have hcard_i : 2 ≤ Fintype.card ↥(blockTorusSet (ZMod 5) m₀ m_block G i) := by
      rcases hcoord : blockSubgroupCoord m₀ m_block i with _ | k
      · have hbi : blockTorusSet (ZMod 5) m₀ m_block G i = Set.univ := by
          simp [blockTorusSet_def, hcoord]
        have heq := Fintype.card_congr (Equiv.mk Subtype.val
          (fun x ↦ ⟨x, hbi ▸ Set.mem_univ x⟩) (fun _ ↦ rfl) fun _ ↦ rfl)
        rw [heq, ZMod.card]; omega
      · obtain ⟨t, rfl⟩ := (blockSubgroupCoord_eq_some_iff m₀ m_block i k).mp hcoord
        rw [Fintype.card_eq_nat_card]
        have heq := congrArg (fun S : Set (ZMod 5) ↦ Nat.card S)
          (blockTorusSet_natAdd_finSigmaFinEquiv (ZMod 5) m₀ m_block G k t)
        rw [heq, ← Fintype.card_eq_nat_card (α := ↥(multSubgroupSet (G k))),
          card_multSubgroupSet (G k)]
        exact hG_nt k
    omega
  have hdec : IsDivisibilityClosed L := isDivisibilityClosed_sum_le 1
  have hB : HasBorelProperty L := by
    rw [hasBorelProperty_iff]; intro u hu i j hji _
    change ∑ k, borelMove u i j k ≤ 1
    rw [← pBorelMove_one_of_ne u hji.ne, sum_pBorelMove (by omega : 1 ≤ u i)]; exact hu
  have hb : ∀ i : Fin (m₀ + ∑ k, m_block k), m₀ ≤ i.1 → b i = 0 := fun i hi ↦ by
    dsimp [m₀] at hi; fin_cases i <;> dsimp at hi <;> first | omega | (dsimp [b]; decide)
  have hA_top : ∀ i j : Fin (m₀ + ∑ k, m_block k), i.1 < m₀ → m₀ ≤ j.1 → A i j = 0 := by
    intro i j hi hj; dsimp [m₀] at hi hj
    fin_cases i <;> fin_cases j <;> dsimp at hi hj <;> first | omega | (dsimp [A]; decide)
  have hA_bot : ∀ i j : Fin (m₀ + ∑ k, m_block k), m₀ ≤ i.1 → j.1 < m₀ → A i j = 0 := by
    intro i j hi hj; dsimp [m₀] at hi hj
    fin_cases i <;> fin_cases j <;> dsimp at hi hj <;> first | omega | (dsimp [A]; decide)
  have hA_id : ∀ i j : Fin (m₀ + ∑ k, m_block k),
      m₀ ≤ i.1 → m₀ ≤ j.1 → A i j = if i = j then 1 else 0 := by
    intro i j hi hj; dsimp [m₀] at hi hj
    fin_cases i <;> fin_cases j <;> dsimp at hi hj <;> first | omega | (dsimp [A]; decide)
  let A₀ : Matrix (Fin m₀) (Fin m₀) (ZMod 5) := Matrix.of fun i j : Fin m₀ ↦
    A (Fin.castAdd (∑ k : Fin l, m_block k) i) (Fin.castAdd (∑ k : Fin l, m_block k) j)
  have hA₀_lt : Matrix.IsLowerTriangular A₀ := by
    intro i j hij; have hij' : i.1 < j.1 := hij
    fin_cases i <;> fin_cases j <;> dsimp at hij' <;> first | omega | (dsimp [A₀, A]; decide)
  have hA₀_unit : IsUnit A₀.det := by
    rw [(by rw [Matrix.det_fin_two]; decide : A₀.det = 2)]
    exact isUnit_iff_ne_zero.mpr (by decide)
  have hperm := theorem18_repaired_blockTorus_isAffinePermutation (F := ZMod 5)
    hG_inj hG_nt hL hdec hB hb hA_top hA_bot hA_id hA₀_lt hA₀_unit
  have hdim : 1 < Module.finrank (ZMod 5)
      (cartesianCode (blockTorusSet (ZMod 5) m₀ m_block G) L) := by
    rw [finrank_cartesianCode (blockTorusSet (ZMod 5) m₀ m_block G) hL]
    have hsub : ({(0 : Fin (m₀ + ∑ k, m_block k) → ℕ), Pi.single 0 1} :
        Finset (Fin (m₀ + ∑ k, m_block k) → ℕ)) ⊆
        (cartesianReducedExponents (blockTorusSet (ZMod 5) m₀ m_block G)).filter (· ∈ L) := by
      intro ν hν
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at hν ⊢
      rcases hν with rfl | rfl <;> exact ⟨hL (by simp [L]), by simp [L]⟩
    have hne0 : (0 : Fin (m₀ + ∑ k, m_block k) → ℕ) ≠ Pi.single 0 1 := fun h ↦ by
      have h0 := congrFun h 0; simp at h0
    have hL_eq : L = ↑((cartesianReducedExponents (blockTorusSet (ZMod 5) m₀ m_block G)).filter
        (· ∈ L)) := by
      ext ν; simp only [Finset.mem_coe, Finset.mem_filter]; exact iff_and_self.mpr fun hν ↦ hL hν
    rw [hL_eq, Set.ncard_coe_finset]
    have hle := Finset.card_le_card hsub; rw [Finset.card_pair hne0] at hle; omega
  exact ⟨m₀, l, m_block, G, instFG, instFB, L, A, b,
    by decide, by decide, hG_inj, hG_nt, hL, hdec, hB, hperm, hdim⟩

end Witness

end BlockTorusInvariance

end Papers.arxiv_2405_08112
