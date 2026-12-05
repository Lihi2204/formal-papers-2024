module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On CLT and non-CLT
   groups", arXiv:2403.05774, https://arxiv.org/abs/2403.05774, DOI:
   https://doi.org/10.1007/s10231-024-01450-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.CLT
public import PaperLib.GroupTheory.Subgroup.IsoConjClasses
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.NatDivisors

import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Subgroup-Order Counts, CLT-Degrees, and Foundational Properties

This module formalizes the subgroup-order count $D(G)$, the CLT-degree
$d_{\mathrm{CLT}}(G) = D(G) / \tau(|G|)$, the unit-interval, coprime-product, and normal-quotient
properties, the subgroup-isomorphism upper bound, and exact small-group evaluations from Section 1
of Marius Tărnăuceanu, *On CLT and non-CLT groups* (`arXiv:2403.05774`), proved unconditionally
under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2403_05774`:
* `subgroupOrderCount`, `subgroupOrderCount_def`, `subgroupOrderCount_eq_card_filter`,
  `one_le_subgroupOrderCount`, `subgroupOrderCount_le_card_divisors`,
  `subgroupOrderCount_eq_card_divisors_iff`, `subgroupOrderCount_congr`: subgroup-order count
  $D(G)$, divisor bounds, CLT characterization, and isomorphism invariance.
* `cltDegree`, `cltDegree_def`, `cltDegree_congr`, `cltDegree_pos`, `cltDegree_le_one`,
  `cltDegree_mem_Icc`, `cltDegree_eq_one_iff`, `cltDegree_lt_one_iff`: CLT-degree
  $d_{\mathrm{CLT}}(G)$, isomorphism invariance, unit-interval range, and CLT criteria.
* `subgroupOrderCount_prod_of_coprime`, `cltDegree_prod_of_coprime`,
  `subgroupOrderCount_pi_of_pairwise_coprime`, `cltDegree_pi_of_pairwise_coprime`:
  multiplicativity across binary and finite indexed coprime direct products.
* `subgroupOrderCount_quotient_le`, `cltDegree_quotient_le`,
  `subgroupOrderCount_le_natCard_isoClasses`, `subgroupOrderCount_perm_fin_three`,
  `cltDegree_perm_fin_three`, `subgroupOrderCount_alternatingGroup_fin_four`,
  `cltDegree_alternatingGroup_fin_four`, `cltDegree_alternatingGroup_fin_four_prod_zmod_five`,
  `cltDegree_lt_one_alternatingGroup_fin_five`: quotient bounds, subgroup-isomorphism bound, and
  concrete $S_3$, $A_4$, $A_4 \times C_5$, and $A_5$ evaluations.

## Source correspondence

* `main.tex` (`arXiv:2403.05774`, Section 1; no `\label` anchors):
  * Lines 69--74 ($D(G)$ and $d_{\mathrm{CLT}}(G)$): `subgroupOrderCount`, `subgroupOrderCount_def`,
    `subgroupOrderCount_eq_card_filter`, `one_le_subgroupOrderCount`,
    `subgroupOrderCount_le_card_divisors`, `subgroupOrderCount_eq_card_divisors_iff`, `cltDegree`,
    `cltDegree_def`, `subgroupOrderCount_congr`, `cltDegree_congr`.
  * Lines 76--81 (first three properties of $d_{\mathrm{CLT}}$): `cltDegree_pos`,
    `cltDegree_le_one`, `cltDegree_mem_Icc`, `cltDegree_eq_one_iff`, `cltDegree_lt_one_iff`,
    `subgroupOrderCount_prod_of_coprime`, `cltDegree_prod_of_coprime`,
    `subgroupOrderCount_pi_of_pairwise_coprime`, `cltDegree_pi_of_pairwise_coprime`,
    `subgroupOrderCount_quotient_le`, `cltDegree_quotient_le`.
  * Lines 51--55, 88, 118--121 (subgroup-isomorphism inequality and small-group witnesses):
    `subgroupOrderCount_le_natCard_isoClasses`, `subgroupOrderCount_perm_fin_three`,
    `cltDegree_perm_fin_three`, `subgroupOrderCount_alternatingGroup_fin_four`,
    `cltDegree_alternatingGroup_fin_four`, `cltDegree_alternatingGroup_fin_four_prod_zmod_five`,
    `cltDegree_lt_one_alternatingGroup_fin_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05774

/-! ### 1. Subgroup-Order Count, CLT-Degree, and Isomorphism Invariance -/

/-- The subgroup-order count $D(G)$ of a group $G$, equal to the number of divisors of
$\lvert G \rvert$ realized as the cardinality of at least one subgroup of $G$. -/
noncomputable def subgroupOrderCount (G : Type*) [Group G] : ℕ := by
  classical
  exact ((Nat.card G).divisors.filter fun d ↦ ∃ H : Subgroup G, Nat.card H = d).card

/-- Definitional expansion of `subgroupOrderCount`. -/
theorem subgroupOrderCount_def (G : Type*) [Group G] :
    subgroupOrderCount G = by
      classical
      exact ((Nat.card G).divisors.filter fun d ↦ ∃ H : Subgroup G, Nat.card H = d).card := by rfl

/-- Evaluation of `subgroupOrderCount` against any `DecidablePred` instance. -/
theorem subgroupOrderCount_eq_card_filter (G : Type*) [Group G]
    [DecidablePred fun d : ℕ ↦ ∃ H : Subgroup G, Nat.card H = d] :
    subgroupOrderCount G =
      ((Nat.card G).divisors.filter fun d ↦ ∃ H : Subgroup G, Nat.card H = d).card := by
  rw [subgroupOrderCount_def]; congr 1; ext d; simp

/-- Every finite group realizes at least one subgroup order, namely $1 = \lvert \bot \rvert$. -/
theorem one_le_subgroupOrderCount (G : Type*) [Group G] [Finite G] :
    1 ≤ subgroupOrderCount G := by
  rw [subgroupOrderCount_def]; classical
  exact Finset.card_pos.mpr
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr Nat.card_pos.ne', ⟨⊥, Subgroup.card_bot⟩⟩⟩

/-- The subgroup-order count $D(G)$ is at most the number of divisors of $\lvert G \rvert$. -/
theorem subgroupOrderCount_le_card_divisors (G : Type*) [Group G] :
    subgroupOrderCount G ≤ (Nat.card G).divisors.card := by
  rw [subgroupOrderCount_def]; classical exact Finset.card_filter_le _ _

/-- A finite group $G$ is CLT if and only if $D(G)$ equals the number of divisors of
$\lvert G \rvert$. -/
theorem subgroupOrderCount_eq_card_divisors_iff (G : Type*) [Group G] [Finite G] :
    subgroupOrderCount G = (Nat.card G).divisors.card ↔ Group.IsCLT G := by
  rw [subgroupOrderCount_def, Group.isCLT_iff]; classical
  rw [Finset.card_filter_eq_iff]
  exact ⟨fun h d hd ↦ h d (Nat.mem_divisors.mpr ⟨hd, Nat.card_pos.ne'⟩),
    fun h d hd ↦ h d (Nat.dvd_of_mem_divisors hd)⟩

/-- The CLT-degree $d_{\mathrm{CLT}}(G) = D(G) / \tau(\lvert G \rvert) \in \mathbb{R}$ of a group
$G$, defined as the ratio of realized subgroup orders to all divisors of $\lvert G \rvert$. -/
noncomputable def cltDegree (G : Type*) [Group G] : ℝ :=
  (subgroupOrderCount G : ℝ) / ((Nat.card G).divisors.card : ℝ)

/-- Definitional expansion of `cltDegree`. -/
theorem cltDegree_def (G : Type*) [Group G] :
    cltDegree G = (subgroupOrderCount G : ℝ) / ((Nat.card G).divisors.card : ℝ) := by rfl

/-- Group isomorphisms preserve `subgroupOrderCount`. -/
theorem subgroupOrderCount_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    subgroupOrderCount G = subgroupOrderCount H := by
  rw [subgroupOrderCount_def, subgroupOrderCount_def, Nat.card_congr e.toEquiv]; congr 1
  classical
  exact Finset.filter_congr fun _ _ ↦ ⟨fun ⟨K, hK⟩ ↦ ⟨K.map e.toMonoidHom,
    (Nat.card_congr (K.equivMapOfInjective e.toMonoidHom e.injective).toEquiv).symm.trans hK⟩,
    fun ⟨K, hK⟩ ↦ ⟨K.map e.symm.toMonoidHom, (Nat.card_congr
      (K.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).toEquiv).symm.trans hK⟩⟩

/-- Group isomorphisms preserve `cltDegree`. -/
theorem cltDegree_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    cltDegree G = cltDegree H := by
  rw [cltDegree_def, cltDegree_def, subgroupOrderCount_congr e, Nat.card_congr e.toEquiv]

/-! ### 2. Unit-Interval Bounds and Characterization of CLT Groups -/

/-- For every finite group $G$, $d_{\mathrm{CLT}}(G) > 0$. -/
theorem cltDegree_pos (G : Type*) [Group G] [Finite G] : 0 < cltDegree G := by
  rw [cltDegree_def]
  exact div_pos (Nat.cast_pos.mpr (one_le_subgroupOrderCount G))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr Nat.card_pos.ne')))

/-- For every group $G$, $d_{\mathrm{CLT}}(G) \le 1$. -/
theorem cltDegree_le_one (G : Type*) [Group G] : cltDegree G ≤ 1 := by
  rw [cltDegree_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (subgroupOrderCount_le_card_divisors G))
    (Nat.cast_nonneg _)

/-- For every finite group $G$, $d_{\mathrm{CLT}}(G) \in [0, 1]$. -/
theorem cltDegree_mem_Icc (G : Type*) [Group G] [Finite G] :
    cltDegree G ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(cltDegree_pos G).le, cltDegree_le_one G⟩

/-- A finite group $G$ is CLT if and only if $d_{\mathrm{CLT}}(G) = 1$. -/
theorem cltDegree_eq_one_iff (G : Type*) [Group G] [Finite G] :
    cltDegree G = 1 ↔ Group.IsCLT G := by
  rw [cltDegree_def]
  have hden : ((Nat.card G).divisors.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr Nat.card_pos.ne')).ne'
  rw [div_eq_one_iff_eq hden, Nat.cast_inj, subgroupOrderCount_eq_card_divisors_iff]

/-- A finite group $G$ is non-CLT if and only if $d_{\mathrm{CLT}}(G) < 1$. -/
theorem cltDegree_lt_one_iff (G : Type*) [Group G] [Finite G] :
    cltDegree G < 1 ↔ ¬ Group.IsCLT G := by
  rw [lt_iff_le_and_ne, and_iff_right (cltDegree_le_one G), ne_eq,
    not_congr (cltDegree_eq_one_iff G)]

/-! ### 3. Multiplicativity Across Coprime Direct Products -/

private lemma exists_subgroup_card_mul_of_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (H : Subgroup (G₁ × G₂)) :
    ∃ (H₁ : Subgroup G₁) (H₂ : Subgroup G₂), Nat.card H = Nat.card H₁ * Nat.card H₂ := by
  let φ : H →* G₁ := (MonoidHom.fst G₁ G₂).comp H.subtype
  let ψ : φ.ker →* G₂ := ((MonoidHom.snd G₁ G₂).comp H.subtype).comp φ.ker.subtype
  have hψ : Function.Injective ψ := (injective_iff_map_eq_one ψ).mpr fun x hx₂ ↦
    Subtype.ext (Subtype.ext (Prod.ext x.2 hx₂))
  refine ⟨φ.range, ψ.range, ?_⟩
  rw [← Subgroup.card_ker_mul_card_range φ,
    Nat.card_congr (MonoidHom.ofInjective hψ).toEquiv, mul_comm]

/-- Subgroup-order counts multiply across direct products of finite groups of coprime orders. -/
theorem subgroupOrderCount_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) :
    subgroupOrderCount (G₁ × G₂) = subgroupOrderCount G₁ * subgroupOrderCount G₂ := by
  classical
  rw [subgroupOrderCount_def, subgroupOrderCount_def, subgroupOrderCount_def]
  let S₁ := (Nat.card G₁).divisors.filter fun d₁ ↦ ∃ H₁ : Subgroup G₁, Nat.card H₁ = d₁
  let S₂ := (Nat.card G₂).divisors.filter fun d₂ ↦ ∃ H₂ : Subgroup G₂, Nat.card H₂ = d₂
  let S₁₂ := (Nat.card (G₁ × G₂)).divisors.filter
    fun d ↦ ∃ H : Subgroup (G₁ × G₂), Nat.card H = d
  have hS_eq : S₁₂ = (S₁ ×ˢ S₂).image fun p : ℕ × ℕ ↦ p.1 * p.2 := by
    ext d
    simp only [S₁₂, S₁, S₂, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Nat.mem_divisors, Nat.card_prod]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨H, rfl⟩⟩
      obtain ⟨H₁, H₂, hcard⟩ := exists_subgroup_card_mul_of_prod H
      exact ⟨(Nat.card H₁, Nat.card H₂), ⟨⟨⟨Subgroup.card_subgroup_dvd_card H₁,
        Nat.card_pos.ne'⟩, ⟨H₁, rfl⟩⟩, ⟨⟨Subgroup.card_subgroup_dvd_card H₂,
        Nat.card_pos.ne'⟩, ⟨H₂, rfl⟩⟩⟩, hcard.symm⟩
    · rintro ⟨⟨d₁, d₂⟩, ⟨⟨⟨hd₁, _⟩, ⟨H₁, rfl⟩⟩, ⟨⟨hd₂, _⟩, ⟨H₂, rfl⟩⟩⟩, rfl⟩
      exact ⟨⟨mul_dvd_mul hd₁ hd₂, mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'⟩,
        ⟨H₁.prod H₂, (Nat.card_congr (H₁.prodEquiv H₂).toEquiv).trans (Nat.card_prod H₁ H₂)⟩⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * p.2) ↑(S₁ ×ˢ S₂) :=
    hcop.mul_injOn_divisors.mono
      (Finset.coe_subset.mpr (Finset.product_subset_product (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)))
  change S₁₂.card = S₁.card * S₂.card
  rw [hS_eq, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- The CLT-degree is multiplicative across direct products of finite groups of coprime orders. -/
theorem cltDegree_prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) :
    cltDegree (G₁ × G₂) = cltDegree G₁ * cltDegree G₂ := by
  rw [cltDegree_def, cltDegree_def, cltDegree_def, subgroupOrderCount_prod_of_coprime hcop,
    Nat.card_prod, hcop.card_divisors_mul, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

private noncomputable def piInsertMulEquiv {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ i, Group (G i)] {a : ι} {s : Finset ι} (ha : a ∉ s) :
    (∀ i : ↥(insert a s), G i) ≃* G a × (∀ i : ↥s, G i) where
  toFun f := (f ⟨a, Finset.mem_insert_self a s⟩,
    fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun p i :=
    if h : i.1 = a then cast (congrArg G h.symm) p.1
    else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv f := funext fun ⟨i, _⟩ ↦ by
    dsimp only; by_cases h : i = a <;> [subst h; skip] <;> simp [*]
  right_inv p := Prod.ext (by simp)
    (funext fun ⟨i, hi⟩ ↦ by simp [ne_of_mem_of_not_mem hi ha])
  map_mul' _ _ := Prod.ext rfl rfl

private lemma coprime_insert_pi {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    {a : ι} {s : Finset ι} (ha : a ∉ s)
    (hcop : (↑(insert a s) : Set ι).Pairwise
      fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    Nat.Coprime (Nat.card (G a)) (Nat.card (∀ i : ↥s, G i)) := by
  rw [Nat.card_pi]
  exact Nat.Coprime.prod_right fun i _ ↦
    hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem i.2)
      (ne_of_mem_of_not_mem i.2 ha).symm

private lemma subgroupOrderCount_and_card_divisors_pi_finset {ι : Type*} (s : Finset ι)
    (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    subgroupOrderCount (∀ i : ↥s, G i) = (∏ i ∈ s, subgroupOrderCount (G i)) ∧
      (Nat.card (∀ i : ↥s, G i)).divisors.card = ∏ i ∈ s, (Nat.card (G i)).divisors.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : Subsingleton (∀ i : ↥(∅ : Finset ι), G i) :=
      ⟨fun _ _ ↦ funext fun ⟨i, hi⟩ ↦ absurd hi (Finset.notMem_empty i)⟩
    refine ⟨?_, by rw [Finset.prod_empty, Nat.card_unique]; decide⟩
    rw [Finset.prod_empty]
    exact le_antisymm ((subgroupOrderCount_le_card_divisors _).trans_eq
      (by rw [Nat.card_unique]; decide)) (one_le_subgroupOrderCount _)
  | @insert a s ha ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
    have hcop_a := coprime_insert_pi G ha hcop
    exact ⟨by rw [subgroupOrderCount_congr (piInsertMulEquiv G ha),
        subgroupOrderCount_prod_of_coprime hcop_a, ih₁, Finset.prod_insert ha],
      by rw [Nat.card_congr (piInsertMulEquiv G ha).toEquiv, Nat.card_prod,
        hcop_a.card_divisors_mul, ih₂, Finset.prod_insert ha]⟩

private def piUnivMulEquiv {ι : Type*} [Fintype ι] (G : ι → Type*) [∀ i, Group (G i)] :
    (∀ i, G i) ≃* (∀ i : ↥(Finset.univ : Finset ι), G i) :=
  { toFun := fun f i ↦ f i.1, invFun := fun g i ↦ g ⟨i, Finset.mem_univ i⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }

/-- Subgroup-order counts multiply over finite indexed direct products of finite groups of
pairwise coprime orders. -/
theorem subgroupOrderCount_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    subgroupOrderCount (∀ i, G i) = ∏ i, subgroupOrderCount (G i) := by
  rw [subgroupOrderCount_congr (piUnivMulEquiv G)]
  exact (subgroupOrderCount_and_card_divisors_pi_finset Finset.univ G
    fun i _ j _ hij ↦ hcop hij).1

/-- The CLT-degree multiplies over finite indexed direct products of finite groups of pairwise
coprime orders. -/
theorem cltDegree_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    cltDegree (∀ i, G i) = ∏ i, cltDegree (G i) := by
  rw [cltDegree_def, subgroupOrderCount_pi_of_pairwise_coprime G hcop,
    Nat.card_congr (piUnivMulEquiv G).toEquiv,
    (subgroupOrderCount_and_card_divisors_pi_finset Finset.univ G fun i _ j _ hij ↦ hcop hij).2,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  rfl

/-! ### 4. Normal-Subgroup Quotient Bounds -/

/-- For any normal subgroup $N \trianglelefteq G$ of a finite group $G$, the subgroup-order count
of $G / N$ is at most that of $G$. -/
theorem subgroupOrderCount_quotient_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    subgroupOrderCount (G ⧸ N) ≤ subgroupOrderCount G := by
  classical
  rw [subgroupOrderCount_def, subgroupOrderCount_def]
  let q := QuotientGroup.mk' N
  let S_Q := (Nat.card (G ⧸ N)).divisors.filter
    fun d' ↦ ∃ K' : Subgroup (G ⧸ N), Nat.card K' = d'
  let S_G := (Nat.card G).divisors.filter fun d ↦ ∃ K : Subgroup G, Nat.card K = d
  have hcardG : Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
    N.card_eq_card_quotient_mul_card_subgroup
  have hsub : S_Q.image (· * Nat.card N) ⊆ S_G := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hd'_div, K', rfl⟩ := Finset.mem_filter.mp hd'
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hcardG ▸ mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd'_div) _, Nat.card_pos.ne'⟩,
      ⟨K'.comap q, mul_right_cancel₀ K'.index_ne_zero_of_finite ?_⟩⟩
    calc
      Nat.card ↥(K'.comap q) * K'.index
        = Nat.card ↥(K'.comap q) * (K'.comap q).index := by
            rw [K'.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]
      _ = Nat.card (G ⧸ N) * Nat.card N := (K'.comap q).card_mul_index.trans hcardG
      _ = (Nat.card K' * K'.index) * Nat.card N := by rw [K'.card_mul_index]
      _ = (Nat.card K' * Nat.card N) * K'.index := by ring
  exact (Finset.card_image_of_injective S_Q (mul_left_injective₀ Nat.card_pos.ne')).symm.trans_le
    (Finset.card_le_card hsub)

/-- For any normal subgroup $N \trianglelefteq G$ of a finite group $G$,
$d_{\mathrm{CLT}}(G / N) \le \frac{\tau(|G|)}{\tau(|G| / |N|)}\, d_{\mathrm{CLT}}(G)$. -/
theorem cltDegree_quotient_le {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    cltDegree (G ⧸ N) ≤ ((Nat.card G).divisors.card : ℝ) /
      ((Nat.card G / Nat.card N).divisors.card : ℝ) * cltDegree G := by
  have hcardQ : Nat.card (G ⧸ N) = Nat.card G / Nat.card N :=
    Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' N.card_eq_card_quotient_mul_card_subgroup.symm
  have hG_pos : (0 : ℝ) < ((Nat.card G).divisors.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr Nat.card_pos.ne'))
  have hQ_pos : (0 : ℝ) < ((Nat.card G / Nat.card N).divisors.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (hcardQ ▸ Nat.card_pos.ne')))
  rw [cltDegree_def, cltDegree_def, hcardQ]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (subgroupOrderCount_quotient_le N))
    hQ_pos.le).trans_eq (by field_simp [hG_pos.ne', hQ_pos.ne'])

/-! ### 5. Subgroup-Isomorphism Bound and Small-Group Evaluations -/

/-- In every finite group $G$, $D(G)$ is at most the number of subgroup isomorphism classes. -/
theorem subgroupOrderCount_le_natCard_isoClasses (G : Type*) [Group G] [Finite G] :
    subgroupOrderCount G ≤ Nat.card (Subgroup.IsoClasses G) := by
  classical
  rw [subgroupOrderCount_def]
  let ord : Subgroup.IsoClasses G → ℕ :=
    Quotient.lift (fun H : Subgroup G ↦ Nat.card H) fun _ _ ⟨e⟩ ↦ Nat.card_congr e.toEquiv
  let inst := Fintype.ofFinite (Subgroup.IsoClasses G)
  have hsub : ((Nat.card G).divisors.filter fun d ↦ ∃ H : Subgroup G, Nat.card H = d) ⊆
      inst.elems.image ord := fun d hd ↦ by
    obtain ⟨_, H, rfl⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_image.mpr
      ⟨Subgroup.IsoClasses.mk H, inst.complete _, by simp [ord, Subgroup.IsoClasses.mk_def]⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_eq
    (@Nat.card_eq_fintype_card (Subgroup.IsoClasses G) inst).symm

/-- Exact subgroup-order count on $S_3$: all $4$ divisors of $6$ occur as subgroup orders. -/
theorem subgroupOrderCount_perm_fin_three : subgroupOrderCount (Equiv.Perm (Fin 3)) = 4 := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  rw [(subgroupOrderCount_eq_card_divisors_iff _).mpr Group.isCLT_perm_fin_three, hcard]; decide

/-- Exact CLT-degree on $S_3$: $d_{\mathrm{CLT}}(S_3) = 1$. -/
theorem cltDegree_perm_fin_three : cltDegree (Equiv.Perm (Fin 3)) = 1 :=
  (cltDegree_eq_one_iff _).mpr Group.isCLT_perm_fin_three

/-- Exact subgroup-order count on $A_4$: the realized subgroup orders are $\{1, 2, 3, 4, 12\}$,
giving $D(A_4) = 5$. -/
theorem subgroupOrderCount_alternatingGroup_fin_four :
    subgroupOrderCount (alternatingGroup (Fin 4)) = 5 := by
  classical
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  rw [subgroupOrderCount_eq_card_filter, hcardA4]
  have h2 : ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Sylow.exists_subgroup_card_pow_prime 2 (n := 1) (hcardA4 ▸ by decide)
  have h3 : ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact Sylow.exists_subgroup_card_pow_prime 3 (n := 1) (hcardA4 ▸ by decide)
  have h4 : ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = 4 :=
    ⟨alternatingGroup.kleinFour (Fin 4), alternatingGroup.kleinFour_card_of_card_eq_four (by simp)⟩
  have hfilter : ((12 : ℕ).divisors.filter
      fun d ↦ ∃ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H = d) = {1, 2, 3, 4, 12} := by
    rw [show (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} by decide]; ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hd, hex⟩ ↦ ?_, ?_⟩
    · rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd hex alternatingGroup.not_exists_subgroup_card_six_fin_four | simp
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨by simp, ⟨⊥, Subgroup.card_bot⟩⟩
      · exact ⟨by simp, h2⟩
      · exact ⟨by simp, h3⟩
      · exact ⟨by simp, h4⟩
      · exact ⟨by simp, ⟨⊤, Subgroup.card_top.trans hcardA4⟩⟩
  rw [hfilter]; decide

/-- Exact CLT-degree on $A_4$: $d_{\mathrm{CLT}}(A_4) = 5 / 6$. -/
theorem cltDegree_alternatingGroup_fin_four : cltDegree (alternatingGroup (Fin 4)) = 5 / 6 := by
  have hdiv : (Nat.card (alternatingGroup (Fin 4))).divisors.card = 6 := by
    rw [alternatingGroup.card_of_card_eq_four (by simp)]; decide
  rw [cltDegree_def, subgroupOrderCount_alternatingGroup_fin_four, hdiv]; norm_num

/-- Coprime direct-product CLT-degree evaluation: $d_{\mathrm{CLT}}(A_4 \times C_5) = 5 / 6$. -/
theorem cltDegree_alternatingGroup_fin_four_prod_zmod_five :
    cltDegree (alternatingGroup (Fin 4) × Multiplicative (ZMod 5)) = 5 / 6 := by
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four (by simp)
  have hcard5 : Nat.card (Multiplicative (ZMod 5)) = 5 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hcop : Nat.Coprime (Nat.card (alternatingGroup (Fin 4)))
      (Nat.card (Multiplicative (ZMod 5))) := by rw [hcardA4, hcard5]; decide
  have hC5 : cltDegree (Multiplicative (ZMod 5)) = 1 :=
    (cltDegree_eq_one_iff _).mpr Group.IsCLT.of_isMulCommutative
  rw [cltDegree_prod_of_coprime hcop, cltDegree_alternatingGroup_fin_four, hC5, mul_one]

/-- Strict CLT-degree bound on the non-solvable simple group $A_5$: $d_{\mathrm{CLT}}(A_5) < 1$. -/
theorem cltDegree_lt_one_alternatingGroup_fin_five :
    cltDegree (alternatingGroup (Fin 5)) < 1 :=
  (cltDegree_lt_one_iff _).mpr alternatingGroup.not_isCLT_fin_five

end Papers.arxiv_2403_05774

end
