module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "A remark on the number of
automorphisms of finite abelian groups", arXiv:2412.18640 (v1), https://arxiv.org/abs/2412.18640v1.
Original paper copyright (c) 2024 Marius Tărnăuceanu, licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound
import PaperLib.GroupTheory.FiniteAbelian.HillarRhea
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Positivity

/-!
# Automorphism-Order Ratios of Finite Groups and Elementary Abelian $2$-Group Asymptotics

Algebraic and asymptotic theory of the automorphism-order ratio $f(G) = |\mathrm{Aut}(G)| / |G|$
and the automorphism-totient ratio $f'(G) = |\mathrm{Aut}(G)| / \varphi(|G|)$ from Marius
Tărnăuceanu, *A remark on the number of automorphisms of finite abelian groups*
(`arXiv:2412.18640v1`):

1. **Automorphism-order and automorphism-totient ratios**: `Group.autOrderRatio`,
   `AddGroup.autOrderRatio`, and `Group.autTotientRatio`, together with isomorphism invariance,
   multiplicative-additive compatibility, universe-lifting invariance, positivity on finite groups,
   evaluation on subsingleton groups, and the lower bound $1 \le f'(G)$ on finite commutative
   groups.
2. **Universe-polymorphic image sets**: `CommGroup.autOrderRatioSet` ($\mathrm{Im}(f)$ across finite
   abelian groups), `CommGroup.oddAutOrderRatioSet` ($\mathrm{Im}(f|_{Ab_0'})$ across finite
   abelian groups of odd order), and `AddCommGroup.autOrderRatioSet`, with universe-invariance
   identities `CommGroup.autOrderRatioSet_univ_eq` and `CommGroup.oddAutOrderRatioSet_univ_eq`.
3. **Coprime direct-product multiplicativity**: `Group.autOrderRatio_prod_of_coprime` for arbitrary
   groups of coprime natural cardinalities (in particular finite groups of coprime orders), its
   additive counterpart, and pairwise-coprime finite indexed product formulas.
4. **Cyclic groups and products of prime-order cyclic groups**:
   `IsCyclic.autOrderRatio_eq_totient_div`, `Group.autOrderRatio_multiplicative_zmod_prime`,
   `Group.autOrderRatio_pi_multiplicative_zmod_primes`, and membership of finite Euler-type products
   $\prod_{p \in I} (p - 1)/p$ in $\mathrm{Im}(f) \cap [0, 1]$ and
   $\mathrm{Im}(f|_{Ab_0'}) \cap [0, 1]$.
5. **Elementary abelian $2$-groups $C_2^n$ and divergence**: the explicit group isomorphism
   `Group.mulAutElemAbelianTwoEquivGL` ($\mathrm{Aut}(C_2^n) \simeq_* \mathrm{GL}_n(\mathbb{F}_2)$),
   exact formulas for $|\mathrm{Aut}(C_2^n)|$ and $f(C_2^n)$, divergence
   $\lim_{n \to \infty} f(C_2^n) = \infty$ (`Group.tendsto_autOrderRatio_elemAbelianTwo_atTop`),
   and concrete benchmark and sharpness witnesses.

## Main declarations

- **Ratios and basic bounds**: `Group.autOrderRatio`, `AddGroup.autOrderRatio`,
  `Group.autTotientRatio`, `Group.autOrderRatio_congr`, `AddGroup.autOrderRatio_congr`,
  `Group.autTotientRatio_congr`, `Group.autOrderRatio_multiplicative`,
  `AddGroup.autOrderRatio_additive`, `Group.autOrderRatio_ulift`, `AddGroup.autOrderRatio_ulift`,
  `Group.autOrderRatio_subsingleton`, `Group.autOrderRatio_pos`, `AddGroup.autOrderRatio_pos`,
  `Group.autTotientRatio_pos`, `CommGroup.one_le_autTotientRatio`,
  `CommGroup.totient_div_card_le_autOrderRatio`.
- **Image sets**: `CommGroup.autOrderRatioSet`, `CommGroup.oddAutOrderRatioSet`,
  `AddCommGroup.autOrderRatioSet`, `CommGroup.autOrderRatioSet_univ_eq`,
  `CommGroup.oddAutOrderRatioSet_univ_eq`, `AddCommGroup.autOrderRatioSet_eq_commGroup`,
  `CommGroup.autOrderRatioSet_subset_Ioi`, `CommGroup.zero_notMem_autOrderRatioSet`,
  `CommGroup.one_mem_oddAutOrderRatioSet`, `CommGroup.one_mem_autOrderRatioSet`.
- **Coprime multiplicativity**: `Group.autOrderRatio_prod_of_coprime`,
  `AddGroup.autOrderRatio_prod_of_coprime`, `Group.autOrderRatio_pi_of_pairwise_coprime`,
  `AddGroup.autOrderRatio_pi_of_pairwise_coprime`.
- **Prime-order cyclic products**: `IsCyclic.autOrderRatio_eq_totient_div`,
  `Group.autOrderRatio_multiplicative_zmod_prime`,
  `Group.autOrderRatio_pi_multiplicative_zmod_primes`,
  `Group.autOrderRatio_pi_multiplicative_zmod_indexed_primes`,
  `Group.odd_card_pi_multiplicative_zmod_of_odd`,
  `CommGroup.prod_prime_sub_one_div_mem_autOrderRatioSet_inter_Icc`,
  `CommGroup.prod_odd_prime_sub_one_div_mem_oddAutOrderRatioSet_inter_Icc`,
  `CommGroup.prod_indexed_prime_sub_one_div_mem_autOrderRatioSet_inter_Icc`,
  `CommGroup.prod_indexed_odd_prime_sub_one_div_mem_oddAutOrderRatioSet_inter_Icc`.
- **Elementary abelian $2$-groups**: `Group.mulAutElemAbelianTwoEquivGL`,
  `Group.card_mulAut_elemAbelianTwo`, `Group.autOrderRatio_elemAbelianTwo`,
  `Group.tendsto_one_div_two_pow_mul_prod_atTop`,
  `Group.tendsto_autOrderRatio_elemAbelianTwo_atTop`,
  `Group.exists_elemAbelianTwo_autOrderRatio_gt`,
  `CommGroup.autOrderRatio_elemAbelianTwo_mul_mem_autOrderRatioSet`,
  `Group.autOrderRatio_elemAbelianTwo_two`, `Group.autOrderRatio_elemAbelianTwo_three`,
  `Group.autOrderRatio_zmod_two_prod_ne_mul`.

## Source correspondence

`arXiv:2412.18640v1` (`main.tex`):
- Abstract (line 63) and Section 1, displayed definitions (lines 73–86): `Group.autOrderRatio`,
  `AddGroup.autOrderRatio`, `Group.autTotientRatio`, `CommGroup.autOrderRatioSet`,
  `CommGroup.one_le_autTotientRatio`.
- Section 1, coprime multiplicativity equation (lines 96–99): `Group.autOrderRatio_prod_of_coprime`,
  `AddGroup.autOrderRatio_prod_of_coprime`, `Group.autOrderRatio_pi_of_pairwise_coprime`,
  `AddGroup.autOrderRatio_pi_of_pairwise_coprime`, `Group.autOrderRatio_zmod_two_prod_ne_mul`.
- Section 2, prime-order cyclic product identities (lines 115–120) and odd-order remark (line 145):
  `IsCyclic.autOrderRatio_eq_totient_div`, `Group.autOrderRatio_multiplicative_zmod_prime`,
  `Group.autOrderRatio_pi_multiplicative_zmod_primes`,
  `Group.autOrderRatio_pi_multiplicative_zmod_indexed_primes`, `CommGroup.oddAutOrderRatioSet`,
  `CommGroup.prod_prime_sub_one_div_mem_autOrderRatioSet_inter_Icc`,
  `CommGroup.prod_odd_prime_sub_one_div_mem_oddAutOrderRatioSet_inter_Icc`.
- Section 2, elementary abelian $2$-group isomorphism and divergence (lines 152–158):
  `Group.mulAutElemAbelianTwoEquivGL`, `Group.card_mulAut_elemAbelianTwo`,
  `Group.autOrderRatio_elemAbelianTwo`, `Group.tendsto_one_div_two_pow_mul_prod_atTop`,
  `Group.tendsto_autOrderRatio_elemAbelianTwo_atTop`,
  `Group.exists_elemAbelianTwo_autOrderRatio_gt`,
  `CommGroup.autOrderRatio_elemAbelianTwo_mul_mem_autOrderRatioSet`.

-/

public section

universe u v

namespace Papers.arxiv_2412_18640

/-! ### 1. Automorphism-order ratio $f(G) = |\mathrm{Aut}(G)| / |G|$ and totient ratio $f'(G)$ -/

namespace Group

/-- The automorphism-order ratio $f(G) = |\mathrm{Aut}(G)| / |G|$ of a group $G$, defined over
$\mathbb{R}$ via `Nat.card`. For finite groups $G$, both cardinalities are positive and this equals
the exact real ratio of the automorphism group order to the group order. -/
noncomputable def autOrderRatio (G : Type*) [Group G] : ℝ :=
  (Nat.card (MulAut G) : ℝ) / (Nat.card G : ℝ)

/-- Definitional unfolding of `Group.autOrderRatio`. -/
theorem autOrderRatio_def (G : Type*) [Group G] :
    autOrderRatio G = (Nat.card (MulAut G) : ℝ) / (Nat.card G : ℝ) := by
  rfl

/-- The automorphism-totient ratio $f'(G) = |\mathrm{Aut}(G)| / \varphi(|G|)$ of a group $G$,
comparing the automorphism group order to Euler's totient of the group order. -/
noncomputable def autTotientRatio (G : Type*) [Group G] : ℝ :=
  (Nat.card (MulAut G) : ℝ) / ((Nat.card G).totient : ℝ)

/-- Definitional unfolding of `Group.autTotientRatio`. -/
theorem autTotientRatio_def (G : Type*) [Group G] :
    autTotientRatio G = (Nat.card (MulAut G) : ℝ) / ((Nat.card G).totient : ℝ) := by
  rfl

/-- Isomorphic groups have the same automorphism-order ratio. -/
theorem autOrderRatio_congr {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    autOrderRatio G₁ = autOrderRatio G₂ := by
  rw [autOrderRatio_def, autOrderRatio_def,
    Nat.card_congr (MulAut.congr e).toEquiv, Nat.card_congr e.toEquiv]

/-- Isomorphic groups have the same automorphism-totient ratio. -/
theorem autTotientRatio_congr {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    autTotientRatio G₁ = autTotientRatio G₂ := by
  rw [autTotientRatio_def, autTotientRatio_def,
    Nat.card_congr (MulAut.congr e).toEquiv, Nat.card_congr e.toEquiv]

@[simp, grind =]
theorem autOrderRatio_ulift (G : Type v) [Group G] :
    autOrderRatio (ULift.{u} G) = autOrderRatio G :=
  autOrderRatio_congr MulEquiv.ulift

@[simp, grind =]
theorem autTotientRatio_ulift (G : Type v) [Group G] :
    autTotientRatio (ULift.{u} G) = autTotientRatio G :=
  autTotientRatio_congr MulEquiv.ulift

/-- Every subsingleton group has automorphism-order ratio equal to $1$. -/
@[simp, grind =]
theorem autOrderRatio_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    autOrderRatio G = 1 := by
  have : Unique G := uniqueOfSubsingleton 1
  have : Unique (MulAut G) :=
    { default := MulEquiv.refl G
      uniq := fun e ↦ MulEquiv.ext fun x ↦ Subsingleton.elim _ _ }
  rw [autOrderRatio_def, Nat.card_unique, Nat.card_unique]
  norm_num

/-- Every subsingleton group has automorphism-totient ratio equal to $1$. -/
@[simp, grind =]
theorem autTotientRatio_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    autTotientRatio G = 1 := by
  have : Unique G := uniqueOfSubsingleton 1
  have : Unique (MulAut G) :=
    { default := MulEquiv.refl G
      uniq := fun e ↦ MulEquiv.ext fun x ↦ Subsingleton.elim _ _ }
  rw [autTotientRatio_def, Nat.card_unique, Nat.card_unique, Nat.totient_one]
  norm_num

/-- For every finite group $G$, the automorphism-order ratio $f(G) = |\mathrm{Aut}(G)| / |G|$ is
strictly positive. -/
theorem autOrderRatio_pos {G : Type*} [Group G] [Finite G] : 0 < autOrderRatio G := by
  have : Finite (MulAut G) :=
    Finite.of_injective (fun e : MulAut G ↦ (e : G → G)) DFunLike.coe_injective
  rw [autOrderRatio_def]
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

/-- For every finite group $G$, the automorphism-totient ratio $f'(G) = |\mathrm{Aut}(G)| /
\varphi(|G|)$ is strictly positive. -/
theorem autTotientRatio_pos {G : Type*} [Group G] [Finite G] : 0 < autTotientRatio G := by
  have : Finite (MulAut G) :=
    Finite.of_injective (fun e : MulAut G ↦ (e : G → G)) DFunLike.coe_injective
  rw [autTotientRatio_def]
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr Nat.card_pos))

end Group

namespace AddGroup

/-- The automorphism-order ratio $f(A) = |\mathrm{AddAut}(A)| / |A|$ of an additive group $A$,
defined over $\mathbb{R}$ via `Nat.card`. -/
noncomputable def autOrderRatio (A : Type*) [AddGroup A] : ℝ :=
  (Nat.card (AddAut A) : ℝ) / (Nat.card A : ℝ)

/-- Definitional unfolding of `AddGroup.autOrderRatio`. -/
theorem autOrderRatio_def (A : Type*) [AddGroup A] :
    autOrderRatio A = (Nat.card (AddAut A) : ℝ) / (Nat.card A : ℝ) := by
  rfl

/-- Isomorphic additive groups have the same automorphism-order ratio. -/
theorem autOrderRatio_congr {A₁ : Type u} {A₂ : Type v} [AddGroup A₁] [AddGroup A₂]
    (e : A₁ ≃+ A₂) : autOrderRatio A₁ = autOrderRatio A₂ := by
  rw [autOrderRatio_def, autOrderRatio_def,
    Nat.card_congr (AddAut.congr e).toEquiv, Nat.card_congr e.toEquiv]

@[simp, grind =]
theorem autOrderRatio_ulift (A : Type v) [AddGroup A] :
    autOrderRatio (ULift.{u} A) = autOrderRatio A :=
  autOrderRatio_congr AddEquiv.ulift

/-- Every subsingleton additive group has automorphism-order ratio equal to $1$. -/
@[simp, grind =]
theorem autOrderRatio_subsingleton {A : Type*} [AddGroup A] [Subsingleton A] :
    autOrderRatio A = 1 := by
  have : Unique A := uniqueOfSubsingleton 0
  have : Unique (AddAut A) :=
    { default := AddEquiv.refl A
      uniq := fun e ↦ AddEquiv.ext fun x ↦ Subsingleton.elim _ _ }
  rw [autOrderRatio_def, Nat.card_unique, Nat.card_unique]
  norm_num

/-- For every finite additive group $A$, the automorphism-order ratio $f(A)$ is strictly positive.
-/
theorem autOrderRatio_pos {A : Type*} [AddGroup A] [Finite A] : 0 < autOrderRatio A := by
  have : Finite (AddAut A) :=
    Finite.of_injective (fun e : AddAut A ↦ (e : A → A)) DFunLike.coe_injective
  rw [autOrderRatio_def]
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

@[simp]
theorem autOrderRatio_additive (G : Type*) [Group G] :
    autOrderRatio (Additive G) = Group.autOrderRatio G := by
  rw [autOrderRatio_def, Group.autOrderRatio_def,
    Nat.card_congr ((AddAutAdditive G).toEquiv.trans Additive.toMul),
    Nat.card_congr Additive.toMul]

end AddGroup

namespace Group

@[simp]
theorem autOrderRatio_multiplicative (A : Type*) [AddGroup A] :
    autOrderRatio (Multiplicative A) = AddGroup.autOrderRatio A := by
  rw [autOrderRatio_def, AddGroup.autOrderRatio_def,
    Nat.card_congr ((MulAutMultiplicative A).toEquiv.trans Multiplicative.toAdd),
    Nat.card_congr Multiplicative.toAdd]

end Group

namespace CommGroup

/-- For every finite commutative group $G$, $\varphi(|G|) \le |\mathrm{Aut}(G)|$ implies
$1 \le f'(G) = |\mathrm{Aut}(G)| / \varphi(|G|)$. -/
theorem one_le_autTotientRatio {G : Type*} [CommGroup G] [Finite G] :
    1 ≤ Group.autTotientRatio G := by
  rw [Group.autTotientRatio_def, one_le_div
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr Nat.card_pos))]
  exact Nat.cast_le.mpr _root_.CommGroup.totient_card_le_card_mulAut

/-- For every finite commutative group $G$, $\varphi(|G|) / |G| \le f(G)$. -/
theorem totient_div_card_le_autOrderRatio {G : Type*} [CommGroup G] [Finite G] :
    ((Nat.card G).totient : ℝ) / (Nat.card G : ℝ) ≤ Group.autOrderRatio G := by
  rw [Group.autOrderRatio_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr _root_.CommGroup.totient_card_le_card_mulAut)
    (Nat.cast_nonneg _)

end CommGroup

/-! ### 2. Universe-polymorphic image sets $\mathrm{Im}(f)$ and $\mathrm{Im}(f|_{Ab_0'})$ -/

namespace CommGroup

/-- The image $\mathrm{Im}(f) = \{f(G) \mid G \in Ab_0\} \subseteq \mathbb{R}$ of the
automorphism-order ratio across all finite commutative groups in `Type u`. By
`CommGroup.autOrderRatioSet_univ_eq`, this set of real numbers is independent of the universe level
`u`. -/
def autOrderRatioSet : Set ℝ :=
  { r : ℝ | ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G), Group.autOrderRatio G = r }

/-- Definitional unfolding of `CommGroup.autOrderRatioSet`. -/
theorem autOrderRatioSet_def :
    autOrderRatioSet.{u} =
      { r : ℝ | ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G), Group.autOrderRatio G = r } := by
  rfl

@[simp, grind =]
theorem mem_autOrderRatioSet_iff {r : ℝ} :
    r ∈ autOrderRatioSet.{u} ↔
      ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G), Group.autOrderRatio G = r := by
  rfl

/-- The image $\mathrm{Im}(f|_{Ab_0'}) = \{f(G) \mid G \in Ab_0'\} \subseteq \mathbb{R}$ of the
automorphism-order ratio across all finite commutative groups of odd order in `Type u`. By
`CommGroup.oddAutOrderRatioSet_univ_eq`, this set of real numbers is independent of the universe
level `u`. -/
def oddAutOrderRatioSet : Set ℝ :=
  { r : ℝ | ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G),
    Odd (Nat.card G) ∧ Group.autOrderRatio G = r }

/-- Definitional unfolding of `CommGroup.oddAutOrderRatioSet`. -/
theorem oddAutOrderRatioSet_def :
    oddAutOrderRatioSet.{u} =
      { r : ℝ | ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G),
        Odd (Nat.card G) ∧ Group.autOrderRatio G = r } := by
  rfl

@[simp, grind =]
theorem mem_oddAutOrderRatioSet_iff {r : ℝ} :
    r ∈ oddAutOrderRatioSet.{u} ↔
      ∃ (G : Type u) (_ : CommGroup G) (_ : Finite G),
        Odd (Nat.card G) ∧ Group.autOrderRatio G = r := by
  rfl

/-- Every finite commutative group $G$ in `Type u` contributes $f(G)$ to
`CommGroup.autOrderRatioSet.{u}`. -/
theorem autOrderRatio_mem_autOrderRatioSet (G : Type u) [CommGroup G] [Finite G] :
    Group.autOrderRatio G ∈ autOrderRatioSet.{u} :=
  ⟨G, inferInstance, inferInstance, rfl⟩

/-- Every finite commutative group $G$ of odd order in `Type u` contributes $f(G)$ to
`CommGroup.oddAutOrderRatioSet.{u}`. -/
theorem autOrderRatio_mem_oddAutOrderRatioSet (G : Type u) [CommGroup G] [Finite G]
    (hodd : Odd (Nat.card G)) : Group.autOrderRatio G ∈ oddAutOrderRatioSet.{u} :=
  ⟨G, inferInstance, inferInstance, hodd, rfl⟩

/-- The image of $f$ on odd-order finite abelian groups is contained in the full finite abelian
image $\mathrm{Im}(f)$. -/
theorem oddAutOrderRatioSet_subset_autOrderRatioSet :
    oddAutOrderRatioSet.{u} ⊆ autOrderRatioSet.{u} := by
  rintro r ⟨G, hG, hFin, _, rfl⟩
  exact ⟨G, hG, hFin, rfl⟩

/-- Every element of $\mathrm{Im}(f)$ is strictly positive: $\mathrm{Im}(f) \subseteq (0, \infty)$.
-/
theorem autOrderRatioSet_subset_Ioi : autOrderRatioSet.{u} ⊆ Set.Ioi 0 := by
  rintro r ⟨G, hG, hFin, rfl⟩
  exact Group.autOrderRatio_pos

/-- Zero does not belong to $\mathrm{Im}(f)$ since $f(G) > 0$ for every finite group $G$. -/
theorem zero_notMem_autOrderRatioSet : (0 : ℝ) ∉ autOrderRatioSet.{u} :=
  fun h ↦ (lt_irrefl (0 : ℝ)) (autOrderRatioSet_subset_Ioi h)

/-- The ratio $1$ belongs to $\mathrm{Im}(f|_{Ab_0'})$, witnessed by the trivial group of odd order
$1$. -/
theorem one_mem_oddAutOrderRatioSet : (1 : ℝ) ∈ oddAutOrderRatioSet.{u} := by
  refine ⟨PUnit.{u + 1}, inferInstance, inferInstance, ?_, Group.autOrderRatio_subsingleton⟩
  rw [Nat.card_unique]
  exact odd_one

/-- The ratio $1$ belongs to $\mathrm{Im}(f)$. -/
theorem one_mem_autOrderRatioSet : (1 : ℝ) ∈ autOrderRatioSet.{u} :=
  oddAutOrderRatioSet_subset_autOrderRatioSet one_mem_oddAutOrderRatioSet

/-- Universe invariance of $\mathrm{Im}(f)$: every finite commutative group in `Type u` is
isomorphic to one in `Type 0` via `Shrink`, and vice versa via `ULift`. -/
theorem autOrderRatioSet_univ_eq : autOrderRatioSet.{u} = autOrderRatioSet.{0} := by
  ext r
  simp only [mem_autOrderRatioSet_iff]
  constructor
  · rintro ⟨G, hG, hFin, rfl⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
    have : Small.{0} G := ⟨Fin n, ⟨e⟩⟩
    exact ⟨Shrink.{0} G, inferInstance, Finite.of_equiv G (equivShrink G),
      Group.autOrderRatio_congr Shrink.mulEquiv⟩
  · rintro ⟨G₀, hG₀, hFin₀, rfl⟩
    exact ⟨ULift.{u} G₀, inferInstance, inferInstance, Group.autOrderRatio_ulift G₀⟩

/-- Universe invariance of $\mathrm{Im}(f|_{Ab_0'})$ across all universe levels. -/
theorem oddAutOrderRatioSet_univ_eq : oddAutOrderRatioSet.{u} = oddAutOrderRatioSet.{0} := by
  ext r
  simp only [mem_oddAutOrderRatioSet_iff]
  constructor
  · rintro ⟨G, hG, hFin, hodd, rfl⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
    have : Small.{0} G := ⟨Fin n, ⟨e⟩⟩
    refine ⟨Shrink.{0} G, inferInstance, Finite.of_equiv G (equivShrink G), ?_,
      Group.autOrderRatio_congr Shrink.mulEquiv⟩
    rwa [Nat.card_congr Shrink.mulEquiv.toEquiv]
  · rintro ⟨G₀, hG₀, hFin₀, hodd, rfl⟩
    refine ⟨ULift.{u} G₀, inferInstance, inferInstance, ?_, Group.autOrderRatio_ulift G₀⟩
    rwa [Nat.card_congr Equiv.ulift]

end CommGroup

namespace AddCommGroup

/-- The image $\{f(A) \mid A \text{ finite additive abelian group}\} \subseteq \mathbb{R}$ of the
additive automorphism-order ratio across all finite additive commutative groups in `Type u`. -/
def autOrderRatioSet : Set ℝ :=
  { r : ℝ | ∃ (A : Type u) (_ : AddCommGroup A) (_ : Finite A), AddGroup.autOrderRatio A = r }

/-- Definitional unfolding of `AddCommGroup.autOrderRatioSet`. -/
theorem autOrderRatioSet_def :
    autOrderRatioSet.{u} =
      { r : ℝ | ∃ (A : Type u) (_ : AddCommGroup A) (_ : Finite A),
        AddGroup.autOrderRatio A = r } := by
  rfl

@[simp, grind =]
theorem mem_autOrderRatioSet_iff {r : ℝ} :
    r ∈ autOrderRatioSet.{u} ↔
      ∃ (A : Type u) (_ : AddCommGroup A) (_ : Finite A), AddGroup.autOrderRatio A = r := by
  rfl

/-- Every finite additive commutative group $A$ in `Type u` contributes $f(A)$ to
`AddCommGroup.autOrderRatioSet.{u}`. -/
theorem autOrderRatio_mem_autOrderRatioSet (A : Type u) [AddCommGroup A] [Finite A] :
    AddGroup.autOrderRatio A ∈ autOrderRatioSet.{u} :=
  ⟨A, inferInstance, inferInstance, rfl⟩

/-- The image of the automorphism-order ratio over finite additive commutative groups coincides
with the image over finite multiplicative commutative groups. -/
theorem autOrderRatioSet_eq_commGroup :
    autOrderRatioSet.{u} = CommGroup.autOrderRatioSet.{u} := by
  ext r
  simp only [mem_autOrderRatioSet_iff, CommGroup.mem_autOrderRatioSet_iff]
  constructor
  · rintro ⟨A, hA, hFin, rfl⟩
    exact ⟨Multiplicative A, inferInstance, inferInstance, Group.autOrderRatio_multiplicative A⟩
  · rintro ⟨G, hG, hFin, rfl⟩
    exact ⟨Additive G, inferInstance, inferInstance, AddGroup.autOrderRatio_additive G⟩

end AddCommGroup

/-! ### 3. Coprime direct-product multiplicativity -/

namespace Group

/-- **Coprime multiplicativity of the automorphism-order ratio**: for any two groups $G_1, G_2$
(not necessarily abelian) of coprime natural cardinalities — in particular, any finite groups of
coprime orders — $f(G_1 \times G_2) = f(G_1) f(G_2)$. -/
theorem autOrderRatio_prod_of_coprime {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    (h : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) :
    autOrderRatio (G₁ × G₂) = autOrderRatio G₁ * autOrderRatio G₂ := by
  rw [autOrderRatio_def, autOrderRatio_def, autOrderRatio_def,
    MulAut.card_prod_of_coprime h, Nat.card_prod]
  push_cast
  exact mul_div_mul_comm _ _ _ _

end Group

namespace AddGroup

/-- **Coprime multiplicativity of the additive automorphism-order ratio**: for any two additive
groups $A_1, A_2$ of coprime natural cardinalities — in particular, any finite additive groups of
coprime orders — $f(A_1 \times A_2) = f(A_1) f(A_2)$. -/
theorem autOrderRatio_prod_of_coprime {A₁ : Type u} {A₂ : Type v} [AddGroup A₁] [AddGroup A₂]
    (h : Nat.Coprime (Nat.card A₁) (Nat.card A₂)) :
    autOrderRatio (A₁ × A₂) = autOrderRatio A₁ * autOrderRatio A₂ := by
  rw [autOrderRatio_def, autOrderRatio_def, autOrderRatio_def,
    AddAut.card_prod_of_coprime h, Nat.card_prod]
  push_cast
  exact mul_div_mul_comm _ _ _ _

/-- **Pairwise-coprime finite product multiplicativity for additive groups**: if a finite family of
additive groups $(A_i)_{i \in \iota}$ has pairwise coprime natural cardinalities, then
$f(\prod_{i \in \iota} A_i) = \prod_{i \in \iota} f(A_i)$. -/
theorem autOrderRatio_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, AddGroup (A i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (A i)) (Nat.card (A j))) :
    autOrderRatio (∀ i, A i) = ∏ i, autOrderRatio (A i) := by
  rw [autOrderRatio_def, AddAut.card_pi_of_pairwise_coprime A hcop, Nat.card_pi]
  simp only [autOrderRatio_def, Nat.cast_prod, Finset.prod_div_distrib]

end AddGroup

namespace Group

/-- **Pairwise-coprime finite product multiplicativity for groups**: if a finite family of groups
$(G_i)_{i \in \iota}$ has pairwise coprime natural cardinalities, then
$f(\prod_{i \in \iota} G_i) = \prod_{i \in \iota} f(G_i)$. -/
theorem autOrderRatio_pi_of_pairwise_coprime {ι : Type*} [Fintype ι] (G : ι → Type*)
    [∀ i, Group (G i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (G i)) (Nat.card (G j))) :
    autOrderRatio (∀ i, G i) = ∏ i, autOrderRatio (G i) := by
  let e : Additive (∀ i, G i) ≃+ ∀ i, Additive (G i) :=
    { toFun := fun x i ↦ Additive.ofMul (Additive.toMul x i)
      invFun := fun y ↦ Additive.ofMul (fun i ↦ Additive.toMul (y i))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hcop' : Pairwise fun i j ↦
      Nat.Coprime (Nat.card (Additive (G i))) (Nat.card (Additive (G j))) := by
    intro i j hij
    rw [Nat.card_congr Additive.toMul, Nat.card_congr Additive.toMul]
    exact hcop hij
  rw [← AddGroup.autOrderRatio_additive, AddGroup.autOrderRatio_congr e,
    AddGroup.autOrderRatio_pi_of_pairwise_coprime _ hcop']
  exact Finset.prod_congr rfl fun i _ ↦ AddGroup.autOrderRatio_additive (G i)

end Group

/-! ### 4. Cyclic groups and finite products of prime-order cyclic groups -/

namespace IsCyclic

/-- For every finite cyclic group $G$, $f(G) = \varphi(|G|) / |G|$. -/
theorem autOrderRatio_eq_totient_div (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Group.autOrderRatio G = ((Nat.card G).totient : ℝ) / (Nat.card G : ℝ) := by
  rw [Group.autOrderRatio_def, _root_.IsCyclic.card_mulAut]

end IsCyclic

namespace Group

/-- For any prime $p$, the cyclic group $C_p = \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ of
order $p$ satisfies $f(C_p) = (p - 1) / p$. -/
theorem autOrderRatio_multiplicative_zmod_prime {p : ℕ} (hp : p.Prime) :
    autOrderRatio (Multiplicative (ZMod p)) = ((p : ℝ) - 1) / (p : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclic (Multiplicative (ZMod p)) := isCyclic_multiplicative_iff.mpr inferInstance
  rw [IsCyclic.autOrderRatio_eq_totient_div, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]

end Group

namespace AddGroup

/-- For any prime $p$, the additive cyclic group $\mathbb{Z}/p\mathbb{Z}$ satisfies
$f(\mathbb{Z}/p\mathbb{Z}) = (p - 1) / p$. -/
theorem autOrderRatio_zmod_prime {p : ℕ} (hp : p.Prime) :
    autOrderRatio (ZMod p) = ((p : ℝ) - 1) / (p : ℝ) := by
  rw [← Group.autOrderRatio_multiplicative, Group.autOrderRatio_multiplicative_zmod_prime hp]

end AddGroup

namespace Group

/-- For any finite set of primes $I \subseteq \mathbb{N}$, the direct product
$\prod_{p \in I} C_p$ satisfies $f(\prod_{p \in I} C_p) = \prod_{p \in I} \frac{p - 1}{p}$. -/
theorem autOrderRatio_pi_multiplicative_zmod_primes (I : Finset ℕ) (hI : ∀ p ∈ I, p.Prime) :
    autOrderRatio (∀ p : I, Multiplicative (ZMod p.1)) =
      ∏ p ∈ I, (((p : ℝ) - 1) / (p : ℝ)) := by
  have hcop : Pairwise fun p q : I ↦
      Nat.Coprime (Nat.card (Multiplicative (ZMod p.1)))
        (Nat.card (Multiplicative (ZMod q.1))) := by
    intro p q hpq
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
    exact (Nat.coprime_primes (hI p.1 p.2) (hI q.1 q.2)).mpr (Subtype.coe_ne_coe.mpr hpq)
  rw [autOrderRatio_pi_of_pairwise_coprime _ hcop]
  calc (∏ p : I, autOrderRatio (Multiplicative (ZMod p.1)))
      = ∏ p : I, (((p.1 : ℝ) - 1) / (p.1 : ℝ)) :=
          Finset.prod_congr rfl fun p _ ↦ autOrderRatio_multiplicative_zmod_prime (hI p.1 p.2)
    _ = ∏ p ∈ I, (((p : ℝ) - 1) / (p : ℝ)) :=
          Finset.prod_coe_sort I fun p ↦ ((p : ℝ) - 1) / (p : ℝ)

/-- Indexed version of `Group.autOrderRatio_pi_multiplicative_zmod_primes`: for any finite index
set $I \subseteq \iota$ and prime-valued family $p : \iota \to \mathbb{N}$ injective on $I$,
$f(\prod_{i \in I} C_{p_i}) = \prod_{i \in I} \frac{p_i - 1}{p_i}$. -/
theorem autOrderRatio_pi_multiplicative_zmod_indexed_primes {ι : Type*} (I : Finset ι)
    (p : ι → ℕ) (hp : ∀ i ∈ I, (p i).Prime) (hinj : Set.InjOn p I) :
    autOrderRatio (∀ i : I, Multiplicative (ZMod (p i.1))) =
      ∏ i ∈ I, (((p i : ℝ) - 1) / (p i : ℝ)) := by
  have hcop : Pairwise fun i j : I ↦
      Nat.Coprime (Nat.card (Multiplicative (ZMod (p i.1))))
        (Nat.card (Multiplicative (ZMod (p j.1)))) := by
    intro i j hij
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod]
    exact (Nat.coprime_primes (hp i.1 i.2) (hp j.1 j.2)).mpr
      fun hpij ↦ hij (Subtype.ext (hinj i.2 j.2 hpij))
  rw [autOrderRatio_pi_of_pairwise_coprime _ hcop]
  calc (∏ i : I, autOrderRatio (Multiplicative (ZMod (p i.1))))
      = ∏ i : I, (((p i.1 : ℝ) - 1) / (p i.1 : ℝ)) :=
          Finset.prod_congr rfl fun i _ ↦ autOrderRatio_multiplicative_zmod_prime (hp i.1 i.2)
    _ = ∏ i ∈ I, (((p i : ℝ) - 1) / (p i : ℝ)) :=
          Finset.prod_coe_sort I fun i ↦ ((p i : ℝ) - 1) / (p i : ℝ)

/-- If $I \subseteq \mathbb{N}$ is a finite set of odd natural numbers, then the finite abelian
group $\prod_{m \in I} \mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$ has odd cardinality. -/
theorem odd_card_pi_multiplicative_zmod_of_odd (I : Finset ℕ) (hI : ∀ m ∈ I, Odd m) :
    Odd (Nat.card (∀ m : I, Multiplicative (ZMod m.1))) := by
  have hprod_odd : ∀ s : Finset ℕ, (∀ m ∈ s, Odd m) → Odd (∏ m ∈ s, m) := by
    classical
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).mul
        (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
  have : ∀ m : I, NeZero m.1 := fun m ↦ ⟨(hI m.1 m.2).pos.ne'⟩
  have hcard : Nat.card (∀ m : I, Multiplicative (ZMod m.1)) = ∏ m ∈ I, m := by
    rw [Nat.card_pi]
    calc (∏ m : I, Nat.card (Multiplicative (ZMod m.1)))
        = ∏ m : I, m.1 := Finset.prod_congr rfl fun m _ ↦ by
            rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      _ = ∏ m ∈ I, m := Finset.prod_coe_sort I id
  rw [hcard]
  exact hprod_odd I hI

end Group

namespace CommGroup

private lemma prime_prod_mem_Icc (I : Finset ℕ) (hI : ∀ p ∈ I, p.Prime) :
    (∏ p ∈ I, (((p : ℝ) - 1) / (p : ℝ))) ∈ Set.Icc (0 : ℝ) 1 := by
  have hnonneg : ∀ p ∈ I, (0 : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) := fun p hp ↦ by
    have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (hI p hp).one_le
    exact div_nonneg (by linarith) (Nat.cast_nonneg p)
  have hle1 : ∀ p ∈ I, ((p : ℝ) - 1) / (p : ℝ) ≤ 1 := fun p _ ↦
    div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg p)
  exact ⟨Finset.prod_nonneg hnonneg, Finset.prod_le_one₀ hnonneg hle1⟩

/-- For every finite set of primes $I \subseteq \mathbb{N}$, the product
$\prod_{p \in I} \frac{p - 1}{p}$ belongs to $\mathrm{Im}(f) \cap [0, 1]$. -/
theorem prod_prime_sub_one_div_mem_autOrderRatioSet_inter_Icc (I : Finset ℕ)
    (hI : ∀ p ∈ I, p.Prime) :
    (∏ p ∈ I, (((p : ℝ) - 1) / (p : ℝ))) ∈ autOrderRatioSet.{u} ∩ Set.Icc 0 1 := by
  have hNe : ∀ p : I, NeZero p.1 := fun p ↦ ⟨(hI p.1 p.2).ne_zero⟩
  refine ⟨?_, prime_prod_mem_Icc I hI⟩
  rw [autOrderRatioSet_univ_eq]
  exact ⟨∀ p : I, Multiplicative (ZMod p.1), inferInstance, inferInstance,
    Group.autOrderRatio_pi_multiplicative_zmod_primes I hI⟩

/-- For every finite set of odd primes $I \subseteq \mathbb{N}$, the product
$\prod_{p \in I} \frac{p - 1}{p}$ belongs to $\mathrm{Im}(f|_{Ab_0'}) \cap [0, 1]$. -/
theorem prod_odd_prime_sub_one_div_mem_oddAutOrderRatioSet_inter_Icc (I : Finset ℕ)
    (hI : ∀ p ∈ I, p.Prime) (hodd : ∀ p ∈ I, Odd p) :
    (∏ p ∈ I, (((p : ℝ) - 1) / (p : ℝ))) ∈ oddAutOrderRatioSet.{u} ∩ Set.Icc 0 1 := by
  have hNe : ∀ p : I, NeZero p.1 := fun p ↦ ⟨(hI p.1 p.2).ne_zero⟩
  refine ⟨?_, prime_prod_mem_Icc I hI⟩
  rw [oddAutOrderRatioSet_univ_eq]
  exact ⟨∀ p : I, Multiplicative (ZMod p.1), inferInstance, inferInstance,
    Group.odd_card_pi_multiplicative_zmod_of_odd I hodd,
    Group.autOrderRatio_pi_multiplicative_zmod_primes I hI⟩

/-- Indexed version of `CommGroup.prod_prime_sub_one_div_mem_autOrderRatioSet_inter_Icc`: for any
finite index set $I \subseteq \iota$ and prime-valued family $p : \iota \to \mathbb{N}$ injective
on $I$, $\prod_{i \in I} \frac{p_i - 1}{p_i} \in \mathrm{Im}(f) \cap [0, 1]$. -/
theorem prod_indexed_prime_sub_one_div_mem_autOrderRatioSet_inter_Icc {ι : Type*} (I : Finset ι)
    (p : ι → ℕ) (hp : ∀ i ∈ I, (p i).Prime) (hinj : Set.InjOn p I) :
    (∏ i ∈ I, (((p i : ℝ) - 1) / (p i : ℝ))) ∈ autOrderRatioSet.{u} ∩ Set.Icc 0 1 := by
  classical
  have himg : ∀ q ∈ I.image p, q.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    exact hp i hi
  have hprod : (∏ i ∈ I, (((p i : ℝ) - 1) / (p i : ℝ))) =
      ∏ q ∈ I.image p, (((q : ℝ) - 1) / (q : ℝ)) :=
    (Finset.prod_image (f := fun q : ℕ ↦ ((q : ℝ) - 1) / (q : ℝ)) hinj).symm
  rw [hprod]
  exact prod_prime_sub_one_div_mem_autOrderRatioSet_inter_Icc (I.image p) himg

/-- Indexed version of `CommGroup.prod_odd_prime_sub_one_div_mem_oddAutOrderRatioSet_inter_Icc`:
for any finite index set $I \subseteq \iota$ and odd-prime-valued family $p : \iota \to \mathbb{N}$
injective on $I$, $\prod_{i \in I} \frac{p_i - 1}{p_i} \in \mathrm{Im}(f|_{Ab_0'}) \cap [0, 1]$. -/
theorem prod_indexed_odd_prime_sub_one_div_mem_oddAutOrderRatioSet_inter_Icc {ι : Type*}
    (I : Finset ι) (p : ι → ℕ) (hp : ∀ i ∈ I, (p i).Prime) (hodd : ∀ i ∈ I, Odd (p i))
    (hinj : Set.InjOn p I) :
    (∏ i ∈ I, (((p i : ℝ) - 1) / (p i : ℝ))) ∈ oddAutOrderRatioSet.{u} ∩ Set.Icc 0 1 := by
  classical
  have himg : ∀ q ∈ I.image p, q.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    exact hp i hi
  have himg_odd : ∀ q ∈ I.image p, Odd q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    exact hodd i hi
  have hprod : (∏ i ∈ I, (((p i : ℝ) - 1) / (p i : ℝ))) =
      ∏ q ∈ I.image p, (((q : ℝ) - 1) / (q : ℝ)) :=
    (Finset.prod_image (f := fun q : ℕ ↦ ((q : ℝ) - 1) / (q : ℝ)) hinj).symm
  rw [hprod]
  exact prod_odd_prime_sub_one_div_mem_oddAutOrderRatioSet_inter_Icc (I.image p) himg himg_odd

end CommGroup

/-! ### 5. Elementary abelian $2$-groups $C_2^n$ and $\lim_{n \to \infty} f(C_2^n) = \infty$ -/

namespace Group

private def mulAutMultiplicativeFinZModTwoLinearEquiv (n : ℕ) :
    MulAut (Multiplicative (Fin n → ZMod 2)) ≃*
      ((Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) where
  toFun e :=
    let ae : (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2) := AddEquiv.toMultiplicative.symm e
    { ae with map_smul' := ZMod.map_smul ae }
  invFun f := AddEquiv.toMultiplicative f.toAddEquiv
  left_inv e := by ext x; rfl
  right_inv f := by ext x; rfl
  map_mul' e₁ e₂ := by ext x; rfl

/-- **Canonical group isomorphism $\mathrm{Aut}(C_2^n) \simeq_* \mathrm{GL}_n(\mathbb{F}_2)$**:
viewing the elementary abelian $2$-group $C_2^n = \mathrm{Multiplicative}(\mathrm{Fin}\,n \to
\mathbb{Z}/2\mathbb{Z})$ as an $n$-dimensional vector space over $\mathbb{Z}/2\mathbb{Z}$, every
group automorphism corresponds uniquely to an invertible $n \times n$ matrix over
$\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def mulAutElemAbelianTwoEquivGL (n : ℕ) :
    MulAut (Multiplicative (Fin n → ZMod 2)) ≃* Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
  (mulAutMultiplicativeFinZModTwoLinearEquiv n).trans <|
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin n → ZMod 2)).symm.trans
      Matrix.GeneralLinearGroup.toLin.symm

/-- Matrix-vector action of `Group.mulAutElemAbelianTwoEquivGL n e` on a coordinate vector
$v : \mathrm{Fin}\,n \to \mathbb{Z}/2\mathbb{Z}$. -/
@[simp]
theorem mulVec_mulAutElemAbelianTwoEquivGL (n : ℕ)
    (e : MulAut (Multiplicative (Fin n → ZMod 2))) (v : Fin n → ZMod 2) :
    (mulAutElemAbelianTwoEquivGL n e : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec v =
      Multiplicative.toAdd (e (Multiplicative.ofAdd v)) := by
  have h := Matrix.GeneralLinearGroup.toLin_apply (mulAutElemAbelianTwoEquivGL n e) v
  rw [Matrix.mulVecBilin_apply] at h
  rw [← h]
  simp [mulAutElemAbelianTwoEquivGL, mulAutMultiplicativeFinZModTwoLinearEquiv,
    LinearMap.GeneralLinearGroup.generalLinearEquiv]

/-- Inverse evaluation of `Group.mulAutElemAbelianTwoEquivGL` at an invertible matrix
$M \in \mathrm{GL}_n(\mathbb{Z}/2\mathbb{Z})$. -/
@[simp]
theorem mulAutElemAbelianTwoEquivGL_symm_apply (n : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :
    (mulAutElemAbelianTwoEquivGL n).symm M (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd ((M : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec v) := by
  apply Multiplicative.toAdd.injective
  rw [← mulVec_mulAutElemAbelianTwoEquivGL, MulEquiv.apply_symm_apply]
  rfl

/-- **Automorphism group order of the elementary abelian $2$-group $C_2^n$**:
$|\mathrm{Aut}(C_2^n)| = |\mathrm{GL}_n(\mathbb{F}_2)| = \prod_{k=0}^{n-1} (2^n - 2^k)$. -/
theorem card_mulAut_elemAbelianTwo (n : ℕ) :
    Nat.card (MulAut (Multiplicative (Fin n → ZMod 2))) =
      ∏ k : Fin n, (2 ^ n - 2 ^ (k : ℕ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_congr (mulAutElemAbelianTwoEquivGL n).toEquiv, Matrix.card_GL_field]
  simp [ZMod.card]

/-- **Automorphism-order ratio of the elementary abelian $2$-group $C_2^n$**:
$f(C_2^n) = \frac{1}{2^n} \prod_{k=0}^{n-1} (2^n - 2^k)$. -/
theorem autOrderRatio_elemAbelianTwo (n : ℕ) :
    autOrderRatio (Multiplicative (Fin n → ZMod 2)) =
      (1 / (2 : ℝ) ^ n) * ∏ k : Fin n, ((2 : ℝ) ^ n - (2 : ℝ) ^ (k : ℕ)) := by
  rw [autOrderRatio_def, card_mulAut_elemAbelianTwo,
    Nat.card_congr Multiplicative.toAdd, Nat.card_pi]
  have hcard : (∏ _i : Fin n, Nat.card (ZMod 2)) = 2 ^ n := by simp
  have hprod : ((∏ k : Fin n, (2 ^ n - 2 ^ (k : ℕ)) : ℕ) : ℝ) =
      ∏ k : Fin n, ((2 : ℝ) ^ n - (2 : ℝ) ^ (k : ℕ)) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hle : 2 ^ (k : ℕ) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) k.isLt.le
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard, hprod, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- **Divergence of the $\mathrm{GL}_n(\mathbb{F}_2) / 2^n$ product**:
$\lim_{n \to \infty} \frac{1}{2^n} \prod_{k=0}^{n-1} (2^n - 2^k) = \infty$. -/
theorem tendsto_one_div_two_pow_mul_prod_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / (2 : ℝ) ^ n) * ∏ k : Fin n, ((2 : ℝ) ^ n - (2 : ℝ) ^ (k : ℕ)))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hterm : ∀ k : Fin n, (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n - (2 : ℝ) ^ (k : ℕ) := fun k ↦ by
    have hk : (k : ℕ) ≤ n - 1 := by omega
    have hpow_le : (2 : ℝ) ^ (k : ℕ) ≤ (2 : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by norm_num) hk
    have hpow_n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    linarith
  have hprod : ((2 : ℝ) ^ (n - 1)) ^ n ≤ ∏ k : Fin n, ((2 : ℝ) ^ n - (2 : ℝ) ^ (k : ℕ)) := by
    calc ((2 : ℝ) ^ (n - 1)) ^ n
        = ∏ _k : Fin n, (2 : ℝ) ^ (n - 1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ k : Fin n, ((2 : ℝ) ^ n - (2 : ℝ) ^ (k : ℕ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ hterm k
  have hexp : n + n ≤ (n - 1) * n := by
    have h2 : 2 ≤ n - 1 := by omega
    calc n + n = 2 * n := (two_mul n).symm
      _ ≤ (n - 1) * n := Nat.mul_le_mul_right n h2
  have hpow2 : (2 : ℝ) ^ n * (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ (n - 1)) ^ n := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hexp
  have hdiv : (2 : ℝ) ^ n ≤
      (1 / (2 : ℝ) ^ n) * ∏ k : Fin n, ((2 : ℝ) ^ n - (2 : ℝ) ^ (k : ℕ)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc (2 : ℝ) ^ n
        = (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by field_simp
      _ ≤ (1 / (2 : ℝ) ^ n) * ∏ k : Fin n, ((2 : ℝ) ^ n - (2 : ℝ) ^ (k : ℕ)) :=
            mul_le_mul_of_nonneg_left (hpow2.trans hprod) (by positivity)
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  exact hn_le.trans hdiv

/-- **Divergence of $f(C_2^n)$**: as $n \to \infty$, the automorphism-order ratio of the elementary
abelian $2$-group $C_2^n$ tends to $+\infty$. -/
theorem tendsto_autOrderRatio_elemAbelianTwo_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ autOrderRatio (Multiplicative (Fin n → ZMod 2)))
      Filter.atTop Filter.atTop := by
  simpa only [autOrderRatio_elemAbelianTwo] using tendsto_one_div_two_pow_mul_prod_atTop

/-- For every real threshold $a$, there exists $n \in \mathbb{N}$ such that $f(C_2^n) > a$. -/
theorem exists_elemAbelianTwo_autOrderRatio_gt (a : ℝ) :
    ∃ n : ℕ, a < autOrderRatio (Multiplicative (Fin n → ZMod 2)) :=
  (tendsto_autOrderRatio_elemAbelianTwo_atTop.eventually_gt_atTop a).exists

end Group

namespace CommGroup

/-- Multiplying $f(C_2^n)$ by any ratio $r \in \mathrm{Im}(f|_{Ab_0'})$ realized by an odd-order
finite abelian group stays inside $\mathrm{Im}(f)$, since $2^n$ is coprime to every odd group
order. -/
theorem autOrderRatio_elemAbelianTwo_mul_mem_autOrderRatioSet (n : ℕ) {r : ℝ}
    (hr : r ∈ oddAutOrderRatioSet.{u}) :
    Group.autOrderRatio (Multiplicative (Fin n → ZMod 2)) * r ∈ autOrderRatioSet.{u} := by
  rcases hr with ⟨G₂, hG₂, hFin₂, hodd₂, rfl⟩
  let G₁ := ULift.{u} (Multiplicative (Fin n → ZMod 2))
  have hcard₁ : Nat.card G₁ = 2 ^ n := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_pi]
    simp
  have hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂) := by
    rw [hcard₁]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd₂.not_two_dvd_nat).pow_left n
  refine ⟨G₁ × G₂, inferInstance, inferInstance, ?_⟩
  rw [Group.autOrderRatio_prod_of_coprime hcop, Group.autOrderRatio_ulift]

end CommGroup

/-! ### 6. Concrete benchmark evaluations and coprime-hypothesis sharpness -/

namespace Group

/-- Concrete evaluation $f(C_2^0) = 1$ on the rank-$0$ elementary abelian $2$-group. -/
theorem autOrderRatio_elemAbelianTwo_zero :
    autOrderRatio (Multiplicative (Fin 0 → ZMod 2)) = 1 := by
  rw [autOrderRatio_elemAbelianTwo]
  norm_num

/-- Concrete evaluation $f(C_2^1) = 1 / 2$ on the cyclic group of order $2$. -/
theorem autOrderRatio_elemAbelianTwo_one :
    autOrderRatio (Multiplicative (Fin 1 → ZMod 2)) = 1 / 2 := by
  rw [autOrderRatio_elemAbelianTwo, Fin.prod_univ_one]
  norm_num

/-- Concrete evaluation $f(C_2^2) = \frac{1}{4}(4 - 1)(4 - 2) = \frac{3}{2}$ on the Klein
four-group. -/
theorem autOrderRatio_elemAbelianTwo_two :
    autOrderRatio (Multiplicative (Fin 2 → ZMod 2)) = 3 / 2 := by
  rw [autOrderRatio_elemAbelianTwo, Fin.prod_univ_two]
  norm_num

/-- Concrete evaluation $f(C_2^3) = \frac{1}{8}(8 - 1)(8 - 2)(8 - 4) = 21$. -/
theorem autOrderRatio_elemAbelianTwo_three :
    autOrderRatio (Multiplicative (Fin 3 → ZMod 2)) = 21 := by
  rw [autOrderRatio_elemAbelianTwo, Fin.prod_univ_three]
  norm_num

/-- Concrete evaluation $f(C_2 \times C_2) = 3 / 2$ on the direct product presentation
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem autOrderRatio_zmod_two_prod :
    autOrderRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 3 / 2 := by
  let e : Multiplicative (ZMod 2 × ZMod 2) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
        Multiplicative.ofAdd (Multiplicative.toAdd x).2)
      invFun := fun y ↦ Multiplicative.ofAdd (Multiplicative.toAdd y.1, Multiplicative.toAdd y.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  rw [← autOrderRatio_congr e, autOrderRatio_multiplicative, AddGroup.autOrderRatio_def,
    _root_.AddCommGroup.card_addAut_zmod_two_prod_zmod_two, Nat.card_prod, Nat.card_zmod]
  norm_num

/-- **Sharpness of the coprime-order hypothesis in `Group.autOrderRatio_prod_of_coprime`**: for
$G_1 = G_2 = C_2$ (orders $\gcd(2, 2) = 2 \neq 1$),
$f(C_2 \times C_2) = 3/2 \neq (1/2) \cdot (1/2) = f(C_2) f(C_2)$. -/
theorem autOrderRatio_zmod_two_prod_ne_mul :
    autOrderRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≠
      autOrderRatio (Multiplicative (ZMod 2)) * autOrderRatio (Multiplicative (ZMod 2)) := by
  rw [autOrderRatio_zmod_two_prod, autOrderRatio_multiplicative_zmod_prime Nat.prime_two]
  norm_num

end Group

end Papers.arxiv_2412_18640

end
