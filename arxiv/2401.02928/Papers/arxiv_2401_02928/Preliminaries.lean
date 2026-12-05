module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Positselski, "The categories of
   corings and coalgebras over a ring are locally countably presentable", arXiv:2401.02928,
   https://arxiv.org/abs/2401.02928, DOI: https://doi.org/10.1007/s10474-025-01538-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Presentable.Equifier
public import PaperLib.CategoryTheory.Presentable.Inserter
public import PaperLib.CategoryTheory.Presentable.ModuleCat
public import PaperLib.CategoryTheory.Presentable.Product
public import PaperLib.CategoryTheory.Presentable.Pseudopullback
public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Regular

import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Category-Theoretic Preliminaries (Section 1)

This module formalizes Section 1 (*Category-Theoretic Preliminaries*) of Leonid Positselski's
paper *The categories of corings and coalgebras over a ring are locally countably presentable*
(`arXiv:2401.02928`):

1. **Countable/uncountable cardinal & chain-index conventions**:
   - `alephOne` (`Order.succ Cardinal.aleph0.{w}`), `alephOne_eq_aleph_one`,
     `fact_isRegular_aleph_one`, `fact_isRegular_alephOne`, `aleph0_lt_aleph_one`, and
     `aleph0_lt_alephOne` for specializing `(κ, μ) = (ℵ₁, ℵ₀)`.
   - `ordToTypeOrderIsoIio` and `ordToType_isChain`, bridging the chain index category
     `μ.ord.ToType` with well-ordered initial segments `Set.Iio μ.ord` via `Ordinal.typein`.
2. **Products of accessible categories**:
   - `product_proposition` (`∀ i : ι, K i` for `#ι < κ`) and `product_proposition_prod`
     (`K₁ × K₂`), characterizing both `κ`-accessibility and `κ`-presentable objects.
3. **Asymmetric accessibility theorems for inserters, equifiers, and pseudopullbacks**:
   - `inserter_theorem` and its sharper locally-small form `inserter_theorem_locallySmall`
     (strictly generalizing the target-category hypotheses on `L` to
     `[IsCardinalAccessibleCategory L κ]` and `[LocallySmall L]`, respectively, with no
     chain-colimit hypothesis on `L`).
   - `equifier_theorem` (requiring no accessibility or chain-colimit hypotheses on the target
     category `L`).
   - `pseudopullback_theorem` and its sharper locally-small form `pseudopullback_theorem_general`
     (requiring `[IsCardinalAccessibleCategory L κ]` and `[LocallySmall L]`, respectively, with no
     chain-colimit hypothesis on `L`).
4. **Module-theoretic accessibility and presentability**:
   - `isCardinalPresentable_iff_exists_cokernel_free` and `modules_locally_presentable`
     (local `κ`-presentability of `ModuleCat.{u} R` and characterization of `κ`-presentable
     objects as cokernels of morphisms between `< κ`-generated free `R`-modules).
   - `flat_modules_accessible` (`κ`-accessibility of `FlatModuleCat R` and characterization of
     its `κ`-presentable objects).
5. **Non-degenerate `[Nontrivial]` witnesses**:
   - `preliminaries_nontrivial_witness`: concrete witnesses on `ModuleCat.{0} ℤ` and
     `FlatModuleCat ℤ` at `(κ, μ) = (ℵ₁, ℵ₀)` (including `ℚ` as an `ℵ₁`-presentable
     non-finitely-presentable flat `ℤ`-module).

## Main declarations

- `Papers.«arxiv-2401.02928».alephOne`, `Papers.«arxiv-2401.02928».alephOne_eq_aleph_one`,
  `Papers.«arxiv-2401.02928».fact_isRegular_aleph_one`,
  `Papers.«arxiv-2401.02928».fact_isRegular_alephOne`,
  `Papers.«arxiv-2401.02928».aleph0_lt_aleph_one`,
  `Papers.«arxiv-2401.02928».aleph0_lt_alephOne`,
  `Papers.«arxiv-2401.02928».ordToTypeOrderIsoIio`,
  `Papers.«arxiv-2401.02928».ordToType_isChain`.
- `Papers.«arxiv-2401.02928».product_proposition`,
  `Papers.«arxiv-2401.02928».product_proposition_prod`.
- `Papers.«arxiv-2401.02928».inserter_theorem`,
  `Papers.«arxiv-2401.02928».inserter_theorem_locallySmall`.
- `Papers.«arxiv-2401.02928».equifier_theorem`.
- `Papers.«arxiv-2401.02928».pseudopullback_theorem`,
  `Papers.«arxiv-2401.02928».pseudopullback_theorem_general`.
- `Papers.«arxiv-2401.02928».isCardinalPresentable_iff_exists_cokernel_free`,
  `Papers.«arxiv-2401.02928».modules_locally_presentable`,
  `Papers.«arxiv-2401.02928».flat_modules_accessible`.
- `Papers.«arxiv-2401.02928».preliminaries_nontrivial_witness`.

## Source correspondence

Corresponds to `coalgebras-corings.tex`, Section 1
(`\label{prelim-secn}`, `arXiv:2401.02928`):
- `\label{product-proposition}` (Proposition 1.1): `product_proposition`,
  `product_proposition_prod`.
- `\label{inserter-theorem}` (Theorem 1.2): `inserter_theorem`, `inserter_theorem_locallySmall`.
- `\label{equifier-theorem}` (Theorem 1.3): `equifier_theorem`.
- `\label{pseudopullback-theorem}` (Theorem 1.4): `pseudopullback_theorem`,
  `pseudopullback_theorem_general`.
- `\label{modules-locally-presentable}` (Proposition 1.5):
  `isCardinalPresentable_iff_exists_cokernel_free`, `modules_locally_presentable`.
- `\label{flat-modules-accessible}` (Proposition 1.6): `flat_modules_accessible`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits
open scoped Cardinal

universe w v u u' u₁ v₁ u₂ v₂

/-! ### 1. Cardinal `ℵ₁` and `μ`-Indexed Chains -/

section AlephOneAndChains

/-- The first uncountable cardinal `ℵ₁` in universe `w`, defined as `Order.succ Cardinal.aleph0`. -/
noncomputable abbrev alephOne : Cardinal.{w} :=
  Order.succ Cardinal.aleph0.{w}

/-- `alephOne` coincides with `Cardinal.aleph 1`. -/
theorem alephOne_eq_aleph_one : alephOne.{w} = (Cardinal.aleph 1 : Cardinal.{w}) :=
  Cardinal.succ_aleph0

/-- `Cardinal.aleph 1` is a regular cardinal in every universe `w`. -/
theorem fact_isRegular_aleph_one : Fact (Cardinal.aleph 1 : Cardinal.{w}).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

/-- `alephOne` is a regular cardinal in every universe `w`. -/
theorem fact_isRegular_alephOne : Fact alephOne.{w}.IsRegular :=
  ⟨by rw [alephOne_eq_aleph_one]; exact Cardinal.isRegular_aleph_one⟩

/-- `ℵ₀ < ℵ₁` in every universe `w`. -/
theorem aleph0_lt_aleph_one : Cardinal.aleph0.{w} < (Cardinal.aleph 1 : Cardinal.{w}) :=
  Cardinal.aleph0_lt_aleph_one

/-- `ℵ₀ < alephOne` in every universe `w`. -/
theorem aleph0_lt_alephOne : Cardinal.aleph0.{w} < alephOne.{w} :=
  Order.lt_succ Cardinal.aleph0.{w}

/-- Order isomorphism between the chain index type `μ.ord.ToType` and the initial segment
`Set.Iio μ.ord`, given on elements by `Ordinal.typein (· < ·)`. -/
@[expose] noncomputable def ordToTypeOrderIsoIio (μ : Cardinal.{w}) :
    μ.ord.ToType ≃o Set.Iio μ.ord where
  toFun i :=
    ⟨Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) i,
      Set.mem_Iio.2 ((Ordinal.typein_lt_type
        (· < · : μ.ord.ToType → μ.ord.ToType → Prop) i).trans_eq (Ordinal.type_toType μ.ord))⟩
  invFun o :=
    Ordinal.enum (· < · : μ.ord.ToType → μ.ord.ToType → Prop)
      ⟨o.1, (Set.mem_Iio.1 o.2).trans_eq (Ordinal.type_toType μ.ord).symm⟩
  left_inv i := by simp
  right_inv o := by
    ext
    exact Ordinal.typein_enum (· < · : μ.ord.ToType → μ.ord.ToType → Prop)
      ((Set.mem_Iio.1 o.2).trans_eq (Ordinal.type_toType μ.ord).symm)
  map_rel_iff' {i j} := by
    change Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) i ≤
        Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) j ↔ i ≤ j
    rw [Ordinal.typein_le_typein, not_lt]

/-- On `i : μ.ord.ToType`, the underlying ordinal of `ordToTypeOrderIsoIio μ i` is
`Ordinal.typein (· < ·) i`. -/
@[simp]
theorem ordToTypeOrderIsoIio_coe_apply (μ : Cardinal.{w}) (i : μ.ord.ToType) :
    (ordToTypeOrderIsoIio μ i : Ordinal.{w}) =
      Ordinal.typein (· < · : μ.ord.ToType → μ.ord.ToType → Prop) i :=
  rfl

/-- For any infinite cardinal `μ : Cardinal.{w}`, the poset category `μ.ord.ToType` is a
well-ordered, nonempty, non-maximal filtered chain of cardinality `μ` and order type `μ.ord`,
order-isomorphic to `{ o : Ordinal // o < μ.ord }` via `Ordinal.typein`. -/
theorem ordToType_isChain (μ : Cardinal.{w}) (hμ : Cardinal.aleph0.{w} ≤ μ) :
    IsWellOrder μ.ord.ToType (· < ·) ∧
      Nonempty μ.ord.ToType ∧
      NoMaxOrder μ.ord.ToType ∧
      IsFiltered μ.ord.ToType ∧
      Ordinal.type (· < · : μ.ord.ToType → μ.ord.ToType → Prop) = μ.ord ∧
      #μ.ord.ToType = μ := by
  have hne : Nonempty μ.ord.ToType :=
    Cardinal.nonempty_ord_toType (Cardinal.aleph0_pos.trans_le hμ).ne'
  have hnoMax : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ
  have hfilt : IsFiltered μ.ord.ToType :=
    { cocone_objs := fun i j ↦ ⟨max i j, homOfLE (le_max_left i j), homOfLE (le_max_right i j),
        trivial⟩
      cocone_maps := fun {i j} _ _ ↦ ⟨j, 𝟙 j, Subsingleton.elim _ _⟩
      nonempty := hne }
  exact ⟨inferInstance, hne, hnoMax, hfilt, Ordinal.type_toType μ.ord, Cardinal.mk_ord_toType μ⟩

end AlephOneAndChains

/-! ### 2. Products of Accessible Categories -/

section ProductProposition

/-- If `κ` is a regular cardinal, `ι` is an index type of cardinality strictly less than `κ`, and
`(K i)_{i : ι}` is a family of `κ`-accessible categories, then `∀ i, K i` is `κ`-accessible, and
an object `S : ∀ i, K i` is `κ`-presentable if and only if `S i` is `κ`-presentable in `K i` for
every `i : ι`. -/
theorem product_proposition
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    {ι : Type u'} (K : ι → Type u) [∀ i, Category.{v} (K i)]
    (hι : HasCardinalLT ι κ) [∀ i, IsCardinalAccessibleCategory.{w} (K i) κ] :
    IsCardinalAccessibleCategory.{w} (∀ i, K i) κ ∧
      ∀ S : ∀ i, K i,
        IsCardinalPresentable.{w} S κ ↔ ∀ i, IsCardinalPresentable.{w} (S i) κ :=
  ⟨CategoryTheory.Pi.isCardinalAccessibleCategory (C := K) hι,
    fun S ↦ CategoryTheory.Pi.isCardinalPresentable_iff hι S⟩

/-- Binary product of accessible categories: if `K₁` and `K₂` are `κ`-accessible categories, then
`K₁ × K₂` is `κ`-accessible, and `S : K₁ × K₂` is `κ`-presentable if and only if both `S.1` and
`S.2` are `κ`-presentable. -/
theorem product_proposition_prod
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (K₁ : Type u₁) [Category.{v₁} K₁] [IsCardinalAccessibleCategory.{w} K₁ κ]
    (K₂ : Type u₂) [Category.{v₂} K₂] [IsCardinalAccessibleCategory.{w} K₂ κ] :
    IsCardinalAccessibleCategory.{w} (K₁ × K₂) κ ∧
      ∀ S : K₁ × K₂,
        IsCardinalPresentable.{w} S κ ↔
          IsCardinalPresentable.{w} S.1 κ ∧ IsCardinalPresentable.{w} S.2 κ :=
  ⟨CategoryTheory.Prod.isCardinalAccessibleCategory κ,
    fun S ↦ CategoryTheory.Prod.isCardinalPresentable_iff S⟩

end ProductProposition

/-! ### 3. Asymmetric Inserter Accessibility -/

section InserterTheorem

/-- Locally-small asymmetric inserter accessibility theorem: for a regular cardinal `κ` and
infinite cardinal `μ < κ`, if `K` is `κ`-accessible with `μ.ord.ToType`-chain colimits, `L` is
locally `w`-small, `F G : K ⥤ L` are `κ`-accessible, and `F` preserves `μ.ord.ToType`-chain
colimits and `κ`-presentable objects, then `Inserter F G` is `κ`-accessible and `E : Inserter F G`
is `κ`-presentable iff `E.obj` is `κ`-presentable in `K`. -/
theorem inserter_theorem_locallySmall
    {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
    (F G : K ⥤ L) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} K κ] [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ S : K, IsCardinalPresentable.{w} S κ → IsCardinalPresentable.{w} (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0.{w} ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (Inserter F G) κ ∧
      ∀ E : Inserter F G,
        IsCardinalPresentable.{w} E κ ↔ IsCardinalPresentable.{w} E.obj κ :=
  ⟨Inserter.isCardinalAccessibleCategory (F := F) (G := G) hF_pres hμ_inf hμκ,
    fun E ↦ Inserter.isCardinalPresentable_iff (F := F) (G := G) hF_pres hμ_inf hμκ E⟩

/-- Asymmetric inserter accessibility theorem: let `κ` be a regular cardinal and `μ < κ` an
infinite cardinal. If `K` and `L` are `κ`-accessible categories, `K` admits colimits of
`μ.ord.ToType`-indexed chains, `F G : K ⥤ L` are `κ`-accessible functors, and `F` preserves
colimits of `μ.ord.ToType`-indexed chains and sends `κ`-presentable objects to `κ`-presentable
objects, then `Inserter F G` is `κ`-accessible, and an object `E : Inserter F G` is
`κ`-presentable iff `E.obj` is `κ`-presentable in `K`. -/
theorem inserter_theorem
    {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
    (F G : K ⥤ L) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} K κ] [IsCardinalAccessibleCategory.{w} L κ]
    [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ S : K, IsCardinalPresentable.{w} S κ → IsCardinalPresentable.{w} (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0.{w} ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (Inserter F G) κ ∧
      ∀ E : Inserter F G,
        IsCardinalPresentable.{w} E κ ↔ IsCardinalPresentable.{w} E.obj κ :=
  inserter_theorem_locallySmall F G hF_pres hμ_inf hμκ

end InserterTheorem

/-! ### 4. Asymmetric Equifier Accessibility -/

section EquifierTheorem

/-- Asymmetric equifier accessibility theorem: let `κ` be a regular cardinal and `μ < κ` an
infinite cardinal. If `K` is a `κ`-accessible category admitting colimits of
`μ.ord.ToType`-indexed chains, `F G : K ⥤ L` are `κ`-accessible functors into an arbitrary
category `L`, `F` preserves colimits of `μ.ord.ToType`-indexed chains and sends `κ`-presentable
objects to `κ`-presentable objects, and `φ ψ : F ⟶ G` are parallel natural transformations, then
`Equifier φ ψ` is `κ`-accessible, and an object `E : Equifier φ ψ` is `κ`-presentable iff `E.obj`
is `κ`-presentable in `K`. -/
theorem equifier_theorem
    {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
    {F G : K ⥤ L} (φ ψ : F ⟶ G) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} K κ] [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ S : K, IsCardinalPresentable.{w} S κ → IsCardinalPresentable.{w} (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0.{w} ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (Equifier φ ψ) κ ∧
      ∀ E : Equifier φ ψ,
        IsCardinalPresentable.{w} E κ ↔ IsCardinalPresentable.{w} E.obj κ :=
  ⟨Equifier.isCardinalAccessibleCategory φ ψ hF_pres hμ_inf hμκ,
    fun E ↦ Equifier.isCardinalPresentable_iff φ ψ hF_pres hμ_inf hμκ E⟩

end EquifierTheorem

/-! ### 5. Pseudopullback Accessibility -/

section PseudopullbackTheorem

/-- Locally-small pseudopullback accessibility theorem: for a regular cardinal `κ` and infinite
cardinal `μ < κ`, if `K₁, K₂` are `κ`-accessible with `μ.ord.ToType`-chain colimits, `L` is
locally `w`-small, and `F₁ : K₁ ⥤ L`, `F₂ : K₂ ⥤ L` are `κ`-accessible functors preserving
`μ.ord.ToType`-chain colimits and `κ`-presentable objects, then `CategoricalPullback F₁ F₂` is
`κ`-accessible and `X : CategoricalPullback F₁ F₂` is `κ`-presentable iff both `X.fst` and `X.snd`
are `κ`-presentable. -/
theorem pseudopullback_theorem_general
    {K₁ : Type u₁} [Category.{v₁} K₁] {K₂ : Type u₂} [Category.{v₂} K₂]
    {L : Type u'} [Category.{v} L]
    (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} K₁ κ] [IsCardinalAccessibleCategory.{w} K₂ κ]
    [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K₁] [HasColimitsOfShape μ.ord.ToType K₂]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ]
    [PreservesColimitsOfShape μ.ord.ToType F₁] [PreservesColimitsOfShape μ.ord.ToType F₂]
    (hF₁_pres : ∀ S : K₁, IsCardinalPresentable.{w} S κ → IsCardinalPresentable.{w} (F₁.obj S) κ)
    (hF₂_pres : ∀ S : K₂, IsCardinalPresentable.{w} S κ → IsCardinalPresentable.{w} (F₂.obj S) κ)
    (hμ_inf : Cardinal.aleph0.{w} ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (CategoricalPullback F₁ F₂) κ ∧
      ∀ X : CategoricalPullback F₁ F₂,
        IsCardinalPresentable.{w} X κ ↔
          IsCardinalPresentable.{w} X.fst κ ∧ IsCardinalPresentable.{w} X.snd κ :=
  ⟨CategoricalPullback.isCardinalAccessibleCategory F₁ F₂ hF₁_pres hF₂_pres hμ_inf hμκ,
    fun X ↦ CategoricalPullback.isCardinalPresentable_iff F₁ F₂ hF₁_pres hF₂_pres hμ_inf hμκ X⟩

/-- Pseudopullback accessibility theorem: let `κ` be a regular cardinal and `μ < κ` an infinite
cardinal. If `K₁`, `K₂`, and `L` are `κ`-accessible categories, `K₁` and `K₂` admit colimits of
`μ.ord.ToType`-indexed chains, and `F₁ : K₁ ⥤ L`, `F₂ : K₂ ⥤ L` are `κ`-accessible functors
preserving `μ.ord.ToType`-chain colimits and `κ`-presentable objects, then
`CategoricalPullback F₁ F₂` is `κ`-accessible, and an object `X : CategoricalPullback F₁ F₂` is
`κ`-presentable iff `X.fst` is `κ`-presentable in `K₁` and `X.snd` is `κ`-presentable in `K₂`. -/
theorem pseudopullback_theorem
    {K₁ : Type u₁} [Category.{v₁} K₁] {K₂ : Type u₂} [Category.{v₂} K₂]
    {L : Type u'} [Category.{v} L]
    (F₁ : K₁ ⥤ L) (F₂ : K₂ ⥤ L) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} K₁ κ] [IsCardinalAccessibleCategory.{w} K₂ κ]
    [IsCardinalAccessibleCategory.{w} L κ]
    [HasColimitsOfShape μ.ord.ToType K₁] [HasColimitsOfShape μ.ord.ToType K₂]
    [Functor.IsCardinalAccessible F₁ κ] [Functor.IsCardinalAccessible F₂ κ]
    [PreservesColimitsOfShape μ.ord.ToType F₁] [PreservesColimitsOfShape μ.ord.ToType F₂]
    (hF₁_pres : ∀ S : K₁, IsCardinalPresentable.{w} S κ → IsCardinalPresentable.{w} (F₁.obj S) κ)
    (hF₂_pres : ∀ S : K₂, IsCardinalPresentable.{w} S κ → IsCardinalPresentable.{w} (F₂.obj S) κ)
    (hμ_inf : Cardinal.aleph0.{w} ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (CategoricalPullback F₁ F₂) κ ∧
      ∀ X : CategoricalPullback F₁ F₂,
        IsCardinalPresentable.{w} X κ ↔
          IsCardinalPresentable.{w} X.fst κ ∧ IsCardinalPresentable.{w} X.snd κ :=
  pseudopullback_theorem_general F₁ F₂ hF₁_pres hF₂_pres hμ_inf hμκ

end PseudopullbackTheorem

/-! ### 6. Module Categories and Flat Modules -/

section ModuleCategories

/-- Characterization of `κ`-presentable objects in `ModuleCat.{u} R`: an `R`-module `M` is
`κ`-presentable if and only if it is isomorphic to the categorical cokernel of a morphism between
free left `R`-modules with strictly fewer than `κ` generators. -/
theorem isCardinalPresentable_iff_exists_cokernel_free
    {R : Type u} [Ring R] (M : ModuleCat.{u} R) (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalPresentable.{u} M κ ↔
      ∃ (I J : Type u), #I < κ ∧ #J < κ ∧
        ∃ g : ModuleCat.of R (J →₀ R) ⟶ ModuleCat.of R (I →₀ R),
          Nonempty (M ≅ cokernel g) := by
  constructor
  · intro hM
    have hmod : Module.IsCardinalPresentable R M κ :=
      (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable M κ).mp hM
    rw [Module.isCardinalPresentable_iff] at hmod
    obtain ⟨I, J, hI, hJ, f, g, hf, hker⟩ := hmod
    refine ⟨I, J, hI, hJ, ModuleCat.ofHom g, ⟨?_⟩⟩
    let eQuot : ((I →₀ R) ⧸ LinearMap.range (ModuleCat.ofHom g).hom) ≃ₗ[R] M :=
      (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hf)
    exact eQuot.toModuleIso.symm.trans (ModuleCat.cokernelIsoRangeQuotient (ModuleCat.ofHom g)).symm
  · rintro ⟨I, J, hI, hJ, g, ⟨e⟩⟩
    have hI_pres : IsCardinalPresentable.{u} (ModuleCat.of R (I →₀ R)) κ :=
      ModuleCat.isCardinalPresentable_finsupp κ hI
    have hJ_pres : IsCardinalPresentable.{u} (ModuleCat.of R (J →₀ R)) κ :=
      ModuleCat.isCardinalPresentable_finsupp κ hJ
    have hD : ∀ k : WalkingParallelPair,
        IsCardinalPresentable.{u} ((parallelPair g 0).obj k) κ
      | .zero => hJ_pres
      | .one => hI_pres
    have hArr : HasCardinalLT (Arrow WalkingParallelPair) κ :=
      hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le
    have hcok : IsCardinalPresentable.{u} (cokernel g) κ :=
      isCardinalPresentable_of_isColimit (colimit.cocone (parallelPair g 0))
        (colimit.isColimit (parallelPair g 0)) κ hArr
    exact isCardinalPresentable_of_iso e.symm κ

/-- For any associative ring `R : Type u` and any regular cardinal `κ : Cardinal.{u}`, the
category `ModuleCat.{u} R` is locally `κ`-presentable, and an object `M : ModuleCat.{u} R` is
`κ`-presentable if and only if it is isomorphic to the cokernel of a morphism between free left
`R`-modules with `< κ` generators. -/
theorem modules_locally_presentable
    (R : Type u) [Ring R] (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalLocallyPresentable.{u} (ModuleCat.{u} R) κ ∧
      ∀ M : ModuleCat.{u} R,
        IsCardinalPresentable.{u} M κ ↔
          ∃ (I J : Type u), #I < κ ∧ #J < κ ∧
            ∃ g : ModuleCat.of R (J →₀ R) ⟶ ModuleCat.of R (I →₀ R),
              Nonempty (M ≅ cokernel g) :=
  ⟨ModuleCat.isCardinalLocallyPresentable R κ,
    fun M ↦ isCardinalPresentable_iff_exists_cokernel_free M κ⟩

/-- For any associative ring `R : Type u` and any regular cardinal `κ : Cardinal.{u}`, the full
subcategory `FlatModuleCat R` of flat left `R`-modules is `κ`-accessible, and an object
`F : FlatModuleCat R` is `κ`-presentable in `FlatModuleCat R` if and only if its underlying left
`R`-module `F.obj` is `κ`-presentable in `ModuleCat.{u} R`. -/
theorem flat_modules_accessible
    (R : Type u) [Ring R] (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    IsCardinalAccessibleCategory.{u} (FlatModuleCat R) κ ∧
      ∀ F : FlatModuleCat R,
        IsCardinalPresentable.{u} F κ ↔ IsCardinalPresentable.{u} F.obj κ :=
  ⟨FlatModuleCat.instIsCardinalAccessibleCategory R κ,
    fun F ↦ FlatModuleCat.isCardinalPresentable_iff F κ⟩

end ModuleCategories

/-! ### 7. Non-Degenerate Witnesses -/

section Witnesses

/-- Non-degenerate `[Nontrivial]` witness instantiating all accessibility and local presentability
results of this module on `ModuleCat.{0} ℤ` and `FlatModuleCat ℤ` with `(κ, μ) = (ℵ₁, ℵ₀)`:
- `ModuleCat.{0} ℤ` and `FlatModuleCat ℤ` are `Nontrivial`.
- By `modules_locally_presentable` and `flat_modules_accessible`, `ℚ` (`FlatModuleCat.ratFlat`) is
  `ℵ₁`-presentable in `FlatModuleCat ℤ` and in `ModuleCat.{0} ℤ`, hence admits a countable free
  cokernel presentation in `ModuleCat.{0} ℤ` (despite not being `ℵ₀`-presentable).
- By `product_proposition`, `inserter_theorem`, `equifier_theorem`, and `pseudopullback_theorem`,
  indexed products, `Inserter`, `Equifier`, and `CategoricalPullback` of the identity functor on
  `ModuleCat.{0} ℤ` are `ℵ₁`-accessible, with `(ModuleCat.of ℤ ℚ, ...)` `ℵ₁`-presentable. -/
theorem preliminaries_nontrivial_witness :
    let _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
    let I := 𝟭 (ModuleCat.{0} ℤ)
    Nontrivial (ModuleCat.{0} ℤ) ∧
      Nontrivial (FlatModuleCat ℤ) ∧
      ¬ IsFinitelyPresentable.{0} FlatModuleCat.ratFlat ∧
      IsCardinalPresentable.{0} FlatModuleCat.ratFlat alephOne.{0} ∧
      (∃ (I₀ J₀ : Type 0), #I₀ < alephOne.{0} ∧ #J₀ < alephOne.{0} ∧
        ∃ g : ModuleCat.of ℤ (J₀ →₀ ℤ) ⟶ ModuleCat.of ℤ (I₀ →₀ ℤ),
          Nonempty (ModuleCat.of ℤ ℚ ≅ cokernel g)) ∧
      IsCardinalAccessibleCategory.{0} (Fin 2 → ModuleCat.{0} ℤ) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (Inserter I I) alephOne.{0} ∧
      IsCardinalPresentable.{0}
        (Inserter.mk (F := I) (G := I) (obj := ModuleCat.of ℤ ℚ) (𝟙 _)) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (Equifier (𝟙 I) (𝟙 I)) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (CategoricalPullback I I) alephOne.{0} := by
  let _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
  let I := 𝟭 (ModuleCat.{0} ℤ)
  have hmod := modules_locally_presentable ℤ alephOne.{0}
  have _ := hmod.1
  have hflat := flat_modules_accessible ℤ alephOne.{0}
  have hrat_flat : IsCardinalPresentable.{0} FlatModuleCat.ratFlat alephOne.{0} :=
    FlatModuleCat.isCardinalPresentable_rat_aleph_one
  have hrat_mod : IsCardinalPresentable.{0} (ModuleCat.of ℤ ℚ) alephOne.{0} :=
    (hflat.2 FlatModuleCat.ratFlat).mp hrat_flat
  have hrat_cok := (hmod.2 (ModuleCat.of ℤ ℚ)).mp hrat_mod
  have hprod := product_proposition alephOne.{0} (fun _ : Fin 2 ↦ ModuleCat.{0} ℤ)
    (hasCardinalLT_of_finite (Fin 2) alephOne.{0}
      (Fact.out : alephOne.{0}.IsRegular).aleph0_le)
  have hins := inserter_theorem (μ := Cardinal.aleph0.{0}) I I
    (fun _ h ↦ h) le_rfl aleph0_lt_alephOne
  have heq := equifier_theorem (μ := Cardinal.aleph0.{0}) (𝟙 I) (𝟙 I)
    (fun _ h ↦ h) le_rfl aleph0_lt_alephOne
  have hpb := pseudopullback_theorem (μ := Cardinal.aleph0.{0}) I I
    (fun _ h ↦ h) (fun _ h ↦ h) le_rfl aleph0_lt_alephOne
  have hnt_mod : Nontrivial (ModuleCat.{0} ℤ) :=
    ⟨ModuleCat.of ℤ PUnit.{1}, ModuleCat.of ℤ ℤ, fun h ↦ by
      have heq' : (PUnit.{1} : Type 0) = ℤ :=
        congrArg (fun M : ModuleCat.{0} ℤ ↦ (M : Type 0)) h
      have hsub : Subsingleton ℤ := heq' ▸ (inferInstance : Subsingleton PUnit.{1})
      exact zero_ne_one (α := ℤ) (Subsingleton.elim 0 1)⟩
  exact ⟨hnt_mod,
    FlatModuleCat.not_isFinitelyPresentable_rat.1,
    FlatModuleCat.not_isFinitelyPresentable_rat.2,
    hrat_flat,
    hrat_cok,
    hprod.1,
    hins.1,
    (hins.2 (Inserter.mk (F := I) (G := I) (obj := ModuleCat.of ℤ ℚ) (𝟙 _))).2 hrat_mod,
    heq.1,
    hpb.1⟩

end Witnesses

end Papers.arxiv_2401_02928
