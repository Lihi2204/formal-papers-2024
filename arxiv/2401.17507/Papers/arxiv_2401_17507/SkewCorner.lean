module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Dmitrii Zakharov, "On skew corner-free sets", arXiv:2401.17507v1,
https://arxiv.org/abs/2401.17507v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_17507/README.md. -/

public import Mathlib.Combinatorics.Additive.Corner.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Skew Corners and Skew Corner-Free Sets

This file develops the theory of skew corners and skew corner-free subsets of `G × G` in
commutative additive monoids and groups, following Cosmin Pohoata and Dmitrii Zakharov,
*On skew corner-free sets* (`arXiv:2401.17507v1`).

In an abelian group `G`, a skew corner in `A ⊆ G × G` is a triple of points of the form
`(x, y), (x, y + d), (x + d, y')`, which is nontrivial when `d ≠ 0`. Following
`Mathlib.Combinatorics.Additive.Corner.Defs`, we formulate `IsSkewCorner A x₁ y₁ x₂ y₂ y'` over any
commutative additive monoid via the condition `x₁ + y₂ = x₂ + y₁`, and say `A` is skew corner-free
(`IsSkewCornerFree A`) if every skew corner in `A` satisfies `x₁ = x₂`.

We establish:
- basic API, ambient-product restatements, monotonicity, and subsingleton cases on commutative
  additive monoids;
- additive-group characterizations in terms of configurations `(x, y), (x, y + d), (x + d, y')`
  with `d ≠ 0`, together with `Finset` specializations and the cast bridge between `ℕ × ℕ` and
  `ℤ × ℤ`;
- the implication from skew corner-freeness to Mathlib's `IsCornerFree`, together with explicit
  finite witnesses in `ZMod 3 × ZMod 3` separating `IsCornerFree` from `IsSkewCornerFree` and
  exhibiting a non-singleton skew corner-free set;
- invariance and transfer under group translations, additive equivalences, and Freiman
  `2`-homomorphisms and `2`-isomorphisms;
- the double-counting / averaging bound guaranteeing a group shift whose intersection with a
  product box `B ×ˢ B` has at least average cardinality.

## Main declarations

* `IsSkewCorner`: predicate that `(x₁, y₁), (x₁, y₂), (x₂, y') ∈ A` satisfy `x₁ + y₂ = x₂ + y₁`.
* `IsSkewCornerFree`: predicate that every skew corner in `A` is trivial (`x₁ = x₂`).
* `isSkewCornerFree_def`, `isSkewCornerFree_iff_forall`, `isSkewCornerFree_iff_on`: unfolding and
  ambient-product characterizations of `IsSkewCornerFree`.
* `isSkewCornerFree_iff_add`, `isSkewCornerFree_iff_no_triple`, `isSkewCornerFree_coe_iff_add`,
  `isSkewCornerFree_coe_iff_no_triple`: additive-group and `Finset` characterizations via triples
  `(x, y), (x, y + d), (x + d, y')`.
* `isSkewCornerFree_image_natCast`, `isSkewCornerFree_coe_image_natCast`: equivalence of skew
  corner-freeness in `ℕ × ℕ` and under `Nat.cast` into `ℤ × ℤ`.
* `IsCorner.isSkewCorner`, `IsSkewCornerFree.isCornerFree`,
  `isCornerFree_and_not_isSkewCornerFree_zmod_three`, `isSkewCornerFree_pair_zmod_three`,
  `exists_card_eq_two_and_isSkewCornerFree_zmod_three`: comparison with `IsCornerFree` and concrete
  `ZMod 3 × ZMod 3` benchmark witnesses.
* `isSkewCornerFree_image_add`, `isSkewCornerFree_image_sub`, `isSkewCornerFree_image_addEquiv`,
  `IsSkewCorner.image`, `IsSkewCornerFree.of_image`, `isSkewCorner_image`,
  `isSkewCornerFree_image`, `IsSkewCornerFree.image_of_injOn_add_eq`: permanence under
  translations, additive equivalences, and Freiman `2`-maps.
* `Finset.exists_sub_shift_inter_product_card_ge`: averaging shift existence for
  `((T - s) ∩ (B ×ˢ B)).card`.

## Source correspondence

* Equation `\eqref{skew}` and surrounding prose in Section 1 (`main.tex`, lines 132–139):
  `IsSkewCorner`, `IsSkewCornerFree`, `isSkewCornerFree_iff_add`,
  `isSkewCornerFree_iff_no_triple`, `IsCorner.isSkewCorner`, `IsSkewCornerFree.isCornerFree`.
* Section 2 shift-and-Freiman-encoding reduction (`main.tex`, lines 177–183):
  `isSkewCornerFree_image_sub`, `IsSkewCornerFree.image_of_injOn_add_eq`,
  `isSkewCornerFree_image`, `Finset.exists_sub_shift_inter_product_card_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17507

open Set

/-! ### Skew corners in commutative additive monoids -/

section AddCommMonoid

variable {G : Type*} [AddCommMonoid G] {A B : Set (G × G)} {s : Set G} {x₁ y₁ x₂ y₂ y' : G}

/-- A **skew corner** of a set `A` in a commutative additive monoid is a configuration of points of
the form `(x, y), (x, y + d), (x + d, y')`. It is **nontrivial** if `d ≠ 0`.

Here we define it as points `(x₁, y₁), (x₁, y₂), (x₂, y')` in `A` satisfying `x₁ + y₂ = x₂ + y₁`
so that the definition makes sense in arbitrary commutative additive monoids such as `ℕ`. -/
@[mk_iff]
structure IsSkewCorner (A : Set (G × G)) (x₁ y₁ x₂ y₂ y' : G) : Prop where
  /-- The base point `(x₁, y₁)` belongs to `A`. -/
  fst_fst_mem : (x₁, y₁) ∈ A
  /-- The vertical-arm point `(x₁, y₂)` belongs to `A`. -/
  fst_snd_mem : (x₁, y₂) ∈ A
  /-- The shifted-column point `(x₂, y')` belongs to `A`. -/
  snd_mem : (x₂, y') ∈ A
  /-- The step relation `x₁ + y₂ = x₂ + y₁` holds. -/
  add_eq_add : x₁ + y₂ = x₂ + y₁

/-- A **skew corner-free set** in `G × G` is a set containing no nontrivial skew corner, meaning
that every skew corner `(x₁, y₁), (x₁, y₂), (x₂, y')` in `A` satisfies `x₁ = x₂`. -/
def IsSkewCornerFree (A : Set (G × G)) : Prop :=
  ∀ ⦃x₁ y₁ x₂ y₂ y'⦄, IsSkewCorner A x₁ y₁ x₂ y₂ y' → x₁ = x₂

/-- Definitional characterization of `IsSkewCornerFree`. -/
theorem isSkewCornerFree_def {A : Set (G × G)} :
    IsSkewCornerFree A ↔ ∀ ⦃x₁ y₁ x₂ y₂ y'⦄, IsSkewCorner A x₁ y₁ x₂ y₂ y' → x₁ = x₂ :=
  Iff.rfl

/-- Explicit elementwise characterization of `IsSkewCornerFree` without bundled `IsSkewCorner`
structures. -/
@[grind =]
theorem isSkewCornerFree_iff_forall {A : Set (G × G)} :
    IsSkewCornerFree A ↔
      ∀ x₁ y₁ x₂ y₂ y' : G,
        (x₁, y₁) ∈ A → (x₁, y₂) ∈ A → (x₂, y') ∈ A → x₁ + y₂ = x₂ + y₁ → x₁ = x₂ := by
  simp only [isSkewCornerFree_def, isSkewCorner_iff, and_imp]

/-- Restatement of `IsSkewCornerFree` when `A` is contained in an ambient product set `s ×ˢ s`. -/
theorem isSkewCornerFree_iff_on (hAs : A ⊆ s ×ˢ s) :
    IsSkewCornerFree A ↔
      ∀ ⦃x₁⦄, x₁ ∈ s → ∀ ⦃y₁⦄, y₁ ∈ s → ∀ ⦃x₂⦄, x₂ ∈ s → ∀ ⦃y₂⦄, y₂ ∈ s →
        ∀ ⦃y'⦄, y' ∈ s → IsSkewCorner A x₁ y₁ x₂ y₂ y' → x₁ = x₂ :=
  ⟨fun hA _ _ _ _ _ _ _ _ _ _ hxy ↦ hA hxy,
    fun hA _ _ _ _ _ hxy ↦
      hA (hAs hxy.fst_fst_mem).1 (hAs hxy.fst_fst_mem).2
        (hAs hxy.snd_mem).1 (hAs hxy.fst_snd_mem).2 (hAs hxy.snd_mem).2 hxy⟩

/-- Monotonicity of `IsSkewCorner` with respect to set inclusion. -/
theorem IsSkewCorner.mono (hAB : A ⊆ B) (hA : IsSkewCorner A x₁ y₁ x₂ y₂ y') :
    IsSkewCorner B x₁ y₁ x₂ y₂ y' where
  fst_fst_mem := hAB hA.fst_fst_mem
  fst_snd_mem := hAB hA.fst_snd_mem
  snd_mem := hAB hA.snd_mem
  add_eq_add := hA.add_eq_add

/-- Subsets of skew corner-free sets are skew corner-free. -/
theorem IsSkewCornerFree.mono (hAB : A ⊆ B) (hB : IsSkewCornerFree B) : IsSkewCornerFree A :=
  fun _ _ _ _ _ hxy ↦ hB (hxy.mono hAB)

/-- The empty set contains no skew corners. -/
@[simp]
theorem not_isSkewCorner_empty : ¬ IsSkewCorner (∅ : Set (G × G)) x₁ y₁ x₂ y₂ y' := by
  simp [isSkewCorner_iff]

/-- Every subsingleton subset of `G × G` is skew corner-free. -/
@[simp]
theorem isSkewCornerFree_of_subsingleton (hA : A.Subsingleton) : IsSkewCornerFree A :=
  fun _ _ _ _ _ hxy ↦ congrArg Prod.fst (hA hxy.fst_fst_mem hxy.snd_mem)

/-- The empty set in `G × G` is skew corner-free. -/
theorem isSkewCornerFree_empty : IsSkewCornerFree (∅ : Set (G × G)) :=
  isSkewCornerFree_of_subsingleton subsingleton_empty

/-- Every singleton in `G × G` is skew corner-free. -/
theorem isSkewCornerFree_singleton (x : G × G) : IsSkewCornerFree ({x} : Set (G × G)) :=
  isSkewCornerFree_of_subsingleton subsingleton_singleton

/-- Every regular corner `(x₁, y₁), (x₁, y₂), (x₂, y₁)` in `A` is a skew corner with `y' = y₁`. -/
theorem IsCorner.isSkewCorner {x₁ y₁ x₂ y₂ : G} (h : IsCorner A x₁ y₁ x₂ y₂) :
    IsSkewCorner A x₁ y₁ x₂ y₂ y₁ where
  fst_fst_mem := h.fst_fst_mem
  fst_snd_mem := h.fst_snd_mem
  snd_mem := h.snd_fst_mem
  add_eq_add := h.add_eq_add

/-- Every skew corner-free set in `G × G` is corner-free. -/
theorem IsSkewCornerFree.isCornerFree (h : IsSkewCornerFree A) : IsCornerFree A :=
  fun _ _ _ _ hc ↦ h (IsCorner.isSkewCorner hc)

end AddCommMonoid

/-! ### Permanence under Freiman homomorphisms, isomorphisms, and additive equivalences -/

section Freiman

variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] {A : Set (G × G)} {s : Set G}
  {t : Set H} {f : G → H} {x₁ y₁ x₂ y₂ y' : G}

/-- Skew corners are preserved under additive `2`-Freiman homomorphisms on `s`. -/
theorem IsSkewCorner.image (hf : IsAddFreimanHom 2 s t f) (hAs : A ⊆ s ×ˢ s)
    (hA : IsSkewCorner A x₁ y₁ x₂ y₂ y') :
    IsSkewCorner (Prod.map f f '' A) (f x₁) (f y₁) (f x₂) (f y₂) (f y') := by
  obtain ⟨hx₁y₁, hx₁y₂, hx₂y', hxy⟩ := hA
  exact ⟨mem_image_of_mem _ hx₁y₁, mem_image_of_mem _ hx₁y₂, mem_image_of_mem _ hx₂y',
    hf.add_eq_add (hAs hx₁y₁).1 (hAs hx₁y₂).2 (hAs hx₂y').1 (hAs hx₁y₁).2 hxy⟩

/-- Skew corner-freeness pulls back along an injective additive `2`-Freiman homomorphism. -/
theorem IsSkewCornerFree.of_image (hf : IsAddFreimanHom 2 s t f) (hf' : s.InjOn f)
    (hAs : A ⊆ s ×ˢ s) (hA : IsSkewCornerFree (Prod.map f f '' A)) : IsSkewCornerFree A :=
  fun _ _ _ _ _ hxy ↦
    hf' (hAs hxy.fst_fst_mem).1 (hAs hxy.snd_mem).1 <| hA <| hxy.image hf hAs

/-- Additive `2`-Freiman isomorphisms preserve and reflect skew corners on `s`. -/
theorem isSkewCorner_image (hf : IsAddFreimanIso 2 s t f) (hAs : A ⊆ s ×ˢ s)
    (hx₁ : x₁ ∈ s) (hy₁ : y₁ ∈ s) (hx₂ : x₂ ∈ s) (hy₂ : y₂ ∈ s) (hy' : y' ∈ s) :
    IsSkewCorner (Prod.map f f '' A) (f x₁) (f y₁) (f x₂) (f y₂) (f y') ↔
      IsSkewCorner A x₁ y₁ x₂ y₂ y' := by
  have hf' := hf.bijOn.injOn.prodMap hf.bijOn.injOn
  rw [isSkewCorner_iff, isSkewCorner_iff]
  congr!
  · exact hf'.mem_image_iff hAs (mk_mem_prod hx₁ hy₁)
  · exact hf'.mem_image_iff hAs (mk_mem_prod hx₁ hy₂)
  · exact hf'.mem_image_iff hAs (mk_mem_prod hx₂ hy')
  · exact hf.add_eq_add hx₁ hy₂ hx₂ hy₁

/-- Skew corner-freeness is invariant under additive `2`-Freiman isomorphisms on `s`. -/
theorem isSkewCornerFree_image (hf : IsAddFreimanIso 2 s t f) (hAs : A ⊆ s ×ˢ s) :
    IsSkewCornerFree (Prod.map f f '' A) ↔ IsSkewCornerFree A := by
  have hAt : Prod.map f f '' A ⊆ t ×ˢ t :=
    ((hf.bijOn.mapsTo.prodMap hf.bijOn.mapsTo).mono hAs Subset.rfl).image_subset
  rw [isSkewCornerFree_iff_on hAs, isSkewCornerFree_iff_on hAt]
  simp +contextual only [hf.bijOn.forall, isSkewCorner_image hf hAs, hf.bijOn.injOn.eq_iff]

/-- Forward transfer of `IsSkewCornerFree` along an additive `2`-Freiman isomorphism. -/
theorem IsSkewCornerFree.image (hf : IsAddFreimanIso 2 s t f) (hAs : A ⊆ s ×ˢ s)
    (hA : IsSkewCornerFree A) : IsSkewCornerFree (Prod.map f f '' A) :=
  (isSkewCornerFree_image hf hAs).2 hA

/-- If `f` is injective on `s` and reflects `2`-sums on `s`, then `Prod.map f f` preserves skew
corner-freeness for any `A ⊆ s ×ˢ s`. -/
theorem IsSkewCornerFree.image_of_injOn_add_eq (hAs : A ⊆ s ×ˢ s) (hinj : s.InjOn f)
    (hadd : ∀ x₁ ∈ s, ∀ y₂ ∈ s, ∀ x₂ ∈ s, ∀ y₁ ∈ s,
      f x₁ + f y₂ = f x₂ + f y₁ → x₁ + y₂ = x₂ + y₁)
    (hA : IsSkewCornerFree A) :
    IsSkewCornerFree (Prod.map f f '' A) := by
  rw [isSkewCornerFree_iff_forall]
  rintro u₁ v₁ u₂ v₂ v' ⟨⟨x₁, y₁⟩, hxy₁, hp₁⟩ ⟨⟨x₁', y₂⟩, hxy₂, hp₂⟩
    ⟨⟨x₂, y'⟩, hx₂y', hp₃⟩ huv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₁
  obtain ⟨hx₁', rfl⟩ := Prod.mk.inj hp₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp₃
  have hx₁s : x₁ ∈ s := (hAs hxy₁).1
  have hy₁s : y₁ ∈ s := (hAs hxy₁).2
  have hx₁'s : x₁' ∈ s := (hAs hxy₂).1
  have hy₂s : y₂ ∈ s := (hAs hxy₂).2
  have hx₂s : x₂ ∈ s := (hAs hx₂y').1
  have hx_eq : x₁' = x₁ := hinj hx₁'s hx₁s hx₁'
  subst x₁'
  have hsum : x₁ + y₂ = x₂ + y₁ := hadd x₁ hx₁s y₂ hy₂s x₂ hx₂s y₁ hy₁s huv
  exact congrArg f (hA ⟨hxy₁, hxy₂, hx₂y', hsum⟩)

/-- Skew corner-freeness is invariant under `Prod.map e e` for any additive equivalence
`e : G ≃+ H`. -/
theorem isSkewCornerFree_image_addEquiv (e : G ≃+ H) :
    IsSkewCornerFree (Prod.map e e '' A) ↔ IsSkewCornerFree A := by
  have hbij : BijOn e (univ : Set G) (univ : Set H) :=
    ⟨mapsTo_univ _ _, e.injective.injOn, fun y _ ↦ ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩
  have he : IsAddFreimanIso 2 (univ : Set G) (univ : Set H) e :=
    AddEquivClass.isAddFreimanIso e hbij
  exact isSkewCornerFree_image he ((subset_univ A).trans_eq univ_prod_univ.symm)

end Freiman

/-! ### Group characterizations, translations, and the `ℕ × ℕ` to `ℤ × ℤ` bridge -/

section AddCommGroup

variable {G : Type*} [AddCommGroup G] {A : Set (G × G)}

/-- In an additive commutative group, `A` is skew corner-free if and only if every configuration
`(x, y), (x, y + d), (x + d, y')` in `A` has `d = 0`. -/
theorem isSkewCornerFree_iff_add :
    IsSkewCornerFree A ↔
      ∀ x y y' d : G, (x, y) ∈ A → (x, y + d) ∈ A → (x + d, y') ∈ A → d = 0 := by
  constructor
  · intro hA x y y' d hxy hxyd hxdy'
    have hc : IsSkewCorner A x y (x + d) (y + d) y' :=
      ⟨hxy, hxyd, hxdy', by abel⟩
    simpa using (hA hc).symm
  · intro h x₁ y₁ x₂ y₂ y' hc
    have hd : y₂ - y₁ = 0 := by
      apply h x₁ y₁ y' (y₂ - y₁) hc.fst_fst_mem
      · simpa only [add_sub_cancel] using hc.fst_snd_mem
      · have hx : x₁ + (y₂ - y₁) = x₂ := by
          calc
            x₁ + (y₂ - y₁) = x₁ + y₂ - y₁ := by abel
            _ = x₂ + y₁ - y₁ := by rw [hc.add_eq_add]
            _ = x₂ := by abel
        simpa only [hx] using hc.snd_mem
    have hy : y₂ = y₁ := sub_eq_zero.mp hd
    have hsum := hc.add_eq_add
    rw [hy] at hsum
    exact add_right_cancel hsum

/-- In an additive commutative group, `A` is skew corner-free if and only if `A` contains no triple
`(x, y), (x, y + d), (x + d, y')` with `d ≠ 0`. -/
theorem isSkewCornerFree_iff_no_triple :
    IsSkewCornerFree A ↔
      ∀ x y y' d : G, d ≠ 0 → ¬ ((x, y) ∈ A ∧ (x, y + d) ∈ A ∧ (x + d, y') ∈ A) := by
  rw [isSkewCornerFree_iff_add]
  constructor
  · rintro h x y y' d hd ⟨h₁, h₂, h₃⟩
    exact hd (h x y y' d h₁ h₂ h₃)
  · intro h x y y' d h₁ h₂ h₃
    by_contra hd
    exact h x y y' d hd ⟨h₁, h₂, h₃⟩

/-- `Finset` specialization of `isSkewCornerFree_iff_add` without decidability assumptions. -/
theorem isSkewCornerFree_coe_iff_add {S : Finset (G × G)} :
    IsSkewCornerFree (S : Set (G × G)) ↔
      ∀ x y y' d : G, (x, y) ∈ S → (x, y + d) ∈ S → (x + d, y') ∈ S → d = 0 := by
  simp only [isSkewCornerFree_iff_add, Finset.mem_coe]

/-- `Finset` specialization of `isSkewCornerFree_iff_no_triple` without decidability
assumptions. -/
theorem isSkewCornerFree_coe_iff_no_triple {S : Finset (G × G)} :
    IsSkewCornerFree (S : Set (G × G)) ↔
      ∀ x y y' d : G, d ≠ 0 → ¬ ((x, y) ∈ S ∧ (x, y + d) ∈ S ∧ (x + d, y') ∈ S) := by
  simp only [isSkewCornerFree_iff_no_triple, Finset.mem_coe]

/-- Skew corner-freeness is preserved and reflected under translation by `+ s` in `G × G`. -/
theorem isSkewCornerFree_image_add (s : G × G) :
    IsSkewCornerFree ((fun p ↦ p + s) '' A) ↔ IsSkewCornerFree A := by
  have hshift : ∀ {B : Set (G × G)} (t : G × G),
      IsSkewCornerFree B → IsSkewCornerFree ((fun p ↦ p + t) '' B) := by
    intro B t hB
    rw [isSkewCornerFree_iff_add] at hB ⊢
    rintro x y y' d ⟨⟨x₀, y₀⟩, h₀, hxy₀⟩ ⟨⟨x₁, y₁⟩, h₁, hxy₁⟩ ⟨⟨x₂, y₂⟩, h₂, hxy₂⟩
    have hx₀ : x₀ = x - t.1 := eq_sub_iff_add_eq.mpr (congrArg Prod.fst hxy₀)
    have hy₀ : y₀ = y - t.2 := eq_sub_iff_add_eq.mpr (congrArg Prod.snd hxy₀)
    have hx₁ : x₁ = x - t.1 := eq_sub_iff_add_eq.mpr (congrArg Prod.fst hxy₁)
    have hy₁ : y₁ = y - t.2 + d := by
      have hy₁' : y₁ + t.2 = y + d := congrArg Prod.snd hxy₁
      calc
        y₁ = y + d - t.2 := eq_sub_iff_add_eq.mpr hy₁'
        _ = y - t.2 + d := by abel
    have hx₂ : x₂ = x - t.1 + d := by
      have hx₂' : x₂ + t.1 = x + d := congrArg Prod.fst hxy₂
      calc
        x₂ = x + d - t.1 := eq_sub_iff_add_eq.mpr hx₂'
        _ = x - t.1 + d := by abel
    rw [hx₀, hy₀] at h₀
    rw [hx₁, hy₁] at h₁
    rw [hx₂] at h₂
    exact hB (x - t.1) (y - t.2) y₂ d h₀ h₁ h₂
  refine ⟨fun h ↦ ?_, hshift s⟩
  have hback := hshift (-s) h
  have himg : (fun p ↦ p + -s) '' ((fun p ↦ p + s) '' A) = A := by
    ext p
    simp only [mem_image, exists_exists_and_eq_and, add_neg_cancel_right, exists_eq_right]
  rwa [himg] at hback

/-- Skew corner-freeness is preserved and reflected under translation by `- s` in `G × G`. -/
theorem isSkewCornerFree_image_sub (s : G × G) :
    IsSkewCornerFree ((fun p ↦ p - s) '' A) ↔ IsSkewCornerFree A := by
  simp_rw [sub_eq_add_neg]
  exact isSkewCornerFree_image_add (-s)

end AddCommGroup

section NatIntBridge

/-- Embedding `ℕ × ℕ` into `ℤ × ℤ` via `Nat.cast` preserves and reflects `IsSkewCornerFree`. -/
theorem isSkewCornerFree_image_natCast {A : Set (ℕ × ℕ)} :
    IsSkewCornerFree (Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ) '' A) ↔
      IsSkewCornerFree A := by
  have hAu : A ⊆ (univ : Set ℕ) ×ˢ (univ : Set ℕ) :=
    (subset_univ A).trans_eq univ_prod_univ.symm
  have hhom : IsAddFreimanHom 2 (univ : Set ℕ) (univ : Set ℤ) (Nat.cast : ℕ → ℤ) :=
    AddHomClass.isAddFreimanHom (Nat.castAddMonoidHom ℤ) (mapsTo_univ _ _)
  refine ⟨IsSkewCornerFree.of_image hhom Nat.cast_injective.injOn hAu, ?_⟩
  refine IsSkewCornerFree.image_of_injOn_add_eq hAu Nat.cast_injective.injOn ?_
  intro x₁ _ y₂ _ x₂ _ y₁ _ hsum
  exact_mod_cast hsum

/-- `Finset` specialization of `isSkewCornerFree_image_natCast` for `S : Finset (ℕ × ℕ)`. -/
theorem isSkewCornerFree_coe_image_natCast {S : Finset (ℕ × ℕ)} :
    IsSkewCornerFree
        ((S.image (Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ)) : Finset (ℤ × ℤ)) :
          Set (ℤ × ℤ)) ↔
      IsSkewCornerFree (S : Set (ℕ × ℕ)) := by
  rw [Finset.coe_image, isSkewCornerFree_image_natCast]

end NatIntBridge

/-! ### Benchmark witnesses in `ZMod 3 × ZMod 3` -/

section Benchmarks

/-- The three-element subset `{(0, 0), (0, 1), (1, 2)}` of `ZMod 3 × ZMod 3` is corner-free
(`IsCornerFree`) because its three points have pairwise distinct second coordinates, yet is not skew
corner-free (`¬ IsSkewCornerFree`) because `(0, 0), (0, 1), (1, 2)` form a skew corner with step
`d = 1`. -/
theorem isCornerFree_and_not_isSkewCornerFree_zmod_three :
    IsCornerFree
        (({(0, 0), (0, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)) : Set (ZMod 3 × ZMod 3)) ∧
      ¬ IsSkewCornerFree
        (({(0, 0), (0, 1), (1, 2)} : Finset (ZMod 3 × ZMod 3)) : Set (ZMod 3 × ZMod 3)) := by
  constructor
  · intro x₁ y₁ x₂ y₂ hc
    have h₁ := hc.fst_fst_mem
    have h₂ := hc.snd_fst_mem
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hx.symm
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact hx.symm
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact absurd hy (by decide)
    · exact hx.symm
  · intro hfree
    rw [isSkewCornerFree_coe_iff_add] at hfree
    have hd : (1 : ZMod 3) = 0 := hfree 0 0 2 1 (by decide) (by decide) (by decide)
    exact absurd hd (by decide)

/-- The two-element subset `{(0, 0), (1, 1)}` of `ZMod 3 × ZMod 3` is a non-singleton skew
corner-free set. -/
theorem isSkewCornerFree_pair_zmod_three :
    IsSkewCornerFree
      (({(0, 0), (1, 1)} : Finset (ZMod 3 × ZMod 3)) : Set (ZMod 3 × ZMod 3)) := by
  intro x₁ y₁ x₂ y₂ y' hc
  have h₁ := hc.fst_fst_mem
  have h₂ := hc.fst_snd_mem
  have hsum := hc.add_eq_add
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
    Prod.mk.injEq] at h₁ h₂
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · subst hy
    exact add_right_cancel hsum
  · exact absurd hx (by decide)
  · exact absurd hx (by decide)
  · subst hy
    exact add_right_cancel hsum

/-- Existence of a non-singleton (`card = 2`) skew corner-free subset of `ZMod 3 × ZMod 3`,
witnessed by `{(0, 0), (1, 1)}`. -/
theorem exists_card_eq_two_and_isSkewCornerFree_zmod_three :
    ∃ S : Finset (ZMod 3 × ZMod 3),
      S.card = 2 ∧ IsSkewCornerFree (S : Set (ZMod 3 × ZMod 3)) :=
  ⟨{(0, 0), (1, 1)}, by decide, isSkewCornerFree_pair_zmod_three⟩

end Benchmarks

/-! ### Random-shift box averaging -/

section BoxShift

private lemma sum_sub_shift_inter_product_card
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset (G × G)) (B : Finset G) :
    ∑ s : G × G, ((T.image fun p ↦ p - s) ∩ (B ×ˢ B)).card = T.card * B.card ^ 2 := by
  have hmem : ∀ (s q : G × G), q ∈ T.image (fun p ↦ p - s) ↔ q + s ∈ T := by
    intro s q
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa only [sub_add_cancel] using hp
    · intro hqs
      exact ⟨q + s, hqs, add_sub_cancel_right q s⟩
  have hinner : ∀ q : G × G,
      (∑ s : G × G, if q + s ∈ T then (1 : ℕ) else 0) = T.card := by
    intro q
    have heq :
        (∑ s : G × G, if q + s ∈ T then (1 : ℕ) else 0) =
          ∑ p : G × G, if p ∈ T then (1 : ℕ) else 0 :=
      Fintype.sum_equiv (Equiv.addLeft q)
        (fun s ↦ if q + s ∈ T then (1 : ℕ) else 0)
        (fun p ↦ if p ∈ T then (1 : ℕ) else 0) (fun _ ↦ rfl)
    rw [heq]
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_univ_mem]
  calc
    ∑ s : G × G, ((T.image fun p ↦ p - s) ∩ (B ×ˢ B)).card
        = ∑ s : G × G, ∑ q ∈ B ×ˢ B, if q ∈ T.image (fun p ↦ p - s) then 1 else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_eq_sum_ones,
            Finset.sum_filter]
    _ = ∑ s : G × G, ∑ q ∈ B ×ˢ B, if q + s ∈ T then 1 else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [hmem s q]
    _ = ∑ q ∈ B ×ˢ B, ∑ s : G × G, if q + s ∈ T then 1 else 0 := Finset.sum_comm
    _ = ∑ _q ∈ B ×ˢ B, T.card := Finset.sum_congr rfl fun q _ ↦ hinner q
    _ = (B ×ˢ B).card * T.card := by rw [Finset.sum_const, smul_eq_mul]
    _ = T.card * B.card ^ 2 := by rw [Finset.card_product, ← sq, mul_comm]

/-- Averaging over all shifts `s : G × G` guarantees the existence of `s` such that
`T.card * B.card ^ 2 ≤ (Fintype.card G) ^ 2 * ((T.image fun p ↦ p - s) ∩ (B ×ˢ B)).card`. -/
theorem Finset.exists_sub_shift_inter_product_card_ge
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset (G × G)) (B : Finset G) :
    ∃ s : G × G,
      T.card * B.card ^ 2 ≤
        (Fintype.card G) ^ 2 * ((T.image fun p ↦ p - s) ∩ (B ×ˢ B)).card := by
  let f : G × G → ℕ := fun s ↦ ((T.image fun p ↦ p - s) ∩ (B ×ˢ B)).card
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨s, ?_⟩
  calc
    T.card * B.card ^ 2 = ∑ s' : G × G, f s' :=
      (sum_sub_shift_inter_product_card T B).symm
    _ ≤ ∑ _s' : G × G, f s :=
      Finset.sum_le_sum fun s' _ ↦ hs s' (Finset.mem_univ s')
    _ = (Fintype.card G) ^ 2 * f s := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← sq, smul_eq_mul]

end BoxShift

end Papers.arxiv_2401_17507
