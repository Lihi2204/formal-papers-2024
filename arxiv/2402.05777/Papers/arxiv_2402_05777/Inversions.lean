module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Fernandes, Alexei Vernitski, "Groups
   of permutations preserving orientation (parity) of subsets of a fixed size, and related
   monoids", arXiv:2402.05777v1, https://arxiv.org/abs/2402.05777v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2402_05777.Defs
public import TauCeti.Data.Finset.Inversions
public import TauCeti.GroupTheory.Perm.Inversion

/-!
# Inversions of Partial Mappings and the Subset-Parity Groups $\Gamma_n^t$

This module formalizes under standard Lean axioms injective partial mappings, their inversion
counts and parity, Lemma 1 (`lem:product-is-even`), and the subset-parity permutation groups
$\Gamma_n^t$ together with the boundary cases $t = 1, 2, n$ from Section 2 of Fernandes and
Vernitski, *Groups of permutations preserving orientation (parity) of subsets of a fixed size,
and related monoids* (`arXiv:2402.05777v1`).

## Main declarations

* `Papers.arxiv_2402_05777.IsInjectivePartial`, `Papers.arxiv_2402_05777.partialInversions`,
  `Papers.arxiv_2402_05777.IsEvenPartial`, `Papers.arxiv_2402_05777.IsOddPartial`:
  injectivity, inversions, and parity of partial mappings.
* `Papers.arxiv_2402_05777.IsEvenPartial.comp`,
  `Papers.arxiv_2402_05777.isEvenPartial_comp`: Lemma 1 (`lem:product-is-even`).
* `Papers.arxiv_2402_05777.gammaGroup`, `Papers.arxiv_2402_05777.gammaGroup_one`,
  `Papers.arxiv_2402_05777.gammaGroup_two`, `Papers.arxiv_2402_05777.gammaGroup_self`:
  the groups $\Gamma_n^t$ and the special cases $\Gamma_n^1 = S_n$,
  $\Gamma_n^2 = \{\iota_n\}$, $\Gamma_n^n = A_n$.

## Source correspondence

* Section 2 (`sec:definition-groups`, lines 86–118): inversions and parity of partial
  bijections, Lemma 1 (`lem:product-is-even`), definition of $\Gamma_n^t$, and the identities
  $\Gamma_n^1 = S_n$, $\Gamma_n^2 = \{\iota_n\}$, $\Gamma_n^n = A_n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05777

/-! ### Section 2: Inversions, parity of partial bijections, and the groups $\Gamma_n^t$ -/

/-- Injective partial mappings `α : Fin n →. Fin m`. -/
def IsInjectivePartial {n m : ℕ} (α : Fin n →. Fin m) : Prop :=
  ∀ ⦃x y : Fin n⦄ ⦃z : Fin m⦄, z ∈ α x → z ∈ α y → x = y

/-- Unfolding lemma for `IsInjectivePartial`. -/
theorem isInjectivePartial_def {n m : ℕ} (α : Fin n →. Fin m) :
    IsInjectivePartial α ↔ ∀ ⦃x y : Fin n⦄ ⦃z : Fin m⦄, z ∈ α x → z ∈ α y → x = y := by rfl

/-- `PFun.res f S` is an injective partial mapping if and only if `f` is injective on `S`. -/
@[simp, grind =] theorem isInjectivePartial_res_iff {n m : ℕ} {f : Fin n → Fin m}
    {S : Set (Fin n)} : IsInjectivePartial (PFun.res f S) ↔ Set.InjOn f S := by
  rw [isInjectivePartial_def]
  refine ⟨fun h x hx y hy hxy => h ((PFun.mem_res f S x _).mpr ⟨hx, rfl⟩)
    ((PFun.mem_res f S y _).mpr ⟨hy, hxy.symm⟩), fun h x y z hx hy => ?_⟩
  obtain ⟨hxS, rfl⟩ := (PFun.mem_res f S x z).mp hx
  obtain ⟨hyS, hfy⟩ := (PFun.mem_res f S y _).mp hy
  exact h hxS hyS hfy.symm

/-- A lifted total function is an injective partial mapping if and only if it is injective. -/
@[simp, grind =] theorem isInjectivePartial_coe_iff {n m : ℕ} {f : Fin n → Fin m} :
    IsInjectivePartial (f : Fin n →. Fin m) ↔ Function.Injective f := by
  simpa [PFun.res_univ] using isInjectivePartial_res_iff (f := f) (S := Set.univ)

/-- Finite set of inversions of a partial mapping `α : Fin n →. Fin m`. -/
noncomputable def partialInversions {n m : ℕ} (α : Fin n →. Fin m) : Finset (Fin n × Fin n) :=
  let _ := Classical.decPred fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ ∃ y₁ ∈ α p.1, ∃ y₂ ∈ α p.2, y₂ < y₁
  Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ ∃ y₁ ∈ α p.1, ∃ y₂ ∈ α p.2, y₂ < y₁

/-- Membership characterization for `partialInversions α`. -/
@[simp, grind =] theorem mem_partialInversions_iff {n m : ℕ} {α : Fin n →. Fin m}
    {p : Fin n × Fin n} :
    p ∈ partialInversions α ↔ p.1 < p.2 ∧ ∃ y₁ ∈ α p.1, ∃ y₂ ∈ α p.2, y₂ < y₁ := by
  simp [partialInversions]

/-- Inversions of `PFun.res f S` coincide with `S.inversions f`. -/
@[simp, grind =] theorem partialInversions_res {n m : ℕ} (f : Fin n → Fin m) (S : Finset (Fin n)) :
    partialInversions (PFun.res f (S : Set (Fin n))) = S.inversions f := by
  ext ⟨x, y⟩
  simp only [mem_partialInversions_iff, PFun.mem_res, Finset.mem_coe, Finset.mem_inversions]
  exact ⟨fun ⟨hxy, _, ⟨hx, rfl⟩, _, ⟨hy, rfl⟩, hlt⟩ => ⟨hx, hy, hxy, hlt⟩,
    fun ⟨hx, hy, hxy, hlt⟩ => ⟨hxy, f x, ⟨hx, rfl⟩, f y, ⟨hy, rfl⟩, hlt⟩⟩

/-- Inversions of a lifted total function `f` coincide with `Finset.univ.inversions f`. -/
@[simp, grind =] theorem partialInversions_coe {n m : ℕ} (f : Fin n → Fin m) :
    partialInversions (f : Fin n →. Fin m) = Finset.univ.inversions f := by
  simpa [PFun.res_univ] using partialInversions_res f Finset.univ

/-- A partial mapping `α : Fin n →. Fin m` is even if its number of inversions is even. -/
def IsEvenPartial {n m : ℕ} (α : Fin n →. Fin m) : Prop := Even (partialInversions α).card

/-- Unfolding lemma for `IsEvenPartial`. -/
@[grind =] theorem isEvenPartial_def {n m : ℕ} (α : Fin n →. Fin m) :
    IsEvenPartial α ↔ Even (partialInversions α).card := by rfl

/-- Characterization of `IsEvenPartial`. -/
theorem isEvenPartial_iff {n m : ℕ} {α : Fin n →. Fin m} :
    IsEvenPartial α ↔ Even (partialInversions α).card := by rfl

/-- A partial mapping `α : Fin n →. Fin m` is odd if its number of inversions is odd. -/
def IsOddPartial {n m : ℕ} (α : Fin n →. Fin m) : Prop := Odd (partialInversions α).card

/-- Unfolding lemma for `IsOddPartial`. -/
@[grind =] theorem isOddPartial_def {n m : ℕ} (α : Fin n →. Fin m) :
    IsOddPartial α ↔ Odd (partialInversions α).card := by rfl

/-- Characterization of `IsOddPartial`. -/
theorem isOddPartial_iff {n m : ℕ} {α : Fin n →. Fin m} :
    IsOddPartial α ↔ Odd (partialInversions α).card := by rfl

/-- `PFun.res f S` is even if and only if `(S.inversions f).card` is even. -/
@[simp, grind =] theorem isEvenPartial_res_iff {n m : ℕ} {f : Fin n → Fin m}
    {S : Finset (Fin n)} :
    IsEvenPartial (PFun.res f (S : Set (Fin n))) ↔ Even (S.inversions f).card := by
  rw [isEvenPartial_def, partialInversions_res]

/-- `PFun.res f S` is odd if and only if `(S.inversions f).card` is odd. -/
@[simp, grind =] theorem isOddPartial_res_iff {n m : ℕ} {f : Fin n → Fin m}
    {S : Finset (Fin n)} :
    IsOddPartial (PFun.res f (S : Set (Fin n))) ↔ Odd (S.inversions f).card := by
  rw [isOddPartial_def, partialInversions_res]

/-- Every order-preserving partial mapping has zero inversions and is therefore even. -/
theorem isEvenPartial_of_isOrderPreservingPartial {n m : ℕ} {α : Fin n →. Fin m}
    (hα : IsOrderPreservingPartial α) : IsEvenPartial α := by
  rw [isEvenPartial_def]
  have hemp : partialInversions α = ∅ := by
    ext ⟨x, y⟩; simp only [mem_partialInversions_iff, Finset.notMem_empty, iff_false, not_and]
    exact fun hxy ⟨_, hy₁, _, hy₂, hlt⟩ =>
      not_lt_of_ge ((isOrderPreservingPartial_def α).mp hα hy₁ hy₂ hxy) hlt
  simp [hemp]

/-- A permutation `σ` of `Fin n` is even as a partial mapping iff `σ ∈ alternatingGroup (Fin n)`. -/
@[simp, grind =] theorem isEvenPartial_coe_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsEvenPartial ((⇑σ : Fin n → Fin n) : Fin n →. Fin n) ↔ σ ∈ alternatingGroup (Fin n) := by
  rw [isEvenPartial_def, partialInversions_coe, Equiv.Perm.mem_alternatingGroup,
    TauCeti.sign_eq_neg_one_pow_card_inversion, neg_one_pow_eq_one_iff_even (by decide)]

/-- A permutation `σ` of `Fin n` is odd as a partial mapping iff `Equiv.Perm.sign σ = -1`. -/
@[simp, grind =] theorem isOddPartial_coe_perm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsOddPartial ((⇑σ : Fin n → Fin n) : Fin n →. Fin n) ↔ Equiv.Perm.sign σ = -1 := by
  rw [isOddPartial_def, ← Nat.not_even_iff_odd, ← isEvenPartial_def,
    isEvenPartial_coe_perm_iff, Equiv.Perm.mem_alternatingGroup]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem card_dom_inversions_eq {n m : ℕ} (γ : Fin n →. Fin m) (D : Finset (Fin n))
    (hD : ∀ x : Fin n, x ∈ D ↔ x ∈ γ.Dom) (h : D → Fin m) (hh : ∀ x : D, h x ∈ γ x.1) :
    ((Finset.univ : Finset D).inversions h).card = (partialInversions γ).card := by
  refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) (fun ⟨x₁, x₂⟩ hp => ?_)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq =>
      Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2))
    fun ⟨x₁, x₂⟩ hp => ?_
  · obtain ⟨-, -, hlt, hhlt⟩ := Finset.mem_inversions.mp hp
    exact mem_partialInversions_iff.mpr ⟨hlt, h x₁, hh x₁, h x₂, hh x₂, hhlt⟩
  · obtain ⟨hlt, y₁, hy₁, y₂, hy₂, hylt⟩ := mem_partialInversions_iff.mp hp
    have hx₁ : x₁ ∈ D := (hD x₁).mpr ((PFun.mem_dom γ x₁).mpr ⟨y₁, hy₁⟩)
    have hx₂ : x₂ ∈ D := (hD x₂).mpr ((PFun.mem_dom γ x₂).mpr ⟨y₂, hy₂⟩)
    refine ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), Finset.mem_inversions.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _, hlt, ?_⟩, rfl⟩
    rwa [show h ⟨x₁, hx₁⟩ = y₁ from Part.mem_unique (hh ⟨x₁, hx₁⟩) hy₁,
      show h ⟨x₂, hx₂⟩ = y₂ from Part.mem_unique (hh ⟨x₂, hx₂⟩) hy₂]

/-- Composition of injective partial mappings with `α.ran ⊆ β.Dom` preserves evenness when `α` and
`β.restrict` are even. -/
theorem IsEvenPartial.comp_of_ran_subset {n k m : ℕ} {α : Fin n →. Fin k}
    {β : Fin k →. Fin m} (hα : IsInjectivePartial α) (hβ : IsInjectivePartial β)
    (hsub : α.ran ⊆ β.Dom) (heα : IsEvenPartial α)
    (heβ : IsEvenPartial (β.restrict hsub)) : IsEvenPartial (β.comp α) := by
  let D : Finset (Fin n) := partialDomFinset α
  let R : Finset (Fin k) := partialDomFinset (β.restrict hsub)
  have hmemR : ∀ x : D, (α x.1).get (mem_partialDomFinset_iff.mp x.2) ∈ R := fun x => by
    rw [mem_partialDomFinset_iff, PFun.dom_restrict]; exact ⟨x.1, Part.get_mem _⟩
  let f : D ↪ R :=
    { toFun := fun x => ⟨(α x.1).get (mem_partialDomFinset_iff.mp x.2), hmemR x⟩
      inj' := fun x₁ x₂ h => by
        have hv : (α x₁.1).get (mem_partialDomFinset_iff.mp x₁.2) =
            (α x₂.1).get (mem_partialDomFinset_iff.mp x₂.2) := congrArg Subtype.val h
        exact Subtype.ext (hα (Part.get_mem _) (hv.symm ▸ Part.get_mem _)) }
  let g : R → Fin m := fun y =>
    (β y.1).get (hsub ((PFun.dom_restrict hsub).subset (mem_partialDomFinset_iff.mp y.2)))
  have hg_inj : Function.Injective g := fun y₁ y₂ h => by
    have hv : (β y₁.1).get _ = (β y₂.1).get _ := h
    exact Subtype.ext (hβ (Part.get_mem _) (hv.symm ▸ Part.get_mem _))
  have hmap_univ : (Finset.univ : Finset D).map f = Finset.univ := by
    ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    obtain ⟨x, hx⟩ := (PFun.dom_restrict hsub).subset (mem_partialDomFinset_iff.mp y.2)
    exact ⟨⟨x, mem_partialDomFinset_iff.mpr ((PFun.mem_dom α x).mpr ⟨y.1, hx⟩)⟩,
      Subtype.ext (Part.get_eq_of_mem hx _)⟩
  have hcard_α : ((Finset.univ : Finset D).inversions f).card = (partialInversions α).card := by
    rw [show (Finset.univ : Finset D).inversions f =
        (Finset.univ : Finset D).inversions (fun x : D => (f x).1) by
      ext ⟨u, v⟩; simp [Finset.mem_inversions]]
    exact card_dom_inversions_eq α D (fun _ => mem_partialDomFinset_iff) _ (fun _ => Part.get_mem _)
  have hcard_β : ((Finset.univ : Finset R).inversions g).card =
      (partialInversions (β.restrict hsub)).card :=
    card_dom_inversions_eq (β.restrict hsub) R (fun _ => mem_partialDomFinset_iff) g fun y =>
      (PFun.mem_restrict hsub _ _).mpr
        ⟨(PFun.dom_restrict hsub).subset (mem_partialDomFinset_iff.mp y.2), Part.get_mem _⟩
  have hdom_comp : ∀ x : Fin n, x ∈ D ↔ x ∈ (β.comp α).Dom := fun x => by
    rw [mem_partialDomFinset_iff, PFun.mem_dom, PFun.mem_dom]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
    · obtain ⟨z, hz⟩ := (PFun.mem_dom β y).mp (hsub ⟨x, hy⟩)
      exact ⟨z, Part.mem_bind_iff.mpr ⟨y, hy, hz⟩⟩
    · obtain ⟨y, hy, -⟩ := Part.mem_bind_iff.mp hz; exact ⟨y, hy⟩
  have hcard_comp : ((Finset.univ : Finset D).inversions (g ∘ f)).card =
      (partialInversions (β.comp α)).card :=
    card_dom_inversions_eq (β.comp α) D hdom_comp (g ∘ f) fun x =>
      Part.mem_bind_iff.mpr ⟨(f x).1, Part.get_mem _, Part.get_mem _⟩
  have heven := Finset.even_card_inversions_comp (f := f) hg_inj (Finset.univ : Finset D)
  rw [hmap_univ, hcard_comp, hcard_α, hcard_β] at heven
  rw [isEvenPartial_def] at heα heβ ⊢; rw [Nat.even_iff] at heven heα heβ ⊢; omega

/-- Composition of two even injective partial mappings with `β.Dom = α.ran` is even. -/
theorem IsEvenPartial.comp {n k m : ℕ} {α : Fin n →. Fin k} {β : Fin k →. Fin m}
    (hα : IsInjectivePartial α) (hβ : IsInjectivePartial β) (hdom : β.Dom = α.ran)
    (heα : IsEvenPartial α) (heβ : IsEvenPartial β) : IsEvenPartial (β.comp α) := by
  have hres : β.restrict hdom.symm.subset = β := by
    ext x y; rw [PFun.mem_restrict, and_iff_right_iff_imp]
    exact fun hy => hdom ▸ (PFun.mem_dom β x).mpr ⟨y, hy⟩
  exact IsEvenPartial.comp_of_ran_subset hα hβ hdom.symm.subset heα (hres.symm ▸ heβ)

/-- Composition of two even injective partial mappings on `Fin n` with `β.Dom = α.ran` is even. -/
theorem isEvenPartial_comp {n : ℕ} {α β : Fin n →. Fin n}
    (hα : IsInjectivePartial α) (hβ : IsInjectivePartial β) (hdom : β.Dom = α.ran)
    (heα : IsEvenPartial α) (heβ : IsEvenPartial β) : IsEvenPartial (β.comp α) :=
  IsEvenPartial.comp hα hβ hdom heα heβ

/-- The subgroup $\Gamma_n^t \le S_n$ of permutations even on every $t$-element subset of
`Fin n`. -/
def gammaGroup (n t : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {α : Equiv.Perm (Fin n) |
    ∀ S : Finset (Fin n), S.card = t → Even (S.inversions α).card}
  one_mem' S _ := by change Even (S.inversions id).card; simp
  mul_mem' {β α} hβ hα S hS := by
    have heven := Finset.even_card_inversions_comp (f := α.toEmbedding) β.injective S
    simp only [Equiv.coe_toEmbedding] at heven
    have hαS : Even (S.inversions α).card := hα S hS
    have hβS : Even ((S.map α.toEmbedding).inversions β).card :=
      hβ (S.map α.toEmbedding) (by rw [Finset.card_map, hS])
    change Even (S.inversions (⇑β ∘ ⇑α)).card
    rw [Nat.even_iff] at heven hαS hβS ⊢; omega
  inv_mem' {α} hα S hS := by
    have heven := Finset.even_card_inversions_comp (f := α⁻¹.toEmbedding) α.injective S
    simp only [Equiv.coe_toEmbedding] at heven
    have hcomp : (⇑α ∘ ⇑(α⁻¹)) = (id : Fin n → Fin n) := by
      rw [← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one]
    have h0 : Even (S.inversions (⇑α ∘ ⇑(α⁻¹))).card := by rw [hcomp, Finset.inversions_id]; simp
    have hαS : Even ((S.map α⁻¹.toEmbedding).inversions α).card :=
      hα (S.map α⁻¹.toEmbedding) (by rw [Finset.card_map, hS])
    rw [Nat.even_iff] at heven h0 hαS ⊢; omega

/-- Membership in `gammaGroup n t` via subset inversion counts. -/
@[simp, grind =] theorem mem_gammaGroup_iff {n t : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ gammaGroup n t ↔ ∀ S : Finset (Fin n), S.card = t → Even (S.inversions α).card := by rfl

/-- Membership in `gammaGroup n t` expressed in terms of `IsEvenPartial` on `PFun.res`. -/
theorem mem_gammaGroup_iff_isEvenPartial_res {n t : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ gammaGroup n t ↔
      ∀ S : Finset (Fin n), S.card = t → IsEvenPartial (PFun.res α (S : Set (Fin n))) := by
  simp only [mem_gammaGroup_iff, isEvenPartial_res_iff]

/-- Computable decidable membership in `gammaGroup n t`. -/
instance instDecidablePredMemGammaGroup (n t : ℕ) : DecidablePred (· ∈ gammaGroup n t) :=
  fun α => decidable_of_iff
    (∀ S : Finset (Fin n), S.card = t → Even (S.inversions α).card) mem_gammaGroup_iff.symm

/-- `Fintype` structure on `gammaGroup n t`. -/
instance instFintypeGammaGroup (n t : ℕ) : Fintype (gammaGroup n t) :=
  Subtype.fintype (· ∈ gammaGroup n t)

/-- At subset size `t = 1`, `gammaGroup n 1` coincides with `⊤`. -/
@[simp, grind =] theorem gammaGroup_one (n : ℕ) : gammaGroup n 1 = ⊤ := by
  ext α; simp only [mem_gammaGroup_iff, Subgroup.mem_top, iff_true]; intro S hS
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
  have hemp : ({a} : Finset (Fin n)).inversions α = ∅ := by
    ext ⟨x, y⟩; simp only [Finset.mem_inversions, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]; rintro ⟨rfl, rfl, hlt, -⟩; exact lt_irrefl _ hlt
  simp [hemp]

/-- At subset size `t = 2`, `gammaGroup n 2` is the trivial subgroup `⊥`. -/
@[simp, grind =] theorem gammaGroup_two (n : ℕ) : gammaGroup n 2 = ⊥ := by
  ext α; simp only [mem_gammaGroup_iff, Subgroup.mem_bot]
  refine ⟨fun hα => (perm_monotone_iff α).mp fun a b hab => ?_,
    fun h => h ▸ fun S _ => by change Even (S.inversions id).card; simp⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  by_contra hgt; rw [not_le] at hgt
  have hev := hα {a, b} (Finset.card_pair hlt.ne)
  have hinv : ({a, b} : Finset (Fin n)).inversions α = {(a, b)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inversions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl, hxy, -⟩
      · exact absurd hxy (lt_irrefl _)
      · exact ⟨rfl, rfl⟩
      · exact absurd (hlt.trans hxy) (lt_irrefl _)
      · exact absurd hxy (lt_irrefl _)
    · rintro ⟨rfl, rfl⟩; exact ⟨Or.inl rfl, Or.inr rfl, hlt, hgt⟩
  rw [hinv, Finset.card_singleton] at hev; exact absurd hev (by decide)

/-- The group `gammaGroup n 2` has cardinality `1`. -/
theorem card_gammaGroup_two (n : ℕ) : Fintype.card (gammaGroup n 2) = 1 := by
  rw [← Nat.card_eq_fintype_card, gammaGroup_two, Subgroup.card_bot]

/-- At subset size `t = n`, `gammaGroup n n` coincides with `alternatingGroup (Fin n)`. -/
@[simp, grind =] theorem gammaGroup_self (n : ℕ) : gammaGroup n n = alternatingGroup (Fin n) := by
  ext α
  rw [mem_gammaGroup_iff, ← isEvenPartial_coe_perm_iff, isEvenPartial_def, partialInversions_coe]
  exact ⟨fun h => h Finset.univ (by simp),
    fun h S hS => Finset.eq_univ_of_card S (by simpa using hS) ▸ h⟩

/-- For `2 ≤ n`, twice the cardinality of `gammaGroup n n` equals `n.factorial`. -/
theorem two_mul_card_gammaGroup_self {n : ℕ} (hn : 2 ≤ n) :
    2 * Fintype.card (gammaGroup n n) = n.factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [← Nat.card_eq_fintype_card, gammaGroup_self, two_mul_nat_card_alternatingGroup,
    Nat.card_perm, Nat.card_fin]


end Papers.arxiv_2402_05777
