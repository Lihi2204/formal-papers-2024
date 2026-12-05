module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "Weak
   Freiman isomorphisms and sequencings of small sets", arXiv:2407.15785v2,
   https://arxiv.org/abs/2407.15785v2, DOI: https://doi.org/10.1016/j.disc.2026.115077. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Sequenceable.Subset
public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDihedral
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Tactic.FinCases

/-!
# Core Definitions: Weak Freiman Isomorphisms, Interval Sequencings, and Sign Actions

Foundational definitions and API for Costa–Della Fiore (Section 2): ordered Freiman maps
(`IsOrderedMulFreimanHom`, `IsOrderedMulFreimanIso`) and `IsMulFreimanHom`/`IsMulFreimanIso`
bridges; weak Freiman maps (`IsWeakMulFreimanHom`, `IsWeakMulFreimanIso`, `AreWeakMulFreimanIso`,
`AreFullWeakMulFreimanIso`) and subset-sequencing transport; Property `(*)` (`HasSignAction`),
`signLift`, Remark 2.3 (`dihedralSignAction`, `dihedralGroupMulEquivSemidirect`), and `List.ofFn`
formulas (`semidirectProduct_list_ofFn_prod_right`, `semidirectProduct_list_ofFn_prod_left`,
`semidirectProduct_toAdd_list_ofFn_prod_left`, `semidirectProduct_list_ofFn_prod_eq_one_iff`).
-/

public section

namespace Papers.arxiv_2407_15785

@[to_additive]
private lemma list_ofFn_map_prod {V W F : Type*} [Monoid V] [Monoid W]
    [FunLike F V W] [MonoidHomClass F V W] {n : ℕ} (f : F) (c : Fin n → V) :
    (List.ofFn (f ∘ c)).prod = f (List.ofFn c).prod := by
  rw [List.ofFn_eq_map, ← List.map_map, ← List.ofFn_eq_map, map_list_prod]

/-! ### 1. Ordered Non-Abelian Freiman Homomorphisms and Isomorphisms (Def. 2.1) -/

section Freiman
variable {V W U : Type*} [Monoid V] [Monoid W] [Monoid U]

/-- Ordered non-abelian Freiman homomorphism of order `n` from `(S, V)` to `(S', W)`. -/
@[to_additive
  /-- Ordered additive Freiman homomorphism of order `n` from `(S, V)` to `(S', W)`. -/]
def IsOrderedMulFreimanHom (n : ℕ) (S : Set V) (S' : Set W) (φ : V → W) : Prop :=
  Set.MapsTo φ S S' ∧ ∀ a b : Fin n → V, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
    (List.ofFn a).prod = (List.ofFn b).prod → (List.ofFn (φ ∘ a)).prod = (List.ofFn (φ ∘ b)).prod
@[to_additive] theorem isOrderedMulFreimanHom_def (n : ℕ) (S : Set V) (S' : Set W) (φ : V → W) :
    IsOrderedMulFreimanHom n S S' φ ↔ Set.MapsTo φ S S' ∧ ∀ a b : Fin n → V, (∀ i, a i ∈ S) →
      (∀ i, b i ∈ S) → (List.ofFn a).prod = (List.ofFn b).prod →
      (List.ofFn (φ ∘ a)).prod = (List.ofFn (φ ∘ b)).prod := Iff.rfl
@[to_additive (attr := simp, grind =)]
theorem isOrderedMulFreimanHom_iff (n : ℕ) (S : Set V) (S' : Set W) (φ : V → W) :
    IsOrderedMulFreimanHom n S S' φ ↔ Set.MapsTo φ S S' ∧ ∀ a b : Fin n → V, (∀ i, a i ∈ S) →
      (∀ i, b i ∈ S) → (List.ofFn a).prod = (List.ofFn b).prod →
      (List.ofFn (φ ∘ a)).prod = (List.ofFn (φ ∘ b)).prod := Iff.rfl

/-- Ordered non-abelian Freiman isomorphism of order `n` from `(S, V)` to `(S', W)`. -/
@[to_additive
  /-- Ordered additive Freiman isomorphism of order `n` from `(S, V)` to `(S', W)`. -/]
def IsOrderedMulFreimanIso (n : ℕ) (S : Set V) (S' : Set W) (φ : V → W) : Prop :=
  Set.BijOn φ S S' ∧ ∀ a b : Fin n → V, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
    ((List.ofFn (φ ∘ a)).prod = (List.ofFn (φ ∘ b)).prod ↔
      (List.ofFn a).prod = (List.ofFn b).prod)
@[to_additive] theorem isOrderedMulFreimanIso_def (n : ℕ) (S : Set V) (S' : Set W) (φ : V → W) :
    IsOrderedMulFreimanIso n S S' φ ↔ Set.BijOn φ S S' ∧ ∀ a b : Fin n → V, (∀ i, a i ∈ S) →
      (∀ i, b i ∈ S) → ((List.ofFn (φ ∘ a)).prod = (List.ofFn (φ ∘ b)).prod ↔
        (List.ofFn a).prod = (List.ofFn b).prod) := Iff.rfl
@[to_additive (attr := simp, grind =)]
theorem isOrderedMulFreimanIso_iff (n : ℕ) (S : Set V) (S' : Set W) (φ : V → W) :
    IsOrderedMulFreimanIso n S S' φ ↔ Set.BijOn φ S S' ∧ ∀ a b : Fin n → V, (∀ i, a i ∈ S) →
      (∀ i, b i ∈ S) → ((List.ofFn (φ ∘ a)).prod = (List.ofFn (φ ∘ b)).prod ↔
        (List.ofFn a).prod = (List.ofFn b).prod) := Iff.rfl

/-- Existence of an ordered non-abelian Freiman isomorphism of order `n` from `S` to `S'`. -/
@[to_additive /-- Existence of an ordered additive Freiman isomorphism of order `n`. -/]
def AreOrderedMulFreimanIso (n : ℕ) (S : Set V) (S' : Set W) : Prop :=
  ∃ φ : V → W, IsOrderedMulFreimanIso n S S' φ
@[to_additive] theorem areOrderedMulFreimanIso_def (n : ℕ) (S : Set V) (S' : Set W) :
    AreOrderedMulFreimanIso n S S' ↔ ∃ φ : V → W, IsOrderedMulFreimanIso n S S' φ := Iff.rfl
@[to_additive (attr := simp, grind =)]
theorem areOrderedMulFreimanIso_iff (n : ℕ) (S : Set V) (S' : Set W) :
    AreOrderedMulFreimanIso n S S' ↔ ∃ φ : V → W, IsOrderedMulFreimanIso n S S' φ := Iff.rfl

section
variable {n : ℕ} {S : Set V} {S' : Set W} {S'' : Set U} {φ : V → W} {ψ : W → U}
@[to_additive] theorem IsOrderedMulFreimanHom.mapsTo
    (h : IsOrderedMulFreimanHom n S S' φ) : Set.MapsTo φ S S' := h.1
@[to_additive] theorem IsOrderedMulFreimanHom.map_prod_eq_map_prod
    (h : IsOrderedMulFreimanHom n S S' φ) {a b : Fin n → V} (ha : ∀ i, a i ∈ S)
    (hb : ∀ i, b i ∈ S) (hp : (List.ofFn a).prod = (List.ofFn b).prod) :
    (List.ofFn (φ ∘ a)).prod = (List.ofFn (φ ∘ b)).prod := h.2 a b ha hb hp
@[to_additive] theorem IsOrderedMulFreimanIso.bijOn
    (h : IsOrderedMulFreimanIso n S S' φ) : Set.BijOn φ S S' := h.1
@[to_additive] theorem IsOrderedMulFreimanIso.map_prod_iff
    (h : IsOrderedMulFreimanIso n S S' φ) {a b : Fin n → V} (ha : ∀ i, a i ∈ S)
    (hb : ∀ i, b i ∈ S) : (List.ofFn (φ ∘ a)).prod = (List.ofFn (φ ∘ b)).prod ↔
      (List.ofFn a).prod = (List.ofFn b).prod := h.2 a b ha hb
@[to_additive] theorem IsOrderedMulFreimanIso.isOrderedMulFreimanHom
    (h : IsOrderedMulFreimanIso n S S' φ) : IsOrderedMulFreimanHom n S S' φ :=
  ⟨h.bijOn.mapsTo, fun _ _ ha hb ↦ (h.map_prod_iff ha hb).mpr⟩
@[to_additive] theorem IsOrderedMulFreimanHom.comp (hψ : IsOrderedMulFreimanHom n S' S'' ψ)
    (hφ : IsOrderedMulFreimanHom n S S' φ) : IsOrderedMulFreimanHom n S S'' (ψ ∘ φ) :=
  ⟨hψ.mapsTo.comp hφ.mapsTo, fun _ _ ha hb h ↦ hψ.map_prod_eq_map_prod
    (fun i ↦ hφ.mapsTo (ha i)) (fun i ↦ hφ.mapsTo (hb i)) (hφ.map_prod_eq_map_prod ha hb h)⟩
@[to_additive] theorem IsOrderedMulFreimanIso.comp (hψ : IsOrderedMulFreimanIso n S' S'' ψ)
    (hφ : IsOrderedMulFreimanIso n S S' φ) : IsOrderedMulFreimanIso n S S'' (ψ ∘ φ) :=
  ⟨hψ.bijOn.comp hφ.bijOn, fun _ _ ha hb ↦ (hψ.map_prod_iff (fun i ↦ hφ.bijOn.mapsTo (ha i))
    (fun i ↦ hφ.bijOn.mapsTo (hb i))).trans (hφ.map_prod_iff ha hb)⟩
@[to_additive] theorem IsOrderedMulFreimanHom.to_isOrderedMulFreimanIso {ψ : W → V}
    (h : Set.InvOn ψ φ S S') (hφ : IsOrderedMulFreimanHom n S S' φ)
    (hψ : IsOrderedMulFreimanHom n S' S ψ) : IsOrderedMulFreimanIso n S S' φ := by
  refine ⟨h.bijOn hφ.mapsTo hψ.mapsTo, fun a b ha hb ↦
    ⟨fun hp ↦ ?_, hφ.map_prod_eq_map_prod ha hb⟩⟩
  simpa only [Function.comp_def, funext fun i ↦ h.1 (ha i), funext fun i ↦ h.1 (hb i)] using
    hψ.map_prod_eq_map_prod (fun i ↦ hφ.mapsTo (ha i)) (fun i ↦ hφ.mapsTo (hb i)) hp
@[to_additive] theorem IsOrderedMulFreimanIso.symm {ψ : W → V} (hψ₁ : Set.MapsTo ψ S' S)
    (hψ₂ : Set.RightInvOn ψ φ S') (hφ : IsOrderedMulFreimanIso n S S' φ) :
    IsOrderedMulFreimanIso n S' S ψ := by
  refine ⟨hφ.bijOn.symm ⟨hψ₂, Set.InjOn.rightInvOn_of_leftInvOn hφ.bijOn.injOn hψ₂
    hφ.bijOn.mapsTo hψ₁⟩, fun a b ha hb ↦ ?_⟩
  simpa only [Function.comp_def, funext fun i ↦ hψ₂ (ha i), funext fun i ↦ hψ₂ (hb i)] using
    (hφ.map_prod_iff (fun i ↦ hψ₁ (ha i)) (fun i ↦ hψ₁ (hb i))).symm
@[to_additive] theorem IsOrderedMulFreimanIso.invFunOn (hφ : IsOrderedMulFreimanIso n S S' φ) :
    IsOrderedMulFreimanIso n S' S (Function.invFunOn φ S) :=
  hφ.symm hφ.bijOn.surjOn.mapsTo_invFunOn hφ.bijOn.surjOn.rightInvOn_invFunOn
@[to_additive] theorem MonoidHomClass.isOrderedMulFreimanHom {F : Type*} [FunLike F V W]
    [MonoidHomClass F V W] (n : ℕ) (f : F) (hf : Set.MapsTo f S S') :
    IsOrderedMulFreimanHom n S S' f :=
  ⟨hf, fun a b _ _ h ↦ by rw [list_ofFn_map_prod f a, list_ofFn_map_prod f b, h]⟩
@[to_additive] theorem MulEquivClass.isOrderedMulFreimanIso {F : Type*} [EquivLike F V W]
    [MulEquivClass F V W] (n : ℕ) (f : F) (hf : Set.BijOn f S S') :
    IsOrderedMulFreimanIso n S S' f :=
  ⟨hf, fun a b _ _ ↦ by simp [list_ofFn_map_prod]⟩
end

@[to_additive] theorem isOrderedMulFreimanHom_iff_isMulFreimanHom {V W : Type*} [CommMonoid V]
    [CommMonoid W] {n : ℕ} {S : Set V} {S' : Set W} {φ : V → W} :
    IsOrderedMulFreimanHom n S S' φ ↔ IsMulFreimanHom n S S' φ := by
  constructor
  · refine fun hφ ↦ ⟨hφ.mapsTo, fun s t hsS htS hs ht hprod ↦ ?_⟩
    have hrep (u : Multiset V) (hu : u.card = n) (huS : ∀ x ∈ u, x ∈ S) :
        ∃ a : Fin n → V, (∀ i, a i ∈ S) ∧ (List.ofFn a : Multiset V) = u := by
      obtain ⟨l, hl⟩ := Quotient.exists_rep u; change (l : Multiset V) = u at hl; subst hl
      have hlen : l.length = n := by simpa using hu
      refine ⟨fun i ↦ l[Fin.cast hlen.symm i],
        fun i ↦ huS _ (Multiset.mem_coe.mpr (List.getElem_mem _)), ?_⟩
      congr 1; exact List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
    obtain ⟨a, ha, rfl⟩ := hrep s hs hsS; obtain ⟨b, hb, rfl⟩ := hrep t ht htS
    simpa [List.ofFn_eq_map, List.map_map] using
      hφ.map_prod_eq_map_prod ha hb (by simpa using hprod)
  · refine fun hφ ↦ ⟨hφ.mapsTo, fun a b ha hb hprod ↦ ?_⟩
    simpa [List.ofFn_eq_map, List.map_map] using hφ.map_prod_eq_map_prod
      (s := (List.ofFn a : Multiset V)) (t := (List.ofFn b : Multiset V))
      (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx; exact ha i)
      (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx; exact hb i)
      (by simp) (by simp) (by simpa using hprod)

@[to_additive] theorem isOrderedMulFreimanIso_iff_isMulFreimanIso {V W : Type*} [CommMonoid V]
    [CommMonoid W] {n : ℕ} {S : Set V} {S' : Set W} {φ : V → W} :
    IsOrderedMulFreimanIso n S S' φ ↔ IsMulFreimanIso n S S' φ :=
  ⟨fun h ↦ (isOrderedMulFreimanHom_iff_isMulFreimanHom.mp
      h.isOrderedMulFreimanHom).to_isMulFreimanIso h.bijOn.invOn_invFunOn
    (isOrderedMulFreimanHom_iff_isMulFreimanHom.mp h.invFunOn.isOrderedMulFreimanHom),
   fun h ↦ (isOrderedMulFreimanHom_iff_isMulFreimanHom.mpr
      h.isMulFreimanHom).to_isOrderedMulFreimanIso h.bijOn.invOn_invFunOn
    (isOrderedMulFreimanHom_iff_isMulFreimanHom.mpr h.invFunOn.isMulFreimanHom)⟩

/-! ### 2. Weak Freiman Homomorphisms, Isomorphisms, and Sequenceability (Def. 2.2) -/

/-- Weak Freiman homomorphism of order `k` from `(S, V)` to `(S', W)`. -/
@[to_additive /-- Additive weak Freiman homomorphism of order `k` from `(S, V)` to `(S', W)`. -/]
def IsWeakMulFreimanHom (k : ℕ) (S : Set V) (S' : Set W) (φ : V → W) : Prop :=
  Set.MapsTo φ S S' ∧ ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (a : Fin ℓ → V), Function.Injective a →
    (∀ i, a i ∈ S) → (List.ofFn a).prod = 1 → (List.ofFn (φ ∘ a)).prod = 1
@[to_additive] theorem isWeakMulFreimanHom_def (k : ℕ) (S : Set V) (S' : Set W) (φ : V → W) :
    IsWeakMulFreimanHom k S S' φ ↔ Set.MapsTo φ S S' ∧ ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (a : Fin ℓ → V),
      Function.Injective a → (∀ i, a i ∈ S) → (List.ofFn a).prod = 1 →
      (List.ofFn (φ ∘ a)).prod = 1 := Iff.rfl
@[to_additive (attr := simp, grind =)]
theorem isWeakMulFreimanHom_iff (k : ℕ) (S : Set V) (S' : Set W) (φ : V → W) :
    IsWeakMulFreimanHom k S S' φ ↔ Set.MapsTo φ S S' ∧ ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (a : Fin ℓ → V),
      Function.Injective a → (∀ i, a i ∈ S) → (List.ofFn a).prod = 1 →
      (List.ofFn (φ ∘ a)).prod = 1 := Iff.rfl

/-- Weak Freiman isomorphism of order `k` from `(S, V)` to `(S', W)`. -/
@[to_additive /-- Additive weak Freiman isomorphism of order `k` from `(S, V)` to `(S', W)`. -/]
def IsWeakMulFreimanIso (k : ℕ) (S : Set V) (S' : Set W) (φ : V → W) : Prop :=
  Set.BijOn φ S S' ∧ ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (a : Fin ℓ → V), Function.Injective a →
    (∀ i, a i ∈ S) → ((List.ofFn (φ ∘ a)).prod = 1 ↔ (List.ofFn a).prod = 1)
@[to_additive] theorem isWeakMulFreimanIso_def (k : ℕ) (S : Set V) (S' : Set W) (φ : V → W) :
    IsWeakMulFreimanIso k S S' φ ↔ Set.BijOn φ S S' ∧ ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (a : Fin ℓ → V),
      Function.Injective a → (∀ i, a i ∈ S) →
      ((List.ofFn (φ ∘ a)).prod = 1 ↔ (List.ofFn a).prod = 1) := Iff.rfl
@[to_additive (attr := simp, grind =)]
theorem isWeakMulFreimanIso_iff (k : ℕ) (S : Set V) (S' : Set W) (φ : V → W) :
    IsWeakMulFreimanIso k S S' φ ↔ Set.BijOn φ S S' ∧ ∀ (ℓ : ℕ), ℓ ≤ k → ∀ (a : Fin ℓ → V),
      Function.Injective a → (∀ i, a i ∈ S) →
      ((List.ofFn (φ ∘ a)).prod = 1 ↔ (List.ofFn a).prod = 1) := Iff.rfl

/-- Existence of a weak Freiman isomorphism of order `k` from `S` to `S'`. -/
@[to_additive /-- Existence of an additive weak Freiman isomorphism of order `k`. -/]
def AreWeakMulFreimanIso (k : ℕ) (S : Set V) (S' : Set W) : Prop :=
  ∃ φ : V → W, IsWeakMulFreimanIso k S S' φ
@[to_additive] theorem areWeakMulFreimanIso_def (k : ℕ) (S : Set V) (S' : Set W) :
    AreWeakMulFreimanIso k S S' ↔ ∃ φ : V → W, IsWeakMulFreimanIso k S S' φ := Iff.rfl
@[to_additive (attr := simp, grind =)]
theorem areWeakMulFreimanIso_iff (k : ℕ) (S : Set V) (S' : Set W) :
    AreWeakMulFreimanIso k S S' ↔ ∃ φ : V → W, IsWeakMulFreimanIso k S S' φ := Iff.rfl

/-- Weak Freiman homomorphism of full order `S.ncard` from `(S, V)` to `(S', W)`. -/
@[to_additive /-- Additive weak Freiman homomorphism of full order `S.ncard`. -/]
def IsFullWeakMulFreimanHom (S : Set V) (S' : Set W) (φ : V → W) : Prop :=
  IsWeakMulFreimanHom S.ncard S S' φ
@[to_additive] theorem isFullWeakMulFreimanHom_def (S : Set V) (S' : Set W) (φ : V → W) :
    IsFullWeakMulFreimanHom S S' φ ↔ IsWeakMulFreimanHom S.ncard S S' φ := Iff.rfl
@[to_additive (attr := simp, grind =)]
theorem isFullWeakMulFreimanHom_iff (S : Set V) (S' : Set W) (φ : V → W) :
    IsFullWeakMulFreimanHom S S' φ ↔ IsWeakMulFreimanHom S.ncard S S' φ := Iff.rfl

/-- Weak Freiman isomorphism of full order `S.ncard` from `(S, V)` to `(S', W)`. -/
@[to_additive /-- Additive weak Freiman isomorphism of full order `S.ncard`. -/]
def IsFullWeakMulFreimanIso (S : Set V) (S' : Set W) (φ : V → W) : Prop :=
  IsWeakMulFreimanIso S.ncard S S' φ
@[to_additive] theorem isFullWeakMulFreimanIso_def (S : Set V) (S' : Set W) (φ : V → W) :
    IsFullWeakMulFreimanIso S S' φ ↔ IsWeakMulFreimanIso S.ncard S S' φ := Iff.rfl
@[to_additive (attr := simp, grind =)]
theorem isFullWeakMulFreimanIso_iff (S : Set V) (S' : Set W) (φ : V → W) :
    IsFullWeakMulFreimanIso S S' φ ↔ IsWeakMulFreimanIso S.ncard S S' φ := Iff.rfl

/-- `S` and `S'` are full weakly Freiman isomorphic (order `S.ncard`). -/
@[to_additive /-- `S` and `S'` are additively full weakly Freiman isomorphic. -/]
def AreFullWeakMulFreimanIso (S : Set V) (S' : Set W) : Prop := AreWeakMulFreimanIso S.ncard S S'
@[to_additive] theorem areFullWeakMulFreimanIso_def (S : Set V) (S' : Set W) :
    AreFullWeakMulFreimanIso S S' ↔ AreWeakMulFreimanIso S.ncard S S' := Iff.rfl
@[to_additive (attr := simp, grind =)]
theorem areFullWeakMulFreimanIso_iff (S : Set V) (S' : Set W) :
    AreFullWeakMulFreimanIso S S' ↔ AreWeakMulFreimanIso S.ncard S S' := Iff.rfl

section
variable {k k₁ k₂ : ℕ} {S : Set V} {S' : Set W} {S'' : Set U} {φ : V → W} {ψ : W → U}
@[to_additive] theorem IsWeakMulFreimanHom.mapsTo
    (h : IsWeakMulFreimanHom k S S' φ) : Set.MapsTo φ S S' := h.1
@[to_additive] theorem IsWeakMulFreimanHom.map_prod_eq_one (h : IsWeakMulFreimanHom k S S' φ)
    {ℓ : ℕ} (hℓ : ℓ ≤ k) {a : Fin ℓ → V} (hinj : Function.Injective a) (ha : ∀ i, a i ∈ S)
    (hp : (List.ofFn a).prod = 1) : (List.ofFn (φ ∘ a)).prod = 1 := h.2 ℓ hℓ a hinj ha hp
@[to_additive] theorem IsWeakMulFreimanHom.mono
    (hk : k₁ ≤ k₂) (h : IsWeakMulFreimanHom k₂ S S' φ) : IsWeakMulFreimanHom k₁ S S' φ :=
  ⟨h.mapsTo, fun _ hℓ _ hinj ha hp ↦ h.map_prod_eq_one (hℓ.trans hk) hinj ha hp⟩
@[to_additive] theorem IsWeakMulFreimanIso.bijOn
    (h : IsWeakMulFreimanIso k S S' φ) : Set.BijOn φ S S' := h.1
@[to_additive] theorem IsWeakMulFreimanIso.map_prod_eq_one_iff (h : IsWeakMulFreimanIso k S S' φ)
    {ℓ : ℕ} (hℓ : ℓ ≤ k) {a : Fin ℓ → V} (hinj : Function.Injective a) (ha : ∀ i, a i ∈ S) :
    (List.ofFn (φ ∘ a)).prod = 1 ↔ (List.ofFn a).prod = 1 := h.2 ℓ hℓ a hinj ha
@[to_additive] theorem IsWeakMulFreimanIso.isWeakMulFreimanHom
    (h : IsWeakMulFreimanIso k S S' φ) : IsWeakMulFreimanHom k S S' φ :=
  ⟨h.bijOn.mapsTo, fun _ hℓ _ hinj ha hp ↦ (h.map_prod_eq_one_iff hℓ hinj ha).mpr hp⟩
@[to_additive] theorem IsWeakMulFreimanIso.mono
    (hk : k₁ ≤ k₂) (h : IsWeakMulFreimanIso k₂ S S' φ) : IsWeakMulFreimanIso k₁ S S' φ :=
  ⟨h.bijOn, fun _ hℓ _ hinj ha ↦ h.map_prod_eq_one_iff (hℓ.trans hk) hinj ha⟩
@[to_additive] theorem IsWeakMulFreimanHom.to_isWeakMulFreimanIso {ψ : W → V}
    (h : Set.InvOn ψ φ S S') (hφ : IsWeakMulFreimanHom k S S' φ)
    (hψ : IsWeakMulFreimanHom k S' S ψ) : IsWeakMulFreimanIso k S S' φ := by
  have hbij : Set.BijOn φ S S' := h.bijOn hφ.mapsTo hψ.mapsTo
  refine ⟨hbij, fun ℓ hℓ a hinj ha ↦ ⟨fun hp ↦ ?_, hφ.map_prod_eq_one hℓ hinj ha⟩⟩
  simpa only [Function.comp_def, funext fun i ↦ h.1 (ha i)] using hψ.map_prod_eq_one hℓ
    (fun _ _ hij ↦ hinj (hbij.injOn (ha _) (ha _) hij)) (fun i ↦ hφ.mapsTo (ha i)) hp
@[to_additive] theorem IsWeakMulFreimanIso.symm {ψ : W → V} (hψ₁ : Set.MapsTo ψ S' S)
    (hψ₂ : Set.RightInvOn ψ φ S') (hφ : IsWeakMulFreimanIso k S S' φ) :
    IsWeakMulFreimanIso k S' S ψ := by
  refine ⟨hφ.bijOn.symm ⟨hψ₂, Set.InjOn.rightInvOn_of_leftInvOn hφ.bijOn.injOn hψ₂
    hφ.bijOn.mapsTo hψ₁⟩, fun ℓ hℓ b hinj hb ↦ ?_⟩
  have hinj' : Function.Injective (ψ ∘ b) := fun i j hij ↦ hinj <| by
    simpa [hψ₂ (hb i), hψ₂ (hb j)] using congrArg φ hij
  simpa only [Function.comp_def, funext fun i ↦ hψ₂ (hb i)] using
    (hφ.map_prod_eq_one_iff hℓ hinj' fun i ↦ hψ₁ (hb i)).symm
@[to_additive] theorem IsWeakMulFreimanIso.invFunOn (hφ : IsWeakMulFreimanIso k S S' φ) :
    IsWeakMulFreimanIso k S' S (Function.invFunOn φ S) :=
  hφ.symm hφ.bijOn.surjOn.mapsTo_invFunOn hφ.bijOn.surjOn.rightInvOn_invFunOn
@[to_additive] theorem IsWeakMulFreimanIso.comp (hψ : IsWeakMulFreimanIso k S' S'' ψ)
    (hφ : IsWeakMulFreimanIso k S S' φ) : IsWeakMulFreimanIso k S S'' (ψ ∘ φ) :=
  ⟨hψ.bijOn.comp hφ.bijOn, fun _ hℓ _ hinj ha ↦ (hψ.map_prod_eq_one_iff hℓ
    (fun _ _ hij ↦ hinj (hφ.bijOn.injOn (ha _) (ha _) hij))
    (fun i ↦ hφ.bijOn.mapsTo (ha i))).trans (hφ.map_prod_eq_one_iff hℓ hinj ha)⟩
@[to_additive] theorem IsWeakMulFreimanIso.trans (hφ : IsWeakMulFreimanIso k S S' φ)
    (hψ : IsWeakMulFreimanIso k S' S'' ψ) : IsWeakMulFreimanIso k S S'' (ψ ∘ φ) := hψ.comp hφ
@[to_additive] theorem IsWeakMulFreimanIso.ncard_eq (hφ : IsWeakMulFreimanIso k S S' φ) :
    S.ncard = S'.ncard := by
  rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr (hφ.bijOn.equiv φ)
@[to_additive AddEquiv.isWeakAddFreimanIso]
theorem MulEquiv.isWeakMulFreimanIso (k : ℕ) (e : V ≃* W) (S : Set V) :
    IsWeakMulFreimanIso k S (e '' S) e :=
  ⟨e.bijective.1.injOn.bijOn_image, fun _ _ a _ _ ↦ by simp [list_ofFn_map_prod]⟩
@[to_additive] theorem AreWeakMulFreimanIso.mono
    (hk : k₁ ≤ k₂) (h : AreWeakMulFreimanIso k₂ S S') : AreWeakMulFreimanIso k₁ S S' :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ.mono hk⟩
@[to_additive] theorem areWeakMulFreimanIso_symm (h : AreWeakMulFreimanIso k S S') :
    AreWeakMulFreimanIso k S' S := let ⟨_, hφ⟩ := h; ⟨_, hφ.invFunOn⟩
@[to_additive] theorem areWeakMulFreimanIso_trans (h₁ : AreWeakMulFreimanIso k S S')
    (h₂ : AreWeakMulFreimanIso k S' S'') : AreWeakMulFreimanIso k S S'' :=
  let ⟨_, hφ⟩ := h₁; let ⟨_, hψ⟩ := h₂; ⟨_, hφ.trans hψ⟩
@[to_additive] theorem AreWeakMulFreimanIso.ncard_eq (h : AreWeakMulFreimanIso k S S') :
    S.ncard = S'.ncard := let ⟨_, hφ⟩ := h; hφ.ncard_eq
@[to_additive] theorem AreFullWeakMulFreimanIso.symm (h : AreFullWeakMulFreimanIso S S') :
    AreFullWeakMulFreimanIso S' S := by
  rw [areFullWeakMulFreimanIso_iff, ← h.ncard_eq]; exact areWeakMulFreimanIso_symm h
@[to_additive] theorem AreFullWeakMulFreimanIso.trans (h₁ : AreFullWeakMulFreimanIso S S')
    (h₂ : AreFullWeakMulFreimanIso S' S'') : AreFullWeakMulFreimanIso S S'' := by
  rw [areFullWeakMulFreimanIso_iff]; exact areWeakMulFreimanIso_trans h₁ (h₁.ncard_eq ▸ h₂)
end
end Freiman

private lemma take_drop_ofFn_eq {α : Type*} {n : ℕ} (a : Fin n → α) {i j : ℕ} (_hij : i ≤ j)
    (hj : j < n) : ((List.ofFn a).take (j + 1)).drop i =
      List.ofFn (fun t : Fin (j + 1 - i) ↦ a ⟨i + t.1, by omega⟩) :=
  List.ext_getElem (by simp; omega) fun _ _ _ ↦ by simp

@[to_additive]
private lemma partialProd_eq_take_prod {G : Type*} [Group G] {n : ℕ} (a : Fin n → G) :
    ∀ k (hk : k < n), partialProd a ⟨k, hk⟩ = ((List.ofFn a).take (k + 1)).prod
  | 0, hk => by rw [partialProd_mk_zero, List.take_succ_eq_append_getElem (by simpa)]; simp
  | k + 1, hk => by
    rw [partialProd_mk_succ _ hk, List.take_succ_eq_append_getElem (i := k + 1) (by simpa),
      List.prod_append, partialProd_eq_take_prod a k (Nat.lt_of_succ_lt hk)]; simp

@[to_additive]
private lemma partialProd_mul_subinterval {G : Type*} [Group G] {n : ℕ} (a : Fin n → G)
    {i j : ℕ} (hipos : 0 < i) (hij : i ≤ j + 1) (hj : j < n) :
    partialProd a ⟨i - 1, by omega⟩ * (((List.ofFn a).take (j + 1)).drop i).prod =
      partialProd a ⟨j, hj⟩ := by
  have hs := (List.take_append_drop i ((List.ofFn a).take (j + 1))).symm
  rw [List.take_take, Nat.min_eq_left hij] at hs
  rw [partialProd_eq_take_prod a (i - 1) (by omega), partialProd_eq_take_prod a j hj,
    show i - 1 + 1 = i by omega, ← List.prod_append, ← hs]

/-- Non-commutative interval characterization of subset sequencings. -/
@[to_additive isAddSubsetSequencing_iff_forall_subinterval_list_sum_ne_zero
  /-- Non-abelian interval characterization of additive subset sequencings. -/]
theorem isSubsetSequencing_iff_forall_subinterval_list_prod_ne_one {G : Type*} [Group G]
    {n : ℕ} (a : Fin n → G) :
    (Function.Injective (partialProd a) ∧ ∀ i : Fin n, i.1 + 1 < n → partialProd a i ≠ 1) ↔
      ∀ i j : ℕ, i ≤ j → j < n → ¬(i = 0 ∧ j + 1 = n) →
        (((List.ofFn a).take (j + 1)).drop i).prod ≠ 1 := by
  constructor
  · rintro ⟨hinj, hne⟩ i j hij hj hnot hprod
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hne ⟨j, hj⟩ (by dsimp; omega)
        (by rw [partialProd_eq_take_prod a j hj]; simpa using hprod)
    · have hmul := partialProd_mul_subinterval a hipos (by omega) hj; rw [hprod, mul_one] at hmul
      have hfin := congrArg Fin.val (hinj hmul); dsimp only at hfin; omega
  · intro hsub; refine ⟨fun i j hij ↦ ?_, fun i hi ↦ ?_⟩
    · wlog hle : i.1 ≤ j.1
      · exact (this a hsub j i hij.symm (by omega)).symm
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Fin.ext heq
      · exfalso; refine hsub (i.1 + 1) j.1 (by omega) j.2 (by omega) ?_
        have hmul := partialProd_mul_subinterval a (Nat.succ_pos i.1) (by omega) j.2
        rw [show (⟨i.1 + 1 - 1, by omega⟩ : Fin n) = i from Fin.ext rfl, hij] at hmul
        exact mul_left_cancel (hmul.trans (mul_one _).symm)
    · rw [partialProd_eq_take_prod]
      simpa using hsub 0 i.1 (Nat.zero_le _) i.2 (by omega)

section Transport
variable {V W : Type*} [Group V] [Group W] {k : ℕ} {S : Set V} {S' : Set W} {φ : V → W}
/-- Transport of a subset sequencing under a weak isomorphism of order `k ≥ S.ncard - 1`. -/
@[to_additive IsWeakAddFreimanIso.isAddSubsetSequencing_comp_of_pred_le
  /-- Transport of an additive subset sequencing under a weak iso of order `k ≥ S.ncard - 1`. -/]
theorem IsWeakMulFreimanIso.isSubsetSequencing_comp_of_pred_le (hφ : IsWeakMulFreimanIso k S S' φ)
    (hk : S.ncard - 1 ≤ k) {n : ℕ} {a : Fin n → V} (ha : IsSubsetSequencing S a) :
    IsSubsetSequencing S' (φ ∘ a) := by
  refine ⟨fun i j hij ↦ ha.injective (hφ.bijOn.injOn (ha.range_eq ▸ Set.mem_range_self i)
    (ha.range_eq ▸ Set.mem_range_self j) hij),
    by rw [Set.range_comp, ha.range_eq, hφ.bijOn.image_eq], ?_⟩
  refine (isSubsetSequencing_iff_forall_subinterval_list_prod_ne_one (φ ∘ a)).mpr
    fun i j hij hj hnot hprod ↦ ?_
  let b : Fin (j + 1 - i) → V := fun t ↦ a ⟨i + t.1, by omega⟩
  have hb_inj : Function.Injective b := fun _ _ ht ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val (ha.injective ht)))
  rw [take_drop_ofFn_eq (φ ∘ a) hij hj] at hprod
  change (List.ofFn (φ ∘ b)).prod = 1 at hprod
  rw [hφ.map_prod_eq_one_iff (by have := ha.card_eq; omega) hb_inj
      (fun _ ↦ ha.range_eq ▸ Set.mem_range_self _), ← take_drop_ofFn_eq a hij hj] at hprod
  exact (isSubsetSequencing_iff_forall_subinterval_list_prod_ne_one a).mp
    ⟨ha.partialProd_injective, fun _ hi ↦ ha.partialProd_ne_one hi⟩ i j hij hj hnot hprod
@[to_additive IsWeakAddFreimanIso.isAddSubsetSequencing_comp]
theorem IsWeakMulFreimanIso.isSubsetSequencing_comp (hφ : IsWeakMulFreimanIso S.ncard S S' φ)
    {n : ℕ} {a : Fin n → V} (ha : IsSubsetSequencing S a) : IsSubsetSequencing S' (φ ∘ a) :=
  hφ.isSubsetSequencing_comp_of_pred_le (Nat.sub_le _ _) ha
@[to_additive IsWeakAddFreimanIso.isAddSubsetSequencing_comp_pred]
theorem IsWeakMulFreimanIso.isSubsetSequencing_comp_pred
    (hφ : IsWeakMulFreimanIso (S.ncard - 1) S S' φ) {n : ℕ} {a : Fin n → V}
    (ha : IsSubsetSequencing S a) : IsSubsetSequencing S' (φ ∘ a) :=
  hφ.isSubsetSequencing_comp_of_pred_le le_rfl ha
@[to_additive AreWeakAddFreimanIso.isAddSubsetSequenceable_iff_of_pred_le]
theorem AreWeakMulFreimanIso.isSubsetSequenceable_iff_of_pred_le (hk : S.ncard - 1 ≤ k)
    (h : AreWeakMulFreimanIso k S S') : IsSubsetSequenceable S ↔ IsSubsetSequenceable S' := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun ⟨n, a, ha⟩ ↦ ⟨n, φ ∘ a, hφ.isSubsetSequencing_comp_of_pred_le hk ha⟩,
    fun ⟨n, b, hb⟩ ↦ ⟨n, Function.invFunOn φ S ∘ b,
      hφ.invFunOn.isSubsetSequencing_comp_of_pred_le (hφ.ncard_eq ▸ hk) hb⟩⟩
@[to_additive AreWeakAddFreimanIso.isAddSubsetSequenceable_iff_pred]
theorem AreWeakMulFreimanIso.isSubsetSequenceable_iff_pred
    (h : AreWeakMulFreimanIso (S.ncard - 1) S S') :
    IsSubsetSequenceable S ↔ IsSubsetSequenceable S' :=
  h.isSubsetSequenceable_iff_of_pred_le le_rfl
@[to_additive AreWeakAddFreimanIso.isAddSubsetSequenceable_iff]
theorem AreWeakMulFreimanIso.isSubsetSequenceable_iff (h : AreWeakMulFreimanIso S.ncard S S') :
    IsSubsetSequenceable S ↔ IsSubsetSequenceable S' :=
  h.isSubsetSequenceable_iff_of_pred_le (Nat.sub_le _ _)
@[to_additive AreFullWeakAddFreimanIso.isAddSubsetSequenceable_iff]
theorem AreFullWeakMulFreimanIso.isSubsetSequenceable_iff (h : AreFullWeakMulFreimanIso S S') :
    IsSubsetSequenceable S ↔ IsSubsetSequenceable S' :=
  AreWeakMulFreimanIso.isSubsetSequenceable_iff h
end Transport

/-! ### 3. Semidirect Products with Property `(*)` and Remark 2.3 -/

section SignAction
open Multiplicative (toAdd ofAdd)
section
variable (A : Type*) [AddCommGroup A]
/-- Inversion automorphism `x ↦ x⁻¹` on `Multiplicative A` (additively `a ↦ -a`). -/
def invAut : MulAut (Multiplicative A) := MulEquiv.inv (Multiplicative A)
theorem invAut_def : invAut A = MulEquiv.inv (Multiplicative A) := by unfold invAut; rfl
@[simp, grind =] theorem invAut_apply (x : Multiplicative A) : invAut A x = x⁻¹ := by
  unfold invAut; rfl
theorem toAdd_invAut (x : Multiplicative A) : toAdd (invAut A x) = -toAdd x := by simp
@[simp] theorem invAut_mul_self : invAut A * invAut A = 1 := by ext x; simp
@[simp] theorem invAut_inv : (invAut A)⁻¹ = invAut A :=
  MulEquiv.ext fun _ ↦ (invAut A).symm_apply_eq.mpr (by simp)
end

/-- Inversion on `Multiplicative ℤ` is nontrivial. -/
theorem invAut_int_ne_one : invAut ℤ ≠ 1 := fun h ↦ by
  simpa using congrArg toAdd (DFunLike.congr_fun h (ofAdd 1))

section
variable {A H : Type*} [AddCommGroup A] [Group H]
/-- Property `(*)` of Costa–Della Fiore: every `h ∈ H` acts by `1` or `invAut A`. -/
def HasSignAction (φ : H →* MulAut (Multiplicative A)) : Prop :=
  ∀ h : H, φ h = 1 ∨ φ h = invAut A
theorem hasSignAction_def (φ : H →* MulAut (Multiplicative A)) :
    HasSignAction φ ↔ ∀ h : H, φ h = 1 ∨ φ h = invAut A := Iff.rfl
@[simp, grind =] theorem hasSignAction_iff (φ : H →* MulAut (Multiplicative A)) :
    HasSignAction φ ↔ ∀ h : H, φ h = 1 ∨ φ h = invAut A := Iff.rfl
/-- The trivial action satisfies Property `(*)`. -/
theorem hasSignAction_one : HasSignAction (1 : H →* MulAut (Multiplicative A)) :=
  fun _ ↦ Or.inl rfl

variable (φ : H →* MulAut (Multiplicative A))
/-- Sign `+1` or `-1` associated to `h : H` under `φ : H →* MulAut (Multiplicative A)`. -/
noncomputable def signCoeff (h : H) : ℤ := by classical exact if φ h = 1 then 1 else -1
theorem signCoeff_def (h : H) [Decidable (φ h = 1)] :
    signCoeff φ h = if φ h = 1 then 1 else -1 := by unfold signCoeff; classical convert rfl
@[simp, grind =] theorem signCoeff_apply (h : H) [Decidable (φ h = 1)] :
    signCoeff φ h = if φ h = 1 then 1 else -1 := signCoeff_def φ h
theorem signCoeff_of_eq_one {φ : H →* MulAut (Multiplicative A)} {h : H} (hh : φ h = 1) :
    signCoeff φ h = 1 := by classical simp [hh]
theorem signCoeff_of_ne_one {φ : H →* MulAut (Multiplicative A)} {h : H} (hh : φ h ≠ 1) :
    signCoeff φ h = -1 := by classical simp [hh]
@[simp] theorem signCoeff_one : signCoeff φ 1 = 1 := signCoeff_of_eq_one (map_one φ)
theorem signCoeff_eq_one_or_neg_one (h : H) : signCoeff φ h = 1 ∨ signCoeff φ h = -1 := by
  classical by_cases hh : φ h = 1 <;> simp [hh]
variable {φ}
theorem HasSignAction.signCoeff_mul (hφ : HasSignAction φ) (h₁ h₂ : H) :
    signCoeff φ (h₁ * h₂) = signCoeff φ h₁ * signCoeff φ h₂ := by
  by_cases hinv : invAut A = 1
  · have ht : ∀ h, φ h = 1 := fun h ↦ (hφ h).elim id (·.trans hinv)
    simp [signCoeff_of_eq_one, ht]
  · have hs (h : H) : (φ h = 1 ∧ signCoeff φ h = 1) ∨ (φ h = invAut A ∧ signCoeff φ h = -1) :=
      (hφ h).imp (fun e ↦ ⟨e, signCoeff_of_eq_one e⟩) fun e ↦ ⟨e, signCoeff_of_ne_one (e ▸ hinv)⟩
    rcases hs h₁ with ⟨h1, s1⟩ | ⟨h1, s1⟩ <;> rcases hs h₂ with ⟨h2, s2⟩ | ⟨h2, s2⟩
    · rw [s1, s2, signCoeff_of_eq_one (by rw [map_mul, h1, h2, mul_one]), mul_one]
    · rw [s1, s2, signCoeff_of_ne_one (by rw [map_mul, h1, h2, one_mul]; exact hinv), one_mul]
    · rw [s1, s2, signCoeff_of_ne_one (by rw [map_mul, h1, h2, mul_one]; exact hinv), mul_one]
    · rw [s1, s2, signCoeff_of_eq_one (by rw [map_mul, h1, h2, invAut_mul_self])]; rfl
theorem HasSignAction.signCoeff_inv (hφ : HasSignAction φ) (h : H) :
    signCoeff φ h⁻¹ = signCoeff φ h := by
  have hm := hφ.signCoeff_mul h h⁻¹; rw [mul_inv_cancel, signCoeff_one] at hm
  rcases signCoeff_eq_one_or_neg_one φ h with h1 | h1 <;>
    rcases signCoeff_eq_one_or_neg_one φ h⁻¹ with h2 | h2 <;> simp_all
theorem HasSignAction.toAdd_ofAdd_eq_zsmul (hφ : HasSignAction φ) (h : H) (x : A) :
    toAdd (φ h (ofAdd x)) = signCoeff φ h • x := by
  by_cases h1 : φ h = 1
  · simp [h1, signCoeff_of_eq_one h1]
  · rw [signCoeff_of_ne_one h1, neg_one_zsmul, (hφ h).resolve_left h1, toAdd_invAut, toAdd_ofAdd]
theorem HasSignAction.toAdd_apply (hφ : HasSignAction φ) (h : H) (x : Multiplicative A) :
    toAdd (φ h x) = signCoeff φ h • toAdd x :=
  hφ.toAdd_ofAdd_eq_zsmul h x.toAdd
end

section Lift
variable {m : ℕ} {H : Type*} [Group H]
  (φ : H →* MulAut (Multiplicative (ZMod m))) (hφ : HasSignAction φ)
/-- Characteristic-zero lift of a Property `(*)` action on `ZMod m` to `ℤ`. -/
noncomputable def signLift : H →* MulAut (Multiplicative ℤ) where
  toFun h := by classical exact if φ h = 1 then 1 else invAut ℤ
  map_one' := by classical simp
  map_mul' h₁ h₂ := by
    classical by_cases hinv : invAut (ZMod m) = 1
    · have ht : ∀ h : H, φ h = 1 := fun h ↦ (hφ h).elim id (·.trans hinv)
      simp [ht h₁, ht h₂, ht (h₁ * h₂)]
    · rcases hφ h₁ with h1 | h1 <;> rcases hφ h₂ with h2 | h2 <;> simp [h1, h2, hinv]
theorem signLift_def (h : H) [Decidable (φ h = 1)] :
    signLift φ hφ h = if φ h = 1 then 1 else invAut ℤ := by
  unfold signLift; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]; classical convert rfl
@[simp] theorem signLift_apply_of_eq_one {h : H} (hh : φ h = 1) : signLift φ hφ h = 1 := by
  classical simp [signLift_def, hh]
@[simp] theorem signLift_apply_of_ne_one {h : H} (hh : φ h ≠ 1) :
    signLift φ hφ h = invAut ℤ := by classical simp [signLift_def, hh]
/-- The characteristic-zero lift `signLift φ hφ` satisfies Property `(*)`. -/
theorem signLift_hasSignAction : HasSignAction (signLift φ hφ) := fun h ↦ by
  by_cases hh : φ h = 1 <;> simp [hh]
@[simp] theorem signCoeff_signLift (h : H) : signCoeff (signLift φ hφ) h = signCoeff φ h := by
  by_cases hh : φ h = 1
  · rw [signCoeff_of_eq_one (signLift_apply_of_eq_one φ hφ hh), signCoeff_of_eq_one hh]
  · rw [signCoeff_of_ne_one (by simp [hh, invAut_int_ne_one]), signCoeff_of_ne_one hh]
/-- Reducing `signLift φ hφ h (ofAdd x)` modulo `m` agrees with `φ h (ofAdd (x : ZMod m))`. -/
theorem zmod_cast_signLift_apply (h : H) (x : ℤ) :
    ((toAdd (signLift φ hφ h (ofAdd x)) : ℤ) : ZMod m) = toAdd (φ h (ofAdd (x : ZMod m))) := by
  by_cases h1 : φ h = 1
  · simp [h1]
  · simp [signLift_apply_of_ne_one φ hφ h1, (hφ h).resolve_left h1]
/-- Reduction projection `(Multiplicative ℤ) ⋊[signLift φ hφ] H →* ...`. -/
noncomputable def signLiftCastHom :
    (Multiplicative ℤ) ⋊[signLift φ hφ] H →* (Multiplicative (ZMod m)) ⋊[φ] H :=
  SemidirectProduct.map
    { toFun := fun x ↦ ofAdd ((toAdd x : ℤ) : ZMod m)
      map_one' := by simp, map_mul' := fun x y ↦ by simp }
    (MonoidHom.id H)
    (fun h ↦ MonoidHom.ext fun x ↦ toAdd.injective (by
      simpa using zmod_cast_signLift_apply φ hφ h (toAdd x)))
@[simp] theorem signLiftCastHom_left (z : (Multiplicative ℤ) ⋊[signLift φ hφ] H) :
    (signLiftCastHom φ hφ z).left = ofAdd ((toAdd z.left : ℤ) : ZMod m) := by
  unfold signLiftCastHom; simp
@[simp] theorem signLiftCastHom_right (z : (Multiplicative ℤ) ⋊[signLift φ hφ] H) :
    (signLiftCastHom φ hφ z).right = z.right := by unfold signLiftCastHom; simp
end Lift

/-- The characteristic-zero lift of the trivial action is trivial. -/
theorem signLift_one {m : ℕ} {H : Type*} [Group H] :
    signLift (1 : H →* MulAut (Multiplicative (ZMod m))) hasSignAction_one = 1 := by
  ext h x; simp [signLift_apply_of_eq_one]

section Dihedral
open GeneralizedDihedral
/-- Dihedral sign action `Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod m))`. -/
def dihedralSignAction (m : ℕ) : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod m)) :=
  action (Multiplicative (ZMod m))
theorem dihedralSignAction_def (m : ℕ) (g : Multiplicative (ZMod 2)) :
    dihedralSignAction m g = if toAdd g = 0 then 1 else invAut (ZMod m) := by
  unfold dihedralSignAction invAut; rw [action_def, GeneralizedDihedral.invAut_def]
@[grind =] theorem dihedralSignAction_ofAdd_zero (m : ℕ) :
    dihedralSignAction m (ofAdd 0) = 1 := by
  unfold dihedralSignAction; exact action_ofAdd_zero _
@[simp, grind =] theorem dihedralSignAction_ofAdd_one (m : ℕ) :
    dihedralSignAction m (ofAdd 1) = invAut (ZMod m) := by
  unfold dihedralSignAction invAut; rw [action_ofAdd_one, GeneralizedDihedral.invAut_def]
/-- The dihedral sign action `dihedralSignAction m` satisfies Property `(*)`. -/
theorem dihedralSignAction_hasSignAction (m : ℕ) : HasSignAction (dihedralSignAction m) := by
  intro g; fin_cases g
  · exact Or.inl (dihedralSignAction_ofAdd_zero m)
  · exact Or.inr (dihedralSignAction_ofAdd_one m)

/-- Isomorphism `DihedralGroup m ≃* (Multiplicative (ZMod m)) ⋊[dihedralSignAction m] ...`. -/
def dihedralGroupMulEquivSemidirect (m : ℕ) : DihedralGroup m ≃*
    (Multiplicative (ZMod m)) ⋊[dihedralSignAction m] (Multiplicative (ZMod 2)) :=
  (mulEquivDihedralGroup m).symm
@[simp, grind =] theorem dihedralGroupMulEquivSemidirect_r (m : ℕ) (i : ZMod m) :
    dihedralGroupMulEquivSemidirect m (DihedralGroup.r i) = ⟨ofAdd i, ofAdd 0⟩ := by
  unfold dihedralGroupMulEquivSemidirect; exact mulEquivDihedralGroup_symm_r m i
@[simp, grind =] theorem dihedralGroupMulEquivSemidirect_sr (m : ℕ) (i : ZMod m) :
    dihedralGroupMulEquivSemidirect m (DihedralGroup.sr i) = ⟨ofAdd (-i), ofAdd 1⟩ := by
  unfold dihedralGroupMulEquivSemidirect; exact mulEquivDihedralGroup_symm_sr m i
@[grind =] theorem dihedralGroupMulEquivSemidirect_symm_ofAdd_zero (m : ℕ) (i : ZMod m) :
    (dihedralGroupMulEquivSemidirect m).symm ⟨ofAdd i, ofAdd 0⟩ = DihedralGroup.r i := by
  unfold dihedralGroupMulEquivSemidirect; exact mulEquivDihedralGroup_rot m (ofAdd i)
@[grind =] theorem dihedralGroupMulEquivSemidirect_symm_ofAdd_one (m : ℕ) (i : ZMod m) :
    (dihedralGroupMulEquivSemidirect m).symm ⟨ofAdd i, ofAdd 1⟩ = DihedralGroup.sr (-i) := by
  unfold dihedralGroupMulEquivSemidirect; exact mulEquivDihedralGroup_refl m (ofAdd i)
end Dihedral

/-- Right component of a `List.ofFn` product in a semidirect product `N ⋊[φ] H`. -/
theorem semidirectProduct_list_ofFn_prod_right {N H : Type*} [Group N] [Group H]
    {φ : H →* MulAut N} {ℓ : ℕ} (z : Fin ℓ → N ⋊[φ] H) :
    (List.ofFn z).prod.right = (List.ofFn (fun i ↦ (z i).right)).prod := by
  rw [← SemidirectProduct.rightHom_eq_right, map_list_prod, List.ofFn_eq_map, List.map_map,
    ← List.ofFn_eq_map]; rfl

/-- Left component of a `List.ofFn` product in a semidirect product `N ⋊[φ] H`. -/
theorem semidirectProduct_list_ofFn_prod_left {N H : Type*} [Group N] [Group H]
    {φ : H →* MulAut N} {ℓ : ℕ} (z : Fin ℓ → N ⋊[φ] H) : (List.ofFn z).prod.left =
    (List.ofFn fun i : Fin ℓ ↦
      φ ((List.ofFn fun j ↦ (z j).right).take i.1).prod (z i).left).prod := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, SemidirectProduct.mul_left, ih (fun i ↦ z i.succ),
      List.ofFn_succ, List.prod_cons, Fin.val_zero, List.take_zero, List.prod_nil, map_one,
      MulAut.one_apply]
    congr 1; rw [map_list_prod, List.ofFn_eq_map, List.map_map, ← List.ofFn_eq_map]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
    dsimp only [Function.comp_apply, Fin.val_succ]
    rw [← MulAut.mul_apply, ← map_mul, ← List.prod_cons, ← List.take_succ_cons,
      ← List.ofFn_succ (f := fun j : Fin (n + 1) ↦ (z j).right)]

section AddSemidirect
variable {A H : Type*} [AddCommGroup A] [Group H] {φ : H →* MulAut (Multiplicative A)}
  {ℓ : ℕ} (z : Fin ℓ → (Multiplicative A) ⋊[φ] H)
/-- Additive first-component formula for a `List.ofFn` product in `(Multiplicative A) ⋊[φ] H`. -/
theorem semidirectProduct_toAdd_list_ofFn_prod_left :
    toAdd (List.ofFn z).prod.left = ∑ i : Fin ℓ,
      toAdd (φ ((List.ofFn fun j ↦ (z j).right).take i.1).prod (z i).left) := by
  rw [semidirectProduct_list_ofFn_prod_left, List.prod_ofFn, toAdd_prod]
/-- Signed-sum first-component formula for a `List.ofFn` product under Property `(*)`. -/
theorem HasSignAction.toAdd_list_ofFn_prod_left (hφ : HasSignAction φ) :
    toAdd (List.ofFn z).prod.left = ∑ i : Fin ℓ,
      signCoeff φ ((List.ofFn fun j ↦ (z j).right).take i.1).prod • toAdd (z i).left := by
  simp [semidirectProduct_toAdd_list_ofFn_prod_left, hφ.toAdd_apply]
/-- Characterization of `(List.ofFn z).prod = 1` in `(Multiplicative A) ⋊[φ] H`. -/
theorem semidirectProduct_list_ofFn_prod_eq_one_iff :
    (List.ofFn z).prod = 1 ↔ (∑ i : Fin ℓ,
      toAdd (φ ((List.ofFn fun j ↦ (z j).right).take i.1).prod (z i).left)) = 0 ∧
      (List.ofFn fun i ↦ (z i).right).prod = 1 := by
  rw [SemidirectProduct.ext_iff, SemidirectProduct.one_left, SemidirectProduct.one_right,
    semidirectProduct_list_ofFn_prod_right, ← toAdd.injective.eq_iff, toAdd_one,
    semidirectProduct_toAdd_list_ofFn_prod_left]
end AddSemidirect
end SignAction
end Papers.arxiv_2407_15785
