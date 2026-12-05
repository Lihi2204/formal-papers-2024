module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.DifferenceSet.Defs
import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Balanced Maps, Character Theory of Relative Difference Sets, and Abelian Bent Functions

This module formalizes balanced maps between finite types, Pott's complex character
characterization of relative difference sets, and general abelian-group bent functions from
`arXiv:2402.05677v1` (Section 1 and Section 3.1):

1. **Balanced functions between finite types (`IsBalanced`)**: fiber-cardinality definition,
   bijectivity and translation invariance, preservation under surjective additive-group
   homomorphisms, and complex additive-character criterion.
2. **Pott's complex character criterion for relative difference sets**:
   dual character orthogonality, character sums over subgroup annihilators, autocorrelation
   expansion via `Finset.addDiffCount`, and `isRelativeDifferenceSet_iff_norm_sq_addChar`.
3. **General abelian-group bent functions (`IsAbelianBent`)**: flat complex
   character spectrum and its three-way equivalence with balanced directional derivatives and
   splitting relative difference set graphs in `A × B`.

## Main declarations

* `IsBalanced`, `isBalanced_def`, `isBalanced_iff`, `isBalanced_iff_card_filter_mul`,
  `isBalanced_iff_natCard_fiber_eq`, `isBalanced_of_bijective`, `isBalanced_iff_bijective`,
  `IsBalanced.comp_bijective_right`, `IsBalanced.comp_bijective_left`, `IsBalanced.add_const`,
  `IsBalanced.sub_const`, `isBalanced_of_surjective_addMonoidHom`,
  `IsBalanced.comp_surjective_addMonoidHom`, `isBalanced_iff_sum_addChar_eq_zero`: balanced maps.
* `sum_univ_apply_eq_ite`, `card_filter_forall_mem_eq_one_mul`,
  `card_filter_forall_mem_eq_one`, `sum_filter_forall_mem_eq_one_eq_ite`,
  `mul_star_sum_mem_eq_sum_addDiffCount`, `isRelativeDifferenceSet_iff_norm_sq_addChar`: dual
  character orthogonality and Pott's character characterization of relative difference sets.
* `IsAbelianBent`, `isAbelianBent_def`, `isAbelianBent_iff`, `isAbelianBent_iff_norm_sq`,
  `isAbelianBent_iff_isBalanced_sub`, `IsAbelianBent.card_dvd`,
  `isAbelianBent_iff_isRelativeDifferenceSet`: general abelian bent functions and their
  derivative and RDS characterizations.

## Source correspondence

* Section 1 (`\label{CS}`, lines 109–121): `IsAbelianBent`, `isAbelianBent_iff_isBalanced_sub`,
  `isAbelianBent_iff_isRelativeDifferenceSet`.
* Section 3.1, `\label{alex95}` (lines 524–538): `isRelativeDifferenceSet_iff_norm_sq_addChar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05677

open Function Finset AddChar
open scoped Finset

/-! ### 1. Balanced Functions Between Finite Types -/


/-- A map `f : α → β` between finite types is *balanced* if `α` and `β` are finite and every fiber
`f ⁻¹' {b}` satisfies `|f ⁻¹' {b}| * |β| = |α|`. -/
def IsBalanced {α β : Type*} (f : α → β) : Prop :=
  Finite α ∧ Finite β ∧ ∀ b : β, Nat.card {a : α // f a = b} * Nat.card β = Nat.card α

theorem isBalanced_def {α β : Type*} (f : α → β) :
    IsBalanced f =
      (Finite α ∧ Finite β ∧ ∀ b : β, Nat.card {a : α // f a = b} * Nat.card β = Nat.card α) := rfl

@[simp, grind =]
theorem isBalanced_iff {α β : Type*} [Finite α] [Finite β] {f : α → β} :
    IsBalanced f ↔ ∀ b : β, Nat.card {a : α // f a = b} * Nat.card β = Nat.card α :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨‹_›, ‹_›, h⟩⟩

section Basic

/-- Every fiber of a balanced map `f : α → β` satisfies
`Nat.card {a // f a = b} * Nat.card β = Nat.card α`. -/
theorem IsBalanced.natCard_fiber_mul {α β : Type*} {f : α → β} (hf : IsBalanced f) (b : β) :
    Nat.card {a : α // f a = b} * Nat.card β = Nat.card α :=
  hf.2.2 b

/-- If `f : α → β` is balanced and `β` is nonempty, then `Nat.card β` divides `Nat.card α`. -/
theorem IsBalanced.card_dvd {α β : Type*} [Nonempty β] {f : α → β} (hf : IsBalanced f) :
    Nat.card β ∣ Nat.card α := by
  obtain ⟨b⟩ := ‹Nonempty β›
  exact ⟨Nat.card {a : α // f a = b}, by rw [mul_comm, hf.natCard_fiber_mul b]⟩

/-- Every fiber of a balanced map `f : α → β` has cardinality `Nat.card α / Nat.card β`. -/
theorem IsBalanced.natCard_fiber_eq_div {α β : Type*} {f : α → β} (hf : IsBalanced f) (b : β) :
    Nat.card {a : α // f a = b} = Nat.card α / Nat.card β := by
  have _ : Finite β := hf.2.1
  have hpos : 0 < Nat.card β := have : Nonempty β := ⟨b⟩; Nat.card_pos
  rw [← hf.natCard_fiber_mul b, Nat.mul_div_cancel _ hpos]

variable {α β γ : Type*} [Finite α] [Finite β] [Finite γ]

/-- Characterization of `IsBalanced` via pairwise equality of fiber cardinalities. -/
theorem isBalanced_iff_natCard_fiber_eq {f : α → β} :
    IsBalanced f ↔ ∀ b₁ b₂ : β, Nat.card {a : α // f a = b₁} = Nat.card {a : α // f a = b₂} := by
  refine ⟨fun hf b₁ b₂ ↦ by
    rw [hf.natCard_fiber_eq_div b₁, hf.natCard_fiber_eq_div b₂],
    fun h ↦ isBalanced_iff.mpr fun b ↦ ?_⟩
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hpart : ∑ y : β, #(Finset.univ.filter fun a : α ↦ f a = y) = Fintype.card α :=
    (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm.trans Finset.card_univ
  have hfib : ∀ y : β, #(Finset.univ.filter fun a : α ↦ f a = y) = Nat.card {a : α // f a = b} :=
    fun y ↦ by rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h y b]
  rw [Finset.sum_congr rfl fun y _ ↦ hfib y, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm] at hpart
  simpa [Nat.card_eq_fintype_card] using hpart

/-- Every bijective map between finite types is balanced. -/
theorem isBalanced_of_bijective {f : α → β} (hf : Bijective f) : IsBalanced f :=
  isBalanced_iff.mpr fun b ↦ by
    obtain ⟨a, ha, huniq⟩ := hf.existsUnique b
    have _ : Unique {x : α // f x = b} :=
      ⟨⟨⟨a, ha⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (huniq x hx)⟩
    rw [Nat.card_unique, one_mul, Nat.card_congr (Equiv.ofBijective f hf)]

/-- Between finite types of equal cardinality, a map is balanced if and only if it is bijective. -/
theorem isBalanced_iff_bijective {f : α → β} (hcard : Nat.card α = Nat.card β) :
    IsBalanced f ↔ Bijective f := by
  refine ⟨fun hf ↦ ?_, isBalanced_of_bijective⟩
  have hsurj : Surjective f := fun b ↦ by
    have hpos : 0 < Nat.card β := have : Nonempty β := ⟨b⟩; Nat.card_pos
    have h1 : Nat.card {a : α // f a = b} = 1 :=
      Nat.eq_of_mul_eq_mul_right hpos (by simpa [hcard] using hf.natCard_fiber_mul b)
    obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card {a : α // f a = b})).1
    exact ⟨a, ha⟩
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  exact (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, by simpa [Nat.card_eq_fintype_card] using hcard⟩

/-- Composing two balanced maps yields a balanced map. -/
theorem IsBalanced.comp {g : β → γ} {f : α → β} (hg : IsBalanced g) (hf : IsBalanced f) :
    IsBalanced (g ∘ f) :=
  isBalanced_iff.mpr fun c ↦ by
    by_cases hβ : Nonempty β
    · obtain ⟨b₀⟩ := hβ
      classical
      let _ : Fintype α := Fintype.ofFinite α
      let _ : Fintype β := Fintype.ofFinite β
      let heq : {a : α // g (f a) = c} ≃ Σ b : {y : β // g y = c}, {a : α // f a = b.1} :=
        { toFun := fun ⟨a, ha⟩ ↦ ⟨⟨f a, ha⟩, ⟨a, rfl⟩⟩
          invFun := fun ⟨⟨_, hb⟩, ⟨a, ha⟩⟩ ↦ ⟨a, by rw [ha, hb]⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨y, _⟩, ⟨a, (ha : f a = y)⟩⟩ ↦ by subst ha; rfl }
      have hcard : Nat.card {a : α // g (f a) = c} =
          Nat.card {y : β // g y = c} * Nat.card {a : α // f a = b₀} := by
        rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hcongr : ∀ b : {y : β // g y = c},
            Fintype.card {a : α // f a = b.1} = Nat.card {a : α // f a = b₀} := fun b ↦ by
          rw [← Nat.card_eq_fintype_card, isBalanced_iff_natCard_fiber_eq.mp hf b.1 b₀]
        simp_rw [hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Nat.card_eq_fintype_card]
      change Nat.card {a : α // g (f a) = c} * Nat.card γ = Nat.card α
      calc
        Nat.card {a : α // g (f a) = c} * Nat.card γ
          = (Nat.card {y : β // g y = c} * Nat.card γ) * Nat.card {a : α // f a = b₀} := by
              rw [hcard]; ring
        _ = Nat.card β * Nat.card {a : α // f a = b₀} := by rw [hg.natCard_fiber_mul c]
        _ = Nat.card α := by rw [mul_comm, hf.natCard_fiber_mul b₀]
    · have _ : IsEmpty β := not_nonempty_iff.mp hβ
      have _ : IsEmpty α := ⟨fun a ↦ IsEmpty.false (f a)⟩
      simp

/-- Precomposing with a bijection preserves and reflects `IsBalanced`. -/
theorem IsBalanced.comp_bijective_right {f : α → β} {g : γ → α} (hg : Bijective g) :
    IsBalanced (f ∘ g) ↔ IsBalanced f := by
  let e : γ ≃ α := Equiv.ofBijective g hg
  refine ⟨fun hfg ↦ ?_, fun hf ↦ hf.comp (isBalanced_of_bijective hg)⟩
  have hfeq : f = (f ∘ g) ∘ e.symm := funext fun a ↦ by change f a = f (e (e.symm a)); simp
  exact hfeq ▸ hfg.comp (isBalanced_of_bijective e.symm.bijective)

/-- Postcomposing with a bijection preserves and reflects `IsBalanced`. -/
theorem IsBalanced.comp_bijective_left {f : α → β} {h : β → γ} (hh : Bijective h) :
    IsBalanced (h ∘ f) ↔ IsBalanced f := by
  let e : β ≃ γ := Equiv.ofBijective h hh
  refine ⟨fun hhf ↦ ?_, fun hf ↦ (isBalanced_of_bijective hh).comp hf⟩
  have hfeq : f = e.symm ∘ (h ∘ f) := funext fun a ↦ by change f a = e.symm (e (f a)); simp
  exact hfeq ▸ (isBalanced_of_bijective e.symm.bijective).comp hhf

end Basic

section Fintype

/-- Characterization of `IsBalanced` via filtered `Finset` cardinalities. -/
theorem isBalanced_iff_card_filter_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} :
    IsBalanced f ↔ ∀ b : β, #(Finset.univ.filter fun a ↦ f a = b) * Fintype.card β =
      Fintype.card α := by
  rw [isBalanced_iff]
  exact forall_congr' fun b ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]

/-- Exact filtered fiber cardinality for a balanced map between `Fintype`s. -/
theorem IsBalanced.card_filter_eq_div {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : IsBalanced f) (b : β) :
    #(Finset.univ.filter fun a ↦ f a = b) = Fintype.card α / Fintype.card β := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hf.natCard_fiber_eq_div b,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

end Fintype

section AddGroup

/-- Adding a constant on the right preserves and reflects `IsBalanced`. -/
theorem isBalanced_add_const_iff {α β : Type*} [Finite α] [AddGroup β] [Finite β]
    (f : α → β) (c : β) :
    IsBalanced (fun x ↦ f x + c) ↔ IsBalanced f :=
  IsBalanced.comp_bijective_left (h := fun y ↦ y + c) (AddGroup.addRight_bijective c)

/-- Adding a constant on the right preserves `IsBalanced`. -/
theorem IsBalanced.add_const {α β : Type*} [Finite α] [AddGroup β] [Finite β]
    {f : α → β} (hf : IsBalanced f) (c : β) :
    IsBalanced (fun x ↦ f x + c) :=
  (isBalanced_add_const_iff f c).mpr hf

/-- Subtracting a constant preserves and reflects `IsBalanced`. -/
theorem isBalanced_sub_const_iff {α β : Type*} [Finite α] [AddGroup β] [Finite β]
    (f : α → β) (c : β) :
    IsBalanced (fun x ↦ f x - c) ↔ IsBalanced f := by
  simp only [sub_eq_add_neg, isBalanced_add_const_iff]

/-- Subtracting a constant preserves `IsBalanced`. -/
theorem IsBalanced.sub_const {α β : Type*} [Finite α] [AddGroup β] [Finite β]
    {f : α → β} (hf : IsBalanced f) (c : β) :
    IsBalanced (fun x ↦ f x - c) :=
  (isBalanced_sub_const_iff f c).mpr hf

/-- Every surjective additive-group homomorphism between finite additive groups is balanced. -/
theorem isBalanced_of_surjective_addMonoidHom {B C : Type*} [AddGroup B] [Finite B]
    [AddGroup C] [Finite C] {φ : B →+ C} (hφ : Surjective φ) :
    IsBalanced (φ : B → C) := by
  rw [isBalanced_iff_natCard_fiber_eq]
  have hker : ∀ c : C, Nat.card {b : B // φ b = c} = Nat.card φ.ker := fun c ↦ by
    obtain ⟨b₀, rfl⟩ := hφ c
    exact Nat.card_congr
      { toFun := fun ⟨b, hb⟩ ↦ ⟨-b₀ + b, by simp [map_add, hb]⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨b₀ + k, by simp [map_add, AddMonoidHom.mem_ker.mp hk]⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }
  exact fun c₁ c₂ ↦ (hker c₁).trans (hker c₂).symm

/-- Postcomposing a balanced map with a surjective additive-group homomorphism yields a balanced
map. -/
theorem IsBalanced.comp_surjective_addMonoidHom {α B C : Type*} [Finite α]
    [AddGroup B] [Finite B] [AddGroup C] [Finite C] {f : α → B} (hf : IsBalanced f)
    {φ : B →+ C} (hφ : Surjective φ) :
    IsBalanced (φ ∘ f) :=
  (isBalanced_of_surjective_addMonoidHom hφ).comp hf

end AddGroup


/-! ### 2. Dual Character Orthogonality and Pott's RDS Characterization -/


section Orthogonality

/-- Embedding of characters of the quotient `G ⧸ N` into characters of `G` trivial on `N`. -/
private noncomputable def quotientPullbackEmb {G : Type*} [AddCommGroup G] (N : AddSubgroup G) :
    AddChar (G ⧸ N) ℂ ↪ AddChar G ℂ where
  toFun ψ := ψ.compAddMonoidHom (QuotientAddGroup.mk' N)
  inj' := AddChar.compAddMonoidHom_injective_left (QuotientAddGroup.mk' N)
    (QuotientAddGroup.mk'_surjective N)

private lemma filter_forall_mem_eq_one_eq_map {G : Type*} [AddCommGroup G] [Finite G]
    (N : AddSubgroup G) [DecidablePred fun χ : AddChar G ℂ ↦ ∀ x ∈ N, χ x = 1] :
    Finset.univ.filter (fun χ : AddChar G ℂ ↦ ∀ x ∈ N, χ x = 1) =
      have _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
      Finset.univ.map (quotientPullbackEmb N) := by
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  ext χ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  refine ⟨fun hχ ↦ ?_, ?_⟩
  · let φ : G ⧸ N →+ Additive ℂ :=
      QuotientAddGroup.lift N χ.toAddMonoidHom fun x hx ↦ by simp [AddMonoidHom.mem_ker, hχ x hx]
    exact ⟨AddChar.toAddMonoidHomEquiv.symm φ, by ext g; rfl⟩
  · rintro ⟨ψ, rfl⟩ x hx
    change ψ (QuotientAddGroup.mk' N x) = 1
    rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero_eq_one]

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Dual character orthogonality** on a finite commutative additive group `G`: summing `χ g` over
all complex additive characters `χ : AddChar G ℂ` yields `|G|` at `g = 0` and `0` otherwise. -/
theorem sum_univ_apply_eq_ite [DecidableEq G] (g : G) :
    ∑ χ : AddChar G ℂ, χ g = if g = 0 then (Fintype.card G : ℂ) else 0 :=
  AddChar.sum_apply_eq_ite g

/-- The number of complex characters `χ : AddChar G ℂ` trivial on `N : AddSubgroup G`, multiplied
by `Nat.card N`, equals `Fintype.card G`. -/
theorem card_filter_forall_mem_eq_one_mul (N : AddSubgroup G)
    [DecidablePred fun χ : AddChar G ℂ ↦ ∀ x ∈ N, χ x = 1] :
    #(Finset.univ.filter fun χ : AddChar G ℂ ↦ ∀ x ∈ N, χ x = 1) * Nat.card N =
      Fintype.card G := by
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  rw [filter_forall_mem_eq_one_eq_map N, Finset.card_map, Finset.card_univ, AddChar.card_eq,
    ← Nat.card_eq_fintype_card (α := G ⧸ N), ← Nat.card_eq_fintype_card (α := G)]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N).symm

/-- The number of complex characters `χ : AddChar G ℂ` trivial on `N : AddSubgroup G` equals
`Fintype.card G / Nat.card N`. -/
theorem card_filter_forall_mem_eq_one (N : AddSubgroup G)
    [DecidablePred fun χ : AddChar G ℂ ↦ ∀ x ∈ N, χ x = 1] :
    #(Finset.univ.filter fun χ : AddChar G ℂ ↦ ∀ x ∈ N, χ x = 1) =
      Fintype.card G / Nat.card N := by
  rw [← card_filter_forall_mem_eq_one_mul N, Nat.mul_div_cancel _ Nat.card_pos]

/-- Summing `χ g` over all complex characters `χ : AddChar G ℂ` trivial on `N : AddSubgroup G`
yields `Fintype.card G / Nat.card N` when `g ∈ N` and `0` when `g ∉ N`. -/
theorem sum_filter_forall_mem_eq_one_eq_ite (N : AddSubgroup G) (g : G)
    [DecidablePred fun χ : AddChar G ℂ ↦ ∀ x ∈ N, χ x = 1] [Decidable (g ∈ N)] :
    ∑ χ ∈ Finset.univ.filter (fun χ : AddChar G ℂ ↦ ∀ x ∈ N, χ x = 1), χ g =
      if g ∈ N then (Fintype.card G / Nat.card N : ℂ) else 0 := by
  classical
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  rw [filter_forall_mem_eq_one_eq_map N, Finset.sum_map]
  change ∑ ψ : AddChar (G ⧸ N) ℂ, ψ (QuotientAddGroup.mk' N g) = _
  rw [AddChar.sum_apply_eq_ite, QuotientAddGroup.mk'_apply]
  by_cases hg : g ∈ N
  · simp only [(QuotientAddGroup.eq_zero_iff g).mpr hg, ↓reduceIte, hg]
    have hmul : (Fintype.card (G ⧸ N) : ℂ) * (Nat.card N : ℂ) = (Fintype.card G : ℂ) := by
      exact_mod_cast (by
        rw [← Nat.card_eq_fintype_card (α := G ⧸ N), ← Nat.card_eq_fintype_card (α := G)]
        exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup N).symm :
        Fintype.card (G ⧸ N) * Nat.card N = Fintype.card G)
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hmul
  · simp [show (g : G ⧸ N) ≠ 0 from fun h ↦ hg ((QuotientAddGroup.eq_zero_iff g).mp h), hg]

/-- **Character autocorrelation identity**: for any finite subset `R : Finset G` of a finite
commutative additive group `G` and any `χ : AddChar G ℂ`,
`(∑ x ∈ R, χ x) * star (∑ x ∈ R, χ x) = ∑ g : G, (Finset.addDiffCount R R g : ℂ) * χ g`. -/
theorem mul_star_sum_mem_eq_sum_addDiffCount [DecidableEq G] (R : Finset G) (χ : AddChar G ℂ) :
    (∑ x ∈ R, χ x) * star (∑ x ∈ R, χ x) =
      ∑ g : G, (Finset.addDiffCount R R g : ℂ) * χ g := by
  rw [star_sum]
  have hconj : ∀ y : G, star (χ y) = χ (-y) := fun y ↦ by rw [RCLike.star_def, ← χ.map_neg_eq_conj]
  simp_rw [hconj, Finset.sum_mul_sum, ← Finset.sum_product',
    show ∀ p : G × G, χ p.1 * χ (-p.2) = χ (p.1 + -p.2) from fun p ↦ (χ.map_add_eq_mul _ _).symm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : G × G ↦ p.1 + -p.2) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ show χ (p.1 + -p.2) = χ g by rw [(Finset.mem_filter.mp hp).2],
    Finset.sum_const, nsmul_eq_mul, ← Finset.addDiffCount_def]

end Orthogonality



/-- Complex additive-character characterization of `IsBalanced` on a finite commutative
additive group `B`: `g : α → B` is balanced if and only if `∑ x : α, φ (g x) = 0` for every
nontrivial character `φ : AddChar B ℂ`. -/
theorem isBalanced_iff_sum_addChar_eq_zero {α B : Type*} [Fintype α] [AddCommGroup B] [Finite B]
    (g : α → B) :
    IsBalanced g ↔ ∀ φ : AddChar B ℂ, φ ≠ 1 → ∑ x : α, φ (g x) = 0 := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  rw [isBalanced_iff_card_filter_mul]
  have hpart : ∀ φ : AddChar B ℂ,
      ∑ x : α, φ (g x) = ∑ b : B, ((#(Finset.univ.filter fun x ↦ g x = b) : ℕ) : ℂ) * φ b :=
    fun φ ↦ by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_congr rfl fun x hx ↦ show φ (g x) = φ b by rw [(Finset.mem_filter.mp hx).2],
        Finset.sum_const, nsmul_eq_mul]
  refine ⟨fun hg φ hφ ↦ ?_, fun hsum b₀ ↦ ?_⟩
  · have hdiv : ∀ b : B, #(Finset.univ.filter fun x ↦ g x = b) =
        Fintype.card α / Fintype.card B := fun b ↦ by
      rw [← hg b, Nat.mul_div_cancel _ Fintype.card_pos]
    rw [hpart φ]; simp_rw [hdiv, ← Finset.mul_sum]
    rw [AddChar.sum_eq_zero_of_ne_one hφ, mul_zero]
  · have hinv : ∑ φ : AddChar B ℂ, (∑ x : α, φ (g x)) * φ (-b₀) = (Fintype.card α : ℂ) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : AddChar B ℂ))]
      have herase : ∑ φ ∈ Finset.univ.erase (1 : AddChar B ℂ), (∑ x : α, φ (g x)) * φ (-b₀) = 0 :=
        Finset.sum_eq_zero fun φ hφ ↦ by rw [hsum φ (Finset.mem_erase.mp hφ).1, zero_mul]
      rw [herase, add_zero]; simp
    have hswap : ∑ φ : AddChar B ℂ, (∑ x : α, φ (g x)) * φ (-b₀) =
        ((#(Finset.univ.filter fun x ↦ g x = b₀) : ℕ) : ℂ) * (Fintype.card B : ℂ) := by
      simp_rw [Finset.sum_mul, ← AddChar.map_add_eq_mul]; rw [Finset.sum_comm]
      have hinner : ∀ x : α, ∑ φ : AddChar B ℂ, φ (g x + -b₀) =
          if g x = b₀ then (Fintype.card B : ℂ) else 0 := fun x ↦ by
        rw [AddChar.sum_apply_eq_ite]; simp [← sub_eq_add_neg, sub_eq_zero]
      simp_rw [hinner]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact_mod_cast hswap.symm.trans hinv



section CharacterRDS

private lemma complex_ofReal_norm_sq (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Pott's complex character characterization of relative difference sets**:
a subset `R` of cardinality `κ` in a finite commutative additive group `G` of cardinality `μ * ν`
is a `(μ, ν, κ, l)`-relative difference set relative to `N : AddSubgroup G` of cardinality `ν` if
and only if for every complex character `χ : AddChar G ℂ`, `‖∑ g ∈ R, χ g‖ ^ 2` equals `κ ^ 2` when
`χ = 1`, `κ - l * ν` when `χ ≠ 1` is trivial on `N`, and `κ` otherwise. -/
theorem isRelativeDifferenceSet_iff_norm_sq_addChar
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {μ ν κ l : ℕ} {R : Finset G} {N : AddSubgroup G}
    [DecidablePred fun χ : AddChar G ℂ ↦ ∀ g ∈ N, χ g = 1]
    (hG : Fintype.card G = μ * ν) (hN : Nat.card N = ν) (hR : #R = κ) :
    R.IsRelativeDifferenceSet μ ν κ l N ↔
      ∀ χ : AddChar G ℂ,
        ‖∑ g ∈ R, χ g‖ ^ 2 =
          if χ = 1 then (κ : ℝ) ^ 2
          else if ∀ g ∈ N, χ g = 1 then (κ : ℝ) - (l : ℝ) * (ν : ℝ)
          else (κ : ℝ) := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  have hN_fintype : Fintype.card N = ν := by rwa [← Nat.card_eq_fintype_card]
  constructor
  · intro hRDS χ
    have hpt : ∀ g : G, (addDiffCount R R g : ℂ) =
        (if g = 0 then (κ : ℂ) else 0) -
          (if g ∈ N then (l : ℂ) else 0) + (l : ℂ) := by
      intro g
      by_cases hg0 : g = 0
      · subst hg0
        simp [addDiffCount_self_zero, hR, N.zero_mem]
      · by_cases hgN : g ∈ N
        · simp [hg0, hgN, hRDS.addDiffCount_eq_zero hg0 hgN]
        · simp [hg0, hgN, hRDS.addDiffCount_eq hgN]
    have hbij : ∑ g ∈ univ.filter (· ∈ N), χ g = ∑ x : N, χ x.1 :=
      (Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun g hg ↦ ⟨⟨g, (mem_filter.mp hg).2⟩, mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    by_cases hχ1 : χ = 1
    · subst hχ1
      simp [hR]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hχ1 h).elim]
      apply Complex.ofReal_inj.mp
      rw [complex_ofReal_norm_sq, mul_star_sum_mem_eq_sum_addDiffCount]
      simp_rw [hpt, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul, zero_mul]
      have hall : ∑ g : G, (l : ℂ) * χ g = 0 := by
        rw [← mul_sum, AddChar.sum_eq_zero_of_ne_one hχ1, mul_zero]
      have h0 : ∑ g : G, (if g = 0 then (κ : ℂ) * χ g else 0) = (κ : ℂ) := by simp
      rw [h0, hall, ← sum_filter, ← mul_sum, hbij, AddChar.sum_addSubgroup_eq_ite N χ, hN_fintype]
      by_cases hχN : ∀ g ∈ N, χ g = 1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hχN).elim, ite_eq_left_iff.mpr fun h ↦ (h hχN).elim]
        push_cast; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ (hχN h).elim, ite_eq_right_iff.mpr fun h ↦ (hχN h).elim]
        push_cast; ring
  · intro hchar
    let S : AddChar G ℂ → ℂ := fun χ ↦ (∑ g ∈ R, χ g) * star (∑ g ∈ R, χ g)
    let ΦN : Finset (AddChar G ℂ) := univ.filter fun χ : AddChar G ℂ ↦ ∀ x ∈ N, χ x = 1
    have hS_eq : ∀ χ : AddChar G ℂ, S χ =
        (κ : ℂ) - (l : ℂ) * (ν : ℂ) * (if χ ∈ ΦN then 1 else 0) +
          ((κ : ℂ) ^ 2 - (κ : ℂ) + (l : ℂ) * (ν : ℂ)) * (if χ = 1 then 1 else 0) := fun χ ↦ by
      have h0 := hchar χ
      by_cases hχ1 : χ = 1
      · subst hχ1
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at h0
        have h1 := congrArg (Complex.ofReal : ℝ → ℂ) h0
        rw [complex_ofReal_norm_sq] at h1; change S 1 = _ at h1; rw [h1]; simp [ΦN]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hχ1 h).elim] at h0
        by_cases hχN : ∀ g ∈ N, χ g = 1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hχN).elim] at h0
          have h1 := congrArg (Complex.ofReal : ℝ → ℂ) h0
          have hmem : χ ∈ ΦN := mem_filter.mpr ⟨mem_univ _, hχN⟩
          rw [complex_ofReal_norm_sq] at h1; change S χ = _ at h1; rw [h1]; simp [hχ1, hmem]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hχN h).elim] at h0
          have h1 := congrArg (Complex.ofReal : ℝ → ℂ) h0
          have hnmem : χ ∉ ΦN := fun hm ↦ hχN (mem_filter.mp hm).2
          rw [complex_ofReal_norm_sq] at h1; change S χ = _ at h1; rw [h1]; simp [hχ1, hnmem]
    have hinv : ∀ g : G, (Fintype.card G : ℂ) * (addDiffCount R R g : ℂ) =
        (κ : ℂ) * (if g = 0 then (Fintype.card G : ℂ) else 0) -
          (l : ℂ) * (ν : ℂ) * (if g ∈ N then (μ : ℂ) else 0) +
          ((κ : ℂ) ^ 2 - (κ : ℂ) + (l : ℂ) * (ν : ℂ)) := fun g ↦ by
      have hL : ∑ χ : AddChar G ℂ, S χ * χ (-g) =
          (Fintype.card G : ℂ) * (addDiffCount R R g : ℂ) := by
        simp_rw [S, mul_star_sum_mem_eq_sum_addDiffCount, sum_mul, mul_assoc,
          ← AddChar.map_add_eq_mul]
        rw [sum_comm]
        have hinner : ∀ h : G, ∑ χ : AddChar G ℂ, χ (h + -g) =
            if h = g then (Fintype.card G : ℂ) else 0 := fun h ↦ by
          rw [AddChar.sum_apply_eq_ite]; simp [← sub_eq_add_neg, sub_eq_zero]
        simp_rw [← mul_sum, hinner, mul_ite, mul_zero, sum_ite_eq']
        simp [mul_comm]
      rw [← hL]
      simp_rw [hS_eq, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_assoc]
      have ht1 : ∑ χ : AddChar G ℂ, (κ : ℂ) * χ (-g) =
          (κ : ℂ) * (if g = 0 then (Fintype.card G : ℂ) else 0) := by
        rw [← mul_sum, AddChar.sum_apply_eq_ite]; by_cases hg0 : g = 0 <;> simp [hg0]
      have ht2 : ∑ χ : AddChar G ℂ,
          (l : ℂ) * ((ν : ℂ) * ((if χ ∈ ΦN then 1 else 0) * χ (-g))) =
          (l : ℂ) * (ν : ℂ) * (if g ∈ N then (μ : ℂ) else 0) := by
        rw [← mul_sum, ← mul_sum]
        simp_rw [ite_mul, one_mul, zero_mul]
        rw [← sum_filter, filter_mem_eq_inter.trans (univ_inter ΦN)]
        have hsumΦ := sum_filter_forall_mem_eq_one_eq_ite N (-g)
        change ∑ χ ∈ ΦN, χ (-g) = _ at hsumΦ
        have hν0 : (ν : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_left (hG ▸ Fintype.card_pos)).ne'
        have hdiv : (Fintype.card G : ℂ) / (Nat.card N : ℂ) = (μ : ℂ) := by
          rw [hG, hN, Nat.cast_mul, mul_div_cancel_right₀ _ hν0]
        rw [hsumΦ, hdiv, ← mul_assoc]
        by_cases hgN : g ∈ N
        · simp [hgN, N.neg_mem hgN]
        · simp [hgN, show -g ∉ N from fun h ↦ hgN (neg_neg g ▸ N.neg_mem h)]
      rw [ht1, ht2]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
        one_apply, mul_one, mul_assoc]
    have hparam : (κ : ℂ) ^ 2 - (κ : ℂ) + (l : ℂ) * (ν : ℂ) = (μ : ℂ) * (l : ℂ) * (ν : ℂ) := by
      have h0 := hinv 0
      simp only [↓reduceIte, N.zero_mem, addDiffCount_self_zero, hR] at h0
      linear_combination -h0
    have hG0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    refine ⟨hG, hN, hR, fun g hg0 ↦ ⟨fun hgN ↦ ?_, fun hgN ↦ ?_⟩⟩
    · have hg := hinv g
      simp only [hg0, ↓reduceIte, hgN, hparam] at hg
      have hzero : (Fintype.card G : ℂ) * (addDiffCount R R g : ℂ) = 0 := by linear_combination hg
      exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hG0)
    · have hg := hinv g
      simp only [hg0, ↓reduceIte, hgN, hparam] at hg
      have hGcast : (Fintype.card G : ℂ) = (μ : ℂ) * (ν : ℂ) := by exact_mod_cast hG
      have hl : (Fintype.card G : ℂ) * (addDiffCount R R g : ℂ) =
          (Fintype.card G : ℂ) * (l : ℂ) := by rw [hGcast] at hg ⊢; linear_combination hg
      exact Nat.cast_inj.mp (mul_left_cancel₀ hG0 hl)

end CharacterRDS


/-! ### 3. General Abelian-Group Bent Functions -/


section AbelianBentDef

variable {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B]

/-- A function `f : A → B` between finite commutative additive groups is *bent* if
`B` is finite and `‖∑ x : A, χ (x, f x)‖ = √|A|` for every complex character `χ : AddChar (A × B) ℂ`
that is nontrivial on `{0} × B`. -/
def IsAbelianBent (f : A → B) : Prop :=
  Finite B ∧ ∀ χ : AddChar (A × B) ℂ, (∃ b : B, χ (0, b) ≠ 1) →
    ‖∑ x : A, χ (x, f x)‖ = Real.sqrt (Fintype.card A)

theorem isAbelianBent_def (f : A → B) :
    IsAbelianBent f = (Finite B ∧ ∀ χ : AddChar (A × B) ℂ, (∃ b : B, χ (0, b) ≠ 1) →
      ‖∑ x : A, χ (x, f x)‖ = Real.sqrt (Fintype.card A)) := rfl

@[simp, grind =]
theorem isAbelianBent_iff [Finite B] {f : A → B} :
    IsAbelianBent f ↔ ∀ χ : AddChar (A × B) ℂ, (∃ b : B, χ (0, b) ≠ 1) →
      ‖∑ x : A, χ (x, f x)‖ = Real.sqrt (Fintype.card A) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨‹_›, h⟩⟩

/-- Squared-norm characterization of `IsAbelianBent`. -/
theorem isAbelianBent_iff_norm_sq [Finite B] {f : A → B} :
    IsAbelianBent f ↔ ∀ χ : AddChar (A × B) ℂ, (∃ b : B, χ (0, b) ≠ 1) →
      ‖∑ x : A, χ (x, f x)‖ ^ 2 = (Fintype.card A : ℝ) := by
  rw [isAbelianBent_iff]
  exact forall_congr' fun χ ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ by rw [h, Real.sq_sqrt (Nat.cast_nonneg _)],
      fun h ↦ by rw [← Real.sqrt_sq (norm_nonneg _), h]⟩

private lemma norm_sq_sum_prod_char_eq [Finite B] (f : A → B) (ψ : AddChar A ℂ) (φ : AddChar B ℂ) :
    ((‖∑ x : A, ψ x * φ (f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : A, ψ a * (∑ x : A, φ (f (x + a) - f x)) := by
  have hz : ((‖∑ x : A, ψ x * φ (f x)‖ ^ 2 : ℝ) : ℂ) =
      (∑ y : A, ψ y * φ (f y)) * star (∑ x : A, ψ x * φ (f x)) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hz, star_sum, Finset.sum_mul_sum]
  have hinner : ∀ y : A, ∑ x : A, (ψ y * φ (f y)) * star (ψ x * φ (f x)) =
      ∑ a : A, ψ a * φ (f y - f (y - a)) := fun y ↦ by
    refine Fintype.sum_equiv (Equiv.subLeft y) _ _ fun x ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    rw [star_mul', RCLike.star_def, ← ψ.map_neg_eq_conj, ← φ.map_neg_eq_conj,
      sub_eq_add_neg, sub_eq_add_neg, ψ.map_add_eq_mul, φ.map_add_eq_mul]
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun y ↦ by simp [Equiv.subRight_apply]

/-- **Balanced-derivative characterization of abelian bent functions**: `f : A → B` is bent if and
only if for every nonzero direction `a : A`, the directional derivative `x ↦ f (x + a) - f x` is
balanced. -/
theorem isAbelianBent_iff_isBalanced_sub [Finite B] (f : A → B) :
    IsAbelianBent f ↔ ∀ a : A, a ≠ 0 → IsBalanced (fun x ↦ f (x + a) - f x) := by
  classical
  have hfactor : IsAbelianBent f ↔ ∀ φ : AddChar B ℂ, φ ≠ 1 → ∀ ψ : AddChar A ℂ,
      ‖∑ x : A, ψ x * φ (f x)‖ ^ 2 = (Fintype.card A : ℝ) := by
    rw [isAbelianBent_iff_norm_sq]
    refine ⟨fun hf φ hφ ψ ↦ ?_, fun h χ ⟨b, hb⟩ ↦ ?_⟩
    · let χ : AddChar (A × B) ℂ :=
        (ψ.compAddMonoidHom (.fst A B)) * (φ.compAddMonoidHom (.snd A B))
      obtain ⟨b, hb⟩ := AddChar.ne_one_iff.mp hφ
      simpa [χ] using hf χ ⟨b, by simpa [χ] using hb⟩
    · let ψ : AddChar A ℂ := χ.compAddMonoidHom (.inl A B)
      let φ : AddChar B ℂ := χ.compAddMonoidHom (.inr A B)
      have hsplit : ∀ x : A, χ (x, f x) = ψ x * φ (f x) := fun x ↦ by
        rw [show (x, f x) = (x, (0 : B)) + ((0 : A), f x) by simp, χ.map_add_eq_mul]; rfl
      simp_rw [hsplit]
      exact h φ (AddChar.ne_one_iff.mpr ⟨b, hb⟩) ψ
  rw [hfactor]
  have hfour : ∀ φ : AddChar B ℂ,
      (∀ ψ : AddChar A ℂ, ‖∑ x : A, ψ x * φ (f x)‖ ^ 2 = (Fintype.card A : ℝ)) ↔
        ∀ a : A, a ≠ 0 → ∑ x : A, φ (f (x + a) - f x) = 0 := fun φ ↦ by
    let D : A → ℂ := fun a ↦ ∑ x : A, φ (f (x + a) - f x)
    have hD0 : D 0 = (Fintype.card A : ℂ) := by simp [D]
    refine ⟨fun hψ a₀ ha₀ ↦ ?_, fun hDa ψ ↦ ?_⟩
    · have hall : ∀ ψ : AddChar A ℂ, ∑ a : A, ψ a * D a = (Fintype.card A : ℂ) := fun ψ ↦ by
        have hc := congrArg (Complex.ofReal : ℝ → ℂ) (hψ ψ)
        rwa [norm_sq_sum_prod_char_eq, Complex.ofReal_natCast] at hc
      have h1 : ∑ ψ : AddChar A ℂ, (∑ a : A, ψ a * D a) * ψ (-a₀) = 0 := by
        simp_rw [hall, ← Finset.mul_sum, AddChar.sum_apply_eq_ite]; simp [ha₀]
      have h2 : ∑ ψ : AddChar A ℂ, (∑ a : A, ψ a * D a) * ψ (-a₀) =
          D a₀ * (Fintype.card A : ℂ) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        have hterm : ∀ a : A, ∑ ψ : AddChar A ℂ, ψ a * D a * ψ (-a₀) =
            D a * ∑ ψ : AddChar A ℂ, ψ (a + -a₀) := fun a ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ψ _ ↦ by rw [ψ.map_add_eq_mul]; ring
        simp_rw [hterm, AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero,
          mul_ite, mul_zero, Finset.sum_ite_eq']; simp
      exact (mul_eq_zero.mp (h2.symm.trans h1)).resolve_right
        (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    · apply Complex.ofReal_inj.mp
      rw [norm_sq_sum_prod_char_eq]
      change ∑ a : A, ψ a * D a = (Fintype.card A : ℂ)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : A)), ψ.map_zero_eq_one, one_mul, hD0,
        Finset.sum_eq_zero fun a ha ↦ by
          rw [show D a = 0 from hDa a (Finset.mem_erase.mp ha).1, mul_zero], add_zero]
  simp_rw [hfour]
  exact ⟨fun h a ha ↦ (isBalanced_iff_sum_addChar_eq_zero _).mpr fun φ hφ ↦ h φ hφ a ha,
    fun h φ hφ a ha ↦ (isBalanced_iff_sum_addChar_eq_zero _).mp (h a ha) φ hφ⟩

/-- If `A` is nontrivial and `f : A → B` is abelian-bent, then `Fintype.card B` divides
`Fintype.card A`. -/
theorem IsAbelianBent.card_dvd [Fintype B] [Nontrivial A] {f : A → B} (hf : IsAbelianBent f) :
    Fintype.card B ∣ Fintype.card A := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  simpa [Nat.card_eq_fintype_card] using ((isAbelianBent_iff_isBalanced_sub f).mp hf a ha).card_dvd

private lemma addDiffCount_graph_eq [DecidableEq A] [DecidableEq B] (f : A → B) (a : A) (b : B) :
    Finset.addDiffCount (Finset.univ.image fun x : A ↦ (x, f x))
      (Finset.univ.image fun x : A ↦ (x, f x)) (a, b) =
      #(Finset.univ.filter fun x : A ↦ f (x + a) - f x = b) := by
  rw [Finset.addDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_
  · rintro ⟨p₁, p₂⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases Finset.mem_image.mp hp.1.1 with ⟨u₁, -, rfl⟩
    rcases Finset.mem_image.mp hp.1.2 with ⟨u₂, -, rfl⟩
    have hu₁_eq : u₁ = u₂ + a := by
      have hfst : u₁ + -u₂ = a := congrArg Prod.fst hp.2
      calc u₁ = u₂ + (u₁ + -u₂) := by abel
        _ = u₂ + a := by rw [hfst]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [← hu₁_eq, sub_eq_add_neg]; exact congrArg Prod.snd hp.2⟩
  · rintro ⟨p₁, p₂⟩ hp₁ ⟨q₁, q₂⟩ hp₂ hxeq
    rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases Finset.mem_image.mp hp₁.1.1 with ⟨u₁, -, rfl⟩
    rcases Finset.mem_image.mp hp₁.1.2 with ⟨u₂, -, rfl⟩
    rcases Finset.mem_image.mp hp₂.1.1 with ⟨v₁, -, rfl⟩
    rcases Finset.mem_image.mp hp₂.1.2 with ⟨v₂, -, rfl⟩
    change u₂ = v₂ at hxeq; subst hxeq
    have huv : u₁ = v₁ := by
      have h1 : u₁ + -u₂ = a := congrArg Prod.fst hp₁.2
      have h2 : v₁ + -u₂ = a := congrArg Prod.fst hp₂.2
      calc u₁ = (u₁ + -u₂) + u₂ := by abel
        _ = (v₁ + -u₂) + u₂ := by rw [h1, h2]
        _ = v₁ := by abel
    subst huv; rfl
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨((x + a, f (x + a)), (x, f x)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, Prod.ext ?_ ?_⟩, rfl⟩
    · change x + a + -x = a; abel
    · change f (x + a) + -f x = b; rw [← sub_eq_add_neg]; exact hx.2

/-- **Relative-difference-set characterization of abelian bent functions**: `f : A → B` is bent if
and only if its graph `{(x, f x) | x ∈ A}` is a `(|A|, |B|, |A|, |A| / |B|)`-relative difference set
in `A × B` relative to `{0} × B` (`AddSubgroup.prod ⊥ ⊤`). -/
theorem isAbelianBent_iff_isRelativeDifferenceSet [Fintype B] [DecidableEq A] [DecidableEq B]
    (f : A → B) :
    IsAbelianBent f ↔
      (Finset.univ.image (fun x ↦ (x, f x))).IsRelativeDifferenceSet
        (Fintype.card A) (Fintype.card B) (Fintype.card A)
        (Fintype.card A / Fintype.card B) (AddSubgroup.prod ⊥ ⊤) := by
  rw [isAbelianBent_iff_isBalanced_sub, Finset.isRelativeDifferenceSet_iff]
  have hcardN : Nat.card (AddSubgroup.prod (⊥ : AddSubgroup A) (⊤ : AddSubgroup B)) =
      Fintype.card B := by
    let eN : B ≃ AddSubgroup.prod (⊥ : AddSubgroup A) (⊤ : AddSubgroup B) :=
      { toFun := fun b ↦ ⟨(0, b), ⟨rfl, trivial⟩⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨a, _⟩, ha, _⟩ ↦ Subtype.ext (Prod.ext ha.symm rfl) }
    rw [Nat.card_congr eN.symm, Nat.card_eq_fintype_card]
  have hcardR : #(Finset.univ.image (fun x : A ↦ (x, f x))) = Fintype.card A := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Finset.card_univ]
  refine ⟨fun hbal ↦ ⟨Fintype.card_prod A B, hcardN, hcardR, ?_⟩, fun ⟨_, _, _, hdiff⟩ a ha0 ↦ ?_⟩
  · rintro ⟨a, b⟩ hab
    refine ⟨fun hmem ↦ ?_, fun hnmem ↦ ?_⟩
    · have ha0 : a = 0 := hmem.1; subst ha0
      have hb0 : b ≠ 0 := fun hb ↦ hab (Prod.ext rfl hb)
      rw [addDiffCount_graph_eq]; simp [hb0.symm]
    · rw [addDiffCount_graph_eq]
      exact IsBalanced.card_filter_eq_div (hbal a fun ha ↦ hnmem ⟨ha, trivial⟩) b
  · rw [isBalanced_iff_natCard_fiber_eq]
    have hconst : ∀ b : B, Nat.card {x : A // f (x + a) - f x = b} =
        Fintype.card A / Fintype.card B := fun b ↦ by
      have hcnt := (hdiff (a, b) fun h ↦ ha0 (congrArg Prod.fst h)).2 fun hm ↦ ha0 hm.1
      rw [addDiffCount_graph_eq] at hcnt
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hcnt]
    exact fun b₁ b₂ ↦ (hconst b₁).trans (hconst b₂).symm

end AbelianBentDef

end Papers.arxiv_2402_05677
