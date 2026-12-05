module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Collapsing Constructive
   and Intuitionistic Modal Logics", arXiv:2408.16428 (v1), https://arxiv.org/abs/2408.16428v1.
   Original paper copyright (c) 2024 Leonardo Pacheco, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or licensors is implied. See
   Papers/arxiv_2408_16428/README.md.
-/

public import Papers.arxiv_2408_16428.Defs

import Mathlib.Order.Zorn

/-!
# Prime Theories, Zorn Extensions, and Completeness for `CK`, `IK`, and `IKB`

General prime-theory and Zorn extension lemmas over arbitrary extensions `Λ ≥ ckLogic P`, together
with canonical-model completeness proofs for Mendler–de Paiva's constructive modal logic `CK`,
Fischer Servi's intuitionistic modal logic `IK`, and Simpson's intuitionistic symmetric modal logic
`IKB` from Leonardo Pacheco, *Collapsing Constructive and Intuitionistic Modal Logics*
(`arXiv:2408.16428v1`, `collapsing-c-and-i.tex`),
universe-polymorphically over `P : Type u`.

## Main declarations

- `Arxiv240816428.ModalLogic.IsPrimeTheory`, `Arxiv240816428.ModalLogic.IsConsistentPrimeTheory`:
  prime and consistent prime `Λ`-theories with modus-ponens and disjunction-elimination APIs.
- `Arxiv240816428.ModalLogic.exists_isPrimeTheory_avoiding_of_notMem`,
  `Arxiv240816428.ModalLogic.exists_isConsistentPrimeTheory_of_notMem`,
  `Arxiv240816428.ModalLogic.exists_isConsistentPrimeTheory_notMem`,
  `Arxiv240816428.ModalLogic.exists_isPrimeTheory_boxPreimage_sub`,
  `Arxiv240816428.ModalLogic.exists_isConsistentPrimeTheory_boxPreimage_sub`,
  `Arxiv240816428.ModalLogic.exists_isPrimeTheory_sub_diaPreimage`,
  `Arxiv240816428.ModalLogic.exists_isConsistentPrimeTheory_sub_diaPreimage`: Zorn extension lemmas
  for prime and consistent prime `Λ`-theories reusable across `CK`, `IK`, `IKB`, and `CKB`.
- `Arxiv240816428.CKCanonicalWorld`, `Arxiv240816428.ckCanonicalModel`,
  `Arxiv240816428.ckCanonicalModel_satisfies_iff`,
  `Arxiv240816428.BimodalFormula.CKValid.mem_ckLogic`: canonical-model truth lemma and
  completeness for `CK` with respect to `CK`-models.
- `Arxiv240816428.ModalLogic.fs_conjList_dia_box`, `Arxiv240816428.IKCanonicalWorld`,
  `Arxiv240816428.ikCanonicalModel`, `Arxiv240816428.isIKModel_ikCanonicalModel`,
  `Arxiv240816428.ikCanonicalModel_satisfies_iff`, `Arxiv240816428.symm_ikCanonicalModel_rel`,
  `Arxiv240816428.isIKBModel_ikCanonicalModel`, `Arxiv240816428.BimodalFormula.IKValid.mem_ikLogic`,
  `Arxiv240816428.BimodalFormula.IKBValid.mem_ikbLogic`: $n$-fold Fischer Servi lemma,
  canonical-model confluence and truth lemma, and completeness for `IK` and `IKB`.

## Source correspondence

- Section 2 (`collapsing-c-and-i.tex`, lines 263–271): completeness directions
  `BimodalFormula.CKValid.mem_ckLogic`, `BimodalFormula.IKValid.mem_ikLogic`, and
  `BimodalFormula.IKBValid.mem_ikbLogic`.
- Section 3.2 (`collapsing-c-and-i.tex`, lines 409–423): `ModalLogic.IsPrimeTheory`,
  `ModalLogic.IsConsistentPrimeTheory`, `IKCanonicalWorld`, and `ikCanonicalModel`.

## Formalization Notes

1. **Valuation typo in the canonical model (Section 3.2, line 422)**: The printed bullet writes
   `Γ ∈ V_c(φ) iff P ∈ Γ` instead of `Γ ∈ V_c(P) iff P ∈ Γ`; `ikCanonicalModel.val` takes an
   atomic proposition symbol `p : P` matching `CKModel.val`.
2. **Theory containment wording (Section 3.2, line 410)**: The printed definition states that a
   theory contains all axioms of the logic, whereas the canonical model arguments (lines 475, 518,
   594) require containment of all theorems `(Λ : Set (BimodalFormula P)) ⊆ Γ`; `IsPrimeTheory`
   uses theorem containment directly.
-/

@[expose] public section

universe u

namespace Arxiv240816428

namespace ModalLogic

/-! ### Prime Theories and Consistent Prime Theories -/

section PrimeTheories
variable {P : Type u} {Λ : ModalLogic P}

/-- A set of formulas `Γ` is a prime `Λ`-theory iff it contains all theorems of `Λ`, is closed
under modus ponens, and satisfies the disjunction property (without requiring `bot ∉ Γ`). -/
def IsPrimeTheory (Λ : ModalLogic P) (Γ : Set (BimodalFormula P)) : Prop :=
  (Λ : Set (BimodalFormula P)) ⊆ Γ ∧
    (∀ ⦃φ ψ : BimodalFormula P⦄, φ ∈ Γ → φ.imp ψ ∈ Γ → ψ ∈ Γ) ∧
      (∀ ⦃φ ψ : BimodalFormula P⦄, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ)

lemma isPrimeTheory_def (Λ : ModalLogic P) (Γ : Set (BimodalFormula P)) :
    Λ.IsPrimeTheory Γ =
      ((Λ : Set (BimodalFormula P)) ⊆ Γ ∧
        (∀ ⦃φ ψ : BimodalFormula P⦄, φ ∈ Γ → φ.imp ψ ∈ Γ → ψ ∈ Γ) ∧
          (∀ ⦃φ ψ : BimodalFormula P⦄, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ)) := rfl

@[grind =] lemma isPrimeTheory_iff {Λ : ModalLogic P} {Γ : Set (BimodalFormula P)} :
    Λ.IsPrimeTheory Γ ↔
      (Λ : Set (BimodalFormula P)) ⊆ Γ ∧
        (∀ ⦃φ ψ : BimodalFormula P⦄, φ ∈ Γ → φ.imp ψ ∈ Γ → ψ ∈ Γ) ∧
          (∀ ⦃φ ψ : BimodalFormula P⦄, φ.or ψ ∈ Γ → φ ∈ Γ ∨ ψ ∈ Γ) := Iff.rfl

/-- Every theorem of `Λ` belongs to any prime `Λ`-theory `Γ`. -/
theorem IsPrimeTheory.mem_of_mem_logic {Γ : Set (BimodalFormula P)} (hΓ : Λ.IsPrimeTheory Γ)
    {φ : BimodalFormula P} (hφ : φ ∈ Λ) : φ ∈ Γ := hΓ.1 hφ

/-- Closure of a prime `Λ`-theory `Γ` under modus ponens. -/
theorem IsPrimeTheory.mp {Γ : Set (BimodalFormula P)} (hΓ : Λ.IsPrimeTheory Γ)
    {φ ψ : BimodalFormula P} (hφ : φ ∈ Γ) (himp : φ.imp ψ ∈ Γ) : ψ ∈ Γ := hΓ.2.1 hφ himp

/-- Disjunction property of a prime `Λ`-theory `Γ`. -/
theorem IsPrimeTheory.or_elim {Γ : Set (BimodalFormula P)} (hΓ : Λ.IsPrimeTheory Γ)
    {φ ψ : BimodalFormula P} (hor : φ.or ψ ∈ Γ) : φ ∈ Γ ∨ ψ ∈ Γ := hΓ.2.2 hor

/-- Any prime `Λ`-theory `Γ` containing `S` contains `Λ.mpClosure S`. -/
theorem IsPrimeTheory.mem_of_mem_mpClosure {Γ S : Set (BimodalFormula P)}
    (hΓ : Λ.IsPrimeTheory Γ) (hS : S ⊆ Γ) {φ : BimodalFormula P} (hφ : φ ∈ Λ.mpClosure S) :
    φ ∈ Γ :=
  (mpClosure_subset_iff hΓ.2.1).mpr ⟨hΓ.1, hS⟩ hφ

/-- Modus-ponens closure fixes every prime `Λ`-theory `Γ`. -/
@[simp] theorem IsPrimeTheory.mpClosure_eq {Γ : Set (BimodalFormula P)}
    (hΓ : Λ.IsPrimeTheory Γ) : Λ.mpClosure Γ = Γ :=
  mpClosure_eq_of_mp_closed hΓ.1 hΓ.2.1

/-- The universal formula set `Set.univ` is a (fallible) prime `Λ`-theory for every `Λ`. -/
theorem IsPrimeTheory.univ (Λ : ModalLogic P) : Λ.IsPrimeTheory Set.univ :=
  ⟨Set.subset_univ _, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ Or.inl trivial⟩

/-- Conjunction characterization `(φ ∧ ψ) ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ` in a prime `Λ`-theory for
`Λ ≥ ckLogic P`. -/
theorem IsPrimeTheory.and_mem_iff (hck : ckLogic P ≤ Λ) {Γ : Set (BimodalFormula P)}
    (hΓ : Λ.IsPrimeTheory Γ) {φ ψ : BimodalFormula P} : φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ :=
  ⟨fun h ↦
      ⟨hΓ.mp h (hΓ.mem_of_mem_logic (mem_of_intTautologies hck
          (BimodalFormula.axC1_mem_intTautologies φ ψ))),
        hΓ.mp h (hΓ.mem_of_mem_logic (mem_of_intTautologies hck
          (BimodalFormula.axC2_mem_intTautologies φ ψ)))⟩,
    fun ⟨hφ, hψ⟩ ↦
      hΓ.mp hψ (hΓ.mp hφ (hΓ.mem_of_mem_logic (mem_of_intTautologies hck
        (BimodalFormula.axC3_mem_intTautologies φ ψ))))⟩

/-- Disjunction characterization `(φ ∨ ψ) ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ` in a prime `Λ`-theory for
`Λ ≥ ckLogic P`. -/
theorem IsPrimeTheory.or_mem_iff (hck : ckLogic P ≤ Λ) {Γ : Set (BimodalFormula P)}
    (hΓ : Λ.IsPrimeTheory Γ) {φ ψ : BimodalFormula P} : φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ :=
  ⟨hΓ.or_elim, fun h ↦ h.elim
    (fun hφ ↦ hΓ.mp hφ (hΓ.mem_of_mem_logic (mem_of_intTautologies hck
      (BimodalFormula.axD1_mem_intTautologies φ ψ))))
    (fun hψ ↦ hΓ.mp hψ (hΓ.mem_of_mem_logic (mem_of_intTautologies hck
      (BimodalFormula.axD2_mem_intTautologies φ ψ))))⟩

/-- Any prime `Λ`-theory over `Λ ≥ ckLogic P` contains finite conjunctions of its members. -/
theorem IsPrimeTheory.conjList_mem (hck : ckLogic P ≤ Λ) {Γ : Set (BimodalFormula P)}
    (hΓ : Λ.IsPrimeTheory Γ) {l : List (BimodalFormula P)} (hl : ∀ χ ∈ l, χ ∈ Γ) :
    BimodalFormula.conjList l ∈ Γ :=
  hΓ.mem_of_mem_mpClosure Set.Subset.rfl (conjList_mem_mpClosure hck hl)

/-- Modus ponens along a nested implication `l.foldr (fun ψ acc ↦ ψ.imp acc) θ` in a prime
`Λ`-theory `Γ` containing every element of `l`. -/
theorem IsPrimeTheory.mem_of_foldr_imp_mem {Γ : Set (BimodalFormula P)} (hΓ : Λ.IsPrimeTheory Γ)
    {l : List (BimodalFormula P)} {θ : BimodalFormula P} (hl : ∀ χ ∈ l, χ ∈ Γ)
    (hfold : l.foldr (fun ψ acc ↦ ψ.imp acc) θ ∈ Γ) : θ ∈ Γ := by
  induction l with
  | nil => exact hfold
  | cons a rest ih =>
    exact ih (fun χ hχ ↦ hl χ (List.mem_cons_of_mem a hχ))
      (hΓ.mp (hl a List.mem_cons_self) hfold)

/-- A set of formulas `Γ` is a consistent prime `Λ`-theory iff it is a prime `Λ`-theory with
`⊥ ∉ Γ`. -/
def IsConsistentPrimeTheory (Λ : ModalLogic P) (Γ : Set (BimodalFormula P)) : Prop :=
  Λ.IsPrimeTheory Γ ∧ BimodalFormula.bot ∉ Γ

lemma isConsistentPrimeTheory_def (Λ : ModalLogic P) (Γ : Set (BimodalFormula P)) :
    Λ.IsConsistentPrimeTheory Γ = (Λ.IsPrimeTheory Γ ∧ BimodalFormula.bot ∉ Γ) := rfl

@[grind =] lemma isConsistentPrimeTheory_iff {Λ : ModalLogic P} {Γ : Set (BimodalFormula P)} :
    Λ.IsConsistentPrimeTheory Γ ↔ Λ.IsPrimeTheory Γ ∧ BimodalFormula.bot ∉ Γ := Iff.rfl

/-- Forget consistency from `IsConsistentPrimeTheory` to `IsPrimeTheory`. -/
theorem IsConsistentPrimeTheory.toIsPrimeTheory {Γ : Set (BimodalFormula P)}
    (hΓ : Λ.IsConsistentPrimeTheory Γ) : Λ.IsPrimeTheory Γ := hΓ.1

/-- Consistency extraction `⊥ ∉ Γ` from `IsConsistentPrimeTheory`. -/
theorem IsConsistentPrimeTheory.notMem_bot {Γ : Set (BimodalFormula P)}
    (hΓ : Λ.IsConsistentPrimeTheory Γ) : BimodalFormula.bot ∉ Γ := hΓ.2

/-- The modus-ponens closure of `∅` over `Λ` coincides with `Λ`. -/
@[simp] theorem mpClosure_empty (Λ : ModalLogic P) :
    Λ.mpClosure ∅ = (Λ : Set (BimodalFormula P)) :=
  Set.Subset.antisymm
    ((mpClosure_subset_iff fun _ _ hφ himp ↦ Λ.mp hφ himp).mpr
      ⟨Set.Subset.rfl, Set.empty_subset _⟩)
    (subset_mpClosure_left Λ ∅)

end PrimeTheories

/-! ### Zorn Extension Lemmas for Prime Theories -/

section ZornExtensions
variable {P : Type u} {Λ : ModalLogic P}

private lemma sUnion_mp_closed {c : Set (Set (BimodalFormula P))}
    (hc : IsChain (· ⊆ ·) c)
    (hmp : ∀ X ∈ c, ∀ ⦃a b : BimodalFormula P⦄, a ∈ X → a.imp b ∈ X → b ∈ X) :
    ∀ ⦃a b : BimodalFormula P⦄, a ∈ ⋃₀ c → a.imp b ∈ ⋃₀ c → b ∈ ⋃₀ c := by
  rintro a b ⟨X₁, hX₁, ha⟩ ⟨X₂, hX₂, himp⟩
  obtain rfl | hne := eq_or_ne X₁ X₂
  · exact ⟨X₁, hX₁, hmp X₁ hX₁ ha himp⟩
  · rcases hc hX₁ hX₂ hne with hsub | hsub
    · exact ⟨X₂, hX₂, hmp X₂ hX₂ (hsub ha) himp⟩
    · exact ⟨X₁, hX₁, hmp X₁ hX₁ ha (hsub himp)⟩

private lemma or_elim_of_mpClosure_mem (hck : ckLogic P ≤ Λ) {Δ : Set (BimodalFormula P)}
    (hΛ : (Λ : Set (BimodalFormula P)) ⊆ Δ)
    (hmp : ∀ ⦃a b : BimodalFormula P⦄, a ∈ Δ → a.imp b ∈ Δ → b ∈ Δ)
    {α β θ : BimodalFormula P} (hor : α.or β ∈ Δ)
    (hα : θ ∈ Λ.mpClosure (insert α Δ)) (hβ : θ ∈ Λ.mpClosure (insert β Δ)) : θ ∈ Δ := by
  have hcl : Λ.mpClosure Δ = Δ := mpClosure_eq_of_mp_closed hΛ hmp
  have hαimp : α.imp θ ∈ Δ := hcl ▸ (mem_mpClosure_insert_iff hck).mp hα
  have hβimp : β.imp θ ∈ Δ := hcl ▸ (mem_mpClosure_insert_iff hck).mp hβ
  have hd3 : (α.imp θ).imp ((β.imp θ).imp ((α.or β).imp θ)) ∈ Δ :=
    hΛ (mem_of_intTautologies hck (BimodalFormula.axD3_mem_intTautologies α β θ))
  exact hmp hor (hmp hβimp (hmp hαimp hd3))

/-- Zorn extension lemma 1: over any `Λ ≥ ckLogic P`, if `φ ∉ Λ.mpClosure S`, then `S` extends
to a prime `Λ`-theory `Γ` avoiding `φ`. -/
theorem exists_isPrimeTheory_avoiding_of_notMem (hck : ckLogic P ≤ Λ)
    {S : Set (BimodalFormula P)} {φ : BimodalFormula P} (hφ : φ ∉ Λ.mpClosure S) :
    ∃ Γ : Set (BimodalFormula P), S ⊆ Γ ∧ Λ.IsPrimeTheory Γ ∧ φ ∉ Γ := by
  let ℱ : Set (Set (BimodalFormula P)) :=
    {X | Λ.mpClosure S ⊆ X ∧ (∀ ⦃a b : BimodalFormula P⦄, a ∈ X → a.imp b ∈ X → b ∈ X) ∧ φ ∉ X}
  have hmem : Λ.mpClosure S ∈ ℱ :=
    ⟨Set.Subset.rfl, fun _ _ ha himp ↦ mp_mpClosure ha himp, hφ⟩
  obtain ⟨Γ, hSΓ, hmax⟩ := zorn_subset_nonempty ℱ (fun c hc hch ⟨X₀, hX₀⟩ ↦ by
    refine ⟨⋃₀ c, ⟨(hc hX₀).1.trans (Set.subset_sUnion_of_mem hX₀),
      sUnion_mp_closed hch fun X hX ↦ (hc hX).2.1, ?_⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩
    rintro ⟨X, hX, hφX⟩
    exact (hc hX).2.2 hφX) (Λ.mpClosure S) hmem
  have hΛΓ : (Λ : Set (BimodalFormula P)) ⊆ Γ := (subset_mpClosure_left Λ S).trans hSΓ
  have hmpΓ : ∀ ⦃a b : BimodalFormula P⦄, a ∈ Γ → a.imp b ∈ Γ → b ∈ Γ := hmax.prop.2.1
  refine ⟨Γ, (subset_mpClosure_right Λ S).trans hSΓ, ⟨hΛΓ, hmpΓ, fun α β hor ↦ ?_⟩, hmax.prop.2.2⟩
  by_contra hnot
  rw [not_or] at hnot
  have hnot_mem : ∀ ψ : BimodalFormula P, ψ ∉ Γ → φ ∈ Λ.mpClosure (insert ψ Γ) := by
    intro ψ hψ
    by_contra hφψ
    have hmemψ : Λ.mpClosure (insert ψ Γ) ∈ ℱ :=
      ⟨hSΓ.trans ((Set.subset_insert ψ Γ).trans (subset_mpClosure_right Λ _)),
        fun _ _ ha himp ↦ mp_mpClosure ha himp, hφψ⟩
    have hsub : Λ.mpClosure (insert ψ Γ) ⊆ Γ :=
      hmax.2 hmemψ ((Set.subset_insert ψ Γ).trans (subset_mpClosure_right Λ _))
    exact hψ (hsub (subset_mpClosure_right Λ _ (Set.mem_insert ψ Γ)))
  exact hmax.1.2.2
    (or_elim_of_mpClosure_mem hck hΛΓ hmpΓ hor (hnot_mem α hnot.1) (hnot_mem β hnot.2))

/-- Over `Λ ≥ ckLogic P`, if `φ ∉ Λ.mpClosure S`, then `S` extends to a consistent prime
`Λ`-theory `Γ` avoiding `φ`. -/
theorem exists_isConsistentPrimeTheory_of_notMem (hck : ckLogic P ≤ Λ)
    {S : Set (BimodalFormula P)} {φ : BimodalFormula P} (hφ : φ ∉ Λ.mpClosure S) :
    ∃ Γ : Set (BimodalFormula P), S ⊆ Γ ∧ Λ.IsConsistentPrimeTheory Γ ∧ φ ∉ Γ := by
  obtain ⟨Γ, hSΓ, hΓ, hφΓ⟩ := exists_isPrimeTheory_avoiding_of_notMem hck hφ
  refine ⟨Γ, hSΓ, ⟨hΓ, fun hbot ↦ ?_⟩, hφΓ⟩
  exact hφΓ (hΓ.mp hbot (hΓ.mem_of_mem_logic (efq_mem hck φ)))

/-- Empty-premise specialization: over `Λ ≥ ckLogic P`, every non-theorem `φ ∉ Λ` is avoided by
a consistent prime `Λ`-theory `Γ`. -/
theorem exists_isConsistentPrimeTheory_notMem (hck : ckLogic P ≤ Λ)
    {φ : BimodalFormula P} (hφ : φ ∉ Λ) :
    ∃ Γ : Set (BimodalFormula P), Λ.IsConsistentPrimeTheory Γ ∧ φ ∉ Γ := by
  have hφ' : φ ∉ Λ.mpClosure ∅ := by rwa [mpClosure_empty]
  obtain ⟨Γ, _, hΓ, hφΓ⟩ := exists_isConsistentPrimeTheory_of_notMem hck hφ'
  exact ⟨Γ, hΓ, hφΓ⟩

/-- Zorn extension lemma 2: over `Λ ≥ ckLogic P`, if `Ψ` is a prime `Λ`-theory and
`(Λ.mpClosure S)^□ ⊆ Ψ`, then `S` extends to a prime `Λ`-theory `Δ` with `Δ^□ ⊆ Ψ`. -/
theorem exists_isPrimeTheory_boxPreimage_sub (hck : ckLogic P ≤ Λ)
    {Ψ : Set (BimodalFormula P)} (hΨ : Λ.IsPrimeTheory Ψ) {S : Set (BimodalFormula P)}
    (hbox : BimodalFormula.boxPreimage (Λ.mpClosure S) ⊆ Ψ) :
    ∃ Δ : Set (BimodalFormula P), S ⊆ Δ ∧ Λ.IsPrimeTheory Δ ∧ BimodalFormula.boxPreimage Δ ⊆ Ψ := by
  let ℱ : Set (Set (BimodalFormula P)) :=
    {X | Λ.mpClosure S ⊆ X ∧ (∀ ⦃a b : BimodalFormula P⦄, a ∈ X → a.imp b ∈ X → b ∈ X) ∧
      BimodalFormula.boxPreimage X ⊆ Ψ}
  have hmem : Λ.mpClosure S ∈ ℱ :=
    ⟨Set.Subset.rfl, fun _ _ ha himp ↦ mp_mpClosure ha himp, hbox⟩
  obtain ⟨Δ, hSΔ, hmax⟩ := zorn_subset_nonempty ℱ (fun c hc hch ⟨X₀, hX₀⟩ ↦ by
    refine ⟨⋃₀ c, ⟨(hc hX₀).1.trans (Set.subset_sUnion_of_mem hX₀),
      sUnion_mp_closed hch fun X hX ↦ (hc hX).2.1, ?_⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩
    rintro γ ⟨X, hX, hγ⟩
    exact (hc hX).2.2 hγ) (Λ.mpClosure S) hmem
  have hΛΔ : (Λ : Set (BimodalFormula P)) ⊆ Δ := (subset_mpClosure_left Λ S).trans hSΔ
  have hmpΔ : ∀ ⦃a b : BimodalFormula P⦄, a ∈ Δ → a.imp b ∈ Δ → b ∈ Δ := hmax.1.2.1
  refine ⟨Δ, (subset_mpClosure_right Λ S).trans hSΔ, ⟨hΛΔ, hmpΔ, fun α β hor ↦ ?_⟩,
    hmax.1.2.2⟩
  by_contra hnot
  rw [not_or] at hnot
  have hex_not : ∀ ψ : BimodalFormula P, ψ ∉ Δ →
      ∃ γ : BimodalFormula P, γ.box ∈ Λ.mpClosure (insert ψ Δ) ∧ γ ∉ Ψ := by
    intro ψ hψ
    by_contra hall
    push Not at hall
    have hmemψ : Λ.mpClosure (insert ψ Δ) ∈ ℱ :=
      ⟨hSΔ.trans ((Set.subset_insert ψ Δ).trans (subset_mpClosure_right Λ _)),
        fun _ _ ha himp ↦ mp_mpClosure ha himp, hall⟩
    have hsub : Λ.mpClosure (insert ψ Δ) ⊆ Δ :=
      hmax.2 hmemψ ((Set.subset_insert ψ Δ).trans (subset_mpClosure_right Λ _))
    exact hψ (hsub (subset_mpClosure_right Λ _ (Set.mem_insert ψ Δ)))
  obtain ⟨γ₁, hγ₁box, hγ₁Ψ⟩ := hex_not α hnot.1
  obtain ⟨γ₂, hγ₂box, hγ₂Ψ⟩ := hex_not β hnot.2
  have hbox₁ : (γ₁.or γ₂).box ∈ Λ.mpClosure (insert α Δ) :=
    mp_mpClosure hγ₁box (subset_mpClosure_left Λ _ (box_imp_of_imp hck
      (mem_of_intTautologies hck (BimodalFormula.axD1_mem_intTautologies γ₁ γ₂))))
  have hbox₂ : (γ₁.or γ₂).box ∈ Λ.mpClosure (insert β Δ) :=
    mp_mpClosure hγ₂box (subset_mpClosure_left Λ _ (box_imp_of_imp hck
      (mem_of_intTautologies hck (BimodalFormula.axD2_mem_intTautologies γ₁ γ₂))))
  have hbox_mem : (γ₁.or γ₂).box ∈ Δ :=
    or_elim_of_mpClosure_mem hck hΛΔ hmpΔ hor hbox₁ hbox₂
  have horΨ : γ₁.or γ₂ ∈ Ψ := hmax.1.2.2 hbox_mem
  exact (hΨ.or_elim horΨ).elim hγ₁Ψ hγ₂Ψ

/-- If `Δ^□ ⊆ Ψ` and `⊥ ∉ Ψ`, then `⊥ ∉ Δ` automatically over `Λ ≥ ckLogic P`. -/
theorem IsPrimeTheory.notMem_bot_of_boxPreimage_sub (hck : ckLogic P ≤ Λ)
    {Δ Ψ : Set (BimodalFormula P)} (hΔ : Λ.IsPrimeTheory Δ)
    (hbox : BimodalFormula.boxPreimage Δ ⊆ Ψ) (hbot : BimodalFormula.bot ∉ Ψ) :
    BimodalFormula.bot ∉ Δ := fun hmem ↦
  hbot (hbox (hΔ.mp hmem (hΔ.mem_of_mem_logic (bot_imp_box_bot_mem hck))))

/-- Consistent version of Zorn extension lemma 2: if `Ψ` is a consistent prime `Λ`-theory and
`(Λ.mpClosure S)^□ ⊆ Ψ`, then `S` extends to a consistent prime `Λ`-theory `Δ` with `Δ^□ ⊆ Ψ`. -/
theorem exists_isConsistentPrimeTheory_boxPreimage_sub (hck : ckLogic P ≤ Λ)
    {Ψ : Set (BimodalFormula P)} (hΨ : Λ.IsConsistentPrimeTheory Ψ) {S : Set (BimodalFormula P)}
    (hbox : BimodalFormula.boxPreimage (Λ.mpClosure S) ⊆ Ψ) :
    ∃ Δ : Set (BimodalFormula P), S ⊆ Δ ∧ Λ.IsConsistentPrimeTheory Δ ∧
      BimodalFormula.boxPreimage Δ ⊆ Ψ := by
  obtain ⟨Δ, hSΔ, hΔ, hΔbox⟩ := exists_isPrimeTheory_boxPreimage_sub hck hΨ.toIsPrimeTheory hbox
  exact ⟨Δ, hSΔ, ⟨hΔ, hΔ.notMem_bot_of_boxPreimage_sub hck hΔbox hΨ.notMem_bot⟩, hΔbox⟩

/-- Zorn extension lemma 3: over `Λ ≥ ckLogic P` containing `dpSchema P`, if `Γ` is a prime
`Λ`-theory and `Λ.mpClosure S ⊆ Γ^◇`, then `S` extends to a prime `Λ`-theory `Δ` with `Δ ⊆ Γ^◇`. -/
theorem exists_isPrimeTheory_sub_diaPreimage (hck : ckLogic P ≤ Λ)
    (hdp : BimodalFormula.dpSchema P ⊆ (Λ : Set (BimodalFormula P)))
    {Γ : Set (BimodalFormula P)} (hΓ : Λ.IsPrimeTheory Γ) {S : Set (BimodalFormula P)}
    (hsub : Λ.mpClosure S ⊆ BimodalFormula.diaPreimage Γ) :
    ∃ Δ : Set (BimodalFormula P), S ⊆ Δ ∧ Λ.IsPrimeTheory Δ ∧
      Δ ⊆ BimodalFormula.diaPreimage Γ := by
  let ℱ : Set (Set (BimodalFormula P)) :=
    {X | Λ.mpClosure S ⊆ X ∧ (∀ ⦃a b : BimodalFormula P⦄, a ∈ X → a.imp b ∈ X → b ∈ X) ∧
      X ⊆ BimodalFormula.diaPreimage Γ}
  have hmem : Λ.mpClosure S ∈ ℱ :=
    ⟨Set.Subset.rfl, fun _ _ ha himp ↦ mp_mpClosure ha himp, hsub⟩
  obtain ⟨Δ, hSΔ, hmax⟩ := zorn_subset_nonempty ℱ (fun c hc hch ⟨X₀, hX₀⟩ ↦ by
    refine ⟨⋃₀ c, ⟨(hc hX₀).1.trans (Set.subset_sUnion_of_mem hX₀),
      sUnion_mp_closed hch fun X hX ↦ (hc hX).2.1, ?_⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩
    rintro γ ⟨X, hX, hγ⟩
    exact (hc hX).2.2 hγ) (Λ.mpClosure S) hmem
  have hΛΔ : (Λ : Set (BimodalFormula P)) ⊆ Δ := (subset_mpClosure_left Λ S).trans hSΔ
  have hmpΔ : ∀ ⦃a b : BimodalFormula P⦄, a ∈ Δ → a.imp b ∈ Δ → b ∈ Δ := hmax.1.2.1
  refine ⟨Δ, (subset_mpClosure_right Λ S).trans hSΔ, ⟨hΛΔ, hmpΔ, fun α β hor ↦ ?_⟩,
    hmax.1.2.2⟩
  by_contra hnot
  rw [not_or] at hnot
  have hex_not : ∀ ψ : BimodalFormula P, ψ ∉ Δ →
      ∃ γ ∈ Λ.mpClosure (insert ψ Δ), γ.dia ∉ Γ := by
    intro ψ hψ
    by_contra hall
    push Not at hall
    have hmemψ : Λ.mpClosure (insert ψ Δ) ∈ ℱ :=
      ⟨hSΔ.trans ((Set.subset_insert ψ Δ).trans (subset_mpClosure_right Λ _)),
        fun _ _ ha himp ↦ mp_mpClosure ha himp, fun γ hγ ↦ hall γ hγ⟩
    have hsub' : Λ.mpClosure (insert ψ Δ) ⊆ Δ :=
      hmax.2 hmemψ ((Set.subset_insert ψ Δ).trans (subset_mpClosure_right Λ _))
    exact hψ (hsub' (subset_mpClosure_right Λ _ (Set.mem_insert ψ Δ)))
  obtain ⟨γ₁, hγ₁, hγ₁Γ⟩ := hex_not α hnot.1
  obtain ⟨γ₂, hγ₂, hγ₂Γ⟩ := hex_not β hnot.2
  have hor₁ : γ₁.or γ₂ ∈ Λ.mpClosure (insert α Δ) :=
    mp_mpClosure hγ₁ (subset_mpClosure_left Λ _ (mem_of_intTautologies hck
      (BimodalFormula.axD1_mem_intTautologies γ₁ γ₂)))
  have hor₂ : γ₁.or γ₂ ∈ Λ.mpClosure (insert β Δ) :=
    mp_mpClosure hγ₂ (subset_mpClosure_left Λ _ (mem_of_intTautologies hck
      (BimodalFormula.axD2_mem_intTautologies γ₁ γ₂)))
  have hdia : (γ₁.or γ₂).dia ∈ Γ :=
    hmax.1.2.2 (or_elim_of_mpClosure_mem hck hΛΔ hmpΔ hor hor₁ hor₂)
  have hdp_mem : (γ₁.or γ₂).dia.imp (γ₁.dia.or γ₂.dia) ∈ Γ := by
    rw [← BimodalFormula.dpAx_def]
    exact hΓ.mem_of_mem_logic (hdp (BimodalFormula.dpAx_mem_dpSchema γ₁ γ₂))
  exact (hΓ.or_elim (hΓ.mp hdia hdp_mem)).elim hγ₁Γ hγ₂Γ

/-- If `nAx ∈ Λ`, `Γ` is a prime `Λ`-theory with `⊥ ∉ Γ`, and `Δ ⊆ Γ^◇`, then `⊥ ∉ Δ`. -/
theorem notMem_bot_of_sub_diaPreimage (hn : BimodalFormula.nAx ∈ Λ)
    {Δ Γ : Set (BimodalFormula P)} (hΓ : Λ.IsPrimeTheory Γ)
    (hsub : Δ ⊆ BimodalFormula.diaPreimage Γ) (hbot : BimodalFormula.bot ∉ Γ) :
    BimodalFormula.bot ∉ Δ := by
  intro hmem
  have hdia : BimodalFormula.bot.dia ∈ Γ := hsub hmem
  have hn_mem : BimodalFormula.bot.dia.imp BimodalFormula.bot ∈ Γ := by
    rw [← BimodalFormula.neg_def, ← BimodalFormula.nAx_def]
    exact hΓ.mem_of_mem_logic hn
  exact hbot (hΓ.mp hdia hn_mem)

/-- Consistent version of Zorn extension lemma 3: when `nAx ∈ Λ` and `Γ` is a consistent prime
`Λ`-theory with `Λ.mpClosure S ⊆ Γ^◇`, `S` extends to a consistent prime `Λ`-theory `Δ ⊆ Γ^◇`. -/
theorem exists_isConsistentPrimeTheory_sub_diaPreimage (hck : ckLogic P ≤ Λ)
    (hdp : BimodalFormula.dpSchema P ⊆ (Λ : Set (BimodalFormula P)))
    (hn : BimodalFormula.nAx ∈ Λ) {Γ : Set (BimodalFormula P)} (hΓ : Λ.IsConsistentPrimeTheory Γ)
    {S : Set (BimodalFormula P)} (hsub : Λ.mpClosure S ⊆ BimodalFormula.diaPreimage Γ) :
    ∃ Δ : Set (BimodalFormula P), S ⊆ Δ ∧ Λ.IsConsistentPrimeTheory Δ ∧
      Δ ⊆ BimodalFormula.diaPreimage Γ := by
  obtain ⟨Δ, hSΔ, hΔ, hΔdia⟩ :=
    exists_isPrimeTheory_sub_diaPreimage hck hdp hΓ.toIsPrimeTheory hsub
  exact ⟨Δ, hSΔ, ⟨hΔ, notMem_bot_of_sub_diaPreimage hn hΓ.toIsPrimeTheory hΔdia hΓ.notMem_bot⟩,
    hΔdia⟩

/-- If `Γ` is a prime `Λ`-theory over `Λ ≥ ckLogic P` and `ψ.box ∉ Γ`, then
`ψ ∉ Λ.mpClosure (Γ^□)`. -/
theorem IsPrimeTheory.notMem_mpClosure_boxPreimage (hck : ckLogic P ≤ Λ)
    {Γ : Set (BimodalFormula P)} (hΓ : Λ.IsPrimeTheory Γ) {ψ : BimodalFormula P}
    (hψ : ψ.box ∉ Γ) : ψ ∉ Λ.mpClosure (BimodalFormula.boxPreimage Γ) := by
  intro hmem
  obtain ⟨l, hl, himp⟩ := (mem_mpClosure_iff_exists_conjList hck).mp hmem
  have hbox_imp : (BimodalFormula.conjList (l.map BimodalFormula.box)).imp ψ.box ∈ Λ :=
    box_conjList_imp hck himp
  have hconj : BimodalFormula.conjList (l.map BimodalFormula.box) ∈ Γ := by
    refine hΓ.conjList_mem hck fun θ hθ ↦ ?_
    rcases List.mem_map.mp hθ with ⟨χ, hχ, rfl⟩
    exact (BimodalFormula.mem_boxPreimage_iff).mp (hl χ hχ)
  exact hψ (hΓ.mp hconj (hΓ.mem_of_mem_logic hbox_imp))

/-- If `Γ` is a prime `Λ`-theory over `Λ ≥ ckLogic P` and `◇ψ ∈ Γ`, then
`Λ.mpClosure (insert ψ (Γ^□)) ⊆ Γ^◇`. -/
theorem IsPrimeTheory.mpClosure_insert_boxPreimage_sub_diaPreimage (hck : ckLogic P ≤ Λ)
    {Γ : Set (BimodalFormula P)} (hΓ : Λ.IsPrimeTheory Γ) {ψ : BimodalFormula P}
    (hψ : ψ.dia ∈ Γ) :
    Λ.mpClosure (insert ψ (BimodalFormula.boxPreimage Γ)) ⊆ BimodalFormula.diaPreimage Γ := by
  intro θ hθ
  have himp_cl : ψ.imp θ ∈ Λ.mpClosure (BimodalFormula.boxPreimage Γ) :=
    (mem_mpClosure_insert_iff hck).mp hθ
  obtain ⟨l, hl, himp⟩ := (mem_mpClosure_iff_exists_conjList hck).mp himp_cl
  have hbox_imp : (BimodalFormula.conjList (l.map BimodalFormula.box)).imp (ψ.imp θ).box ∈ Λ :=
    box_conjList_imp hck himp
  have hconj : BimodalFormula.conjList (l.map BimodalFormula.box) ∈ Γ := by
    refine hΓ.conjList_mem hck fun χ hχ ↦ ?_
    rcases List.mem_map.mp hχ with ⟨α, hα, rfl⟩
    exact (BimodalFormula.mem_boxPreimage_iff).mp (hl α hα)
  have hbox : (ψ.imp θ).box ∈ Γ := hΓ.mp hconj (hΓ.mem_of_mem_logic hbox_imp)
  have hkdia : ψ.dia.imp θ.dia ∈ Γ := by
    have hk := hΓ.mem_of_mem_logic (kDia_mem hck ψ θ)
    rw [BimodalFormula.kDiaAx_def] at hk
    exact hΓ.mp hbox hk
  exact hΓ.mp hψ hkdia

end ZornExtensions
end ModalLogic

/-! ### Canonical Model and Completeness for `CK` -/

section CKCompleteness
variable {P : Type u}

/-- Worlds of the canonical `CK`-model over `P`: pairs `(Γ, o)` where `Γ` is a prime `CK`-theory
and `o = some θ` forbids `◇θ ∈ Γ` (allowing fallible worlds `⊥ ∈ Γ` when `o = none`). -/
def CKCanonicalWorld (P : Type u) : Type u :=
  { p : Set (BimodalFormula P) × Option (BimodalFormula P) //
    (ModalLogic.ckLogic P).IsPrimeTheory p.1 ∧ ∀ θ : BimodalFormula P, p.2 = some θ → θ.dia ∉ p.1 }

/-- Canonical `CK`-model over `P : Type u` (`fallible := {w | ⊥ ∈ w.1.1}`, `le := (⊆)`,
`rel w v := w.1.1^□ ⊆ v.1.1 ∧ ∀ θ, w.1.2 = some θ → θ ∉ v.1.1`, `val p := {w | var p ∈ w.1.1}`). -/
def ckCanonicalModel (P : Type u) : CKModel P (CKCanonicalWorld P) where
  fallible := {w | BimodalFormula.bot ∈ w.1.1}
  le w v := w.1.1 ⊆ v.1.1
  rel w v := BimodalFormula.boxPreimage w.1.1 ⊆ v.1.1 ∧ ∀ θ, w.1.2 = some θ → θ ∉ v.1.1
  le_refl _ := Set.Subset.rfl
  le_trans hwv hvu := hwv.trans hvu
  fallible_le hw hwv := hwv hw
  fallible_rel {w _} hw hrel :=
    hrel.1 (w.2.1.mp hw (w.2.1.mem_of_mem_logic (ModalLogic.bot_imp_box_bot_mem le_rfl)))
  val p := {w | BimodalFormula.var p ∈ w.1.1}
  val_mono hwv hw := hwv hw
  fallible_sub_val p w hw :=
    w.2.1.mp hw (w.2.1.mem_of_mem_logic (ModalLogic.efq_mem le_rfl (.var p)))

@[simp, grind =] lemma ckCanonicalModel_fallible (w : CKCanonicalWorld P) :
    w ∈ (ckCanonicalModel P).fallible ↔ BimodalFormula.bot ∈ w.1.1 := Iff.rfl

@[simp, grind =] lemma ckCanonicalModel_le (w v : CKCanonicalWorld P) :
    (ckCanonicalModel P).le w v ↔ w.1.1 ⊆ v.1.1 := Iff.rfl

@[simp, grind =] lemma ckCanonicalModel_rel (w v : CKCanonicalWorld P) :
    (ckCanonicalModel P).rel w v ↔
      BimodalFormula.boxPreimage w.1.1 ⊆ v.1.1 ∧ ∀ θ, w.1.2 = some θ → θ ∉ v.1.1 := Iff.rfl

@[simp, grind =] lemma ckCanonicalModel_val (p : P) (w : CKCanonicalWorld P) :
    w ∈ (ckCanonicalModel P).val p ↔ BimodalFormula.var p ∈ w.1.1 := Iff.rfl

/-- Truth lemma for the `CK` canonical model:
`(ckCanonicalModel P).Satisfies w φ ↔ φ ∈ w.1.1`. -/
theorem ckCanonicalModel_satisfies_iff (φ : BimodalFormula P) (w : CKCanonicalWorld P) :
    (ckCanonicalModel P).Satisfies w φ ↔ φ ∈ w.1.1 := by
  induction φ generalizing w with
  | var p => simp
  | bot => simp
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [CKModel.satisfies_and, ih₁, ih₂]
    exact (w.2.1.and_mem_iff le_rfl).symm
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [CKModel.satisfies_or, ih₁, ih₂]
    exact (w.2.1.or_mem_iff le_rfl).symm
  | imp φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun hsat ↦ ?_, fun himp v hwv hv ↦ ?_⟩
    · by_contra hnot
      have hnot_cl : φ₂ ∉ (ModalLogic.ckLogic P).mpClosure (insert φ₁ w.1.1) := by
        intro hmem
        have himp' := (ModalLogic.mem_mpClosure_insert_iff le_rfl).mp hmem
        rw [w.2.1.mpClosure_eq] at himp'
        exact hnot himp'
      obtain ⟨Δ, hsub, hΔ, hφ₂Δ⟩ :=
        ModalLogic.exists_isPrimeTheory_avoiding_of_notMem le_rfl hnot_cl
      let v : CKCanonicalWorld P := ⟨(Δ, none), hΔ, fun _ h ↦ by cases h⟩
      have hv_sat : (ckCanonicalModel P).Satisfies v φ₁ :=
        (ih₁ v).mpr (hsub (Set.mem_insert φ₁ w.1.1))
      have hv_le : (ckCanonicalModel P).le w v :=
        (ckCanonicalModel_le w v).mpr ((Set.subset_insert φ₁ w.1.1).trans hsub)
      exact hφ₂Δ ((ih₂ v).mp ((CKModel.satisfies_imp _ _ _ _).mp hsat v hv_le hv_sat))
    · exact (ih₂ v).mpr (v.2.1.mp ((ih₁ v).mp hv) ((ckCanonicalModel_le w v).mp hwv himp))
  | box ψ ih =>
    refine ⟨fun hsat ↦ ?_, fun hbox v u hwv hvu ↦ ?_⟩
    · by_contra hnot
      have hnot_cl : ψ ∉ (ModalLogic.ckLogic P).mpClosure (BimodalFormula.boxPreimage w.1.1) :=
        w.2.1.notMem_mpClosure_boxPreimage le_rfl hnot
      obtain ⟨Δ, hsub, hΔ, hψΔ⟩ :=
        ModalLogic.exists_isPrimeTheory_avoiding_of_notMem le_rfl hnot_cl
      let v : CKCanonicalWorld P := ⟨(w.1.1, none), w.2.1, fun _ h ↦ by cases h⟩
      let u : CKCanonicalWorld P := ⟨(Δ, none), hΔ, fun _ h ↦ by cases h⟩
      have hwv : (ckCanonicalModel P).le w v := (ckCanonicalModel_le w v).mpr Set.Subset.rfl
      have hvu : (ckCanonicalModel P).rel v u :=
        (ckCanonicalModel_rel v u).mpr ⟨hsub, fun _ h ↦ by cases h⟩
      exact hψΔ ((ih u).mp ((CKModel.satisfies_box _ _ _).mp hsat v u hwv hvu))
    · exact (ih u).mpr (((ckCanonicalModel_rel v u).mp hvu).1
        ((BimodalFormula.mem_boxPreimage_iff).mpr ((ckCanonicalModel_le w v).mp hwv hbox)))
  | dia ψ ih =>
    refine ⟨fun hsat ↦ ?_, fun hdia v hwv ↦ ?_⟩
    · by_contra hnot
      let w' : CKCanonicalWorld P :=
        ⟨(w.1.1, some ψ), w.2.1, fun θ h ↦ by cases h; exact hnot⟩
      have hw_le : (ckCanonicalModel P).le w w' := (ckCanonicalModel_le w w').mpr Set.Subset.rfl
      rcases (CKModel.satisfies_dia _ _ _).mp hsat w' hw_le with hfall | ⟨u, hrel, hu⟩
      · have hbot : BimodalFormula.bot ∈ w.1.1 := (ckCanonicalModel_fallible w').mp hfall
        exact hnot (w.2.1.mp hbot (w.2.1.mem_of_mem_logic (ModalLogic.efq_mem le_rfl ψ.dia)))
      · exact ((ckCanonicalModel_rel w' u).mp hrel).2 ψ rfl ((ih u).mp hu)
    · have hdia_v : ψ.dia ∈ v.1.1 := (ckCanonicalModel_le w v).mp hwv hdia
      cases hv2 : v.1.2 with
      | none =>
        let u : CKCanonicalWorld P :=
          ⟨(Set.univ, none), ModalLogic.IsPrimeTheory.univ (ModalLogic.ckLogic P),
            fun _ h ↦ by cases h⟩
        refine Or.inr ⟨u, (ckCanonicalModel_rel v u).mpr ⟨Set.subset_univ _, fun θ h ↦ by
          rw [hv2] at h; cases h⟩, (ih u).mpr trivial⟩
      | some θ =>
        have hθ_not : θ.dia ∉ v.1.1 := v.2.2 θ hv2
        have hsub_dia := v.2.1.mpClosure_insert_boxPreimage_sub_diaPreimage le_rfl hdia_v
        have hnot_cl : θ ∉ (ModalLogic.ckLogic P).mpClosure
            (insert ψ (BimodalFormula.boxPreimage v.1.1)) :=
          fun hmem ↦ hθ_not (hsub_dia hmem)
        obtain ⟨Δ, hsub, hΔ, hθΔ⟩ :=
          ModalLogic.exists_isPrimeTheory_avoiding_of_notMem le_rfl hnot_cl
        let u : CKCanonicalWorld P := ⟨(Δ, none), hΔ, fun _ h ↦ by cases h⟩
        refine Or.inr ⟨u, (ckCanonicalModel_rel v u).mpr
          ⟨(Set.subset_insert ψ _).trans hsub, fun θ' hθ' ↦ ?_⟩,
          (ih u).mpr (hsub (Set.mem_insert ψ _))⟩
        rw [hv2] at hθ'
        cases hθ'
        exact hθΔ

/-- Completeness of `CK` with respect to `CK`-models: every `CK`-valid formula is provable in
`ckLogic P`. -/
theorem BimodalFormula.CKValid.mem_ckLogic {φ : BimodalFormula P} (h : CKValid φ) :
    φ ∈ ModalLogic.ckLogic P := by
  by_contra hnot
  obtain ⟨Γ, hΓ, hφΓ⟩ := ModalLogic.exists_isConsistentPrimeTheory_notMem le_rfl hnot
  let w : CKCanonicalWorld P := ⟨(Γ, none), hΓ.toIsPrimeTheory, fun _ hw ↦ by cases hw⟩
  exact hφΓ
    ((ckCanonicalModel_satisfies_iff φ w).mp (h (CKCanonicalWorld P) (ckCanonicalModel P) w))

end CKCompleteness

/-! ### Canonical Model and Completeness for `IK` and `IKB` -/

namespace ModalLogic
section FischerServiHelper
variable {P : Type u} {Λ : ModalLogic P}

/-- $n$-fold Fischer Servi distribution lemma over `Λ ≥ ikLogic P`: from
`((◇l₀ ∧ ⋯ ∧ ◇lₙ₋₁) ∧ γ) → □θ ∈ Λ`, deduce `γ → □(l₀ → ⋯ → lₙ₋₁ → θ) ∈ Λ`. -/
theorem fs_conjList_dia_box (hik : ikLogic P ≤ Λ) {l : List (BimodalFormula P)}
    {γ θ : BimodalFormula P}
    (h : ((BimodalFormula.conjList (l.map BimodalFormula.dia)).and γ).imp θ.box ∈ Λ) :
    γ.imp (l.foldr (fun ψ acc ↦ ψ.imp acc) θ).box ∈ Λ := by
  have hck : ckLogic P ≤ Λ := ckLogic_le_ikLogic.trans hik
  induction l generalizing γ with
  | nil =>
    simp only [List.map_nil, BimodalFormula.conjList_nil, List.foldr_nil] at h ⊢
    exact Λ.mp (top_mem hck) ((and_imp_mem_iff hck).mp h)
  | cons a rest ih =>
    simp only [List.foldr_cons]
    have hperm :
        ((BimodalFormula.conjList (rest.map BimodalFormula.dia)).and (a.dia.and γ)).imp
          ((a.dia.and (BimodalFormula.conjList (rest.map BimodalFormula.dia))).and γ) ∈ Λ := by
      have hc1 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp φ ∈ Λ :=
        fun φ ψ ↦ mem_of_intTautologies hck (BimodalFormula.axC1_mem_intTautologies φ ψ)
      have hc2 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp ψ ∈ Λ :=
        fun φ ψ ↦ mem_of_intTautologies hck (BimodalFormula.axC2_mem_intTautologies φ ψ)
      refine (imp_and_mem_iff hck).mpr ⟨(imp_and_mem_iff hck).mpr
        ⟨imp_trans_mem hck (hc2 _ _) (hc1 _ _), hc1 _ _⟩,
        imp_trans_mem hck (hc2 _ _) (hc2 _ _)⟩
    have hih := ih (imp_trans_mem hck hperm h)
    have hswap := imp_swap_mem hck ((and_imp_mem_iff hck).mp hih)
    have hfs := hik (fsAx_mem_ikLogic a (rest.foldr (fun ψ acc ↦ ψ.imp acc) θ))
    rw [BimodalFormula.fsAx_def] at hfs
    exact imp_trans_mem hck hswap hfs

end FischerServiHelper
end ModalLogic

section IKCompleteness
variable {P : Type u}

/-- Worlds of the canonical `IK`/`IKB`-model over `Λ : ModalLogic P`: consistent prime
`Λ`-theories. -/
def IKCanonicalWorld (Λ : ModalLogic P) : Type u :=
  { Γ : Set (BimodalFormula P) // Λ.IsConsistentPrimeTheory Γ }

/-- Canonical `IK`-model `M_c` over `Λ : ModalLogic P` (`fallible := ∅`, `le := (⊆)`,
`rel w v := w.1^□ ⊆ v.1 ∧ v.1 ⊆ w.1^◇`, `val p := {w | var p ∈ w.1}`). -/
def ikCanonicalModel (Λ : ModalLogic P) : CKModel P (IKCanonicalWorld Λ) where
  fallible := ∅
  le w v := w.1 ⊆ v.1
  rel w v := BimodalFormula.boxPreimage w.1 ⊆ v.1 ∧ v.1 ⊆ BimodalFormula.diaPreimage w.1
  le_refl _ := Set.Subset.rfl
  le_trans hwv hvu := hwv.trans hvu
  fallible_le h _ := h.elim
  fallible_rel h _ := h.elim
  val p := {w | BimodalFormula.var p ∈ w.1}
  val_mono hwv hw := hwv hw
  fallible_sub_val _ _ h := h.elim

@[simp, grind =] lemma ikCanonicalModel_fallible (Λ : ModalLogic P) :
    (ikCanonicalModel Λ).fallible = ∅ := rfl

@[simp, grind =] lemma ikCanonicalModel_le {Λ : ModalLogic P} (w v : IKCanonicalWorld Λ) :
    (ikCanonicalModel Λ).le w v ↔ w.1 ⊆ v.1 := Iff.rfl

@[simp, grind =] lemma ikCanonicalModel_rel {Λ : ModalLogic P} (w v : IKCanonicalWorld Λ) :
    (ikCanonicalModel Λ).rel w v ↔
      BimodalFormula.boxPreimage w.1 ⊆ v.1 ∧ v.1 ⊆ BimodalFormula.diaPreimage w.1 := Iff.rfl

@[simp, grind =] lemma ikCanonicalModel_val {Λ : ModalLogic P} (p : P) (w : IKCanonicalWorld Λ) :
    w ∈ (ikCanonicalModel Λ).val p ↔ BimodalFormula.var p ∈ w.1 := Iff.rfl

private lemma ik_dpSchema_sub {Λ : ModalLogic P} (hik : ModalLogic.ikLogic P ≤ Λ) :
    BimodalFormula.dpSchema P ⊆ (Λ : Set (BimodalFormula P)) := by
  rintro _ ⟨φ, ψ, rfl⟩
  exact hik (ModalLogic.dpAx_mem_ikLogic φ ψ)

private lemma boxPreimage_mpClosure_union_dia_sub {Λ : ModalLogic P}
    (hik : ModalLogic.ikLogic P ≤ Λ) {w v : Set (BimodalFormula P)}
    (hw : Λ.IsPrimeTheory w) (hv : Λ.IsPrimeTheory v)
    (hsub : BimodalFormula.boxPreimage w ⊆ v) :
    BimodalFormula.boxPreimage (Λ.mpClosure (w ∪ (BimodalFormula.dia '' v))) ⊆ v := by
  have hck : ModalLogic.ckLogic P ≤ Λ := ModalLogic.ckLogic_le_ikLogic.trans hik
  intro θ hθ
  obtain ⟨l, hl, himp⟩ := (ModalLogic.mem_mpClosure_iff_exists_conjList hck).mp hθ
  have hsplit : ∀ l : List (BimodalFormula P),
      (∀ χ ∈ l, χ ∈ w ∪ (BimodalFormula.dia '' v)) →
        ∃ (γ : BimodalFormula P) (m : List (BimodalFormula P)),
          γ ∈ w ∧ (∀ ψ ∈ m, ψ ∈ v) ∧
            ((BimodalFormula.conjList (m.map BimodalFormula.dia)).and γ).imp
              (BimodalFormula.conjList l) ∈ Λ := by
    intro xs hxs
    induction xs with
    | nil =>
      refine ⟨BimodalFormula.top, [], hw.mem_of_mem_logic (ModalLogic.top_mem hck),
        fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩
      simpa only [List.map_nil, BimodalFormula.conjList_nil] using
        ModalLogic.mem_of_intTautologies hck
          (BimodalFormula.axC2_mem_intTautologies BimodalFormula.top BimodalFormula.top)
    | cons a rest ih =>
      obtain ⟨γ, m, hγ, hm, himp_rest⟩ :=
        ih fun χ hχ ↦ hxs χ (List.mem_cons_of_mem a hχ)
      have hc1 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp φ ∈ Λ :=
        fun φ ψ ↦ ModalLogic.mem_of_intTautologies hck
          (BimodalFormula.axC1_mem_intTautologies φ ψ)
      have hc2 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp ψ ∈ Λ :=
        fun φ ψ ↦ ModalLogic.mem_of_intTautologies hck
          (BimodalFormula.axC2_mem_intTautologies φ ψ)
      rcases hxs a List.mem_cons_self with ha_w | ⟨ψ, hψ_v, rfl⟩
      · refine ⟨a.and γ, m, (hw.and_mem_iff hck).mpr ⟨ha_w, hγ⟩, hm, ?_⟩
        refine (ModalLogic.imp_and_mem_iff hck).mpr
          ⟨ModalLogic.imp_trans_mem hck (hc2 _ _) (hc1 _ _),
            ModalLogic.imp_trans_mem hck ?_ himp_rest⟩
        exact (ModalLogic.imp_and_mem_iff hck).mpr
          ⟨hc1 _ _, ModalLogic.imp_trans_mem hck (hc2 _ _) (hc2 _ _)⟩
      · refine ⟨γ, ψ :: m, hγ, fun x hx ↦
          (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hψ_v) (hm x), ?_⟩
        simp only [List.map_cons, BimodalFormula.conjList_cons]
        refine (ModalLogic.imp_and_mem_iff hck).mpr
          ⟨ModalLogic.imp_trans_mem hck (hc1 _ _) (hc1 _ _),
            ModalLogic.imp_trans_mem hck ?_ himp_rest⟩
        exact (ModalLogic.imp_and_mem_iff hck).mpr
          ⟨ModalLogic.imp_trans_mem hck (hc1 _ _) (hc2 _ _), hc2 _ _⟩
  obtain ⟨γ, m, hγ, hm, himp_l⟩ := hsplit l hl
  have hfs := ModalLogic.fs_conjList_dia_box hik (ModalLogic.imp_trans_mem hck himp_l himp)
  have hbox_w : (m.foldr (fun ψ acc ↦ ψ.imp acc) θ).box ∈ w :=
    hw.mp hγ (hw.mem_of_mem_logic hfs)
  exact hv.mem_of_foldr_imp_mem hm (hsub hbox_w)

/-- Over any `Λ ≥ ikLogic P`, `ikCanonicalModel Λ` is an `IK`-model (`fallible = ∅`, forward
confluent, and backward confluent). -/
theorem isIKModel_ikCanonicalModel {Λ : ModalLogic P} (hik : ModalLogic.ikLogic P ≤ Λ) :
    (ikCanonicalModel Λ).IsIKModel := by
  have hck : ModalLogic.ckLogic P ≤ Λ := ModalLogic.ckLogic_le_ikLogic.trans hik
  rw [CKModel.isIKModel_iff, CKFrame.isForwardConfluent_iff, CKFrame.isBackwardConfluent_iff]
  refine ⟨ikCanonicalModel_fallible Λ, fun w v w' hrel hwle ↦ ?_, fun w v v' hrel hvle ↦ ?_⟩
  · have hbox : BimodalFormula.boxPreimage w.1 ⊆ v.1 := ((ikCanonicalModel_rel w v).mp hrel).1
    have hdia : v.1 ⊆ BimodalFormula.diaPreimage w.1 := ((ikCanonicalModel_rel w v).mp hrel).2
    have hww' : w.1 ⊆ w'.1 := (ikCanonicalModel_le w w').mp hwle
    have hsub_cl : Λ.mpClosure (v.1 ∪ BimodalFormula.boxPreimage w'.1) ⊆
        BimodalFormula.diaPreimage w'.1 := by
      intro θ hθ
      obtain ⟨l, hl, himp⟩ := (ModalLogic.mem_mpClosure_iff_exists_conjList hck).mp hθ
      classical
      let l₁ := l.filter (fun χ ↦ χ ∈ v.1)
      let l₂ := l.filter (fun χ ↦ χ ∉ v.1)
      let α := BimodalFormula.conjList l₁
      let β := BimodalFormula.conjList l₂
      have hc1 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp φ ∈ Λ :=
        fun φ ψ ↦ ModalLogic.mem_of_intTautologies hck
          (BimodalFormula.axC1_mem_intTautologies φ ψ)
      have hc2 : ∀ φ ψ : BimodalFormula P, (φ.and ψ).imp ψ ∈ Λ :=
        fun φ ψ ↦ ModalLogic.mem_of_intTautologies hck
          (BimodalFormula.axC2_mem_intTautologies φ ψ)
      have hαβ : (α.and β).imp (BimodalFormula.conjList l) ∈ Λ := by
        refine (ModalLogic.imp_conjList_iff hck).mpr fun χ hχ ↦ ?_
        by_cases hχv : χ ∈ v.1
        · exact ModalLogic.imp_trans_mem hck (hc1 α β)
            (ModalLogic.conjList_imp_of_mem hck (List.mem_filter.mpr ⟨hχ, decide_eq_true hχv⟩))
        · exact ModalLogic.imp_trans_mem hck (hc2 α β)
            (ModalLogic.conjList_imp_of_mem hck (List.mem_filter.mpr ⟨hχ, decide_eq_true hχv⟩))
      have hβα : β.imp (α.imp θ) ∈ Λ :=
        ModalLogic.imp_swap_mem hck
          ((ModalLogic.and_imp_mem_iff hck).mp (ModalLogic.imp_trans_mem hck hαβ himp))
      have hbox_imp :
          (BimodalFormula.conjList (l₂.map BimodalFormula.box)).imp (α.imp θ).box ∈ Λ :=
        ModalLogic.box_conjList_imp hck hβα
      have hl₁ : ∀ χ ∈ l₁, χ ∈ v.1 := fun χ hχ ↦ by simpa [l₁] using (List.mem_filter.mp hχ).2
      have hl₂ : ∀ χ ∈ l₂, χ ∈ BimodalFormula.boxPreimage w'.1 := by
        intro χ hχ
        have hpair := List.mem_filter.mp hχ
        have hnotv : χ ∉ v.1 := by simpa using hpair.2
        exact (hl χ hpair.1).elim (fun hv' ↦ False.elim (hnotv hv')) id
      have hα_dia : α.dia ∈ w'.1 :=
        hww' (hdia (v.2.toIsPrimeTheory.conjList_mem hck hl₁))
      have hconj_l₂ : BimodalFormula.conjList (l₂.map BimodalFormula.box) ∈ w'.1 := by
        refine w'.2.toIsPrimeTheory.conjList_mem hck fun χ hχ ↦ ?_
        rcases List.mem_map.mp hχ with ⟨ψ, hψ, rfl⟩
        exact (BimodalFormula.mem_boxPreimage_iff).mp (hl₂ ψ hψ)
      have hbox_w' : (α.imp θ).box ∈ w'.1 :=
        w'.2.toIsPrimeTheory.mp hconj_l₂ (w'.2.toIsPrimeTheory.mem_of_mem_logic hbox_imp)
      have hkdia : α.dia.imp θ.dia ∈ w'.1 := by
        have hk := w'.2.toIsPrimeTheory.mem_of_mem_logic (ModalLogic.kDia_mem hck α θ)
        rw [BimodalFormula.kDiaAx_def] at hk
        exact w'.2.toIsPrimeTheory.mp hbox_w' hk
      exact w'.2.toIsPrimeTheory.mp hα_dia hkdia
    obtain ⟨Δ, hSΔ, hΔ, hΔdia⟩ := ModalLogic.exists_isConsistentPrimeTheory_sub_diaPreimage
      hck (ik_dpSchema_sub hik) (hik ModalLogic.nAx_mem_ikLogic) w'.2 hsub_cl
    refine ⟨⟨Δ, hΔ⟩, (ikCanonicalModel_le v ⟨Δ, hΔ⟩).mpr (Set.subset_union_left.trans hSΔ),
      (ikCanonicalModel_rel w' ⟨Δ, hΔ⟩).mpr ⟨Set.subset_union_right.trans hSΔ, hΔdia⟩⟩
  · have hbox : BimodalFormula.boxPreimage w.1 ⊆ v'.1 :=
      (((ikCanonicalModel_rel w v).mp hrel).1).trans ((ikCanonicalModel_le v v').mp hvle)
    have hsub_cl := boxPreimage_mpClosure_union_dia_sub hik w.2.toIsPrimeTheory
      v'.2.toIsPrimeTheory hbox
    obtain ⟨Δ, hSΔ, hΔ, hΔbox⟩ :=
      ModalLogic.exists_isConsistentPrimeTheory_boxPreimage_sub hck v'.2 hsub_cl
    refine ⟨⟨Δ, hΔ⟩, (ikCanonicalModel_le w ⟨Δ, hΔ⟩).mpr (Set.subset_union_left.trans hSΔ),
      (ikCanonicalModel_rel ⟨Δ, hΔ⟩ v').mpr ⟨hΔbox, fun ψ hψ ↦ ?_⟩⟩
    exact hSΔ (Set.mem_union_right _ ⟨ψ, hψ, rfl⟩)

/-- Truth lemma for the `IK` canonical model over `Λ ≥ ikLogic P`:
`(ikCanonicalModel Λ).Satisfies w φ ↔ φ ∈ w.1`. -/
theorem ikCanonicalModel_satisfies_iff {Λ : ModalLogic P} (hik : ModalLogic.ikLogic P ≤ Λ)
    (φ : BimodalFormula P) (w : IKCanonicalWorld Λ) :
    (ikCanonicalModel Λ).Satisfies w φ ↔ φ ∈ w.1 := by
  have hck : ModalLogic.ckLogic P ≤ Λ := ModalLogic.ckLogic_le_ikLogic.trans hik
  induction φ generalizing w with
  | var p => simp
  | bot =>
    simp only [CKModel.satisfies_bot, ikCanonicalModel_fallible, Set.mem_empty_iff_false,
      false_iff]
    exact w.2.notMem_bot
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [CKModel.satisfies_and, ih₁, ih₂]
    exact (w.2.toIsPrimeTheory.and_mem_iff hck).symm
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [CKModel.satisfies_or, ih₁, ih₂]
    exact (w.2.toIsPrimeTheory.or_mem_iff hck).symm
  | imp φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun hsat ↦ ?_, fun himp v hwv hv ↦ ?_⟩
    · by_contra hnot
      have hnot_cl : φ₂ ∉ Λ.mpClosure (insert φ₁ w.1) := by
        intro hmem
        have himp' := (ModalLogic.mem_mpClosure_insert_iff hck).mp hmem
        rw [w.2.toIsPrimeTheory.mpClosure_eq] at himp'
        exact hnot himp'
      obtain ⟨Δ, hsub, hΔ, hφ₂Δ⟩ := ModalLogic.exists_isConsistentPrimeTheory_of_notMem hck hnot_cl
      let v : IKCanonicalWorld Λ := ⟨Δ, hΔ⟩
      have hv_sat : (ikCanonicalModel Λ).Satisfies v φ₁ :=
        (ih₁ v).mpr (hsub (Set.mem_insert φ₁ w.1))
      have hv_le : (ikCanonicalModel Λ).le w v :=
        (ikCanonicalModel_le w v).mpr ((Set.subset_insert φ₁ w.1).trans hsub)
      exact hφ₂Δ ((ih₂ v).mp ((CKModel.satisfies_imp _ _ _ _).mp hsat v hv_le hv_sat))
    · exact (ih₂ v).mpr
        (v.2.toIsPrimeTheory.mp ((ih₁ v).mp hv) ((ikCanonicalModel_le w v).mp hwv himp))
  | box ψ ih =>
    refine ⟨fun hsat ↦ ?_, fun hbox v u hwv hvu ↦ ?_⟩
    · by_contra hnot
      have hnot_cl : ψ ∉ Λ.mpClosure (BimodalFormula.boxPreimage w.1) :=
        w.2.toIsPrimeTheory.notMem_mpClosure_boxPreimage hck hnot
      obtain ⟨Δ, hbox_sub, hΔ, hψΔ⟩ :=
        ModalLogic.exists_isConsistentPrimeTheory_of_notMem hck hnot_cl
      let v : IKCanonicalWorld Λ := ⟨Δ, hΔ⟩
      have hsub_cl := boxPreimage_mpClosure_union_dia_sub hik w.2.toIsPrimeTheory
        v.2.toIsPrimeTheory hbox_sub
      obtain ⟨Γ, hSΓ, hΓ, hΓbox⟩ :=
        ModalLogic.exists_isConsistentPrimeTheory_boxPreimage_sub hck v.2 hsub_cl
      let w' : IKCanonicalWorld Λ := ⟨Γ, hΓ⟩
      have hle : (ikCanonicalModel Λ).le w w' :=
        (ikCanonicalModel_le w w').mpr (Set.subset_union_left.trans hSΓ)
      have hrel : (ikCanonicalModel Λ).rel w' v :=
        (ikCanonicalModel_rel w' v).mpr ⟨hΓbox, fun χ hχ ↦ hSΓ (Set.mem_union_right _ ⟨χ, hχ, rfl⟩)⟩
      exact hψΔ ((ih v).mp ((CKModel.satisfies_box _ _ _).mp hsat w' v hle hrel))
    · exact (ih u).mpr (((ikCanonicalModel_rel v u).mp hvu).1
        ((BimodalFormula.mem_boxPreimage_iff).mpr ((ikCanonicalModel_le w v).mp hwv hbox)))
  | dia ψ ih =>
    refine ⟨fun hsat ↦ ?_, fun hdia v hwv ↦ ?_⟩
    · rcases (CKModel.satisfies_dia _ _ _).mp hsat w ((ikCanonicalModel Λ).le_refl w) with
        hfall | ⟨u, hrel, hu⟩
      · exact False.elim hfall
      · exact ((ikCanonicalModel_rel w u).mp hrel).2 ((ih u).mp hu)
    · have hdia_v : ψ.dia ∈ v.1 := (ikCanonicalModel_le w v).mp hwv hdia
      have hsub_cl := v.2.toIsPrimeTheory.mpClosure_insert_boxPreimage_sub_diaPreimage hck hdia_v
      obtain ⟨Δ, hSΔ, hΔ, hΔdia⟩ := ModalLogic.exists_isConsistentPrimeTheory_sub_diaPreimage
        hck (ik_dpSchema_sub hik) (hik ModalLogic.nAx_mem_ikLogic) v.2 hsub_cl
      let u : IKCanonicalWorld Λ := ⟨Δ, hΔ⟩
      refine Or.inr ⟨u, (ikCanonicalModel_rel v u).mpr
        ⟨(Set.subset_insert ψ _).trans hSΔ, hΔdia⟩, (ih u).mpr (hSΔ (Set.mem_insert ψ _))⟩

/-- Symmetry of the canonical modal relation `(ikCanonicalModel Λ).rel` whenever
`ckbLogic P ≤ Λ`. -/
theorem symm_ikCanonicalModel_rel {Λ : ModalLogic P} (hckb : ModalLogic.ckbLogic P ≤ Λ) :
    Std.Symm (ikCanonicalModel Λ).rel := by
  refine ⟨fun w v hrel ↦ ?_⟩
  rw [ikCanonicalModel_rel] at hrel ⊢
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · have hbdia : φ.box.dia.imp φ ∈ w.1 := by
      have hmem := w.2.toIsPrimeTheory.mem_of_mem_logic (hckb (ModalLogic.bDiaAx_mem_ckbLogic φ))
      rwa [BimodalFormula.bDiaAx_def] at hmem
    exact w.2.toIsPrimeTheory.mp (hrel.2 hφ) hbdia
  · have hbbox : φ.imp φ.dia.box ∈ w.1 := by
      have hmem := w.2.toIsPrimeTheory.mem_of_mem_logic (hckb (ModalLogic.bBoxAx_mem_ckbLogic φ))
      rwa [BimodalFormula.bBoxAx_def] at hmem
    exact hrel.1 (w.2.toIsPrimeTheory.mp hφ hbbox)

/-- Over any `Λ ≥ ikbLogic P`, `ikCanonicalModel Λ` is an `IKB`-model. -/
theorem isIKBModel_ikCanonicalModel {Λ : ModalLogic P} (hikb : ModalLogic.ikbLogic P ≤ Λ) :
    (ikCanonicalModel Λ).IsIKBModel :=
  (CKModel.isIKBModel_iff).mpr
    ⟨isIKModel_ikCanonicalModel (ModalLogic.ikLogic_le_ikbLogic.trans hikb),
      symm_ikCanonicalModel_rel (ModalLogic.ckbLogic_le_ikbLogic.trans hikb)⟩

/-- Completeness of `IK` with respect to `IK`-models: every `IK`-valid formula is provable in
`ikLogic P`. -/
theorem BimodalFormula.IKValid.mem_ikLogic {φ : BimodalFormula P} (h : IKValid φ) :
    φ ∈ ModalLogic.ikLogic P := by
  by_contra hnot
  obtain ⟨Γ, hΓ, hφΓ⟩ := ModalLogic.exists_isConsistentPrimeTheory_notMem
    ModalLogic.ckLogic_le_ikLogic hnot
  let w : IKCanonicalWorld (ModalLogic.ikLogic P) := ⟨Γ, hΓ⟩
  exact hφΓ ((ikCanonicalModel_satisfies_iff le_rfl φ w).mp
    (h (IKCanonicalWorld (ModalLogic.ikLogic P))
      (ikCanonicalModel (ModalLogic.ikLogic P)) (isIKModel_ikCanonicalModel le_rfl) w))

/-- Completeness of `IKB` with respect to `IKB`-models: every `IKB`-valid formula is provable in
`ikbLogic P`. -/
theorem BimodalFormula.IKBValid.mem_ikbLogic {φ : BimodalFormula P} (h : IKBValid φ) :
    φ ∈ ModalLogic.ikbLogic P := by
  by_contra hnot
  obtain ⟨Γ, hΓ, hφΓ⟩ := ModalLogic.exists_isConsistentPrimeTheory_notMem
    ModalLogic.ckLogic_le_ikbLogic hnot
  let w : IKCanonicalWorld (ModalLogic.ikbLogic P) := ⟨Γ, hΓ⟩
  exact hφΓ ((ikCanonicalModel_satisfies_iff ModalLogic.ikLogic_le_ikbLogic φ w).mp
    (h (IKCanonicalWorld (ModalLogic.ikbLogic P))
      (ikCanonicalModel (ModalLogic.ikbLogic P)) (isIKBModel_ikCanonicalModel le_rfl) w))

end IKCompleteness

end Arxiv240816428

end
