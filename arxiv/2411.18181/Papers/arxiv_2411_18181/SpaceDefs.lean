module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Definability
public import Papers.arxiv_2411_18181.Defs

/-!
# Definability Spaces (Reducts) and Automorphism Groups

Defines first-order definability spaces (`DefinabilitySpace L M`), their `CompleteLattice`
structure, the generated space `generatedSpace` and single-relation generator `ofRel`, formula
translation `substBoundedFormula`, and the automorphism group functor `autGroupSpace`.

## Main declarations

- `familyLanguage`, `familyStructure`, `substBoundedFormula`, `realize_substBoundedFormula`:
  relational language of a family of predicates and witness-formula translation into `L`.
- `DefinabilitySpace`, `DefinabilitySpace.instCompleteLattice`: complete lattice of
  parameter-free first-order definability spaces of `(M, L)`.
- `DefinabilitySpace.generatedSpace`, `DefinabilitySpace.ofRel`: generated spaces.
- `DefinabilitySpace.autGroupSpace`, `DefinabilitySpace.isPointwiseClosed_autGroupSpace`:
  pointwise-closed automorphism group of a definability space.

## Source correspondence

- `main.tex:100-101, 135-148`: definability spaces, lattice structure, automorphism groups.
-/

public section

namespace Papers.arxiv_2411_18181

open FirstOrder FirstOrder.Language Set

universe u v w

section DefinabilitySpaces

/-- Relational first-order language whose `n`-ary relation symbols are elements of `ℛ n`. -/
@[expose]
def familyLanguage {M : Type w} (ℛ : ∀ n : ℕ, Set (Set (Fin n → M))) :
    FirstOrder.Language.{0, w} where
  Functions _ := Empty
  Relations n := { R : Set (Fin n → M) // R ∈ ℛ n }

/-- Canonical `familyLanguage ℛ`-structure on `M`. -/
@[expose, instance_reducible]
def familyStructure {M : Type w} (ℛ : ∀ n : ℕ, Set (Set (Fin n → M))) :
    (familyLanguage ℛ).Structure M where
  funMap f _ := Empty.elim f
  RelMap R x := x ∈ R.1

@[simp] theorem familyStructure_relMap {M : Type w} (ℛ : ∀ n : ℕ, Set (Set (Fin n → M)))
    {n : ℕ} (R : (familyLanguage ℛ).Relations n) (x : Fin n → M) :
    @Structure.RelMap (familyLanguage ℛ) M (familyStructure ℛ) n R x ↔ x ∈ R.1 :=
  Iff.rfl

private def familyTermToLang {L : FirstOrder.Language.{u, v}} {M : Type w}
    {ℬ : ∀ n : ℕ, Set (Set (Fin n → M))} {γ : Type*} :
    (familyLanguage ℬ).Term γ → L.Term γ
  | .var x => .var x
  | .func f _ => Empty.elim f

private theorem realize_familyTermToLang {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {ℬ : ∀ n : ℕ, Set (Set (Fin n → M))} {γ : Type*}
    (t : (familyLanguage ℬ).Term γ) (env : γ → M) :
    @Term.realize L M _ γ env (familyTermToLang t) =
      @Term.realize (familyLanguage ℬ) M (familyStructure ℬ) γ env t := by
  cases t with
  | var x => rfl
  | func f _ => exact Empty.elim f

/-- Translate a bounded formula in `familyLanguage ℬ` into `L` using witness formulas. -/
noncomputable def substBoundedFormula {L : FirstOrder.Language.{u, v}} {M : Type w}
    (ℬ : ∀ n : ℕ, Set (Set (Fin n → M)))
    (witness : ∀ {n : ℕ} (R : Set (Fin n → M)), R ∈ ℬ n → L.Formula (Fin n))
    {α : Type*} :
    ∀ {k : ℕ}, (familyLanguage ℬ).BoundedFormula α k → L.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (familyTermToLang t₁) (familyTermToLang t₂)
  | k, .rel R ts =>
      ((((witness R.1 R.2).subst fun i ↦ familyTermToLang (ts i)).relabel id).castLE
        (Nat.add_zero k).le)
  | _, .imp φ ψ =>
      (substBoundedFormula ℬ witness φ).imp (substBoundedFormula ℬ witness ψ)
  | _, .all φ => (substBoundedFormula ℬ witness φ).all

/-- Realization of `substBoundedFormula` agrees with realization in `familyStructure ℬ`. -/
theorem realize_substBoundedFormula {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] (ℬ : ∀ n : ℕ, Set (Set (Fin n → M)))
    (witness : ∀ {n : ℕ} (R : Set (Fin n → M)), R ∈ ℬ n → L.Formula (Fin n))
    (hwit : ∀ {n : ℕ} (R : Set (Fin n → M)) (hR : R ∈ ℬ n) (x : Fin n → M),
      (witness R hR).Realize x ↔ x ∈ R)
    {α : Type*} : ∀ {k : ℕ} (φ : (familyLanguage ℬ).BoundedFormula α k)
      (v : α → M) (xs : Fin k → M),
      (substBoundedFormula ℬ witness φ).Realize v xs ↔
        @BoundedFormula.Realize (familyLanguage ℬ) M (familyStructure ℬ) α k φ v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
      simp [substBoundedFormula, BoundedFormula.Realize, realize_familyTermToLang]
  | k, .rel R ts, v, xs => by
      simp only [substBoundedFormula, BoundedFormula.realize_castLE_of_eq (Nat.add_zero k),
        BoundedFormula.realize_relabel, BoundedFormula.realize_subst]
      have hts :
          (fun i ↦ @Term.realize L M _ _
              (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero k)) ∘ Fin.castAdd 0) ∘ id)
              (@familyTermToLang L M ℬ _ (ts i))) =
            fun i ↦ @Term.realize (familyLanguage ℬ) M (familyStructure ℬ) _
              (Sum.elim v xs) (ts i) := by
        funext i
        rw [realize_familyTermToLang]
        refine congrArg
          (fun env ↦ @Term.realize (familyLanguage ℬ) M (familyStructure ℬ) _ env (ts i)) ?_
        ext j
        rcases j with j | j <;> rfl
      have hrel :
          BoundedFormula.Realize (witness R.1 R.2)
              (fun i ↦ @Term.realize L M _ _
                (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero k)) ∘ Fin.castAdd 0) ∘ id)
                (@familyTermToLang L M ℬ _ (ts i)))
              ((xs ∘ Fin.cast (Nat.add_zero k)) ∘ Fin.natAdd k) ↔
            BoundedFormula.Realize (witness R.1 R.2)
              (fun i ↦ @Term.realize (familyLanguage ℬ) M (familyStructure ℬ) _
                (Sum.elim v xs) (ts i))
              default :=
        iff_of_eq (congrArg₂ (BoundedFormula.Realize (witness R.1 R.2)) hts
          (Subsingleton.elim _ _))
      refine hrel.trans ?_
      change (witness R.1 R.2).Realize _ ↔ _
      refine (hwit R.1 R.2 _).trans ?_
      simp [BoundedFormula.Realize]
  | _, .imp φ ψ, v, xs => by
      simp only [substBoundedFormula, BoundedFormula.Realize]
      exact imp_congr (realize_substBoundedFormula ℬ witness hwit φ v xs)
        (realize_substBoundedFormula ℬ witness hwit ψ v xs)
  | _, .all φ, v, xs => by
      simp only [substBoundedFormula, BoundedFormula.Realize]
      exact forall_congr' fun a ↦ realize_substBoundedFormula ℬ witness hwit φ v (Fin.snoc xs a)

/-- A *definability space* (reduct) of an `L`-structure `M` is a family of `L`-`∅`-definable
relations closed under parameter-free first-order definability. -/
@[ext]
structure DefinabilitySpace (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] where
  /-- The `n`-ary relations belonging to the space for each arity `n`. -/
  carrier : ∀ n : ℕ, Set (Set (Fin n → M))
  /-- Every relation in the space is `∅`-definable in `(M, L)`. -/
  definable' : ∀ {n : ℕ} {R : Set (Fin n → M)}, R ∈ carrier n → (∅ : Set M).Definable L R
  /-- The space is closed under parameter-free first-order definability in its own signature. -/
  fo_closed' : ∀ {n : ℕ} {R : Set (Fin n → M)},
    @Set.Definable M ∅ (familyLanguage carrier) (familyStructure carrier) (Fin n) R →
      R ∈ carrier n

namespace DefinabilitySpace

variable {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]

/-- Every relation in a definability space is `L`-`∅`-definable. -/
theorem definable_of_mem (𝒟 : DefinabilitySpace L M) {n : ℕ} {R : Set (Fin n → M)}
    (hR : R ∈ 𝒟.carrier n) : (∅ : Set M).Definable L R :=
  𝒟.definable' hR

/-- Any relation `∅`-definable from `𝒟` already belongs to `𝒟`. -/
theorem mem_of_definable (𝒟 : DefinabilitySpace L M) {n : ℕ} {R : Set (Fin n → M)}
    (hR : @Set.Definable M ∅ (familyLanguage 𝒟.carrier) (familyStructure 𝒟.carrier) (Fin n) R) :
    R ∈ 𝒟.carrier n :=
  𝒟.fo_closed' hR

/-- The definability space generated by a family `ℬ` of `L`-`∅`-definable relations on `M`. -/
def generatedSpace (ℬ : ∀ n : ℕ, Set (Set (Fin n → M)))
    (hℬ : ∀ {n : ℕ} {R : Set (Fin n → M)}, R ∈ ℬ n → (∅ : Set M).Definable L R) :
    DefinabilitySpace L M where
  carrier n := { R | @Set.Definable M ∅ (familyLanguage ℬ) (familyStructure ℬ) (Fin n) R }
  definable' {n R} hR := by
    change @Set.Definable M ∅ (familyLanguage ℬ) (familyStructure ℬ) (Fin n) R at hR
    rw [@Set.empty_definable_iff M (familyLanguage ℬ) (familyStructure ℬ) _ R] at hR
    rw [@Set.empty_definable_iff M L _ _ R]
    obtain ⟨φ, rfl⟩ := hR
    have hw : ∀ {m : ℕ} (S : Set (Fin m → M)), S ∈ ℬ m →
        ∃ ψ : L.Formula (Fin m), ∀ x : Fin m → M, ψ.Realize x ↔ x ∈ S := by
      intro m S hS
      obtain ⟨ψ, hψ⟩ := (@Set.empty_definable_iff M L _ _ S).mp (hℬ hS)
      refine ⟨ψ, fun x ↦ ?_⟩
      change x ∈ Set.ofPred ψ.Realize ↔ x ∈ S
      rw [← hψ]
    let wit : ∀ {m : ℕ} (S : Set (Fin m → M)), S ∈ ℬ m → L.Formula (Fin m) :=
      fun S hS ↦ (hw S hS).choose
    have hwit : ∀ {m : ℕ} (S : Set (Fin m → M)) (hS : S ∈ ℬ m) (x : Fin m → M),
        (wit S hS).Realize x ↔ x ∈ S := fun S hS x ↦ (hw S hS).choose_spec x
    refine ⟨substBoundedFormula ℬ wit φ, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    exact (realize_substBoundedFormula ℬ wit hwit φ x ![]).symm
  fo_closed' {n R} hR := by
    let 𝒞 : ∀ m : ℕ, Set (Set (Fin m → M)) :=
      fun m ↦ { S | @Set.Definable M ∅ (familyLanguage ℬ) (familyStructure ℬ) (Fin m) S }
    change @Set.Definable M ∅ (familyLanguage 𝒞) (familyStructure 𝒞) (Fin n) R at hR
    rw [@Set.empty_definable_iff M (familyLanguage 𝒞) (familyStructure 𝒞) _ R] at hR
    change @Set.Definable M ∅ (familyLanguage ℬ) (familyStructure ℬ) (Fin n) R
    rw [@Set.empty_definable_iff M (familyLanguage ℬ) (familyStructure ℬ) _ R]
    obtain ⟨φ, rfl⟩ := hR
    have hw : ∀ {m : ℕ} (S : Set (Fin m → M)), S ∈ 𝒞 m →
        ∃ ψ : (familyLanguage ℬ).Formula (Fin m),
          ∀ x : Fin m → M,
            @Formula.Realize (familyLanguage ℬ) M (familyStructure ℬ) (Fin m) ψ x ↔
              x ∈ S := by
      intro m S hS
      obtain ⟨ψ, hψ⟩ :=
        (@Set.empty_definable_iff M (familyLanguage ℬ) (familyStructure ℬ) _ S).mp hS
      refine ⟨ψ, fun x ↦ ?_⟩
      change x ∈ Set.ofPred (@Formula.Realize (familyLanguage ℬ) M
        (familyStructure ℬ) _ ψ) ↔ x ∈ S
      rw [← hψ]
    let wit : ∀ {m : ℕ} (S : Set (Fin m → M)), S ∈ 𝒞 m →
        (familyLanguage ℬ).Formula (Fin m) := fun S hS ↦ (hw S hS).choose
    have hwit : ∀ {m : ℕ} (S : Set (Fin m → M)) (hS : S ∈ 𝒞 m) (x : Fin m → M),
        @Formula.Realize (familyLanguage ℬ) M (familyStructure ℬ) (Fin m) (wit S hS) x ↔
          x ∈ S := fun S hS x ↦ (hw S hS).choose_spec x
    refine ⟨substBoundedFormula 𝒞 wit φ, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    exact (@realize_substBoundedFormula (familyLanguage ℬ) M (familyStructure ℬ) 𝒞 wit hwit
      (Fin n) 0 φ x ![]).symm

@[simp] theorem mem_generatedSpace_iff {ℬ : ∀ n : ℕ, Set (Set (Fin n → M))}
    (hℬ : ∀ {n : ℕ} {R : Set (Fin n → M)}, R ∈ ℬ n → (∅ : Set M).Definable L R)
    {n : ℕ} {R : Set (Fin n → M)} :
    R ∈ (generatedSpace ℬ hℬ).carrier n ↔
      @Set.Definable M ∅ (familyLanguage ℬ) (familyStructure ℬ) (Fin n) R := by
  rw [generatedSpace]; rfl

/-- Every generator belongs to the generated space. -/
theorem subset_generatedSpace {ℬ : ∀ n : ℕ, Set (Set (Fin n → M))}
    (hℬ : ∀ {n : ℕ} {R : Set (Fin n → M)}, R ∈ ℬ n → (∅ : Set M).Definable L R)
    {n : ℕ} {R : Set (Fin n → M)} (hR : R ∈ ℬ n) :
    R ∈ (generatedSpace ℬ hℬ).carrier n := by
  rw [mem_generatedSpace_iff,
    (@Set.empty_definable_iff M (familyLanguage ℬ) (familyStructure ℬ) _ R)]
  let r : (familyLanguage ℬ).Relations n := ⟨R, hR⟩
  refine ⟨Relations.formula r Term.var, ?_⟩
  ext x
  change x ∈ R ↔ @Formula.Realize (familyLanguage ℬ) M (familyStructure ℬ) _
    (Relations.formula r Term.var) x
  rw [@Formula.realize_rel (familyLanguage ℬ) M (familyStructure ℬ)]
  simp only [Term.realize_var]
  exact (@familyStructure_relMap M ℬ n r x).symm

/-- Public inclusion form of the universal property of `generatedSpace`. -/
theorem generatedSpace_subset {ℬ : ∀ n : ℕ, Set (Set (Fin n → M))}
    (hℬ : ∀ {n : ℕ} {R : Set (Fin n → M)}, R ∈ ℬ n → (∅ : Set M).Definable L R)
    {𝒟 : DefinabilitySpace L M} (hsub : ∀ n, ℬ n ⊆ 𝒟.carrier n) :
    ∀ n, (generatedSpace ℬ hℬ).carrier n ⊆ 𝒟.carrier n := by
  intro n R hR
  apply 𝒟.mem_of_definable
  rw [mem_generatedSpace_iff] at hR
  let _ : (familyLanguage ℬ).Structure M := familyStructure ℬ
  let _ : (familyLanguage 𝒟.carrier).Structure M := familyStructure 𝒟.carrier
  let ι : familyLanguage ℬ →ᴸ familyLanguage 𝒟.carrier :=
    { onFunction := fun {_} f ↦ Empty.elim f
      onRelation := fun {m} S ↦ ⟨S.1, hsub m S.2⟩ }
  have hexp : ι.IsExpansionOn M := ⟨fun {_} f _ ↦ Empty.elim f, fun {_} _ _ ↦ rfl⟩
  exact Set.Definable.map_expansion hR ι

/-- Infimum of a set of definability spaces. -/
noncomputable def sInfSpace (S : Set (DefinabilitySpace L M)) : DefinabilitySpace L M where
  carrier n := { R | (∅ : Set M).Definable L R ∧ ∀ 𝒟 ∈ S, R ∈ 𝒟.carrier n }
  definable' h := h.1
  fo_closed' {n R} hR := by
    refine ⟨?_, fun 𝒟 h𝒟 ↦ 𝒟.mem_of_definable ?_⟩
    · have hdom : ∀ {m : ℕ} {T : Set (Fin m → M)},
          T ∈ { T | (∅ : Set M).Definable L T ∧ ∀ 𝒟 ∈ S, T ∈ 𝒟.carrier m } →
            (∅ : Set M).Definable L T := fun h ↦ h.1
      exact (generatedSpace _ hdom).definable_of_mem hR
    · let ℱ : ∀ m : ℕ, Set (Set (Fin m → M)) :=
        fun m ↦ { T | (∅ : Set M).Definable L T ∧ ∀ 𝒟 ∈ S, T ∈ 𝒟.carrier m }
      let _ : (familyLanguage ℱ).Structure M := familyStructure ℱ
      let _ : (familyLanguage 𝒟.carrier).Structure M := familyStructure 𝒟.carrier
      let ι : familyLanguage ℱ →ᴸ familyLanguage 𝒟.carrier :=
        { onFunction := fun {_} f ↦ Empty.elim f
          onRelation := fun {_} T ↦ ⟨T.1, T.2.2 𝒟 h𝒟⟩ }
      have hexp : ι.IsExpansionOn M := ⟨fun {_} f _ ↦ Empty.elim f, fun {_} _ _ ↦ rfl⟩
      exact Set.Definable.map_expansion hR ι

@[simp] theorem mem_sInfSpace_iff {S : Set (DefinabilitySpace L M)} {n : ℕ}
    {R : Set (Fin n → M)} :
    R ∈ (sInfSpace S).carrier n ↔ (∅ : Set M).Definable L R ∧ ∀ 𝒟 ∈ S, R ∈ 𝒟.carrier n := by
  rw [sInfSpace]; rfl

/-- Relations in a union of definability spaces are `∅`-definable in `L`. -/
theorem sSupSpace_definable (S : Set (DefinabilitySpace L M)) {n : ℕ} {R : Set (Fin n → M)}
    (hR : R ∈ ⋃ 𝒟 ∈ S, 𝒟.carrier n) : (∅ : Set M).Definable L R := by
  rcases Set.mem_iUnion₂.mp hR with ⟨𝒟, _, hmem⟩
  exact 𝒟.definable_of_mem hmem

/-- Supremum of a set of definability spaces (generated by their union). -/
noncomputable def sSupSpace (S : Set (DefinabilitySpace L M)) : DefinabilitySpace L M :=
  generatedSpace (fun n ↦ ⋃ 𝒟 ∈ S, 𝒟.carrier n) (sSupSpace_definable S)

/-- Bottom (equality-only) definability space. -/
noncomputable def botSpace : DefinabilitySpace L M := sSupSpace ∅

/-- Top (all `L`-`∅`-definable relations) definability space. -/
def topSpace : DefinabilitySpace L M where
  carrier n := { R | (∅ : Set M).Definable L R }
  definable' h := h
  fo_closed' {n R} hR := by
    let ℬ : ∀ m : ℕ, Set (Set (Fin m → M)) := fun m ↦ { T | (∅ : Set M).Definable L T }
    have hdom : ∀ {m : ℕ} {T : Set (Fin m → M)}, T ∈ ℬ m → (∅ : Set M).Definable L T :=
      fun h ↦ h
    exact (generatedSpace ℬ hdom).definable_of_mem hR

noncomputable instance : CompleteLattice (DefinabilitySpace L M) where
  le 𝒟₁ 𝒟₂ := ∀ n, 𝒟₁.carrier n ⊆ 𝒟₂.carrier n
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ n _ h := h₂₃ n (h₁₂ n h)
  le_antisymm 𝒟₁ 𝒟₂ h₁₂ h₂₁ := by
    ext n R
    exact ⟨fun h ↦ h₁₂ n h, fun h ↦ h₂₁ n h⟩
  sup 𝒟₁ 𝒟₂ := sSupSpace {𝒟₁, 𝒟₂}
  le_sup_left 𝒟₁ 𝒟₂ n R hR := by
    rw [sSupSpace]
    exact subset_generatedSpace (sSupSpace_definable {𝒟₁, 𝒟₂})
      (Set.mem_biUnion (Set.mem_insert 𝒟₁ {𝒟₂}) hR)
  le_sup_right 𝒟₁ 𝒟₂ n R hR := by
    rw [sSupSpace]
    exact subset_generatedSpace (sSupSpace_definable {𝒟₁, 𝒟₂})
      (Set.mem_biUnion (Set.mem_insert_of_mem 𝒟₁ rfl) hR)
  sup_le 𝒟₁ 𝒟₂ 𝒟₃ h₁₃ h₂₃ := by
    rw [sSupSpace]
    refine generatedSpace_subset (sSupSpace_definable {𝒟₁, 𝒟₂}) fun n R hR ↦ ?_
    rcases Set.mem_iUnion₂.mp hR with ⟨𝒟, h𝒟, hmem⟩
    rcases h𝒟 with rfl | rfl
    · exact h₁₃ n hmem
    · exact h₂₃ n hmem
  inf 𝒟₁ 𝒟₂ := sInfSpace {𝒟₁, 𝒟₂}
  inf_le_left 𝒟₁ 𝒟₂ n R hR := (mem_sInfSpace_iff.mp hR).2 𝒟₁ (Set.mem_insert 𝒟₁ {𝒟₂})
  inf_le_right 𝒟₁ 𝒟₂ n R hR :=
    (mem_sInfSpace_iff.mp hR).2 𝒟₂ (Set.mem_insert_of_mem 𝒟₁ rfl)
  le_inf 𝒟₁ 𝒟₂ 𝒟₃ h₁₂ h₁₃ n R hR := by
    refine mem_sInfSpace_iff.mpr ⟨𝒟₁.definable_of_mem hR, fun 𝒟 h𝒟 ↦ ?_⟩
    rcases h𝒟 with rfl | rfl
    · exact h₁₂ n hR
    · exact h₁₃ n hR
  sSup := sSupSpace
  isLUB_sSup S :=
    ⟨fun 𝒟 h𝒟 n R hR ↦ by
       rw [sSupSpace]
       exact subset_generatedSpace (sSupSpace_definable S) (Set.mem_biUnion h𝒟 hR),
     fun 𝒟 h𝒟 ↦ by
       rw [sSupSpace]
       refine generatedSpace_subset (sSupSpace_definable S) fun n R hR ↦ ?_
       rcases Set.mem_iUnion₂.mp hR with ⟨𝒟', h𝒟', hmem⟩
       exact h𝒟 h𝒟' n hmem⟩
  sInf := sInfSpace
  isGLB_sInf S :=
    ⟨fun 𝒟 h𝒟 n R hR ↦ (mem_sInfSpace_iff.mp hR).2 𝒟 h𝒟,
     fun 𝒟 h𝒟 n R hR ↦ mem_sInfSpace_iff.mpr ⟨𝒟.definable_of_mem hR, fun 𝒟' h𝒟' ↦ h𝒟 h𝒟' n hR⟩⟩
  top := topSpace
  le_top 𝒟 n R hR := by rw [topSpace]; exact 𝒟.definable_of_mem hR
  bot := botSpace
  bot_le 𝒟 := by
    rw [botSpace, sSupSpace]
    exact generatedSpace_subset (sSupSpace_definable ∅) fun n R hR ↦ by simp at hR

/-- Inclusion of definability spaces unfolds to pointwise inclusion of carriers. -/
theorem le_iff {𝒟₁ 𝒟₂ : DefinabilitySpace L M} :
    𝒟₁ ≤ 𝒟₂ ↔ ∀ n, 𝒟₁.carrier n ⊆ 𝒟₂.carrier n := by
  change (∀ n, 𝒟₁.carrier n ⊆ 𝒟₂.carrier n) ↔ _
  exact Iff.rfl

/-- Universal property of `generatedSpace`. -/
theorem generatedSpace_le {ℬ : ∀ n : ℕ, Set (Set (Fin n → M))}
    (hℬ : ∀ {n : ℕ} {R : Set (Fin n → M)}, R ∈ ℬ n → (∅ : Set M).Definable L R)
    {𝒟 : DefinabilitySpace L M} (hsub : ∀ n, ℬ n ⊆ 𝒟.carrier n) :
    generatedSpace ℬ hℬ ≤ 𝒟 :=
  generatedSpace_subset hℬ hsub

/-- Single-relation family `singletonFamily k R`. -/
def singletonFamily {M : Type w} (k : ℕ) (R : Set (Fin k → M)) :
    ∀ n : ℕ, Set (Set (Fin n → M)) :=
  fun n ↦ { S | ∃ h : k = n, S = h ▸ R }

@[simp] theorem mem_singletonFamily_self {M : Type w} (k : ℕ) (R : Set (Fin k → M)) :
    R ∈ singletonFamily k R k :=
  ⟨rfl, rfl⟩

/-- Relations in `singletonFamily k R` are `∅`-definable in `L` when `R` is. -/
theorem singletonFamily_definable {k : ℕ} {R : Set (Fin k → M)}
    (hR : (∅ : Set M).Definable L R) {n : ℕ} {S : Set (Fin n → M)}
    (hS : S ∈ singletonFamily k R n) : (∅ : Set M).Definable L S := by
  rcases hS with ⟨rfl, rfl⟩
  exact hR

/-- Definability space generated by a single relation `R`. -/
def ofRel {k : ℕ} (R : Set (Fin k → M)) (hR : (∅ : Set M).Definable L R) :
    DefinabilitySpace L M :=
  generatedSpace (singletonFamily k R) (singletonFamily_definable hR)

/-- `R` lies in `ofRel R hR`. -/
theorem mem_ofRel_self {k : ℕ} (R : Set (Fin k → M)) (hR : (∅ : Set M).Definable L R) :
    R ∈ (ofRel R hR).carrier k := by
  rw [ofRel]
  exact subset_generatedSpace (singletonFamily_definable hR) (mem_singletonFamily_self k R)

/-- Universal property of `ofRel`. -/
theorem ofRel_le_iff {k : ℕ} {R : Set (Fin k → M)} {hR : (∅ : Set M).Definable L R}
    {𝒟 : DefinabilitySpace L M} : ofRel R hR ≤ 𝒟 ↔ R ∈ 𝒟.carrier k := by
  constructor
  · intro h; exact le_iff.mp h k (mem_ofRel_self R hR)
  · intro hmem
    rw [ofRel]
    refine generatedSpace_le (singletonFamily_definable hR) fun n S hS ↦ ?_
    rcases hS with ⟨rfl, rfl⟩
    exact hmem

@[simp] theorem mem_topSpace_iff {n : ℕ} {R : Set (Fin n → M)} :
    R ∈ (⊤ : DefinabilitySpace L M).carrier n ↔ (∅ : Set M).Definable L R := by
  change R ∈ topSpace.carrier n ↔ _; rw [topSpace]; rfl

/-- The automorphism group $\Gamma(\mathcal{D})$ of a definability space $\mathcal{D}$ on `M`. -/
def autGroupSpace (𝒟 : DefinabilitySpace L M) : Subgroup (Equiv.Perm M) :=
  ⨅ (n : ℕ) (R : { R : Set (Fin n → M) // R ∈ 𝒟.carrier n }), relAutSubgroup R.1

@[simp] theorem mem_autGroupSpace_iff {𝒟 : DefinabilitySpace L M} {g : Equiv.Perm M} :
    g ∈ autGroupSpace 𝒟 ↔
      ∀ (n : ℕ) (R : Set (Fin n → M)), R ∈ 𝒟.carrier n → preservesRel R g := by
  simp only [autGroupSpace, Subgroup.mem_iInf, Subtype.forall, mem_relAutSubgroup_iff]
  exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ preservesRel_iff.symm

/-- Every automorphism group of a definability space is pointwise closed. -/
theorem isPointwiseClosed_autGroupSpace (𝒟 : DefinabilitySpace L M) :
    IsPointwiseClosed (autGroupSpace 𝒟) := by
  classical
  rw [isPointwiseClosed_iff_forall_finset]
  intro σ hσ
  rw [mem_autGroupSpace_iff]
  intro n R hR
  rw [preservesRel_iff]
  intro x
  obtain ⟨g, hg, hEq⟩ := hσ (Finset.univ.image x)
  have hgx : g ∘ x = σ ∘ x := by
    ext i; exact hEq (Finset.mem_image_of_mem x (Finset.mem_univ i))
  rw [← hgx]
  exact preservesRel_iff.mp (mem_autGroupSpace_iff.mp hg n R hR) x

/-- `autGroupSpace` is antitone on `DefinabilitySpace L M`. -/
theorem autGroupSpace_anti {𝒟₁ 𝒟₂ : DefinabilitySpace L M} (h : 𝒟₁ ≤ 𝒟₂) :
    autGroupSpace 𝒟₂ ≤ autGroupSpace 𝒟₁ := by
  intro g hg
  rw [mem_autGroupSpace_iff] at hg ⊢
  intro n R hR
  exact hg n R (le_iff.mp h n hR)

/-- `autGroupSpace (ofRel R hR) = relAutSubgroup R`. -/
@[simp] theorem autGroupSpace_ofRel {k : ℕ} (R : Set (Fin k → M))
    (hR : (∅ : Set M).Definable L R) :
    autGroupSpace (ofRel R hR) = relAutSubgroup R := by
  refine le_antisymm ?_ ?_
  · intro g hg
    rw [mem_autGroupSpace_iff] at hg
    exact mem_relAutSubgroup_iff.mpr (preservesRel_iff.mp (hg k R (mem_ofRel_self R hR)))
  · intro g hg
    rw [mem_autGroupSpace_iff]
    intro n S hS
    rw [ofRel, mem_generatedSpace_iff (singletonFamily_definable hR), (@Set.empty_definable_iff M
      (familyLanguage (singletonFamily k R)) (familyStructure _) _ S)] at hS
    obtain ⟨φ, rfl⟩ := hS
    rw [preservesRel_iff]
    intro x
    simp only [Set.mem_ofPred_eq]
    let _ : (familyLanguage (singletonFamily k R)).Structure M :=
      familyStructure (singletonFamily k R)
    let e : (familyLanguage (singletonFamily k R)).Equiv M M :=
      { toEquiv := g
        map_fun' := fun {_} f _ ↦ Empty.elim f
        map_rel' := by
          intro m T v
          rcases T.2 with ⟨rfl, hTeq⟩
          simp only [familyStructure_relMap]
          have hv := (mem_relAutSubgroup_iff.mp hg) v
          simpa [hTeq] using hv }
    exact StrongHomClass.realize_formula e φ

/-- `autGroupSpace` maps `sSup S` to the infimum of `autGroupSpace 𝒟` for `𝒟 ∈ S`. -/
theorem autGroupSpace_sSup (S : Set (DefinabilitySpace L M)) :
    autGroupSpace (sSup S) = ⨅ 𝒟 ∈ S, autGroupSpace 𝒟 := by
  refine le_antisymm ?_ ?_
  · intro g hg
    rw [Subgroup.mem_iInf]
    intro 𝒟
    rw [Subgroup.mem_iInf]
    intro h𝒟
    exact autGroupSpace_anti (le_sSup h𝒟) hg
  · intro g hg
    rw [mem_autGroupSpace_iff]
    intro n R hR
    change R ∈ (sSupSpace S).carrier n at hR
    rw [sSupSpace, mem_generatedSpace_iff (sSupSpace_definable S)] at hR
    let ℬ : ∀ m : ℕ, Set (Set (Fin m → M)) := fun m ↦ ⋃ 𝒟 ∈ S, 𝒟.carrier m
    rw [@Set.empty_definable_iff M (familyLanguage ℬ) (familyStructure ℬ) _ R] at hR
    obtain ⟨φ, rfl⟩ := hR
    rw [preservesRel_iff]
    intro x
    simp only [Set.mem_ofPred_eq]
    let _ : (familyLanguage ℬ).Structure M := familyStructure ℬ
    let e : (familyLanguage ℬ).Equiv M M :=
      { toEquiv := g
        map_fun' := fun {_} f _ ↦ Empty.elim f
        map_rel' := by
          intro m T v
          rcases Set.mem_iUnion₂.mp T.2 with ⟨𝒟, h𝒟, hT⟩
          have hg𝒟 : g ∈ autGroupSpace 𝒟 := by
            have h1 := Subgroup.mem_iInf.mp hg 𝒟
            exact Subgroup.mem_iInf.mp h1 h𝒟
          exact preservesRel_iff.mp (mem_autGroupSpace_iff.mp hg𝒟 m T.1 hT) v }
    exact StrongHomClass.realize_formula e φ

/-- `autGroupSpace` converts binary joins into meets of automorphism groups. -/
theorem autGroupSpace_sup (𝒟₁ 𝒟₂ : DefinabilitySpace L M) :
    autGroupSpace (𝒟₁ ⊔ 𝒟₂) = autGroupSpace 𝒟₁ ⊓ autGroupSpace 𝒟₂ := by
  change autGroupSpace (sSup {𝒟₁, 𝒟₂}) = _
  rw [autGroupSpace_sSup, iInf_pair]

/-- The automorphism group of the bottom definability space is `⊤`. -/
@[simp] theorem autGroupSpace_bot :
    autGroupSpace (⊥ : DefinabilitySpace L M) = ⊤ := by
  change autGroupSpace (sSup ∅) = ⊤
  rw [autGroupSpace_sSup]
  simp

end DefinabilitySpace

end DefinabilitySpaces

end Papers.arxiv_2411_18181
