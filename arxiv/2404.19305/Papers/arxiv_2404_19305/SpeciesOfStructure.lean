module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v3), https://arxiv.org/abs/2404.19305v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2404_19305.BuckinghamPi
public import Papers.arxiv_2404_19305.OhmTheory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Species of Structure, Ohm's Species, and the Π-Theorem

Formalizes Section 4 (`sec:SSGA` L940–1059, `sec:SSPT` L1061–1162, Proposition 1 `\label{P1}`) of
Schmidt's *Species of structure and physical dimensions* (`SSPDRevision.tex`,
`arXiv:2404.19305v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_19305.EchelonScheme`, `Papers.arxiv_2404_19305.EchelonScheme.eval`,
  `Papers.arxiv_2404_19305.EchelonScheme.map`, and
  `Papers.arxiv_2404_19305.SpeciesOfStructure`: Bourbaki echelon construction schemes and
  transportable species of structure `Σ = ⟨A, B, τ, σ, α⟩`.
* `Papers.arxiv_2404_19305.topoSpecies` and
  `Papers.arxiv_2404_19305.strictOrderSpecies`: topological spaces and strict-ordered sets
  as species of structure.
* `Papers.arxiv_2404_19305.AutGroup`,
  `Papers.arxiv_2404_19305.SpeciesOfStructure.IsCategorical`,
  `Papers.arxiv_2404_19305.autGroup_equiv_of_categorical`, and
  `Papers.arxiv_2404_19305.nonempty_autGroup_mulEquiv_of_categorical`: automorphism groups
  `Aut(A, B, σ)`, categoricity of a species of structure, and uniqueness of the automorphism group
  up to isomorphism.
* `Papers.arxiv_2404_19305.ohmSpecies`, `Papers.arxiv_2404_19305.ohmStructure`,
  `Papers.arxiv_2404_19305.ohmDilationAut`, and
  `Papers.arxiv_2404_19305.canonicalOhmDilation`: Ohm's species `ΣO` and its positive-dilation
  automorphism group homomorphism.
* `Papers.arxiv_2404_19305.prop_species_dilationInvariant` and
  `Papers.arxiv_2404_19305.prop_species_dilationInvariant_univ`: Proposition 1
  linking dilation automorphisms to dilation invariance on `Y₀` and on `Y₀ = Set.univ`.
* `Papers.arxiv_2404_19305.ohm_species_dilationInvariant` and
  `Papers.arxiv_2404_19305.canonicalOhm_species_dilationInvariant`: instantiation of Proposition 1
  on `OhmTheory` and non-vacuous witness on `canonicalOhmTheory`.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2404_19305
open TensorProduct
universe u v w

/-! ### Echelon construction schemes and species of structure -/
/-- Echelon construction scheme over `a` auxiliary and `b` principal base sets. -/
inductive EchelonScheme (a b : ℕ) : Type where
  /-- Auxiliary base set `A_i`, held fixed under transport. -/
  | aux : Fin a → EchelonScheme a b
  /-- Principal base set `B_j`, transformed under transport. -/
  | prin : Fin b → EchelonScheme a b
  /-- Cartesian product `τ₁(A, B) × τ₂(A, B)`. -/
  | prod : EchelonScheme a b → EchelonScheme a b → EchelonScheme a b
  /-- Power set `𝒫(τ'(A, B))`. -/
  | power : EchelonScheme a b → EchelonScheme a b
  deriving DecidableEq
namespace EchelonScheme
/-- Evaluation `τ(A, B)` of an echelon scheme `τ` on auxiliary sets `A` and principal sets `B`. -/
@[expose] def eval {a b : ℕ} (τ : EchelonScheme a b) (A : Fin a → Type u)
    (B : Fin b → Type v) : Type (max u v) := match τ with
  | .aux i => ULift.{v, u} (A i) | .prin j => ULift.{u, v} (B j)
  | .prod τ₁ τ₂ => τ₁.eval A B × τ₂.eval A B | .power τ' => Set (τ'.eval A B)
/-- Canonical extension `τ(f) : τ.eval A B ≃ τ.eval A B'` of principal-base bijections. -/
@[expose] def map {a b : ℕ} (τ : EchelonScheme a b) {A : Fin a → Type u} {B : Fin b → Type v}
    {B' : Fin b → Type w} (f : ∀ j, B j ≃ B' j) : τ.eval A B ≃ τ.eval A B' := match τ with
  | .aux _ => ⟨fun x ↦ ⟨x.down⟩, fun x ↦ ⟨x.down⟩, fun ⟨_⟩ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩
  | .prin j => ⟨fun x ↦ ⟨f j x.down⟩, fun x ↦ ⟨(f j).symm x.down⟩,
    fun ⟨x⟩ ↦ congrArg ULift.up ((f j).symm_apply_apply x),
    fun ⟨x⟩ ↦ congrArg ULift.up ((f j).apply_symm_apply x)⟩
  | .prod τ₁ τ₂ => (τ₁.map (A := A) f).prodCongr (τ₂.map (A := A) f)
  | .power τ' => ⟨Set.image (τ'.map (A := A) f), Set.image (τ'.map (A := A) f).symm,
    fun _ ↦ Set.ext fun x ↦ ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, Equiv.symm_apply_apply _ x⟩⟩,
    fun _ ↦ Set.ext fun x ↦ ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, Equiv.apply_symm_apply _ x⟩⟩⟩
variable {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v} {B' : Fin b → Type w}
/-- Unwrap `(aux i).eval A B` to `A i`. -/
@[expose] def toAux {i : Fin a} (x : (aux i : EchelonScheme a b).eval A B) : A i := x.down
/-- Wrap `A i` into `(aux i).eval A B`. -/
@[expose] def ofAux {i : Fin a} (x : A i) : (aux i : EchelonScheme a b).eval A B := ⟨x⟩
/-- Unwrap `(prin j).eval A B` to `B j`. -/
@[expose] def toPrin {j : Fin b} (x : (prin j : EchelonScheme a b).eval A B) : B j := x.down
/-- Wrap `B j` into `(prin j).eval A B`. -/
@[expose] def ofPrin {j : Fin b} (x : B j) : (prin j : EchelonScheme a b).eval A B := ⟨x⟩
/-- View `(prod τ₁ τ₂).eval A B` as a pair. -/
@[expose] def toProd {τ₁ τ₂} (p : (prod τ₁ τ₂).eval A B) : τ₁.eval A B × τ₂.eval A B := p
/-- Construct `(prod τ₁ τ₂).eval A B` from a pair. -/
@[expose] def ofProd {τ₁ τ₂} (p : τ₁.eval A B × τ₂.eval A B) : (prod τ₁ τ₂).eval A B := p
/-- View `(power τ').eval A B` as a `Set`. -/
@[expose] def toSet {τ' : EchelonScheme a b} (s : (power τ').eval A B) : Set (τ'.eval A B) := s
/-- Construct `(power τ').eval A B` from a `Set`. -/
@[expose] def ofSet {τ' : EchelonScheme a b} (s : Set (τ'.eval A B)) : (power τ').eval A B := s
@[simp] theorem toPrin_ofPrin {j : Fin b} (x : B j) : toPrin (@ofPrin a b A B j x) = x := rfl
@[simp] theorem toProd_ofProd {τ₁ τ₂ : EchelonScheme a b} (p : τ₁.eval A B × τ₂.eval A B) :
    toProd (ofProd p) = p := rfl
@[simp] theorem toSet_ofSet {τ' : EchelonScheme a b} (s : Set (τ'.eval A B)) :
    toSet (ofSet s) = s := rfl
theorem ofPrin_injective {j : Fin b} : Function.Injective (@ofPrin a b A B j) :=
  fun _ _ ↦ congrArg toPrin
@[simp] theorem mem_toSet_map (τ' : EchelonScheme a b) (f : ∀ j, B j ≃ B' j)
    (s : (power τ').eval A B) (y : τ'.eval A B') :
    y ∈ toSet ((power τ').map f s) ↔ (τ'.map f).symm y ∈ toSet s := by
  change y ∈ τ'.map f '' toSet s ↔ _
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨_, hy, by simp⟩⟩
@[simp] theorem map_ofPrin (j : Fin b) (f : ∀ k, B k ≃ B' k) (x : B j) :
    (prin j : EchelonScheme a b).map f (ofPrin (A := A) (B := B) x) = ofPrin (f j x) := rfl
@[simp] theorem map_ofAux {i : Fin a} (f : ∀ j, B j ≃ B' j) (x : A i) :
    (aux i : EchelonScheme a b).map f (ofAux (A := A) (B := B) x) = ofAux x := rfl
@[simp] theorem map_ofProd {τ₁ τ₂ : EchelonScheme a b} (f : ∀ j, B j ≃ B' j)
    (p : τ₁.eval A B × τ₂.eval A B) :
    (prod τ₁ τ₂).map f (ofProd p) = ofProd (τ₁.map f p.1, τ₂.map f p.2) := rfl
@[simp] theorem map_ofSet {τ' : EchelonScheme a b} (f : ∀ j, B j ≃ B' j)
    (s : Set (τ'.eval A B)) :
    (power τ').map f (ofSet s) = ofSet (τ'.map f '' s) := rfl
@[simp] theorem toProd_map {τ₁ τ₂ : EchelonScheme a b} (f : ∀ j, B j ≃ B' j)
    (p : (prod τ₁ τ₂).eval A B) :
    toProd ((prod τ₁ τ₂).map f p) = (τ₁.map f (toProd p).1, τ₂.map f (toProd p).2) := rfl
theorem toSet_map {τ' : EchelonScheme a b} (f : ∀ j, B j ≃ B' j)
    (s : (power τ').eval A B) :
    toSet ((power τ').map f s) = τ'.map f '' toSet s := rfl
/-- Transport along identity bijections is the identity equivalence. -/
@[simp] theorem map_refl (τ : EchelonScheme a b) :
    τ.map (A := A) (fun j ↦ Equiv.refl (B j)) = Equiv.refl (τ.eval A B) := by
  induction τ with
  | aux _ | prin _ => ext; rfl
  | prod _ _ h₁ h₂ =>
    exact Equiv.ext fun ⟨x, y⟩ ↦ Prod.ext (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ y)
  | power τ' h =>
    exact Equiv.ext fun s ↦ by change τ'.map _ '' s = s; rw [h]; exact Set.image_id s
/-- Transport is functorial with respect to composition of bijections. -/
@[simp] theorem map_trans (τ : EchelonScheme a b) {B₂ : Fin b → Type*}
    (f : ∀ j, B j ≃ B' j) (g : ∀ j, B' j ≃ B₂ j) :
    τ.map (A := A) (fun j ↦ (f j).trans (g j)) = (τ.map f).trans (τ.map g) := by
  induction τ with
  | aux _ | prin _ => ext; rfl
  | prod _ _ h₁ h₂ =>
    exact Equiv.ext fun ⟨x, y⟩ ↦ Prod.ext (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ y)
  | power τ' h =>
    exact Equiv.ext fun s ↦ by
      change τ'.map _ '' toSet s = τ'.map g '' (τ'.map f '' toSet s); rw [h, Set.image_image]; rfl
/-- Transport commutes with inversion of bijections. -/
@[simp] theorem map_symm (τ : EchelonScheme a b) (f : ∀ j, B j ≃ B' j) :
    τ.map (A := A) (fun j ↦ (f j).symm) = (τ.map f).symm := by
  ext x; apply (τ.map f).injective
  rw [Equiv.apply_symm_apply, ← Equiv.trans_apply, ← map_trans]
  simp [Equiv.symm_trans_self]
/-- Applying `τ.map f` after its inverse `(τ.map f).symm` is the identity. -/
theorem map_apply_symm_apply (τ : EchelonScheme a b) (f : ∀ j, B j ≃ B' j) (y : τ.eval A B') :
    τ.map (A := A) f ((τ.map f).symm y) = y := (τ.map f).apply_symm_apply y
/-- Applying `(τ.map f).symm` after `τ.map f` is the identity. -/
theorem map_symm_apply_apply (τ : EchelonScheme a b) (f : ∀ j, B j ≃ B' j) (x : τ.eval A B) :
    (τ.map (A := A) f).symm (τ.map f x) = x := (τ.map f).symm_apply_apply x
end EchelonScheme
open EchelonScheme (ofAux ofPrin ofProd ofSet toProd toSet)

/-- Bourbaki-style species of structure `Σ = ⟨A, B, τ, σ, α⟩` with transportable axioms. -/
structure SpeciesOfStructure (a b : ℕ) where
  /-- Fixed auxiliary base sets `A₁, ..., Aₐ`. -/
  A : Fin a → Type u
  /-- Echelon construction scheme `τ` typing `σ ∈ τ(A, B)`. -/
  scheme : EchelonScheme a b
  /-- Axiom set `{σ | α(A, B, σ)}` evaluated on principal base sets `B`. -/
  axiomSet : ∀ (B : Fin b → Type v), Set (scheme.eval A B)
  /-- Transportability postulate: `α(A, B, σ) ↔ α(A, B', τ(f)(σ))`. -/
  transportable : ∀ {B B' : Fin b → Type v} (f : ∀ j, B j ≃ B' j) (σ : scheme.eval A B),
    σ ∈ axiomSet B ↔ scheme.map f σ ∈ axiomSet B'

namespace SpeciesOfStructure

/-- Axiom predicate `α(A, B, σ)` evaluated on principal base sets `B` and structure `σ`. -/
@[expose, reducible] def axiomPred {a b : ℕ} (S : SpeciesOfStructure.{u, v} a b)
    (B : Fin b → Type v) (σ : S.scheme.eval S.A B) : Prop :=
  σ ∈ S.axiomSet B

theorem axiomPred_def {a b : ℕ} (S : SpeciesOfStructure.{u, v} a b)
    (B : Fin b → Type v) (σ : S.scheme.eval S.A B) :
    S.axiomPred B σ = (σ ∈ S.axiomSet B) := rfl

end SpeciesOfStructure
theorem transport_iff_of_fwd {a b : ℕ} {A : Fin a → Type u} (τ : EchelonScheme a b)
    (P : ∀ (B : Fin b → Type v), τ.eval A B → Prop)
    (fwd : ∀ {B₁ B₂ : Fin b → Type v} (g : ∀ j, B₁ j ≃ B₂ j) {σ}, P B₁ σ → P B₂ (τ.map g σ))
    {B B' : Fin b → Type v} (f : ∀ j, B j ≃ B' j) (σ : τ.eval A B) :
    P B σ ↔ P B' (τ.map f σ) := ⟨fwd f, fun h' ↦ by simpa using fwd (fun j ↦ (f j).symm) h'⟩
/-- Empty family of auxiliary base sets `Fin 0 → Type 0`. -/
@[expose, reducible] def emptyAux : Fin 0 → Type 0 := fun i ↦ i.elim0

/-! ### Topological space and strict-ordered set examples -/
section Examples
variable {B B' : Fin 1 → Type v}
/-- Echelon scheme `𝒫(𝒫(B₁))` for a topological space on a single principal base set `B₁`. -/
@[expose, reducible] def topoScheme : EchelonScheme 0 1 := .power (.power (.prin 0))
/-- Decode `σ : topoScheme.eval emptyAux B` as a family of subsets of `B 0`. -/
@[expose] def topoOpenSets (σ : topoScheme.eval emptyAux B) : Set (Set (B 0)) :=
  {s | ofSet (ofPrin '' s) ∈ toSet σ}
@[simp] theorem mem_topoOpenSets_map (f : ∀ j, B j ≃ B' j) (σ : topoScheme.eval emptyAux B)
    (s' : Set (B' 0)) :
    s' ∈ topoOpenSets (topoScheme.map f σ) ↔ (f 0).symm '' s' ∈ topoOpenSets σ := by
  simp only [topoOpenSets, Set.mem_ofPred_eq, EchelonScheme.mem_toSet_map,
    ← EchelonScheme.map_symm, EchelonScheme.map_ofSet]
  rw [Set.image_image, Set.image_image]; simp only [EchelonScheme.map_ofPrin]
/-- Topology axioms on `σ : topoScheme.eval emptyAux B`. -/
def IsTopoStruct (B : Fin 1 → Type v) (σ : topoScheme.eval emptyAux B) : Prop :=
  Set.univ ∈ topoOpenSets σ ∧
  (∀ s ∈ topoOpenSets σ, ∀ t ∈ topoOpenSets σ, s ∩ t ∈ topoOpenSets σ) ∧
  (∀ S ⊆ topoOpenSets σ, ⋃₀ S ∈ topoOpenSets σ)
theorem isTopoStruct_def (B : Fin 1 → Type v) (σ : topoScheme.eval emptyAux B) :
    IsTopoStruct B σ = (Set.univ ∈ topoOpenSets σ ∧
      (∀ s ∈ topoOpenSets σ, ∀ t ∈ topoOpenSets σ, s ∩ t ∈ topoOpenSets σ) ∧
      (∀ S ⊆ topoOpenSets σ, ⋃₀ S ∈ topoOpenSets σ)) := by unfold IsTopoStruct; rfl
/-- Transportability of the topology axioms under arbitrary bijections. -/
theorem isTopoStruct_transportable (f : ∀ j, B j ≃ B' j) (σ : topoScheme.eval emptyAux B) :
    IsTopoStruct B σ ↔ IsTopoStruct B' (topoScheme.map f σ) :=
  transport_iff_of_fwd topoScheme IsTopoStruct (fun g _ h ↦
    ⟨(mem_topoOpenSets_map g _ _).mpr (by simpa [(g 0).symm.surjective] using h.1),
     fun _ hs' _ ht' ↦ (mem_topoOpenSets_map g _ _).mpr <|
       (Set.image_inter (g 0).symm.injective).symm ▸ h.2.1 _ ((mem_topoOpenSets_map g _ _).mp
         hs') _ ((mem_topoOpenSets_map g _ _).mp ht'),
     fun _ hS' ↦ (mem_topoOpenSets_map g _ _).mpr <| Set.image_sUnion.symm ▸
       h.2.2 _ fun _ ⟨_, hs', e⟩ ↦ e ▸ (mem_topoOpenSets_map g _ _).mp (hS' hs')⟩) f σ
/-- Species of topological spaces `⟨∅, B₁, 𝒫(𝒫(B₁)), σ, α_top⟩`. -/
@[expose] def topoSpecies : SpeciesOfStructure.{0, v} 0 1 where
  A := emptyAux; scheme := topoScheme
  axiomSet := fun B ↦ {σ | IsTopoStruct B σ}; transportable := isTopoStruct_transportable
/-- Structural element in `topoScheme` induced by a Mathlib `TopologicalSpace X`. -/
def topoStructure (X : Type v) [TopologicalSpace X] : topoScheme.eval emptyAux (fun _ ↦ X) :=
  ofSet ((fun s : Set X ↦ ofSet (ofPrin '' s)) '' {s : Set X | IsOpen s})
@[simp] theorem mem_topoOpenSets_topoStructure (X : Type v) [TopologicalSpace X] (s : Set X) :
    s ∈ topoOpenSets (topoStructure X) ↔ IsOpen s := by
  refine ⟨fun ⟨t, ht, hst⟩ ↦ ?_, fun hs ↦ ⟨s, hs, rfl⟩⟩; suffices t = s from this ▸ ht
  ext x; simpa [Set.mem_image, EchelonScheme.ofPrin_injective.eq_iff] using
    congrArg (fun u ↦ ofPrin (a := 0) (A := emptyAux) x ∈ toSet u) hst
/-- Every Mathlib `TopologicalSpace X` satisfies `topoSpecies.axiomPred`. -/
theorem topoStructure_mem_axiomPred (X : Type v) [TopologicalSpace X] :
    topoSpecies.axiomPred (fun _ ↦ X) (topoStructure X) := by
  change IsTopoStruct _ _; rw [isTopoStruct_def]; simp only [mem_topoOpenSets_topoStructure]
  exact ⟨isOpen_univ, fun _ hs _ ht ↦ hs.inter ht,
    fun _ hS ↦ isOpen_sUnion fun _ hs ↦ (mem_topoOpenSets_topoStructure X _).mp (hS hs)⟩
/-- Reconstruct a Mathlib `TopologicalSpace X` from any structure satisfying `topoSpecies`. -/
@[instance_reducible] def topologicalSpaceOfTopoStruct {X : Type v}
    {σ : topoScheme.eval emptyAux (fun _ ↦ X)} (h : topoSpecies.axiomPred (fun _ ↦ X) σ) :
    TopologicalSpace X :=
  ⟨(· ∈ topoOpenSets σ), h.1, fun _ _ hs ht ↦ h.2.1 _ hs _ ht, fun _ hS ↦ h.2.2 _ hS⟩
/-- Echelon scheme `𝒫(B₁ × B₁)` for a strict order relation `<` on `B₁`. -/
@[expose, reducible] def strictOrderScheme : EchelonScheme 0 1 :=
  .power (.prod (.prin 0) (.prin 0))
/-- Decode `σ : strictOrderScheme.eval emptyAux B` as a binary relation on `B 0`. -/
@[expose] def strictOrderRel (σ : strictOrderScheme.eval emptyAux B) (x y : B 0) : Prop :=
  ofProd (ofPrin x, ofPrin y) ∈ toSet σ
@[simp] theorem strictOrderRel_map (f : ∀ j, B j ≃ B' j) (σ : strictOrderScheme.eval emptyAux B)
    (x y : B' 0) : strictOrderRel (strictOrderScheme.map f σ) x y ↔
      strictOrderRel σ ((f 0).symm x) ((f 0).symm y) := by
  simp only [strictOrderRel, EchelonScheme.mem_toSet_map, ← EchelonScheme.map_symm]; rfl
/-- Strict partial order axioms (`IsStrictOrder`) on `σ : strictOrderScheme.eval emptyAux B`. -/
def IsStrictOrderStruct (B : Fin 1 → Type v) (σ : strictOrderScheme.eval emptyAux B) : Prop :=
  IsStrictOrder (B 0) (strictOrderRel σ)
/-- Transportability of the strict order axioms under arbitrary bijections. -/
theorem isStrictOrderStruct_transportable (f : ∀ j, B j ≃ B' j)
    (σ : strictOrderScheme.eval emptyAux B) :
    IsStrictOrderStruct B σ ↔ IsStrictOrderStruct B' (strictOrderScheme.map f σ) :=
  transport_iff_of_fwd strictOrderScheme IsStrictOrderStruct (fun g _ h ↦
    { irrefl := fun x hx ↦ h.irrefl _ ((strictOrderRel_map g _ x x).mp hx)
      trans := fun _ _ _ hxy hyz ↦ (strictOrderRel_map g _ _ _).mpr <| h.trans _ _ _
        ((strictOrderRel_map g _ _ _).mp hxy) ((strictOrderRel_map g _ _ _).mp hyz) }) f σ
/-- Species of strict-ordered sets `⟨∅, B₁, 𝒫(B₁ × B₁), <, α_ord⟩`. -/
@[expose] def strictOrderSpecies : SpeciesOfStructure.{0, v} 0 1 where
  A := emptyAux; scheme := strictOrderScheme
  axiomSet := fun B ↦ {σ | IsStrictOrderStruct B σ}
  transportable := isStrictOrderStruct_transportable
/-- Structural relation in `strictOrderScheme` induced by `<` on `X`. -/
def strictOrderStructure (X : Type v) [LT X] : strictOrderScheme.eval emptyAux (fun _ ↦ X) :=
  ofSet {p | (toProd p).1.down < (toProd p).2.down}
/-- Every strict order `IsStrictOrder X (· < ·)` satisfies `strictOrderSpecies.axiomPred`. -/
theorem strictOrderStructure_mem_axiomPred (X : Type v) [LT X] [h : IsStrictOrder X (· < ·)] :
    strictOrderSpecies.axiomPred (fun _ ↦ X) (strictOrderStructure X) := h
/-- Recover `IsStrictOrder X` from a structure satisfying `strictOrderSpecies`. -/
theorem isStrictOrder_of_strictOrderStruct {X : Type v}
    {σ : strictOrderScheme.eval emptyAux (fun _ ↦ X)}
    (h : strictOrderSpecies.axiomPred (fun _ ↦ X) σ) : IsStrictOrder X (strictOrderRel σ) := h
end Examples

/-! ### Automorphism groups and categoricity -/
/-- Automorphism group `Aut(A, B, σ)` of principal-base bijections preserving `σ`. -/
@[expose, reducible] def AutGroup {a b : ℕ} (A : Fin a → Type u) (B : Fin b → Type v)
    (τ : EchelonScheme a b) (σ : τ.eval A B) : Type v :=
  {f : ∀ j, B j ≃ B j // τ.map f σ = σ}

namespace AutGroup
variable {a b : ℕ} {A : Fin a → Type u} {B : Fin b → Type v} {τ : EchelonScheme a b}
  {σ : τ.eval A B}
@[ext] theorem ext {f g : AutGroup A B τ σ} (h : ∀ j x, f.1 j x = g.1 j x) : f = g :=
  Subtype.ext (funext fun j ↦ Equiv.ext (h j))
/-- Group structure on `AutGroup A B τ σ` with `(f * g).1 j x = f.1 j (g.1 j x)`. -/
instance instGroupAutGroup (A : Fin a → Type u) (B : Fin b → Type v) (τ : EchelonScheme a b)
    (σ : τ.eval A B) : Group (AutGroup A B τ σ) :=
  { mul := fun f g ↦ ⟨fun j ↦ (g.1 j).trans (f.1 j),
      by rw [EchelonScheme.map_trans]; simp [g.2, f.2]⟩
    one := ⟨fun j ↦ Equiv.refl (B j), by rw [EchelonScheme.map_refl]; rfl⟩
    inv := fun f ↦ ⟨fun j ↦ (f.1 j).symm,
      by rw [EchelonScheme.map_symm]; exact (Equiv.symm_apply_eq _).mpr f.2.symm⟩
    mul_assoc := fun _ _ _ ↦ by ext; rfl, one_mul := fun _ ↦ by ext; rfl
    mul_one := fun _ ↦ by ext; rfl
    inv_mul_cancel := fun f ↦ by ext j x; change (f.1 j).symm (f.1 j x) = x; simp }
@[simp] theorem one_apply (j : Fin b) (x : B j) : ((1 : AutGroup A B τ σ).1 j) x = x := rfl
@[simp] theorem mul_apply (f g : AutGroup A B τ σ) (j : Fin b) (x : B j) :
    ((f * g).1 j) x = f.1 j (g.1 j x) := rfl
@[simp] theorem inv_apply (f : AutGroup A B τ σ) (j : Fin b) (x : B j) :
    ((f⁻¹).1 j) x = (f.1 j).symm x := rfl
theorem map_eq (f : AutGroup A B τ σ) : τ.map f.1 σ = σ := f.2
end AutGroup

/-- Categoricity isomorphism: any structural isomorphism `h : ∀ j, B₁ j ≃ B₂ j` sending `σ₁` to
`σ₂` induces a group isomorphism `Aut(A, B₁, σ₁) ≃* Aut(A, B₂, σ₂)` via conjugation. -/
def autGroup_equiv_of_categorical {a b : ℕ} {A : Fin a → Type u} {B₁ : Fin b → Type v}
    {B₂ : Fin b → Type w} {τ : EchelonScheme a b} {σ₁ : τ.eval A B₁} {σ₂ : τ.eval A B₂}
    (h : ∀ j, B₁ j ≃ B₂ j) (hσ : τ.map h σ₁ = σ₂) :
    AutGroup A B₁ τ σ₁ ≃* AutGroup A B₂ τ σ₂ :=
  { toFun := fun f ↦ ⟨fun j ↦ (h j).symm.trans ((f.1 j).trans (h j)),
      by simp [Equiv.trans_apply, ← hσ, f.2]⟩
    invFun := fun g ↦ ⟨fun j ↦ (h j).trans ((g.1 j).trans (h j).symm), by
      simp only [EchelonScheme.map_trans, EchelonScheme.map_symm, Equiv.trans_apply, hσ, g.2]
      rw [← hσ, Equiv.symm_apply_apply]⟩
    left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
    map_mul' := fun f₁ f₂ ↦ by ext j x; change h j (f₁.1 j (f₂.1 j ((h j).symm x))) = _; simp }
@[simp] theorem autGroup_equiv_of_categorical_apply {a b : ℕ} {A : Fin a → Type u}
    {B₁ : Fin b → Type v} {B₂ : Fin b → Type w} {τ : EchelonScheme a b}
    {σ₁ : τ.eval A B₁} {σ₂ : τ.eval A B₂} (h : ∀ j, B₁ j ≃ B₂ j) (hσ : τ.map h σ₁ = σ₂)
    (f : AutGroup A B₁ τ σ₁) (j : Fin b) (x : B₂ j) :
    ((autGroup_equiv_of_categorical h hσ f).1 j) x = h j (f.1 j ((h j).symm x)) := by
  unfold autGroup_equiv_of_categorical; rfl

/-- A species of structure `S` is *categorical* (`SSPDRevision.tex`, L1004) if any two
structures `(B₁, σ₁)` and `(B₂, σ₂)` satisfying `S.axiomPred` are isomorphic. -/
def SpeciesOfStructure.IsCategorical {a b : ℕ} (S : SpeciesOfStructure.{u, v} a b) : Prop :=
  ∀ (B₁ B₂ : Fin b → Type v) (σ₁ : S.scheme.eval S.A B₁) (σ₂ : S.scheme.eval S.A B₂),
    S.axiomPred B₁ σ₁ → S.axiomPred B₂ σ₂ → ∃ f : ∀ j, B₁ j ≃ B₂ j, S.scheme.map f σ₁ = σ₂

theorem SpeciesOfStructure.isCategorical_iff {a b : ℕ} (S : SpeciesOfStructure.{u, v} a b) :
    S.IsCategorical ↔
      ∀ (B₁ B₂ : Fin b → Type v) (σ₁ : S.scheme.eval S.A B₁) (σ₂ : S.scheme.eval S.A B₂),
        S.axiomPred B₁ σ₁ → S.axiomPred B₂ σ₂ → ∃ f : ∀ j, B₁ j ≃ B₂ j, S.scheme.map f σ₁ = σ₂ :=
  Iff.rfl

/-- For a categorical species of structure `S`, the automorphism group `Aut(A, B, σ)` is unique
up to group isomorphism (`SSPDRevision.tex`, L1003–1005). -/
theorem nonempty_autGroup_mulEquiv_of_categorical {a b : ℕ}
    (S : SpeciesOfStructure.{u, v} a b) (hcat : S.IsCategorical)
    {B₁ B₂ : Fin b → Type v} {σ₁ : S.scheme.eval S.A B₁} {σ₂ : S.scheme.eval S.A B₂}
    (h₁ : S.axiomPred B₁ σ₁) (h₂ : S.axiomPred B₂ σ₂) :
    Nonempty (AutGroup S.A B₁ S.scheme σ₁ ≃* AutGroup S.A B₂ S.scheme σ₂) := by
  obtain ⟨f, hf⟩ := hcat B₁ B₂ σ₁ σ₂ h₁ h₂
  exact ⟨autGroup_equiv_of_categorical f hf⟩

/-! ### Ohm's species `ΣO` and positive dilation automorphisms -/
/-- Auxiliary base set family `A₁ = ℝ` for Ohm's species `ΣO`. -/
@[expose, reducible] def ohmAux : Fin 1 → Type 0 := fun _ ↦ ℝ
/-- Principal base set family `B = ⟨𝒰, ℐ, 𝖱⟩` for Ohm's species `ΣO`. -/
@[expose, reducible] def ohmPrincipal (U I Resistors : Type v) : Fin 3 → Type v
  | 0 => U | 1 => I | 2 => Resistors
/-- Auxiliary scheme `τ_ℝ` encoding `(ℝ_{>0}, +, ·)` on `A₁ = ℝ`. -/
@[expose, reducible] def realRelScheme : EchelonScheme 1 3 :=
  (EchelonScheme.power (.aux 0)).prod
    ((EchelonScheme.power (.prod (.aux 0) (.prod (.aux 0) (.aux 0)))).prod
      (EchelonScheme.power (.prod (.aux 0) (.prod (.aux 0) (.aux 0)))))
/-- Echelon scheme `τ_U` / `τ_I` (`strucU`) encoding `(W_{>0}, +, ·)` on `B_j`. -/
@[expose, reducible] def vecSpaceScheme (j : Fin 3) : EchelonScheme 1 3 :=
  (EchelonScheme.power (.prin j)).prod
    ((EchelonScheme.power (.prod (.prin j) (.prod (.prin j) (.prin j)))).prod
      (EchelonScheme.power (.prod (.aux 0) (.prod (.prin j) (.prin j)))))
/-- Measurement scheme `τ_B = 𝒫(𝖱 × 𝒰 × ℐ)` (`gamma`) for Ohm's law. -/
@[expose, reducible] def ohmMeasScheme : EchelonScheme 1 3 :=
  EchelonScheme.power (.prod (.prin 2) (.prod (.prin 0) (.prin 1)))
/-- Complete echelon scheme `τ = τ_ℝ × τ_U × τ_I × τ_B` for Ohm's species `ΣO`. -/
@[expose, reducible] def ohmScheme : EchelonScheme 1 3 :=
  realRelScheme.prod ((vecSpaceScheme 0).prod ((vecSpaceScheme 1).prod ohmMeasScheme))
/-- Extract `(σ_ℝ, σ_U, σ_I, σ_B)` components from `σ : ohmScheme.eval ohmAux B`. -/
@[expose] def ohmParts {B : Fin 3 → Type v} (σ : ohmScheme.eval ohmAux B) :
    realRelScheme.eval ohmAux B × (vecSpaceScheme 0).eval ohmAux B ×
      (vecSpaceScheme 1).eval ohmAux B × ohmMeasScheme.eval ohmAux B := σ
/-- Positive ray subset `W_{>0} ⊆ B_j` encoded in `σ_j`. -/
@[expose] def vecPosSet {j : Fin 3} {B : Fin 3 → Type v}
    (σj : (vecSpaceScheme j).eval ohmAux B) : Set (B j) :=
  {w | ofPrin w ∈ toSet (toProd σj).1}
/-- Addition graph on `B_j` encoded in `σ_j`. -/
@[expose] def vecAddSet {j : Fin 3} {B : Fin 3 → Type v}
    (σj : (vecSpaceScheme j).eval ohmAux B) : Set (B j × B j × B j) :=
  {p | ofProd (ofPrin p.1, ofProd (ofPrin p.2.1, ofPrin p.2.2)) ∈ toSet (toProd (toProd σj).2).1}
/-- Scalar multiplication graph on `B_j` encoded in `σ_j`. -/
@[expose] def vecSmulSet {j : Fin 3} {B : Fin 3 → Type v}
    (σj : (vecSpaceScheme j).eval ohmAux B) : Set (ℝ × B j × B j) :=
  {p | ofProd (ofAux p.1, ofProd (ofPrin p.2.1, ofPrin p.2.2)) ∈ toSet (toProd (toProd σj).2).2}
/-- Measurement subset `γ ⊆ B₂ × B₀ × B₁` encoded in `σ_B`. -/
@[expose] def ohmMeasSet {B : Fin 3 → Type v} (σB : ohmMeasScheme.eval ohmAux B) :
    Set (B 2 × B 0 × B 1) :=
  {p | ofProd (ofPrin p.1, ofProd (ofPrin p.2.1, ofPrin p.2.2)) ∈ toSet σB}

/-- Canonical structural component `σ_ℝ = (ℝ_{>0}, +, ·)` on `A₁ = ℝ`. -/
def canonSigmaReal {B : Fin 3 → Type v} : realRelScheme.eval ohmAux B :=
  ofProd (ofSet {x | 0 < x.down}, ofProd (ofSet {p | p.2.2.down = p.1.down + p.2.1.down},
    ofSet {p | p.2.2.down = p.1.down * p.2.1.down}))
private theorem realRelScheme_map {B : Fin 3 → Type v} {B' : Fin 3 → Type w}
    (f : ∀ j, B j ≃ B' j) :
    realRelScheme.map f (canonSigmaReal (B := B)) = canonSigmaReal (B := B') := by
  refine Prod.ext (Set.ext fun _ ↦ ?_) (Prod.ext (Set.ext fun _ ↦ ?_) (Set.ext fun _ ↦ ?_)) <;>
    exact (EchelonScheme.mem_toSet_map _ f _ _).trans Iff.rfl
/-- Compatibility of `[AddCommGroup (B j)] [Module ℝ (B j)]` and `IsOneDimPosRay` with `σ_j`. -/
def MatchesVecSpaceOps {j : Fin 3} {B : Fin 3 → Type v} [AddCommGroup (B j)] [Module ℝ (B j)]
    (σj : (vecSpaceScheme j).eval ohmAux B) : Prop :=
  vecAddSet σj = {p | p.2.2 = p.1 + p.2.1} ∧ vecSmulSet σj = {p | p.2.2 = p.1 • p.2.1} ∧
  IsOneDimPosRay (vecPosSet σj)
/-- Axiom predicate `α = α_ℝ ∧ α_U ∧ α_I ∧ α_B` of Ohm's species `ΣO`. -/
def IsOhmStructure (B : Fin 3 → Type v) (σ : ohmScheme.eval ohmAux B) : Prop :=
  (ohmParts σ).1 = canonSigmaReal ∧
  ∃ (hAddU : AddCommGroup (B 0)) (hModU : @Module ℝ (B 0) _ hAddU.toAddCommMonoid)
    (hAddI : AddCommGroup (B 1)) (hModI : @Module ℝ (B 1) _ hAddI.toAddCommMonoid),
    @MatchesVecSpaceOps 0 B hAddU hModU (ohmParts σ).2.1 ∧
    @MatchesVecSpaceOps 1 B hAddI hModI (ohmParts σ).2.2.1 ∧
    ∃ T : OhmTheory (B 0) (B 1) (B 2),
      T.PU = vecPosSet (ohmParts σ).2.1 ∧ T.PI = vecPosSet (ohmParts σ).2.2.1 ∧
      ohmMeasSet (ohmParts σ).2.2.2 =
        {p | ∃ hu : p.2.1 ∈ T.PU, ∃ hi : p.2.2 ∈ T.PI, (p.1, ⟨p.2.1, hu⟩, ⟨p.2.2, hi⟩) ∈ T.gamma}

theorem isOneDimPosRay_image_linearEquiv {W W' : Type v} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W'] [Module ℝ W'] (e : W ≃ₗ[ℝ] W') {P : Set W} (hP : IsOneDimPosRay P) :
    IsOneDimPosRay (e '' P) := by
  obtain ⟨g, hgP, hg0, hgen⟩ := hP.exists_generator
  refine ⟨by rw [← LinearEquiv.finrank_eq e, hP.finrank_eq_one], e g, ⟨g, hgP, rfl⟩,
    fun h0 ↦ hg0 (e.injective (by simpa using h0)), fun w' ↦ ⟨fun ⟨w, hw, hw'⟩ ↦
      let ⟨c, hc, h⟩ := (hgen w).mp hw; ⟨c, hc, hw' ▸ h ▸ map_smul e c g⟩,
      fun ⟨c, hc, hw'⟩ ↦ ⟨c • g, (hgen _).mpr ⟨c, hc, rfl⟩, by rw [map_smul, ← hw']⟩⟩⟩
private theorem isMonotoneLinearMap_conj {U U' I I' : Type v} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup U'] [Module ℝ U'] [AddCommGroup I] [Module ℝ I] [AddCommGroup I']
    [Module ℝ I'] (eU : U ≃ₗ[ℝ] U') (eI : I ≃ₗ[ℝ] I') {PU : Set U} {PI : Set I}
    {m : I →ₗ[ℝ] U} (hm : IsMonotoneLinearMap PU PI m) :
    IsMonotoneLinearMap (eU '' PU) (eI '' PI)
      (eU.toLinearMap.comp (m.comp eI.symm.toLinearMap)) := by
  rw [isMonotoneLinearMap_iff] at hm ⊢
  rw [LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    Set.image_comp, Set.image_comp, ← Set.image_comp (⇑eI.symm) (⇑eI)]; simp [hm]
private def transportOhmTheory {U I R U' I' R' : Type v}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup I] [Module ℝ I]
    [AddCommGroup U'] [Module ℝ U'] [AddCommGroup I'] [Module ℝ I']
    (eU : U ≃ₗ[ℝ] U') (eI : I ≃ₗ[ℝ] I') (eR : R ≃ R') (T : OhmTheory U I R) :
    OhmTheory U' I' R' where
  PU := eU '' T.PU; PI := eI '' T.PI
  posRay_U := isOneDimPosRay_image_linearEquiv eU T.posRay_U
  posRay_I := isOneDimPosRay_image_linearEquiv eI T.posRay_I
  gamma := {p | ∃ (hu : eU.symm p.2.1.1 ∈ T.PU) (hi : eI.symm p.2.2.1 ∈ T.PI),
    (eR.symm p.1, ⟨eU.symm p.2.1.1, hu⟩, ⟨eI.symm p.2.2.1, hi⟩) ∈ T.gamma}
  axiom1 _ _ h := eR.symm.injective <| T.axiom1 _ _ <| Set.ext fun ⟨u, i⟩ ↦ by
    simpa using congrArg (fun s ↦ (⟨eU u.1, u.1, u.2, rfl⟩, ⟨eI i.1, i.1, i.2, rfl⟩) ∈ s) h
  axiom2_nonempty := let ⟨⟨ρ, u, i⟩, h⟩ := T.axiom2_nonempty
    ⟨(eR ρ, ⟨eU u.1, u.1, u.2, rfl⟩, ⟨eI i.1, i.1, i.2, rfl⟩), by simpa using h⟩
  axiom2_fwd ρ' := let ⟨m, hm, hiff⟩ := T.axiom2_fwd (eR.symm ρ')
    ⟨eU.toLinearMap.comp (m.comp eI.symm.toLinearMap), isMonotoneLinearMap_conj eU eI hm,
      fun ⟨_, u, hu, rfl⟩ ⟨_, i, hi, rfl⟩ ↦ by
        simpa [hu, hi, eU.symm_apply_eq] using hiff ⟨u, hu⟩ ⟨i, hi⟩⟩
  axiom2_bwd m' hm' :=
    let ⟨ρ, hρ⟩ := T.axiom2_bwd (eU.symm.toLinearMap.comp (m'.comp eI.toLinearMap)) <| by
      simpa [Set.image_image] using isMonotoneLinearMap_conj eU.symm eI.symm hm'
    ⟨eR ρ, fun ⟨_, u, hu, rfl⟩ ⟨_, i, hi, rfl⟩ ↦
      by simpa [hu, hi, eU.eq_symm_apply] using hρ ⟨u, hu⟩ ⟨i, hi⟩⟩
private theorem vecPosSet_map {B B' : Fin 3 → Type v} (f : ∀ k, B k ≃ B' k) (j : Fin 3)
    (σj : (vecSpaceScheme j).eval ohmAux B) :
    vecPosSet ((vecSpaceScheme j).map f σj) = f j '' vecPosSet σj := Set.ext fun w' ↦ by
  change ofPrin w' ∈ toSet ((EchelonScheme.power (.prin j)).map f (toProd σj).1) ↔ _
  rw [EchelonScheme.mem_toSet_map, ← EchelonScheme.map_symm, EchelonScheme.map_ofPrin]
  exact ⟨fun hw ↦ ⟨_, hw, (f j).apply_symm_apply _⟩,
    fun ⟨_, hw, h⟩ ↦ by rwa [← h, (f j).symm_apply_apply]⟩
private theorem matchesVecSpaceOps_transport {B B' : Fin 3 → Type v} (f : ∀ j, B j ≃ B' j)
    (j : Fin 3) [AddCommGroup (B j)] [Module ℝ (B j)] [AddCommGroup (B' j)] [Module ℝ (B' j)]
    (e : B j ≃ₗ[ℝ] B' j) (he : ∀ x, e x = f j x)
    {σj : (vecSpaceScheme j).eval ohmAux B} (h : MatchesVecSpaceOps σj) :
    MatchesVecSpaceOps ((vecSpaceScheme j).map f σj) := by
  have hs : ∀ x', e.symm x' = (f j).symm x' :=
    fun x' ↦ e.injective (by rw [e.apply_symm_apply, he, (f j).apply_symm_apply])
  refine ⟨Set.ext fun ⟨x, y, z⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_,
    Set.ext fun ⟨c, x, z⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_,
    by rw [vecPosSet_map, show f j '' vecPosSet σj = e '' vecPosSet σj by ext w; simp [he]]
       exact isOneDimPosRay_image_linearEquiv e h.2.2⟩
  · change ((f j).symm x, (f j).symm y, (f j).symm z) ∈ vecAddSet σj ↔ _
    rw [h.1]; simp [← hs, ← map_add]
  · change (c, (f j).symm x, (f j).symm z) ∈ vecSmulSet σj ↔ _
    rw [h.2.1]; simp [← hs, ← map_smul]
private theorem isOhmStructure_transport_fwd {B B' : Fin 3 → Type v} (f : ∀ j, B j ≃ B' j)
    {σ : ohmScheme.eval ohmAux B} (h : IsOhmStructure B σ) :
    IsOhmStructure B' (ohmScheme.map f σ) := by
  rcases h with ⟨hR, hAU, hMU, hAI, hMI, hPUm, hPIm, T, hTU, hTI, hγ⟩
  refine ⟨by change realRelScheme.map f (ohmParts σ).1 = _; rw [hR, realRelScheme_map], ?_⟩
  let iAU' := (f 0).symm.addCommGroup; let iAI' := (f 1).symm.addCommGroup
  let eUA : B' 0 ≃+ B 0 := ⟨(f 0).symm, fun _ _ ↦ by change (f 0).symm (f 0 _) = _; simp⟩
  let eIA : B' 1 ≃+ B 1 := ⟨(f 1).symm, fun _ _ ↦ by change (f 1).symm (f 1 _) = _; simp⟩
  let iMU' := eUA.module ℝ; let eUL := (eUA.linearEquiv ℝ).symm
  let iMI' := eIA.module ℝ; let eIL := (eIA.linearEquiv ℝ).symm
  refine ⟨iAU', iMU', iAI', iMI',
    @matchesVecSpaceOps_transport _ _ f 0 hAU hMU iAU' iMU' eUL (fun _ ↦ rfl) _ hPUm,
    @matchesVecSpaceOps_transport _ _ f 1 hAI hMI iAI' iMI' eIL (fun _ ↦ rfl) _ hPIm,
    @transportOhmTheory _ _ _ _ _ _ hAU hMU hAI hMI iAU' iMU' iAI' iMI' eUL eIL (f 2) T,
    by change eUL '' T.PU = vecPosSet ((vecSpaceScheme 0).map f (ohmParts σ).2.1)
       rw [vecPosSet_map, ← hTU]; rfl,
    by change eIL '' T.PI = vecPosSet ((vecSpaceScheme 1).map f (ohmParts σ).2.2.1)
       rw [vecPosSet_map, ← hTI]; rfl, ?_⟩
  refine Set.ext fun ⟨ρ', u', i'⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
  change ((f 2).symm ρ', (f 0).symm u', (f 1).symm i') ∈ ohmMeasSet (ohmParts σ).2.2.2 ↔ _
  rw [hγ]; simp only [Set.mem_ofPred_eq, transportOhmTheory, Set.mem_image]
  exact ⟨fun ⟨hu, hi, hm⟩ ↦ ⟨⟨_, hu, (f 0).apply_symm_apply _⟩,
    ⟨_, hi, (f 1).apply_symm_apply _⟩, hu, hi, hm⟩, fun ⟨_, _, hu, hi, hm⟩ ↦ ⟨hu, hi, hm⟩⟩
/-- Transportability of Ohm's species axiom predicate under arbitrary principal bijections. -/
theorem isOhmStructure_transportable {B B' : Fin 3 → Type v} (f : ∀ j, B j ≃ B' j)
    (σ : ohmScheme.eval ohmAux B) :
    IsOhmStructure B σ ↔ IsOhmStructure B' (ohmScheme.map f σ) :=
  transport_iff_of_fwd ohmScheme IsOhmStructure isOhmStructure_transport_fwd f σ
/-- Ohm's species of structure `ΣO = ⟨ℝ, ⟨𝒰, ℐ, 𝖱⟩, τ, σ, α⟩` (`L1007–1059`). -/
@[expose] def ohmSpecies : SpeciesOfStructure.{0, v} 1 3 where
  A := ohmAux; scheme := ohmScheme
  axiomSet := fun B ↦ {σ | IsOhmStructure B σ}; transportable := isOhmStructure_transportable

section OhmTheorySpecies
variable {U I Resistors : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup I] [Module ℝ I]
  (T : OhmTheory U I Resistors)
private def mkVecSpaceStruct {B : Fin 3 → Type v} (j : Fin 3) [AddCommGroup (B j)]
    [Module ℝ (B j)] (P : Set (B j)) : (vecSpaceScheme j).eval ohmAux B :=
  ofProd (ofSet {w | w.down ∈ P}, ofProd (ofSet {p | p.2.2.down = p.1.down + p.2.1.down},
    ofSet {p | p.2.2.down = p.1.down • p.2.1.down}))
/-- Structural element `σ_O = (σ_ℝ, σ_U, σ_I, σ_B)` induced by an `OhmTheory U I Resistors`. -/
def ohmStructure : ohmScheme.eval ohmAux (ohmPrincipal U I Resistors) :=
  ofProd (canonSigmaReal, ofProd (mkVecSpaceStruct 0 T.PU, ofProd (mkVecSpaceStruct 1 T.PI,
    ofSet {p | ∃ hu : p.2.1.down ∈ T.PU, ∃ hi : p.2.2.down ∈ T.PI,
      (p.1.down, ⟨p.2.1.down, hu⟩, ⟨p.2.2.down, hi⟩) ∈ T.gamma})))
theorem mem_ohmStructure_gamma (ρ : Resistors) (u : U) (i : I) :
    (ρ, u, i) ∈ ohmMeasSet (ohmParts (ohmStructure T)).2.2.2 ↔
      ∃ hu : u ∈ T.PU, ∃ hi : i ∈ T.PI, (ρ, ⟨u, hu⟩, ⟨i, hi⟩) ∈ T.gamma := by
  unfold ohmStructure ohmMeasSet ohmParts; rfl
/-- Every `OhmTheory U I Resistors` induces a structure satisfying `ohmSpecies.axiomPred`. -/
theorem ohmStructure_mem_axiomPred :
    ohmSpecies.axiomPred (ohmPrincipal U I Resistors) (ohmStructure T) := by
  unfold ohmStructure mkVecSpaceStruct
  exact ⟨rfl, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨rfl, rfl, T.posRay_U⟩, ⟨rfl, rfl, T.posRay_I⟩, T, rfl, rfl, rfl⟩
end OhmTheorySpecies

private noncomputable def posRayLinearEquiv {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {P₁ : Set W₁} {P₂ : Set W₂}
    (hP₁ : IsOneDimPosRay P₁) (hP₂ : IsOneDimPosRay P₂) : W₁ ≃ₗ[ℝ] W₂ :=
  let w₁ : W₁ := hP₁.nonempty.some
  let hw₁ : w₁ ∈ P₁ := hP₁.nonempty.some_mem
  let w₂ : W₂ := hP₂.nonempty.some
  let hw₂ : w₂ ∈ P₂ := hP₂.nonempty.some_mem
  let φ₁ := dualInv hP₁.finrank_eq_one w₁ (hP₁.ne_zero_of_mem hw₁)
  let φ₂ := dualInv hP₂.finrank_eq_one w₂ (hP₂.ne_zero_of_mem hw₂)
  { toFun := fun x ↦ φ₁ x • w₂
    invFun := fun y ↦ φ₂ y • w₁
    map_add' := fun x₁ x₂ ↦ by rw [map_add, add_smul]
    map_smul' := fun c x ↦ by rw [map_smul, smul_eq_mul, smul_smul, RingHom.id_apply]
    left_inv := fun x ↦ by
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hP₁.finrank_eq_one
        (hP₁.ne_zero_of_mem hw₁) x
      dsimp only
      rw [dualInv_apply_smul_self, dualInv_apply_smul_self]
    right_inv := fun y ↦ by
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hP₂.finrank_eq_one
        (hP₂.ne_zero_of_mem hw₂) y
      dsimp only
      rw [dualInv_apply_smul_self, dualInv_apply_smul_self] }

private theorem posRayLinearEquiv_image {W₁ W₂ : Type v} [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup W₂] [Module ℝ W₂] {P₁ : Set W₁} {P₂ : Set W₂}
    (hP₁ : IsOneDimPosRay P₁) (hP₂ : IsOneDimPosRay P₂) :
    posRayLinearEquiv hP₁ hP₂ '' P₁ = P₂ := by
  let w₁ : W₁ := hP₁.nonempty.some
  have hw₁ : w₁ ∈ P₁ := hP₁.nonempty.some_mem
  let w₂ : W₂ := hP₂.nonempty.some
  have hw₂ : w₂ ∈ P₂ := hP₂.nonempty.some_mem
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (hP₁.mem_iff_exists_pos_smul hw₁ x).mp hx
    change (dualInv hP₁.finrank_eq_one w₁ (hP₁.ne_zero_of_mem hw₁) (c • w₁)) • w₂ ∈ P₂
    rw [dualInv_apply_smul_self]
    exact hP₂.smul_mem hc hw₂
  · intro hy
    obtain ⟨c, hc, rfl⟩ := (hP₂.mem_iff_exists_pos_smul hw₂ y).mp hy
    refine ⟨c • w₁, hP₁.smul_mem hc hw₁, ?_⟩
    change (dualInv hP₁.finrank_eq_one w₁ (hP₁.ne_zero_of_mem hw₁) (c • w₁)) • w₂ = c • w₂
    rw [dualInv_apply_smul_self]

private theorem linEquivTensorDual_symm_congr {U₁ U₂ I₁ I₂ : Type v}
    [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₂] [Module ℝ U₂]
    [AddCommGroup I₁] [Module ℝ I₁] [AddCommGroup I₂] [Module ℝ I₂]
    [FiniteDimensional ℝ I₁] [FiniteDimensional ℝ I₂]
    (eU : U₁ ≃ₗ[ℝ] U₂) (eI : I₁ ≃ₗ[ℝ] I₂)
    (z : U₁ ⊗[ℝ] Module.Dual ℝ I₁) (i : I₁) :
    linEquivTensorDual.symm (TensorProduct.congr eU eI.dualMap.symm z) (eI i) =
      eU (linEquivTensorDual.symm z i) := by
  refine TensorProduct.inductionOn z ?_ ?_
  · intro u ι
    rw [TensorProduct.congr_tmul, linEquivTensorDual_symm_tmul,
      linEquivTensorDual_symm_tmul]
    change ι (eI.symm (eI i)) • eU u = eU (ι i • u)
    rw [eI.symm_apply_apply, map_smul]
  · intro a b ha hb
    simp only [map_add, LinearMap.add_apply]
    rw [ha, hb]

/-- **Categoricity of Ohm's species `ΣO`** (`SSPDRevision.tex`, L1003–1005, L1058): any two
structures satisfying `ohmSpecies.axiomPred` are isomorphic via 1D positive-ray equivalences on
voltage and current together with `resistanceMap` conjugation on resistors. -/
theorem ohmSpecies_isCategorical : ohmSpecies.{v}.IsCategorical := by
  intro B₁ B₂ σ₁ σ₂ h₁ h₂
  rcases h₁ with ⟨hR₁, hAU₁, hMU₁, hAI₁, hMI₁, hPU₁, hPI₁, T₁, hTU₁, hTI₁, hγ₁⟩
  rcases h₂ with ⟨hR₂, hAU₂, hMU₂, hAI₂, hMI₂, hPU₂, hPI₂, T₂, hTU₂, hTI₂, hγ₂⟩
  let _ := hAU₁; let _ := hMU₁; let _ := hAI₁; let _ := hMI₁
  let _ := hAU₂; let _ := hMU₂; let _ := hAI₂; let _ := hMI₂
  have : FiniteDimensional ℝ (B₁ 1) := T₁.posRay_I.finiteDimensional
  have : FiniteDimensional ℝ (B₂ 1) := T₂.posRay_I.finiteDimensional
  let eU := posRayLinearEquiv T₁.posRay_U T₂.posRay_U
  let eI := posRayLinearEquiv T₁.posRay_I T₂.posRay_I
  have heU : eU '' T₁.PU = T₂.PU := posRayLinearEquiv_image T₁.posRay_U T₂.posRay_U
  have heI : eI '' T₁.PI = T₂.PI := posRayLinearEquiv_image T₁.posRay_I T₂.posRay_I
  let eRes : B₁ 0 ⊗[ℝ] Module.Dual ℝ (B₁ 1) ≃ₗ[ℝ] B₂ 0 ⊗[ℝ] Module.Dual ℝ (B₂ 1) :=
    TensorProduct.congr eU eI.dualMap.symm
  have heRes_fwd : ∀ {z}, z ∈ tensorPos T₁.PU (dualPos T₁.PI) →
      eRes z ∈ tensorPos T₂.PU (dualPos T₂.PI) := by
    intro z hz
    obtain ⟨u, hu, ι, hι, rfl⟩ := mem_tensorPos_iff.mp hz
    refine tmul_mem_tensorPos (heU ▸ Set.mem_image_of_mem eU hu) ?_
    rw [mem_dualPos_iff]
    rintro i' hi'
    rw [← heI] at hi'
    obtain ⟨i, hi, rfl⟩ := hi'
    change ι (eI.symm (eI i)) > 0
    rw [eI.symm_apply_apply]
    exact (mem_dualPos_iff.mp hι) i hi
  have heRes_bwd : ∀ {z'}, z' ∈ tensorPos T₂.PU (dualPos T₂.PI) →
      eRes.symm z' ∈ tensorPos T₁.PU (dualPos T₁.PI) := by
    intro z' hz'
    obtain ⟨u', hu', ι', hι', rfl⟩ := mem_tensorPos_iff.mp hz'
    rw [← heU] at hu'
    obtain ⟨u, hu, rfl⟩ := hu'
    refine tmul_mem_tensorPos (by simpa [eRes] using hu) ?_
    rw [mem_dualPos_iff]
    intro i hi
    exact (mem_dualPos_iff.mp hι') (eI i) (heI ▸ Set.mem_image_of_mem eI hi)
  let eCone : {z : B₁ 0 ⊗[ℝ] Module.Dual ℝ (B₁ 1) // z ∈ tensorPos T₁.PU (dualPos T₁.PI)} ≃
      {z' : B₂ 0 ⊗[ℝ] Module.Dual ℝ (B₂ 1) // z' ∈ tensorPos T₂.PU (dualPos T₂.PI)} :=
    { toFun := fun z ↦ ⟨eRes z.1, heRes_fwd z.2⟩
      invFun := fun z' ↦ ⟨eRes.symm z'.1, heRes_bwd z'.2⟩
      left_inv := fun z ↦ Subtype.ext (eRes.symm_apply_apply z.1)
      right_inv := fun z' ↦ Subtype.ext (eRes.apply_symm_apply z'.1) }
  let eqv₁ := Equiv.ofBijective T₁.resistanceMap T₁.resistanceMap_bijective
  let eqv₂ := Equiv.ofBijective T₂.resistanceMap T₂.resistanceMap_bijective
  let eR : B₁ 2 ≃ B₂ 2 := eqv₁.trans (eCone.trans eqv₂.symm)
  have heR_val : ∀ ρ : B₁ 2, (T₂.resistanceMap (eR ρ)).1 = eRes (T₁.resistanceMap ρ).1 := by
    intro ρ
    exact congrArg Subtype.val (eqv₂.apply_symm_apply (eCone (eqv₁ ρ)))
  let f : ∀ j : Fin 3, B₁ j ≃ B₂ j := fun
    | 0 => eU.toEquiv | 1 => eI.toEquiv | 2 => eR
  have hPU_tr := @matchesVecSpaceOps_transport B₁ B₂ f 0 hAU₁ hMU₁ hAU₂ hMU₂ eU (fun _ ↦ rfl)
    (ohmParts σ₁).2.1 hPU₁
  have hPI_tr := @matchesVecSpaceOps_transport B₁ B₂ f 1 hAI₁ hMI₁ hAI₂ hMI₂ eI (fun _ ↦ rfl)
    (ohmParts σ₁).2.2.1 hPI₁
  refine ⟨f, Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
  · change realRelScheme.map f (ohmParts σ₁).1 = (ohmParts σ₂).1
    rw [hR₁, hR₂, realRelScheme_map]
  · refine Prod.ext (Set.ext fun ⟨u'⟩ ↦ ?_)
      (Prod.ext (Set.ext fun ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩ ↦ ?_) (Set.ext fun ⟨⟨c⟩, ⟨x⟩, ⟨z⟩⟩ ↦ ?_))
    · have hu := Set.ext_iff.mp (vecPosSet_map f 0 (ohmParts σ₁).2.1) u'
      change u' ∈ vecPosSet ((vecSpaceScheme 0).map f (ohmParts σ₁).2.1) ↔
        u' ∈ vecPosSet (ohmParts σ₂).2.1
      rw [hu, ← hTU₁, ← hTU₂]; exact iff_of_eq (congrArg (u' ∈ ·) heU)
    · exact Set.ext_iff.mp (hPU_tr.1.trans hPU₂.1.symm) (x, y, z)
    · exact Set.ext_iff.mp (hPU_tr.2.1.trans hPU₂.2.1.symm) (c, x, z)
  · refine Prod.ext (Set.ext fun ⟨i'⟩ ↦ ?_)
      (Prod.ext (Set.ext fun ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩ ↦ ?_) (Set.ext fun ⟨⟨c⟩, ⟨x⟩, ⟨z⟩⟩ ↦ ?_))
    · have hi := Set.ext_iff.mp (vecPosSet_map f 1 (ohmParts σ₁).2.2.1) i'
      change i' ∈ vecPosSet ((vecSpaceScheme 1).map f (ohmParts σ₁).2.2.1) ↔
        i' ∈ vecPosSet (ohmParts σ₂).2.2.1
      rw [hi, ← hTI₁, ← hTI₂]; exact iff_of_eq (congrArg (i' ∈ ·) heI)
    · exact Set.ext_iff.mp (hPI_tr.1.trans hPI₂.1.symm) (x, y, z)
    · exact Set.ext_iff.mp (hPI_tr.2.1.trans hPI₂.2.1.symm) (c, x, z)
  · refine Set.ext fun ⟨⟨ρ'⟩, ⟨u'⟩, ⟨i'⟩⟩ ↦ (EchelonScheme.mem_toSet_map _ f _ _).trans ?_
    change (eR.symm ρ', eU.symm u', eI.symm i') ∈ ohmMeasSet (ohmParts σ₁).2.2.2 ↔
      (ρ', u', i') ∈ ohmMeasSet (ohmParts σ₂).2.2.2
    rw [hγ₁, hγ₂]
    constructor
    · rintro ⟨hu₁, hi₁, hm₁⟩
      have hu₂ : u' ∈ T₂.PU := heU ▸ ⟨eU.symm u', hu₁, eU.apply_symm_apply u'⟩
      have hi₂ : i' ∈ T₂.PI := heI ▸ ⟨eI.symm i', hi₁, eI.apply_symm_apply i'⟩
      refine ⟨hu₂, hi₂, (T₂.mem_gamma_iff_resistanceMap ρ' ⟨u', hu₂⟩ ⟨i', hi₂⟩).mpr ?_⟩
      have hrel := (T₁.mem_gamma_iff_resistanceMap (eR.symm ρ')
        ⟨eU.symm u', hu₁⟩ ⟨eI.symm i', hi₁⟩).mp hm₁
      have hslope := congrArg eU hrel
      rw [eU.apply_symm_apply, ← linEquivTensorDual_symm_congr eU eI,
        ← heR_val (eR.symm ρ'), eR.apply_symm_apply, eI.apply_symm_apply] at hslope
      exact hslope
    · rintro ⟨hu₂, hi₂, hm₂⟩
      have hu₁ : eU.symm u' ∈ T₁.PU := by
        rw [← heU] at hu₂; obtain ⟨u, hu, hu_eq⟩ := hu₂
        change eU u = u' at hu_eq; rw [← hu_eq, eU.symm_apply_apply]; exact hu
      have hi₁ : eI.symm i' ∈ T₁.PI := by
        rw [← heI] at hi₂; obtain ⟨i, hi, hi_eq⟩ := hi₂
        change eI i = i' at hi_eq; rw [← hi_eq, eI.symm_apply_apply]; exact hi
      refine ⟨hu₁, hi₁, (T₁.mem_gamma_iff_resistanceMap (eR.symm ρ')
        ⟨eU.symm u', hu₁⟩ ⟨eI.symm i', hi₁⟩).mpr ?_⟩
      have hrel := (T₂.mem_gamma_iff_resistanceMap ρ' ⟨u', hu₂⟩ ⟨i', hi₂⟩).mp hm₂
      have hslope := congrArg eU.symm hrel
      have hcongr := linEquivTensorDual_symm_congr eU eI
        (T₁.resistanceMap (eR.symm ρ')).1 (eI.symm i')
      rw [eI.apply_symm_apply, ← heR_val (eR.symm ρ'), eR.apply_symm_apply] at hcongr
      rw [hcongr] at hslope
      simpa using hslope

/-- Unconditional instantiation of `nonempty_autGroup_mulEquiv_of_categorical` on `ohmSpecies`
for any two models satisfying `ohmSpecies.axiomPred`. -/
theorem nonempty_ohmSpecies_autGroup_mulEquiv {B₁ B₂ : Fin 3 → Type v}
    {σ₁ : ohmScheme.eval ohmAux B₁} {σ₂ : ohmScheme.eval ohmAux B₂}
    (h₁ : ohmSpecies.axiomPred B₁ σ₁) (h₂ : ohmSpecies.axiomPred B₂ σ₂) :
    Nonempty (AutGroup ohmAux B₁ ohmScheme σ₁ ≃* AutGroup ohmAux B₂ ohmScheme σ₂) :=
  nonempty_autGroup_mulEquiv_of_categorical ohmSpecies ohmSpecies_isCategorical h₁ h₂

section OhmTheorySpecies
variable {U I Resistors : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup I] [Module ℝ I]
  (T : OhmTheory U I Resistors)
/-- Scalar multiplication by `c : PosReal` as an equivalence `W ≃ W`. -/
@[expose] noncomputable def smulEquiv {W : Type v} [AddCommGroup W] [Module ℝ W]
    (c : PosReal) : W ≃ W :=
  ⟨(c.1 • ·), (c⁻¹.1 • ·), inv_smul_smul₀ c.2.ne', smul_inv_smul₀ c.2.ne'⟩
@[simp] theorem smulEquiv_apply {W : Type v} [AddCommGroup W] [Module ℝ W] (c : PosReal) (w : W) :
    smulEquiv c w = c.1 • w := rfl
@[simp] theorem smulEquiv_symm_apply {W : Type v} [AddCommGroup W] [Module ℝ W] (c : PosReal)
    (w : W) : (smulEquiv c).symm w = c⁻¹.1 • w := rfl
theorem smul_mem_posRay_iff {W : Type v} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) (c : PosReal) (w : W) : c⁻¹.1 • w ∈ P ↔ w ∈ P :=
  ⟨fun h ↦ by simpa [smul_smul, mul_inv_cancel₀ c.2.ne'] using hP.smul_mem c.2 h,
   fun h ↦ hP.smul_mem c⁻¹.2 h⟩
private theorem vecSpaceScheme_smul_inv {B : Fin 3 → Type v} (f : ∀ j, B j ≃ B j) (j : Fin 3)
    [AddCommGroup (B j)] [Module ℝ (B j)] {P : Set (B j)} (hP : IsOneDimPosRay P) (c : PosReal)
    (hf : f j = smulEquiv c) :
    (vecSpaceScheme j).map f (mkVecSpaceStruct j P) = mkVecSpaceStruct j P := by
  refine Prod.ext (Set.ext fun w ↦ ?_) (Prod.ext (Set.ext fun p ↦ ?_) (Set.ext fun p ↦ ?_)) <;>
    (change _ ∈ toSet ((EchelonScheme.power _).map f _) ↔ _
     rw [EchelonScheme.mem_toSet_map, ← EchelonScheme.map_symm])
  · rcases w with ⟨w⟩; change (f j).symm w ∈ P ↔ w ∈ P
    rw [hf]; exact smul_mem_posRay_iff hP c w
  · rcases p with ⟨⟨x⟩, ⟨y⟩, ⟨z⟩⟩; change (f j).symm z = (f j).symm x + (f j).symm y ↔ z = x + y
    rw [hf]; change c⁻¹.1 • z = c⁻¹.1 • x + c⁻¹.1 • y ↔ _
    rw [← smul_add]; exact (smulEquiv c⁻¹).injective.eq_iff
  · rcases p with ⟨⟨a⟩, ⟨x⟩, ⟨z⟩⟩; change (f j).symm z = a • (f j).symm x ↔ z = a • x
    rw [hf]; change c⁻¹.1 • z = a • (c⁻¹.1 • x) ↔ _
    rw [smul_comm]; exact (smulEquiv c⁻¹).injective.eq_iff
private noncomputable def resScale (c : PosReal) (ρ : Resistors) : Resistors :=
  (Equiv.ofBijective T.resistanceMap T.resistanceMap_bijective).symm ⟨c.1 • (T.resistanceMap ρ).1,
    T.isOneDimPosRay_resistancePos.smul_mem c.2 (T.resistanceMap ρ).2⟩
private theorem resScale_resistanceMap (c : PosReal) (ρ : Resistors) :
    (T.resistanceMap (resScale T c ρ)).1 = c.1 • (T.resistanceMap ρ).1 :=
  congrArg Subtype.val ((Equiv.ofBijective _ T.resistanceMap_bijective).apply_symm_apply _)
private theorem resScale_one (ρ : Resistors) : resScale T 1 ρ = ρ :=
  T.resistanceMap_bijective.injective <| Subtype.ext <| by
    rw [resScale_resistanceMap, Positive.val_one, one_smul]
private theorem resScale_mul (a b : PosReal) (ρ : Resistors) :
    resScale T a (resScale T b ρ) = resScale T (a * b) ρ :=
  T.resistanceMap_bijective.injective <| Subtype.ext <| by
    simp only [resScale_resistanceMap, smul_smul, Positive.val_mul]
private noncomputable def resDilationEquiv (lam mu : PosReal) : Resistors ≃ Resistors :=
  { toFun := resScale T (lam / mu), invFun := resScale T (mu / lam)
    left_inv := fun _ ↦ by rw [resScale_mul, div_mul_div_cancel', div_self', resScale_one]
    right_inv := fun _ ↦ by rw [resScale_mul, div_mul_div_cancel', div_self', resScale_one] }
private theorem ohmStructure_dilation_inv (lam mu : PosReal) :
    let f : ∀ j : Fin 3, ohmPrincipal U I Resistors j ≃ ohmPrincipal U I Resistors j :=
      fun | 0 => smulEquiv lam | 1 => smulEquiv mu | 2 => resDilationEquiv T lam mu
    ohmScheme.map f (ohmStructure T) = ohmStructure T := by
  intro f
  refine Prod.ext (realRelScheme_map f) (Prod.ext (vecSpaceScheme_smul_inv f 0 T.posRay_U lam rfl)
    (Prod.ext (vecSpaceScheme_smul_inv f 1 T.posRay_I mu rfl) (Set.ext fun p ↦ ?_)))
  change p ∈ toSet (ohmMeasScheme.map f _) ↔ _
  rw [EchelonScheme.mem_toSet_map, ← EchelonScheme.map_symm]; rcases p with ⟨⟨ρ⟩, ⟨u⟩, ⟨i⟩⟩
  change (∃ hu : lam⁻¹.1 • u ∈ T.PU, ∃ hi : mu⁻¹.1 • i ∈ T.PI,
    (resScale T (mu / lam) ρ, ⟨lam⁻¹.1 • u, hu⟩, ⟨mu⁻¹.1 • i, hi⟩) ∈ T.gamma) ↔
    ∃ hu : u ∈ T.PU, ∃ hi : i ∈ T.PI, (ρ, ⟨u, hu⟩, ⟨i, hi⟩) ∈ T.gamma
  have hres : (linEquivTensorDual (hI := T.posRay_I.finiteDimensional)).symm
      (T.resistanceMap (resScale T (mu / lam) ρ)).1 ((mu.1)⁻¹ • i) =
      (lam.1)⁻¹ • (linEquivTensorDual (hI := T.posRay_I.finiteDimensional)).symm
        (T.resistanceMap ρ).1 i := by
    rw [resScale_resistanceMap, map_smul, LinearEquiv.map_smul, LinearMap.smul_apply, smul_smul]
    congr 1; change (mu.1)⁻¹ * (mu.1 / lam.1) = _; field_simp [lam.2.ne', mu.2.ne']
  have hu := smul_mem_posRay_iff T.posRay_U lam u; have hi := smul_mem_posRay_iff T.posRay_I mu i
  refine ⟨fun ⟨h1, h2, hm⟩ ↦ ⟨hu.mp h1, hi.mp h2, ?_⟩,
    fun ⟨h1, h2, hm⟩ ↦ ⟨hu.mpr h1, hi.mpr h2, ?_⟩⟩ <;>
    (rw [T.mem_gamma_iff_resistanceMap] at hm ⊢; dsimp at hm ⊢)
  · rw [hres] at hm; exact smul_right_injective U (inv_ne_zero lam.2.ne') hm
  · rw [hres, hm]
/-- Two-dimensional subgroup homomorphism `PosReal × PosReal →* AutGroup` sending `(λ, μ)` to
`(λ • ·, μ • ·, f_R)` satisfying `m(f_R(ρ)) = (λ / μ) • m(ρ)`. -/
noncomputable def ohmDilationAut : PosReal × PosReal →*
    AutGroup ohmAux (ohmPrincipal U I Resistors) ohmScheme (ohmStructure T) where
  toFun p := ⟨fun | 0 => smulEquiv p.1 | 1 => smulEquiv p.2 | 2 => resDilationEquiv T p.1 p.2,
    ohmStructure_dilation_inv T p.1 p.2⟩
  map_one' := AutGroup.ext fun j x ↦ by
    fin_cases j <;> simp [smulEquiv, resDilationEquiv, resScale_one]
  map_mul' p q := AutGroup.ext fun j x ↦ by
    rw [AutGroup.mul_apply]; fin_cases j <;>
      [simp [smulEquiv, Positive.val_mul, mul_smul]; simp [smulEquiv, Positive.val_mul, mul_smul];
       (change resScale T ((p.1 * q.1) / (p.2 * q.2)) x = resScale T _ (resScale T _ x)
        rw [resScale_mul, div_mul_div_comm])]
theorem ohmDilationAut_apply_U (lam mu : PosReal) (u : U) :
    ((ohmDilationAut T (lam, mu)).1 0) u = lam.1 • u := by unfold ohmDilationAut; rfl
theorem ohmDilationAut_apply_I (lam mu : PosReal) (i : I) :
    ((ohmDilationAut T (lam, mu)).1 1) i = mu.1 • i := by unfold ohmDilationAut; rfl
/-- Fundamental scaling law `m(f_R(ρ)) = (λ / μ) • m(ρ)` (`L1048`) for `ohmDilationAut`. -/
theorem ohmDilationAut_resistanceMap (lam mu : PosReal) (ρ : Resistors) :
    (T.resistanceMap (((ohmDilationAut T (lam, mu)).1 2) ρ)).1 =
      (lam.1 / mu.1) • (T.resistanceMap ρ).1 := by
  unfold ohmDilationAut; exact resScale_resistanceMap T (lam / mu) ρ
end OhmTheorySpecies
/-- Explicit positive-dilation automorphism on `canonicalOhmTheory`. -/
noncomputable def canonicalOhmDilation (lam mu : PosReal) : AutGroup ohmAux
    (ohmPrincipal ℝ ℝ PosReal) ohmScheme (ohmStructure canonicalOhmTheory) :=
  ohmDilationAut canonicalOhmTheory (lam, mu)
theorem canonicalOhmDilation_apply_U (lam mu : PosReal) (u : ℝ) :
    ((canonicalOhmDilation lam mu).1 0) u = lam.1 * u :=
  (ohmDilationAut_apply_U _ lam mu u).trans (smul_eq_mul _ _)
theorem canonicalOhmDilation_apply_I (lam mu : PosReal) (i : ℝ) :
    ((canonicalOhmDilation lam mu).1 1) i = mu.1 * i :=
  (ohmDilationAut_apply_I _ lam mu i).trans (smul_eq_mul _ _)
theorem canonicalOhmDilation_apply_R (lam mu : PosReal) (ρ : PosReal) :
    ((canonicalOhmDilation lam mu).1 2) ρ = (lam / mu) * ρ := by
  unfold canonicalOhmDilation; apply canonicalOhmTheory.resistanceMap_bijective.injective; ext1
  rw [ohmDilationAut_resistanceMap, canonicalOhmTheory_resistanceMap,
    canonicalOhmTheory_resistanceMap, smul_smul]; rfl

/-! ### Species of structure and the Π-theorem (`sec:SSPT`, Proposition 1) -/
/-- **Proposition 1 (`P1`, `L1117–1145`)**: if every `λ ∈ DilationGroup N` is realized by an
automorphism `f ∈ Aut(A, B, σ₀)` acting by `r ↦ λ_i • r` on fundamental ranges `B (jIdx i)`
while preserving `Y₀` and the intrinsic observables `q_ℓ`, then `Qtilde = Set.range qTuple` and
`F (qTuple y) = 0` are dilationally invariant. -/
theorem prop_species_dilationInvariant {a b N L : ℕ} {A : Fin a → Type u} {B : Fin b → Type v}
    (τ₀ : EchelonScheme a b) (σ₀ : Set (τ₀.eval A B)) (Y₀ : Set (τ₀.eval A B))
    (jIdx : Fin N → Fin b)
    [∀ i, AddCommGroup (B (jIdx i))] [∀ i, Module ℝ (B (jIdx i))]
    {P : ∀ i, Set (B (jIdx i))} (hP : ∀ i, IsOneDimPosRay (P i))
    (A_mat : Matrix (Fin N) (Fin L) ℤ)
    (q : ∀ ℓ : Fin L, Y₀ →
      {x : derivedRange (fun i ↦ B (jIdx i)) (fun i ↦ A_mat i ℓ) //
        x ∈ derivedPos P (fun i ↦ A_mat i ℓ)})
    (F : QPlus P A_mat → ℝ)
    (hσ₀ : σ₀ = {y : τ₀.eval A B | ∃ hy : y ∈ Y₀, F (QPlus.mk fun ℓ ↦ q ℓ ⟨y, hy⟩) = 0})
    (hAut : ∀ lam : DilationGroup N,
      ∃ f : AutGroup A B (.power τ₀) (EchelonScheme.ofSet σ₀),
        (∀ (i : Fin N) (r : B (jIdx i)), f.1 (jIdx i) r = (lam i).1 • r) ∧
        (∀ y, y ∈ Y₀ ↔ τ₀.map f.1 y ∈ Y₀) ∧
        (∀ (ℓ : Fin L) (y : τ₀.eval A B) (hy : y ∈ Y₀) (hyf : τ₀.map f.1 y ∈ Y₀),
          (q ℓ ⟨τ₀.map f.1 y, hyf⟩).1 =
            (dilationFactor A_mat lam ℓ).1 • (q ℓ ⟨y, hy⟩).1)) :
    let qTuple : Y₀ → QPlus P A_mat := fun y ↦ QPlus.mk fun ℓ ↦ q ℓ y
    let Qtilde : Set (QPlus P A_mat) := Set.range qTuple
    IsDilationInvariantSubset hP A_mat Qtilde ∧ IsDilationInvariantLaw hP A_mat Qtilde F := by
  intro qTuple Qtilde
  have hstep (lam : DilationGroup N) (y : τ₀.eval A B) (hy : y ∈ Y₀) :
      ∃ f : AutGroup A B (.power τ₀) (EchelonScheme.ofSet σ₀), ∃ hyf : τ₀.map f.1 y ∈ Y₀,
        dilateQ hP A_mat lam (qTuple ⟨y, hy⟩) = qTuple ⟨τ₀.map f.1 y, hyf⟩ ∧
        (y ∈ σ₀ ↔ τ₀.map f.1 y ∈ σ₀) := by
    obtain ⟨f, _, hfY, hq⟩ := hAut lam; have hyf := (hfY y).mp hy
    refine ⟨f, hyf, by ext ℓ; rw [dilateQ_apply, QPlus.apply_mk, QPlus.apply_mk, hq], ?_⟩
    change y ∈ EchelonScheme.toSet (EchelonScheme.ofSet σ₀) ↔ _
    rw [← congrArg EchelonScheme.toSet f⁻¹.2, EchelonScheme.mem_toSet_map,
      EchelonScheme.toSet_ofSet, show f⁻¹.1 = fun j ↦ (f.1 j).symm from rfl,
      EchelonScheme.map_symm, Equiv.symm_symm]
  have hy_mem (z) (hz : z ∈ Y₀) : z ∈ σ₀ ↔ F (qTuple ⟨z, hz⟩) = 0 := by
    rw [hσ₀]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hz, h⟩⟩
  refine ⟨(isDilationInvariantSubset_iff_forall_mem hP A_mat).mpr ?_, ?_⟩
  · rintro _ ⟨⟨y, hy⟩, rfl⟩ lam
    obtain ⟨f, hyf, hd, _⟩ := hstep lam y hy; exact ⟨⟨τ₀.map f.1 y, hyf⟩, hd.symm⟩
  · rw [isDilationInvariantLaw_def]; rintro _ ⟨⟨y, hy⟩, rfl⟩ lam
    obtain ⟨f, hyf, hd, hm⟩ := hstep lam y hy; rw [hd, ← hy_mem _ hyf, ← hm, hy_mem y hy]

/-- Specialization of Proposition 1 (`prop_species_dilationInvariant`) to `Y₀ = Set.univ`
(`SSPDRevision.tex`, lines 1080–1123). -/
theorem prop_species_dilationInvariant_univ {a b N L : ℕ} {A : Fin a → Type u}
    {B : Fin b → Type v} (τ₀ : EchelonScheme a b) (σ₀ : Set (τ₀.eval A B))
    (jIdx : Fin N → Fin b)
    [∀ i, AddCommGroup (B (jIdx i))] [∀ i, Module ℝ (B (jIdx i))]
    {P : ∀ i, Set (B (jIdx i))} (hP : ∀ i, IsOneDimPosRay (P i))
    (A_mat : Matrix (Fin N) (Fin L) ℤ)
    (q : ∀ ℓ : Fin L, τ₀.eval A B →
      {x : derivedRange (fun i ↦ B (jIdx i)) (fun i ↦ A_mat i ℓ) //
        x ∈ derivedPos P (fun i ↦ A_mat i ℓ)})
    (F : QPlus P A_mat → ℝ)
    (hσ₀ : σ₀ = {y : τ₀.eval A B | F (QPlus.mk fun ℓ ↦ q ℓ y) = 0})
    (hAut : ∀ lam : DilationGroup N,
      ∃ f : AutGroup A B (.power τ₀) (EchelonScheme.ofSet σ₀),
        (∀ (i : Fin N) (r : B (jIdx i)), f.1 (jIdx i) r = (lam i).1 • r) ∧
        (∀ (ℓ : Fin L) (y : τ₀.eval A B),
          (q ℓ (τ₀.map f.1 y)).1 =
            (dilationFactor A_mat lam ℓ).1 • (q ℓ y).1)) :
    let Qtilde : Set (QPlus P A_mat) :=
      Set.range fun y : τ₀.eval A B ↦ QPlus.mk fun ℓ ↦ q ℓ y
    IsDilationInvariantSubset hP A_mat Qtilde ∧ IsDilationInvariantLaw hP A_mat Qtilde F := by
  have hσ₀' : σ₀ = {y : τ₀.eval A B |
      ∃ _ : y ∈ (Set.univ : Set (τ₀.eval A B)), F (QPlus.mk fun ℓ ↦ q ℓ y) = 0} := by
    rw [hσ₀]; ext y; simp
  have hmain := prop_species_dilationInvariant τ₀ σ₀ Set.univ jIdx hP A_mat
    (fun ℓ (y : (Set.univ : Set (τ₀.eval A B))) ↦ q ℓ y.1) F hσ₀' fun lam ↦ by
      obtain ⟨f, hfd, hfq⟩ := hAut lam
      exact ⟨f, hfd, fun _ ↦ Iff.rfl, fun ℓ y _ _ ↦ hfq ℓ y⟩
  have hQ : (Set.range fun y : (Set.univ : Set (τ₀.eval A B)) ↦ QPlus.mk fun ℓ ↦ q ℓ y.1) =
      Set.range fun y : τ₀.eval A B ↦ QPlus.mk fun ℓ ↦ q ℓ y := by
    ext x; simp
  simpa [hQ] using hmain

/-! ### Instantiation on Ohm's theory (`L1147–1162`) -/
/-- Echelon scheme `τ₀ = 𝖱 × 𝒰 × ℐ` for Ohm's law triples `(ρ, U, I)`. -/
@[expose, reducible]
def ohmLawScheme : EchelonScheme 1 3 := .prod (.prin 2) (.prod (.prin 0) (.prin 1))
/-- Principal-base index selector `(0 ↦ 𝒰, 1 ↦ ℐ)` for Ohm's two fundamental quantities. -/
@[expose] def ohmFundIdx : Fin 2 → Fin 3 | 0 => 0 | 1 => 1
@[simp] theorem ohmFundIdx_zero : ohmFundIdx 0 = 0 := rfl
@[simp] theorem ohmFundIdx_one : ohmFundIdx 1 = 1 := rfl
/-- Dimensional exponent matrix `A` for `(R, U, I)` over `(𝒰, ℐ)`: `R = 𝒰¹ ℐ⁻¹`, `U = 𝒰¹`,
`I = ℐ¹`. -/
def ohmMatrix : Matrix (Fin 2) (Fin 3) ℤ := Matrix.of fun
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0 | 1, 0 => -1 | 1, 1 => 0 | 1, 2 => 1
/-- Induced `AddCommGroup` on the two selected Ohm fundamental spaces. -/
instance instAddCommGroupOhmFund {U I Resistors : Type v} [AddCommGroup U] [AddCommGroup I] :
    ∀ i : Fin 2, AddCommGroup (ohmPrincipal U I Resistors (ohmFundIdx i))
  | 0 => ‹AddCommGroup U› | 1 => ‹AddCommGroup I›
/-- Induced `Module ℝ` on the two selected Ohm fundamental spaces. -/
instance instModuleOhmFund {U I Resistors : Type v} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] :
    ∀ i : Fin 2, Module ℝ (ohmPrincipal U I Resistors (ohmFundIdx i))
  | 0 => ‹Module ℝ U› | 1 => ‹Module ℝ I›
/-- Derived quantity space for column `ℓ` of `ohmMatrix` over `(U, I)`. -/
@[expose, reducible] def ohmDerived (U I Resistors : Type v) [AddCommGroup U] [Module ℝ U]
    [AddCommGroup I] [Module ℝ I] (ℓ : Fin 3) : Type v :=
  derivedRange (fun i ↦ ohmPrincipal U I Resistors (ohmFundIdx i)) (fun i ↦ ohmMatrix i ℓ)

section OhmInstantiation
variable {U I Resistors : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup I] [Module ℝ I]
  (T : OhmTheory U I Resistors)
/-- Positive ray family `(T.PU, T.PI)` indexed by `Fin 2`. -/
def ohmPosFamily : ∀ i : Fin 2, Set (ohmPrincipal U I Resistors (ohmFundIdx i))
  | 0 => T.PU | 1 => T.PI
theorem ohmPosFamily_isOneDimPosRay (i : Fin 2) : IsOneDimPosRay (ohmPosFamily T i) := by
  fin_cases i <;> [exact T.posRay_U; exact T.posRay_I]
private noncomputable def pickPos {W : Type v} [AddCommGroup W] [Module ℝ W] {P : Set W}
    (hP : IsOneDimPosRay P) : {w : W // w ∈ P} := ⟨_, hP.nonempty.choose_spec⟩
private noncomputable def pickResPos :
    {r : U ⊗[ℝ] Module.Dual ℝ I // r ∈ tensorPos T.PU (dualPos T.PI)} :=
  ⟨ohmUnit T.posRay_I.finrank_eq_one (pickPos T.posRay_U).1 (pickPos T.posRay_I).1
    (T.posRay_I.ne_zero_of_mem (pickPos T.posRay_I).2),
    ohmUnit_mem_tensorPos T.posRay_I (pickPos T.posRay_U).2 (pickPos T.posRay_I).2⟩
private noncomputable def ohmDerivedLineEquiv (ℓ : Fin 3) {W : Type v} [AddCommGroup W]
    [Module ℝ W] {PW : Set W} (hPW : IsOneDimPosRay PW) (w₀ : {w : W // w ∈ PW}) :
    ohmDerived U I Resistors ℓ ≃ₗ[ℝ] W :=
  let hP := ohmPosFamily_isOneDimPosRay T
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_eq_succ hPW.finrank_eq_one
  (basisDerivedRange (fun i ↦ (hP i).finrank_eq_one) (fun i ↦ (pickPos (hP i)).1)
    (fun i ↦ (hP i).ne_zero_of_mem (pickPos (hP i)).2) (fun i ↦ ohmMatrix i ℓ)).equiv
    (FiniteDimensional.basisSingleton Unit hPW.finrank_eq_one w₀.1 (hPW.ne_zero_of_mem w₀.2))
    (Equiv.refl Unit)
/-- Linear identification of the derived resistance range (`ℓ = 0`) with `U ⊗[ℝ] Dual ℝ I`. -/
noncomputable def ohmDerivedResEquiv :
    ohmDerived U I Resistors 0 ≃ₗ[ℝ] (U ⊗[ℝ] Module.Dual ℝ I) :=
  ohmDerivedLineEquiv T 0 T.isOneDimPosRay_resistancePos (pickResPos T)
/-- Linear identification of the derived voltage range (`ℓ = 1`) with `U`. -/
noncomputable def ohmDerivedVoltEquiv : ohmDerived U I Resistors 1 ≃ₗ[ℝ] U :=
  ohmDerivedLineEquiv T 1 T.posRay_U (pickPos T.posRay_U)
/-- Linear identification of the derived current range (`ℓ = 2`) with `I`. -/
noncomputable def ohmDerivedCurrEquiv : ohmDerived U I Resistors 2 ≃ₗ[ℝ] I :=
  ohmDerivedLineEquiv T 2 T.posRay_I (pickPos T.posRay_I)
private theorem ohmDerivedLine_mem_pos_iff (ℓ : Fin 3) {W : Type v} [AddCommGroup W] [Module ℝ W]
    {PW : Set W} (hPW : IsOneDimPosRay PW) (w₀ : {w : W // w ∈ PW})
    (q : ohmDerived U I Resistors ℓ) : ohmDerivedLineEquiv T ℓ hPW w₀ q ∈ PW ↔
      q ∈ derivedPos (ohmPosFamily T) (fun i ↦ ohmMatrix i ℓ) := by
  have hP := ohmPosFamily_isOneDimPosRay T; let e := ohmDerivedLineEquiv T ℓ hPW w₀
  have : FiniteDimensional ℝ W := FiniteDimensional.of_finrank_eq_succ hPW.finrank_eq_one
  have heq : e (derivedMonomial (fun i ↦ (hP i).finrank_eq_one) (fun i ↦ (pickPos (hP i)).1)
      (fun i ↦ (hP i).ne_zero_of_mem (pickPos (hP i)).2) (fun i ↦ ohmMatrix i ℓ)) = w₀.1 := by
    unfold e ohmDerivedLineEquiv
    rw [← basisDerivedRange_apply _ _ _ (fun i ↦ ohmMatrix i ℓ), Module.Basis.equiv_apply]
    simp [FiniteDimensional.basisSingleton_apply]
  rw [hPW.mem_iff_exists_pos_smul w₀.2, (isOneDimPosRay_derivedPos hP _).mem_iff_exists_pos_smul
    (derivedMonomial_mem_derivedPos hP (fun i ↦ (pickPos (hP i)).2) _)]
  exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, e.injective (by rw [h, map_smul, heq])⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c, hc, by rw [h, map_smul, heq]⟩⟩
private theorem ohmDerivedLine_symm_mem (ℓ : Fin 3) {W : Type v} [AddCommGroup W] [Module ℝ W]
    {PW : Set W} (hPW : IsOneDimPosRay PW) (w₀ : {w : W // w ∈ PW}) {w : W} (hw : w ∈ PW) :
    (ohmDerivedLineEquiv T ℓ hPW w₀).symm w ∈
      derivedPos (ohmPosFamily T) (fun i ↦ ohmMatrix i ℓ) :=
  (ohmDerivedLine_mem_pos_iff T ℓ hPW w₀ _).mp (by rw [LinearEquiv.apply_symm_apply]; exact hw)
/-- Dimensionless Ohm's law function `F(R, U, I) = R(I) / U - 1` (`L1159`) on `QPlus`. -/
noncomputable def ohmLawFunction (Q : QPlus (ohmPosFamily T) ohmMatrix) : ℝ :=
  have hu : ohmDerivedVoltEquiv T (Q 1).1 ∈ T.PU :=
    (ohmDerivedLine_mem_pos_iff T 1 T.posRay_U (pickPos T.posRay_U) (Q 1).1).mpr (Q 1).2
  rayRatio T.posRay_U hu ((linEquivTensorDual (hI := T.posRay_I.finiteDimensional)).symm
    (ohmDerivedResEquiv T (Q 0).1) (ohmDerivedCurrEquiv T (Q 2).1)) - 1
/-- `ohmLawFunction T Q = 0` iff `U = R(I)` under `linEquivTensorDual.symm`. -/
theorem ohmLawFunction_eq_zero_iff (Q : QPlus (ohmPosFamily T) ohmMatrix) :
    ohmLawFunction T Q = 0 ↔ ohmDerivedVoltEquiv T (Q 1).1 =
      (linEquivTensorDual (hI := T.posRay_I.finiteDimensional)).symm
        (ohmDerivedResEquiv T (Q 0).1) (ohmDerivedCurrEquiv T (Q 2).1) := by
  unfold ohmLawFunction
  have hu : ohmDerivedVoltEquiv T (Q 1).1 ∈ T.PU :=
    (ohmDerivedLine_mem_pos_iff T 1 T.posRay_U (pickPos T.posRay_U) (Q 1).1).mpr (Q 1).2
  rw [sub_eq_zero, rayRatio_eq_iff T.posRay_U hu, one_smul, eq_comm]
/-- Positive-measurement domain `Y₀ = 𝖱 × 𝒰_{>0} × ℐ_{>0} ⊆ τ₀(ℝ, B)` for Ohm's law. -/
def ohmPosDomain : Set (ohmLawScheme.eval ohmAux (ohmPrincipal U I Resistors)) :=
  {y | (toProd (toProd y).2).1.down ∈ T.PU ∧ (toProd (toProd y).2).2.down ∈ T.PI}
@[simp] theorem mem_ohmPosDomain (y : ohmLawScheme.eval ohmAux (ohmPrincipal U I Resistors)) :
    y ∈ ohmPosDomain T ↔ (toProd (toProd y).2).1.down ∈ T.PU ∧
      (toProd (toProd y).2).2.down ∈ T.PI := by unfold ohmPosDomain; rfl
/-- Intrinsic derived observables `(q₁ = m(ρ), q₂ = U, q₃ = I)` (`L1155–1157`) on `Y₀`. -/
noncomputable def ohmObservables (ℓ : Fin 3) (y : ohmPosDomain T) :
    {x : ohmDerived U I Resistors ℓ // x ∈ derivedPos (ohmPosFamily T) (fun i ↦ ohmMatrix i ℓ)} :=
  match ℓ with
  | 0 => ⟨(ohmDerivedResEquiv T).symm (T.resistanceMap (toProd y.1).1.down).1,
    ohmDerivedLine_symm_mem T 0 T.isOneDimPosRay_resistancePos (pickResPos T)
      (T.resistanceMap (toProd y.1).1.down).2⟩
  | 1 => ⟨(ohmDerivedVoltEquiv T).symm (toProd (toProd y.1).2).1.down,
    ohmDerivedLine_symm_mem T 1 T.posRay_U (pickPos T.posRay_U) y.2.1⟩
  | 2 => ⟨(ohmDerivedCurrEquiv T).symm (toProd (toProd y.1).2).2.down,
    ohmDerivedLine_symm_mem T 2 T.posRay_I (pickPos T.posRay_I) y.2.2⟩
/-- Instantiation of Proposition 1 (`prop_species_dilationInvariant`) on any `OhmTheory`
(`L1147–1162`): `Qtilde = Set.univ` and `F(R, U, I) = R(I) / U - 1` is dilationally invariant. -/
theorem ohm_species_dilationInvariant :
    let hP := ohmPosFamily_isOneDimPosRay T
    let qTuple : ohmPosDomain T → QPlus (ohmPosFamily T) ohmMatrix :=
      fun y ↦ QPlus.mk fun ℓ ↦ ohmObservables T ℓ y
    let Qtilde : Set (QPlus (ohmPosFamily T) ohmMatrix) := Set.range qTuple
    Qtilde = Set.univ ∧ IsDilationInvariantSubset hP ohmMatrix Qtilde ∧
    IsDilationInvariantLaw hP ohmMatrix Qtilde (ohmLawFunction T) := by
  have hP := ohmPosFamily_isOneDimPosRay T
  let σ₀ := toSet (ohmParts (ohmStructure T)).2.2.2
  have hσ₀ : σ₀ = {y | ∃ hy : y ∈ ohmPosDomain T,
      ohmLawFunction T (QPlus.mk fun ℓ ↦ ohmObservables T ℓ ⟨y, hy⟩) = 0} := by
    refine Set.ext fun ⟨⟨ρ⟩, ⟨u⟩, ⟨i⟩⟩ ↦ (mem_ohmStructure_gamma T ρ u i).trans ?_
    simp only [QPlus.apply_mk, mem_ohmPosDomain, ohmLawFunction_eq_zero_iff, ohmObservables,
      T.mem_gamma_iff_resistanceMap, toProd, LinearEquiv.apply_symm_apply]
    exact ⟨fun ⟨hu, hi, hm⟩ ↦ ⟨⟨hu, hi⟩, hm⟩, fun ⟨⟨hu, hi⟩, hm⟩ ↦ ⟨hu, hi, hm⟩⟩
  have hmain := prop_species_dilationInvariant ohmLawScheme σ₀ (ohmPosDomain T) ohmFundIdx
    hP ohmMatrix (ohmObservables T) (ohmLawFunction T) hσ₀ fun lam ↦ by
      refine ⟨⟨(ohmDilationAut T (lam 0, lam 1)).1,
        congrArg (fun s ↦ (ohmParts s).2.2.2) (ohmDilationAut T (lam 0, lam 1)).2⟩,
        fun i r ↦ by fin_cases i <;> rfl, fun ⟨⟨ρ⟩, ⟨u⟩, ⟨i⟩⟩ ↦ ?_,
        fun ℓ ⟨⟨ρ⟩, ⟨u⟩, ⟨i⟩⟩ _ _ ↦ ?_⟩
      · change (u ∈ T.PU ∧ i ∈ T.PI) ↔ ((lam 0).1 • u ∈ T.PU ∧ (lam 1).1 • i ∈ T.PI)
        exact and_congr (inv_inv (lam 0) ▸ (smul_mem_posRay_iff T.posRay_U (lam 0)⁻¹ u).symm)
          (inv_inv (lam 1) ▸ (smul_mem_posRay_iff T.posRay_I (lam 1)⁻¹ i).symm)
      · have hfac (ℓ' : Fin 3) : (dilationFactor ohmMatrix lam ℓ').1 =
            (lam 0).1 ^ ohmMatrix 0 ℓ' * (lam 1).1 ^ ohmMatrix 1 ℓ' := by
          rw [dilationFactor_def, Fin.prod_univ_two]; simp
        fin_cases ℓ
        · change (ohmDerivedResEquiv T).symm
              (T.resistanceMap (((ohmDilationAut T _).1 2) ρ)).1 = _
          rw [ohmDilationAut_resistanceMap, map_smul, hfac]
          simp [-OhmTheory.resistanceMap_val, ohmMatrix, zpow_neg, div_eq_mul_inv]; rfl
        · change (ohmDerivedVoltEquiv T).symm (((ohmDilationAut T _).1 0) u) = _
          rw [ohmDilationAut_apply_U, map_smul, hfac]; simp [ohmMatrix]; rfl
        · change (ohmDerivedCurrEquiv T).symm (((ohmDilationAut T _).1 1) i) = _
          rw [ohmDilationAut_apply_I, map_smul, hfac]; simp [ohmMatrix]; rfl
  refine ⟨Set.eq_univ_iff_forall.mpr fun Q ↦ ?_, hmain.1, hmain.2⟩
  have hQ0 := (ohmDerivedLine_mem_pos_iff T 0 T.isOneDimPosRay_resistancePos
    (pickResPos T) (Q 0).1).mpr (Q 0).2
  obtain ⟨ρ, hρ⟩ := T.resistanceMap_bijective.surjective ⟨_, hQ0⟩
  refine ⟨⟨ofProd (ofPrin ρ, ofProd (ofPrin _, ofPrin _)),
    (ohmDerivedLine_mem_pos_iff T 1 T.posRay_U (pickPos T.posRay_U) (Q 1).1).mpr (Q 1).2,
    (ohmDerivedLine_mem_pos_iff T 2 T.posRay_I (pickPos T.posRay_I) (Q 2).1).mpr (Q 2).2⟩, ?_⟩
  ext ℓ; fin_cases ℓ <;> [
    (change (ohmDerivedResEquiv T).symm (T.resistanceMap ρ).1 = (Q 0).1
     rw [hρ]; simp [ohmDerivedResEquiv]);
    simp [ohmObservables, ofPrin, ohmDerivedVoltEquiv];
    simp [ohmObservables, ofPrin, ohmDerivedCurrEquiv]]
end OhmInstantiation

/-- Concrete non-vacuous witness instantiating `ohm_species_dilationInvariant` on
`canonicalOhmTheory` together with an explicit measurement solution `(ρ, U, I) = (1, 2, 2)`. -/
theorem canonicalOhm_species_dilationInvariant :
    let T := canonicalOhmTheory
    let hP := ohmPosFamily_isOneDimPosRay T
    let qTuple : ohmPosDomain T → QPlus (ohmPosFamily T) ohmMatrix :=
      fun y ↦ QPlus.mk fun ℓ ↦ ohmObservables T ℓ y
    let Qtilde : Set (QPlus (ohmPosFamily T) ohmMatrix) := Set.range qTuple
    Qtilde = Set.univ ∧ IsDilationInvariantSubset hP ohmMatrix Qtilde ∧
      IsDilationInvariantLaw hP ohmMatrix Qtilde (ohmLawFunction T) ∧
      ∃ y : ohmPosDomain T, ohmLawFunction T (qTuple y) = 0 := by
  have hmain := ohm_species_dilationInvariant canonicalOhmTheory
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_⟩
  let y₀ : ohmLawScheme.eval ohmAux (ohmPrincipal ℝ ℝ PosReal) :=
    ofProd (ofPrin (1 : PosReal), ofProd (ofPrin (2 : ℝ), ofPrin (2 : ℝ)))
  have hy₀ : y₀ ∈ ohmPosDomain canonicalOhmTheory := by
    rw [mem_ohmPosDomain, canonicalOhmTheory_PU, canonicalOhmTheory_PI]
    exact ⟨mem_posRay_iff.mpr two_pos, mem_posRay_iff.mpr two_pos⟩
  refine ⟨⟨y₀, hy₀⟩, ?_⟩
  rw [ohmLawFunction_eq_zero_iff]
  simp [ohmObservables, y₀, ofProd, ofPrin, toProd, canonicalOhmTheory_ohmSlope]

end Papers.arxiv_2404_19305
