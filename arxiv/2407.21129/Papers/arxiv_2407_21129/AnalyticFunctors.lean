module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2407_21129.FiniteSurjection
public import Papers.arxiv_2407_21129.PolynomialAndDividedPower
public import TauCeti.CategoryTheory.FiniteBijection

import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coset.Card

/-!
# Analytic Functors and Generalized Analytic Functors

Formalization of Section 2.3 of Robert Paré, *Taut functors and the difference operator*
(`arXiv:2407.21129`, `Section2.tex`, lines 420–598): Joyal
species on `TauCeti.FiniteBijection`, symmetric tensor functors `X^A ⊗_G C`, classical analytic
functors as left Kan extensions along `FiniteSurjection.ofBijectionCompToType` and as colimits
over `F.Elements`, the coset bridge `X^A ⊗_G (G ⧸ H) ≅ X^A / H`, orbit decomposition, the
product-coset identity for `X^{[n]} × X^{[m]}`, equivalence between analytic functors and
extended divided power series, and generalized analytic functors (`generalizedAnalyticFunctor`,
lines 581–596). Minor notation slips in `Section2.tex` (`c ∈ C` at line 493 for `c ∈ C_n`,
`S/G` at line 511 for `S_n / G`, and `S_n × S_m` at lines 519–527 for `S_n × S_m ≤ S_{n+m}`)
are silently interpreted in their intended meanings. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits
open PaperLib.CategoryTheory

section JoyalSpecies
universe u

/-- A Joyal species is a functor `TauCeti.FiniteBijection ⥤ Type u`. -/
abbrev Species : Type (u + 1) := TauCeti.FiniteBijection ⥤ Type u

/-- Left `S_n`-action on `F.obj (mk n)` induced by a Joyal species `F`. -/
@[instance_reducible]
def speciesMulAction (F : Species.{u}) (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (F.obj (TauCeti.FiniteBijection.mk n)) where
  smul σ c := F.map (TauCeti.FiniteBijection.Hom.mk σ) c
  one_smul c := by change F.map (𝟙 (TauCeti.FiniteBijection.mk n)) c = c; rw [F.map_id]; rfl
  mul_smul σ τ c := by
    let fτ : TauCeti.FiniteBijection.mk n ⟶ TauCeti.FiniteBijection.mk n :=
      TauCeti.FiniteBijection.Hom.mk τ
    let fσ : TauCeti.FiniteBijection.mk n ⟶ TauCeti.FiniteBijection.mk n :=
      TauCeti.FiniteBijection.Hom.mk σ
    have h : (TauCeti.FiniteBijection.Hom.mk (σ * τ) :
        TauCeti.FiniteBijection.mk n ⟶ TauCeti.FiniteBijection.mk n) = fτ ≫ fσ := by
      apply TauCeti.FiniteBijection.hom_ext; intro _; rfl
    change F.map (TauCeti.FiniteBijection.Hom.mk (σ * τ)) c = F.map fσ (F.map fτ c)
    rw [h, F.map_comp]; rfl
/-- Evaluation of `speciesMulAction` scalar multiplication. -/
@[simp] lemma speciesMulAction_smul (F : Species.{u}) {n : ℕ} (σ : Equiv.Perm (Fin n))
    (c : F.obj (TauCeti.FiniteBijection.mk n)) :
    @SMul.smul (Equiv.Perm (Fin n)) _ (speciesMulAction F n).toSMul σ c =
      F.map (TauCeti.FiniteBijection.Hom.mk σ) c := rfl

/-- Construct a Joyal species from a sequence of left `S_n`-sets `C n`. -/
def Species.ofSeq (C : ℕ → Type u) [∀ n, MulAction (Equiv.Perm (Fin n)) (C n)] :
    Species.{u} where
  obj n := C n.len
  map {n m} f := ↾fun c ↦
    let h := congrArg TauCeti.FiniteBijection.len (TauCeti.FiniteBijection.eq_of_hom f)
    ((finCongr h).symm.trans f.toEquiv) • (h ▸ c)
  map_id n := by ext c; exact one_smul (Equiv.Perm (Fin n.len)) c
  map_comp {n m k} f g := by
    obtain rfl := TauCeti.FiniteBijection.eq_of_hom f
    obtain rfl := TauCeti.FiniteBijection.eq_of_hom g
    ext c; exact mul_smul g.toEquiv f.toEquiv c
/-- Object action of `Species.ofSeq`. -/
@[simp, grind =] lemma Species.ofSeq_obj (C : ℕ → Type u)
    [∀ n, MulAction (Equiv.Perm (Fin n)) (C n)] (n : TauCeti.FiniteBijection) :
    (Species.ofSeq C).obj n = C n.len := rfl
/-- Morphism action of `Species.ofSeq` on an automorphism of `mk n`. -/
@[grind =] lemma Species.ofSeq_map_self (C : ℕ → Type u)
    [∀ n, MulAction (Equiv.Perm (Fin n)) (C n)] {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : C n) :
    (Species.ofSeq C).map (TauCeti.FiniteBijection.Hom.mk σ :
      TauCeti.FiniteBijection.mk n ⟶ TauCeti.FiniteBijection.mk n) c = σ • c := rfl
end JoyalSpecies

section SymmetricTensor
universe w w₁ w₂ v v₁ v₂ v₁' v₂' v₃ u

/-- Diagonal left `G`-action on `(A → X) × C`: `g • (φ, c) = (fun a ↦ φ (g⁻¹ • a), g • c)`. -/
@[instance_reducible]
def tensorProdMulAction (G : Type w) [Group G] (A : Type v₁) [MulAction G A] (C : Type v₂)
    [MulAction G C] (X : Type u) : MulAction G ((A → X) × C) where
  smul g p := (fun a ↦ p.1 (g⁻¹ • a), g • p.2)
  one_smul p := Prod.ext (funext fun a ↦ congrArg p.1 (by rw [inv_one, one_smul])) (one_smul G p.2)
  mul_smul g h p := Prod.ext (funext fun a ↦ congrArg p.1 (by simp [mul_smul])) (mul_smul g h p.2)
/-- Evaluation of `tensorProdMulAction` scalar multiplication. -/
@[simp] lemma tensorProdMulAction_smul {G : Type w} [Group G] {A : Type v₁} [MulAction G A]
    {C : Type v₂} [MulAction G C] {X : Type u} (g : G) (φ : A → X) (c : C) :
    @SMul.smul G ((A → X) × C) (tensorProdMulAction G A C X).toSMul g (φ, c) =
      (fun a ↦ φ (g⁻¹ • a), g • c) := rfl

/-- Orbit equivalence relation on `(A → X) × C` defining `X^A ⊗_G C`. -/
def tensorOrbitSetoid (G : Type w) [Group G] (A : Type v₁) [MulAction G A] (C : Type v₂)
    [MulAction G C] (X : Type u) : Setoid ((A → X) × C) :=
  @MulAction.orbitRel G ((A → X) × C) _ (tensorProdMulAction G A C X)
/-- Characterization of equivalence in `tensorOrbitSetoid`. -/
theorem tensorOrbitSetoid_iff {G : Type w} [Group G] {A : Type v₁} [MulAction G A] {C : Type v₂}
    [MulAction G C] {X : Type u} (p₁ p₂ : (A → X) × C) :
    (tensorOrbitSetoid G A C X).r p₁ p₂ ↔
      ∃ g : G, (fun a ↦ p₂.1 (g⁻¹ • a)) = p₁.1 ∧ g • p₂.2 = p₁.2 :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩,
    fun ⟨g, h₁, h₂⟩ ↦ ⟨g, Prod.ext h₁ h₂⟩⟩
/-- Inverse-free characterization of equivalence in `tensorOrbitSetoid`. -/
theorem tensorOrbitSetoid_iff' {G : Type w} [Group G] {A : Type v₁} [MulAction G A] {C : Type v₂}
    [MulAction G C] {X : Type u} (p₁ p₂ : (A → X) × C) :
    (tensorOrbitSetoid G A C X).r p₁ p₂ ↔
      ∃ g : G, (fun a ↦ p₁.1 (g • a)) = p₂.1 ∧ p₁.2 = g • p₂.2 :=
  (tensorOrbitSetoid_iff p₁ p₂).trans
    ⟨fun ⟨g, h₁, h₂⟩ ↦ ⟨g, funext fun a ↦ by rw [← h₁]; simp, h₂.symm⟩,
     fun ⟨g, h₁, h₂⟩ ↦ ⟨g, funext fun a ↦ by rw [← h₁]; simp, h₂.symm⟩⟩

/-- Symmetric tensor functor `X ↦ X^A ⊗_G C` on `Type u`. -/
def symmetricTensorFunctor (G : Type w) [Group G] (A : Type v₁) [MulAction G A] (C : Type v₂)
    [MulAction G C] : Type u ⥤ Type (max u v₁ v₂) where
  obj X := Quotient (tensorOrbitSetoid G A C X)
  map f := ↾Quotient.map (fun p ↦ (f ∘ p.1, p.2)) fun p₁ p₂ h ↦ (tensorOrbitSetoid_iff _ _).2 <|
    let ⟨g, h₁, h₂⟩ := (tensorOrbitSetoid_iff p₁ p₂).1 h
    ⟨g, funext fun a ↦ congrArg f (congrFun h₁ a), h₂⟩
  map_id _ := by ext q; induction q using Quotient.inductionOn'; rfl
  map_comp _ _ := by ext q; induction q using Quotient.inductionOn'; rfl
/-- Object action of `symmetricTensorFunctor`. -/
@[simp, grind =] lemma symmetricTensorFunctor_obj (G : Type w) [Group G] (A : Type v₁)
    [MulAction G A] (C : Type v₂) [MulAction G C] (X : Type u) :
    (symmetricTensorFunctor.{w, v₁, v₂, u} G A C).obj X =
      Quotient (tensorOrbitSetoid G A C X) := rfl
/-- Morphism action of `symmetricTensorFunctor` on quotient representatives. -/
@[grind =] lemma symmetricTensorFunctor_map_mk (G : Type w) [Group G] (A : Type v₁)
    [MulAction G A] (C : Type v₂) [MulAction G C] {X Y : Type u} (f : X ⟶ Y) (φ : A → X) (c : C) :
    (symmetricTensorFunctor.{w, v₁, v₂, u} G A C).map f
        (Quotient.mk (tensorOrbitSetoid G A C X) (φ, c)) =
      Quotient.mk (tensorOrbitSetoid G A C Y) (f ∘ φ, c) := rfl
/-- Equality criterion in `(symmetricTensorFunctor G A C).obj X`. -/
theorem symmetricTensorFunctor_mk_eq_iff {G : Type w} [Group G] {A : Type v₁} [MulAction G A]
    {C : Type v₂} [MulAction G C] {X : Type u} (φ₁ φ₂ : A → X) (c₁ c₂ : C) :
    Quotient.mk (tensorOrbitSetoid G A C X) (φ₁, c₁) =
        Quotient.mk (tensorOrbitSetoid G A C X) (φ₂, c₂) ↔
      ∃ g : G, (fun a ↦ φ₁ (g • a)) = φ₂ ∧ c₁ = g • c₂ :=
  Quotient.eq''.trans (tensorOrbitSetoid_iff' (φ₁, c₁) (φ₂, c₂))
/-- Coequalizer identity `φ ⊗ (g • c) = (fun a ↦ φ (g • a)) ⊗ c` in `X^A ⊗_G C`. -/
theorem symmetricTensorFunctor_mk_smul {G : Type w} [Group G] {A : Type v₁} [MulAction G A]
    {C : Type v₂} [MulAction G C] {X : Type u} (φ : A → X) (g : G) (c : C) :
    Quotient.mk (tensorOrbitSetoid G A C X) (φ, g • c) =
      Quotient.mk (tensorOrbitSetoid G A C X) (fun a ↦ φ (g • a), c) :=
  (symmetricTensorFunctor_mk_eq_iff φ _ (g • c) c).2 ⟨g, rfl, rfl⟩
/-- Every symmetric tensor functor `X ↦ X^A ⊗_G C` is taut. -/
theorem isTaut_symmetricTensorFunctor (G : Type w) [Group G] (A : Type v₁) [MulAction G A]
    (C : Type v₂) [MulAction G C] : IsTaut (symmetricTensorFunctor.{w, v₁, v₂, u} G A C) := by
  refine (isTaut_types_iff (symmetricTensorFunctor.{w, v₁, v₂, u} G A C)).2 ⟨?_, fun X Z f s ↦ ?_⟩
  · intro X Y f hf q₁ q₂ h; refine Quotient.inductionOn₂' q₁ q₂ (fun p₁ p₂ h ↦ ?_) h
    obtain ⟨g, h₁, h₂⟩ := (symmetricTensorFunctor_mk_eq_iff (f ∘ p₁.1) (f ∘ p₂.1) p₁.2 p₂.2).1 h
    exact (symmetricTensorFunctor_mk_eq_iff p₁.1 p₂.1 p₁.2 p₂.2).2
      ⟨g, funext fun a ↦ hf (congrFun h₁ a), h₂⟩
  · ext q; refine Quotient.inductionOn' q fun p ↦ ⟨fun ⟨q₀, h⟩ ↦ Quotient.inductionOn' q₀
      (fun r h ↦ let ⟨g, h₁, h₂⟩ :=
          (symmetricTensorFunctor_mk_eq_iff (Subtype.val ∘ r.1) p.1 r.2 p.2).1 h
        ⟨Quotient.mk _ (fun a ↦ ⟨f (r.1 a).1, (r.1 a).2⟩, r.2),
          (symmetricTensorFunctor_mk_eq_iff _ _ _ _).2
            ⟨g, funext fun a ↦ congrArg f (congrFun h₁ a), h₂⟩⟩) h,
      fun ⟨q₀, h⟩ ↦ Quotient.inductionOn' q₀ (fun r h ↦ ?_) h⟩
    obtain ⟨g, h₁, _⟩ :=
      (symmetricTensorFunctor_mk_eq_iff (Subtype.val ∘ r.1) (f ∘ p.1) r.2 p.2).1 h
    have ha : ∀ a, (r.1 (g • a)).1 = f (p.1 a) := fun a ↦ congrFun h₁ a
    exact ⟨Quotient.mk _ (fun a ↦ ⟨p.1 a, Set.mem_preimage.2 (ha a ▸ (r.1 (g • a)).2)⟩, p.2), rfl⟩

/-- Unquotiented tensor functor `X ↦ (A → X) × C` on `Type u`. -/
def tensorPreFunctor (A : Type v₁) (C : Type v₂) : Type u ⥤ Type (max u v₁ v₂) where
  obj X := (A → X) × C; map f := ↾fun p ↦ (f ∘ p.1, p.2); map_id _ := rfl; map_comp _ _ := rfl
/-- `G`-action on `tensorPreFunctor A C` as `G →* Aut (tensorPreFunctor A C)`. -/
def tensorPreAutHom (G : Type w) [Group G] (A : Type v₁) [MulAction G A] (C : Type v₂)
    [MulAction G C] : G →* Aut (tensorPreFunctor.{v₁, v₂, u} A C) :=
  @autHomOfMulAction G _ (Type u) _ (tensorPreFunctor.{v₁, v₂, u} A C)
    (tensorProdMulAction G A C) fun _ _ _ _ _ ↦ rfl
/-- Natural isomorphism between `symmetricTensorFunctor G A C` and `groupQuotientFunctor`. -/
noncomputable def symmetricTensorFunctorIsoGroupQuotient (G : Type w) [Group G] (A : Type v₁)
    [MulAction G A] (C : Type v₂) [MulAction G C] :
    symmetricTensorFunctor.{w, v₁, v₂, u} G A C ≅
      groupQuotientFunctor (tensorPreFunctor.{v₁, v₂, u} A C)
        (tensorPreAutHom.{w, v₁, v₂, u} G A C) :=
  NatIso.ofComponents (fun X ↦ (@groupQuotientEquiv G _ (Type u) _
    (tensorPreFunctor.{v₁, v₂, u} A C) (tensorPreAutHom.{w, v₁, v₂, u} G A C) X
    (tensorProdMulAction G A C X) fun _ _ ↦ rfl).toIso)
    fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun (q : Quotient (tensorOrbitSetoid G A C X)) ↦ by
      induction q using Quotient.inductionOn' with
      | h p => exact (@groupQuotientEquiv_naturality G _ (Type u) _
          (tensorPreFunctor.{v₁, v₂, u} A C) (tensorPreAutHom.{w, v₁, v₂, u} G A C) X Y f
          (tensorProdMulAction G A C X) (tensorProdMulAction G A C Y)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p).symm

/-- Pointwise equivalence `(symmetricTensorFunctor G A C).obj X ≃ (actionQuotientFunctor G A).obj X`
for a subsingleton nonempty `G`-set `C`. -/
noncomputable def symmetricTensorSubsingletonEquiv (G : Type w) [Group G] (A : Type v₁)
    [MulAction G A] (C : Type v₂) [MulAction G C] [Subsingleton C] [Nonempty C] (X : Type u) :
    (symmetricTensorFunctor.{w, v₁, v₂, u} G A C).obj X ≃
      (actionQuotientFunctor.{w, v₁, u} G A).obj X where
  toFun := Quotient.lift (fun p ↦ Quotient.mk _ p.1) fun p₁ p₂ h ↦
    let ⟨g, h₁, _⟩ := (tensorOrbitSetoid_iff' p₁ p₂).1 h
    Quotient.sound ((powerOrbitSetoid_iff' p₁.1 p₂.1).2 ⟨g, h₁⟩)
  invFun := Quotient.lift (fun φ ↦ Quotient.mk _ (φ, Classical.arbitrary C)) fun φ₁ φ₂ h ↦
    let ⟨g, hg⟩ := (powerOrbitSetoid_iff' φ₁ φ₂).1 h
    Quotient.sound ((tensorOrbitSetoid_iff' _ _).2 ⟨g, hg, Subsingleton.elim _ _⟩)
  left_inv := Quotient.ind fun _ ↦ Quotient.sound
    ((tensorOrbitSetoid_iff' _ _).2 ⟨1, funext fun _ ↦ by simp, Subsingleton.elim _ _⟩)
  right_inv := Quotient.ind fun _ ↦ rfl
/-- Specialization `X^A ⊗_G PUnit ≅ X^A / G` in arbitrary exponent universe `v`. -/
noncomputable def symmetricTensorUnitIso (G : Type w) [Group G] (A : Type v) [MulAction G A]
    [MulAction G PUnit.{1}] :
    symmetricTensorFunctor.{w, v, 0, u} G A PUnit.{1} ≅ actionQuotientFunctor.{w, v, u} G A :=
  NatIso.ofComponents (fun X ↦ (symmetricTensorSubsingletonEquiv G A PUnit.{1} X).toIso)
    fun _ ↦ ConcreteCategory.hom_ext _ _
      fun (q : Quotient (tensorOrbitSetoid G A PUnit.{1} _)) ↦ by
        refine Quotient.inductionOn' q fun _ ↦ rfl

/-- Pointwise distribution equivalence for `X^A ⊗_G (Σ i, C i)` over a compatible `G`-action. -/
def symmetricTensorSigmaEquiv (G : Type w) [Group G] (A : Type v₁) [MulAction G A]
    {ι : Type v₃} (C : ι → Type v₂) [∀ i, MulAction G (C i)] [MulAction G (Σ i, C i)]
    (hsmul : ∀ (g : G) (i : ι) (c : C i), g • (⟨i, c⟩ : Σ i, C i) = ⟨i, g • c⟩) (X : Type u) :
    (symmetricTensorFunctor.{w, v₁, max v₂ v₃, u} G A (Σ i, C i)).obj X ≃
      Σ i : ι, (symmetricTensorFunctor.{w, v₁, v₂, u} G A (C i)).obj X where
  toFun := Quotient.lift (fun p ↦ ⟨p.2.1, Quotient.mk (tensorOrbitSetoid G A (C p.2.1) X)
      (p.1, p.2.2)⟩) fun p₁ p₂ h ↦ by
    obtain ⟨g, h₁, h₂⟩ := (tensorOrbitSetoid_iff' p₁ p₂).1 h
    rcases p₁ with ⟨φ₁, ⟨i₁, c₁⟩⟩; rcases p₂ with ⟨φ₂, ⟨i₂, c₂⟩⟩
    have hsm : (⟨i₁, c₁⟩ : Σ i, C i) = ⟨i₂, g • c₂⟩ := h₂.trans (hsmul g i₂ c₂)
    obtain rfl : i₁ = i₂ := congrArg Sigma.fst hsm
    exact Sigma.ext rfl (heq_of_eq ((symmetricTensorFunctor_mk_eq_iff φ₁ φ₂ c₁ c₂).2
      ⟨g, h₁, eq_of_heq (Sigma.ext_iff.mp hsm).2⟩))
  invFun p := Quotient.lift (fun r : (A → X) × C p.1 ↦
      Quotient.mk (tensorOrbitSetoid G A (Σ i, C i) X) (r.1, ⟨p.1, r.2⟩))
    (fun r₁ r₂ h ↦ let ⟨g, h₁, h₂⟩ := (tensorOrbitSetoid_iff' r₁ r₂).1 h
      (symmetricTensorFunctor_mk_eq_iff (C := Σ i, C i) r₁.1 r₂.1 ⟨p.1, r₁.2⟩ ⟨p.1, r₂.2⟩).2
        ⟨g, h₁, (congrArg (Sigma.mk p.1) h₂).trans (hsmul g p.1 r₂.2).symm⟩) p.2
  left_inv := Quotient.ind fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨i, (q : Quotient (tensorOrbitSetoid G A (C i) X))⟩ ↦ by
    refine Quotient.inductionOn' q fun _ ↦ rfl
/-- Functor isomorphism
`symmetricTensorFunctor G A (Σ i, C i) ≅ ∐ symmetricTensorFunctor G A (C i)`. -/
noncomputable def symmetricTensorSigmaIso (G : Type w) [Group G] (A : Type u) [MulAction G A]
    {ι : Type u} (C : ι → Type u) [∀ i, MulAction G (C i)] [MulAction G (Σ i, C i)]
    (hsmul : ∀ (g : G) (i : ι) (c : C i), g • (⟨i, c⟩ : Σ i, C i) = ⟨i, g • c⟩) :
    symmetricTensorFunctor.{w, u, u, u} G A (Σ i, C i) ≅
      ∐ fun i ↦ symmetricTensorFunctor.{w, u, u, u} G A (C i) :=
  sigmaIsoCoprod (fun i ↦ symmetricTensorFunctor.{w, u, u, u} G A (C i))
    (symmetricTensorFunctor.{w, u, u, u} G A (Σ i, C i))
    (fun X ↦ (symmetricTensorSigmaEquiv G A C hsmul X).symm)
    fun _ i (q : Quotient (tensorOrbitSetoid G A (C i) _)) ↦ by
      refine Quotient.inductionOn' q fun ⟨_, _⟩ ↦ rfl
/-- Transport `(symmetricTensorFunctor G₁ A₁ C₁).obj X ≃ (symmetricTensorFunctor G₂ A₂ C₂).obj X`
along an equivariant triple `(eG : G₁ ≃* G₂, eA : A₁ ≃ A₂, eC : C₁ ≃ C₂)`. -/
def symmetricTensorEquivOfEquiv {G₁ : Type w₁} {G₂ : Type w₂} [Group G₁] [Group G₂]
    {A₁ : Type v₁} {A₂ : Type v₂} [MulAction G₁ A₁] [MulAction G₂ A₂]
    {C₁ : Type v₁'} {C₂ : Type v₂'} [MulAction G₁ C₁] [MulAction G₂ C₂]
    (eG : G₁ ≃* G₂) (eA : A₁ ≃ A₂) (eC : C₁ ≃ C₂)
    (heA : ∀ g a, eA (g • a) = eG g • eA a) (heC : ∀ g c, eC (g • c) = eG g • eC c)
    (X : Type u) :
    (symmetricTensorFunctor.{w₁, v₁, v₁', u} G₁ A₁ C₁).obj X ≃
      (symmetricTensorFunctor.{w₂, v₂, v₂', u} G₂ A₂ C₂).obj X where
  toFun := Quotient.lift (fun p ↦ Quotient.mk _ (fun a₂ ↦ p.1 (eA.symm a₂), eC p.2))
    fun p₁ p₂ h ↦ let ⟨g, h₁, h₂⟩ := (tensorOrbitSetoid_iff' p₁ p₂).1 h
      Quotient.sound ((tensorOrbitSetoid_iff' _ _).2 ⟨eG g, funext fun a₂ ↦ by
        have ha : eA.symm (eG g • a₂) = g • eA.symm a₂ :=
          eA.injective (by rw [eA.apply_symm_apply, heA, eA.apply_symm_apply])
        change p₁.1 (eA.symm (eG g • a₂)) = p₂.1 (eA.symm a₂); rw [ha]; exact congrFun h₁ _,
        by change eC p₁.2 = eG g • eC p₂.2; rw [← heC, h₂]⟩)
  invFun := Quotient.lift (fun p ↦ Quotient.mk _ (fun a₁ ↦ p.1 (eA a₁), eC.symm p.2))
    fun p₁ p₂ h ↦ let ⟨g, h₁, h₂⟩ := (tensorOrbitSetoid_iff' p₁ p₂).1 h
      Quotient.sound ((tensorOrbitSetoid_iff' _ _).2 ⟨eG.symm g, funext fun a₁ ↦ by
        have ha : eA (eG.symm g • a₁) = g • eA a₁ := by rw [heA, eG.apply_symm_apply]
        change p₁.1 (eA (eG.symm g • a₁)) = p₂.1 (eA a₁); rw [ha]; exact congrFun h₁ _,
        eC.injective (by
          change eC (eC.symm p₁.2) = eC (eG.symm g • eC.symm p₂.2)
          rw [eC.apply_symm_apply, heC, eG.apply_symm_apply, eC.apply_symm_apply, h₂])⟩)
  left_inv := Quotient.ind fun _ ↦ Quotient.sound
    ((tensorOrbitSetoid_iff' _ _).2 ⟨1, funext fun _ ↦ by simp, by simp⟩)
  right_inv := Quotient.ind fun _ ↦ Quotient.sound
    ((tensorOrbitSetoid_iff' _ _).2 ⟨1, funext fun _ ↦ by simp, by simp⟩)
end SymmetricTensor

section AnalyticFunctors
universe u

/-- Analytic functor `F̃ : Type u ⥤ Type u` associated to a Joyal species `F : Species.{u}`,
defined as the left Kan extension of `F` along `FiniteSurjection.ofBijectionCompToType`. -/
noncomputable def analyticFunctor (F : Species.{u}) : Type u ⥤ Type u :=
  FiniteSurjection.ofBijectionCompToType.{u}.leftKanExtension F
/-- Unit natural transformation `F ⟶ ofBijectionCompToType ⋙ analyticFunctor F`. -/
noncomputable def analyticFunctorUnit (F : Species.{u}) :
    F ⟶ FiniteSurjection.ofBijectionCompToType.{u} ⋙ analyticFunctor F :=
  FiniteSurjection.ofBijectionCompToType.{u}.leftKanExtensionUnit F
noncomputable instance instIsLeftKanExtensionAnalyticFunctor (F : Species.{u}) :
    (analyticFunctor F).IsLeftKanExtension (analyticFunctorUnit F) := by
  unfold analyticFunctor analyticFunctorUnit; infer_instance
/-- Pointwise colimit `(analyticFunctor F).obj X ≅ colimit (CostructuredArrow.proj _ X ⋙ F)`. -/
noncomputable def analyticFunctorObjIsoColimit (F : Species.{u}) (X : Type u) :
    (analyticFunctor F).obj X ≅
      colimit (CostructuredArrow.proj FiniteSurjection.ofBijectionCompToType.{u} X ⋙ F) :=
  (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension
    (analyticFunctor F) (analyticFunctorUnit F) X).isoColimit

/-- Diagram `F.Elements ⥤ (Type u ⥤ Type u)` sending `(n, a)` to the power functor `X ↦ X^n`. -/
def elementsPowerDiagram (F : Species.{u}) : F.Elements ⥤ (Type u ⥤ Type u) where
  obj p := powerFunctor.{0, u} (Fin p.obj.len)
  map {p q} u :=
    { app := fun _ ↦ ↾fun φ i ↦ φ (u.hom.toEquiv.symm i), naturality := fun _ _ _ ↦ rfl }
  map_id _ := by ext X φ; rfl
  map_comp _ _ := by ext X φ; rfl
/-- Object action of `elementsPowerDiagram`. -/
@[simp, grind =] lemma elementsPowerDiagram_obj (F : Species.{u}) (p : F.Elements) :
    (elementsPowerDiagram F).obj p = powerFunctor.{0, u} (Fin p.obj.len) := rfl

/-- Natural isomorphism `colimit (elementsPowerDiagram F) ≅ analyticFunctor F` presenting `F̃` as
the colimit of `X^n` over the groupoid of elements `F.Elements`. -/
noncomputable def analyticFunctorIsoElementsColimit (F : Species.{u}) :
    colimit (elementsPowerDiagram F) ≅ analyticFunctor F := by
  let L := FiniteSurjection.ofBijectionCompToType.{u}
  let D := elementsPowerDiagram F
  let η : F ⟶ L ⋙ colimit D :=
    { app := fun n ↦ ↾fun c ↦ (colimit.ι D (F.elementsMk n c)).app (L.obj n) ULift.up
      naturality := fun {n m} e ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
        let u : F.elementsMk n c ⟶ F.elementsMk m (F.map e c) := Functor.Elements.homMk e rfl
        have hw := ConcreteCategory.congr_hom
          (congr_app (colimit.w D u) (L.obj m)) (fun i ↦ L.map e (ULift.up i))
        have hnat := NatTrans.naturality_apply (colimit.ι D (F.elementsMk n c)) (L.map e) ULift.up
        have harg : (D.map u).app (L.obj m) (fun i ↦ L.map e (ULift.up i)) = ULift.up :=
          funext fun i ↦ congrArg ULift.up (e.toEquiv.apply_symm_apply i)
        exact (congrArg ((colimit.ι D (F.elementsMk m (F.map e c))).app (L.obj m))
          harg.symm).trans (hw.trans hnat) }
  let ιApp (p : F.Elements) : D.obj p ⟶ analyticFunctor F :=
    { app := fun X ↦ ↾fun φ ↦
        (analyticFunctor F).map (↾fun x : ULift.{u} (Fin p.obj.len) ↦ φ x.down)
          ((analyticFunctorUnit F).app p.obj p.val)
      naturality := fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun φ ↦
        (analyticFunctor F).map_comp_apply (↾fun x : ULift.{u} (Fin p.obj.len) ↦ φ x.down) f
          ((analyticFunctorUnit F).app p.obj p.val) }
  let coc : Cocone D :=
    { pt := analyticFunctor F
      ι := { app := ιApp
             naturality := fun {p q} u ↦ NatTrans.ext (funext fun X ↦
               ConcreteCategory.hom_ext _ _ fun φ ↦ by
                 have hu : (analyticFunctorUnit F).app q.obj q.val =
                     (analyticFunctor F).map (L.map u.hom)
                       ((analyticFunctorUnit F).app p.obj p.val) :=
                   u.map_val ▸
                     ConcreteCategory.congr_hom ((analyticFunctorUnit F).naturality u.hom) p.val
                 dsimp [ιApp, D, elementsPowerDiagram]; rw [hu]
                 exact ((analyticFunctor F).map_comp_apply (L.map u.hom)
                   (↾fun x : ULift.{u} (Fin q.obj.len) ↦ φ (u.hom.toEquiv.symm x.down))
                   ((analyticFunctorUnit F).app p.obj p.val)).symm.trans
                   (congrArg (fun g ↦ (analyticFunctor F).map g _)
                     (ConcreteCategory.hom_ext _ _ fun ⟨i⟩ ↦
                       congrArg φ (u.hom.toEquiv.symm_apply_apply i)))) } }
  let toColim : analyticFunctor F ⟶ colimit D :=
    Functor.descOfIsLeftKanExtension (L := L) (F' := analyticFunctor F) (F := F)
      (analyticFunctorUnit F) (colimit D) η
  refine ⟨colimit.desc D coc, toColim, ?_, ?_⟩
  · refine colimit.hom_ext fun p ↦ ?_
    let n := p.obj
    let c := p.val
    have hp : F.elementsMk n c = p := rfl
    rw [← hp]
    apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; intro φ
    have h1 : (colimit.desc D coc).app X ((colimit.ι D (F.elementsMk n c)).app X φ) =
        (analyticFunctor F).map (↾fun x : ULift.{u} (Fin n.len) ↦ φ x.down)
          ((analyticFunctorUnit F).app n c) :=
      ConcreteCategory.congr_hom (congr_app (colimit.ι_desc coc (F.elementsMk n c)) X) φ
    have hnat := NatTrans.naturality_apply toColim (↾fun x : ULift.{u} (Fin n.len) ↦ φ x.down)
      ((analyticFunctorUnit F).app n c)
    have hfac := ConcreteCategory.congr_hom
      ((analyticFunctor F).descOfIsLeftKanExtension_fac_app
        (analyticFunctorUnit F) (colimit D) η n) c
    have hc := NatTrans.naturality_apply (colimit.ι D (F.elementsMk n c))
      (↾fun x : ULift.{u} (Fin n.len) ↦ φ x.down) ULift.up
    change toColim.app X ((colimit.desc D coc).app X ((colimit.ι D (F.elementsMk n c)).app X φ)) =
      (colimit.ι D (F.elementsMk n c)).app X φ
    exact (congrArg (toColim.app X) h1).trans (hnat.trans
      ((congrArg ((colimit D).map (↾fun x : ULift.{u} (Fin n.len) ↦ φ x.down)) hfac).trans
        hc.symm))
  · refine (analyticFunctor F).hom_ext_of_isLeftKanExtension (analyticFunctorUnit F) _ _ ?_
    ext n c
    have hfac : toColim.app (L.obj n) ((analyticFunctorUnit F).app n c) =
        (colimit.ι D (F.elementsMk n c)).app (L.obj n) ULift.up :=
      ConcreteCategory.congr_hom
        ((analyticFunctor F).descOfIsLeftKanExtension_fac_app
          (analyticFunctorUnit F) (colimit D) η n) c
    have hdesc : (colimit.desc D coc).app (L.obj n)
        ((colimit.ι D (F.elementsMk n c)).app (L.obj n) ULift.up) =
        (analyticFunctor F).map (𝟙 (L.obj n)) ((analyticFunctorUnit F).app n c) :=
      ConcreteCategory.congr_hom
        (congr_app (colimit.ι_desc coc (F.elementsMk n c)) (L.obj n)) ULift.up
    change (colimit.desc D coc).app (L.obj n)
      (toColim.app (L.obj n) ((analyticFunctorUnit F).app n c)) =
      (analyticFunctorUnit F).app n c
    exact (congrArg ((colimit.desc D coc).app (L.obj n)) hfac).trans
      (hdesc.trans (ConcreteCategory.congr_hom ((analyticFunctor F).map_id (L.obj n)) _))
/-- Classical analytic functors are taut. -/
theorem isTaut_analyticFunctor (F : Species.{u}) : IsTaut (analyticFunctor F) := by
  have : IsConfluent F.Elements := isConfluent_of_groupoid F.Elements
  exact (isTaut_iff_of_iso (analyticFunctorIsoElementsColimit F).symm).2
    (isTaut_colimit (elementsPowerDiagram F) fun p ↦ isTaut_powerFunctor (Fin p.obj.len))

/-- Explicit series form `X ↦ ∑_{n=0}^∞ X^n ⊗_{S_n} F(n)` of an analytic functor. -/
def sigmaSymmetricTensorFunctor (F : Species.{u}) : Type u ⥤ Type u where
  obj X := Σ n : ℕ, (@symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) _ (Fin n) _
    (F.obj (TauCeti.FiniteBijection.mk n)) (speciesMulAction F n)).obj X
  map f := ↾fun p ↦ ⟨p.1, (@symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin p.1)) _
    (Fin p.1) _ (F.obj (TauCeti.FiniteBijection.mk p.1))
    (speciesMulAction F p.1)).map f p.2⟩
  map_id X := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ConcreteCategory.congr_hom
      ((@symmetricTensorFunctor.{0, 0, u, u} _ _ _ _ _ (speciesMulAction F p.1)).map_id X) p.2
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ConcreteCategory.congr_hom
      ((@symmetricTensorFunctor.{0, 0, u, u} _ _ _ _ _ (speciesMulAction F p.1)).map_comp f g) p.2
/-- Object action of `sigmaSymmetricTensorFunctor`. -/
@[simp, grind =] lemma sigmaSymmetricTensorFunctor_obj (F : Species.{u}) (X : Type u) :
    (sigmaSymmetricTensorFunctor F).obj X = Σ n : ℕ, (@symmetricTensorFunctor.{0, 0, u, u}
      (Equiv.Perm (Fin n)) _ (Fin n) _ (F.obj (TauCeti.FiniteBijection.mk n))
      (speciesMulAction F n)).obj X := rfl
/-- Morphism action of `sigmaSymmetricTensorFunctor`. -/
@[grind =] lemma sigmaSymmetricTensorFunctor_map_mk (F : Species.{u}) {X Y : Type u}
    (f : X ⟶ Y) (n : ℕ) (q : (@symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) _
      (Fin n) _ (F.obj (TauCeti.FiniteBijection.mk n)) (speciesMulAction F n)).obj X) :
    (sigmaSymmetricTensorFunctor F).map f ⟨n, q⟩ =
      ⟨n, (@symmetricTensorFunctor.{0, 0, u, u} _ _ _ _ _ (speciesMulAction F n)).map f q⟩ := rfl

/-- Natural isomorphism `analyticFunctor F ≅ ∑_{n=0}^∞ X^n ⊗_{S_n} F(n)`. -/
noncomputable def analyticFunctorIsoSigmaTensor (F : Species.{u}) :
    analyticFunctor F ≅ sigmaSymmetricTensorFunctor F := by
  let L := FiniteSurjection.ofBijectionCompToType.{u}
  let mkQ (n : ℕ) {X : Type u} (φ : Fin n → X) (c : F.obj (TauCeti.FiniteBijection.mk n)) :
      (@symmetricTensorFunctor.{0, 0, u, u} (Equiv.Perm (Fin n)) _ (Fin n) _
        (F.obj (TauCeti.FiniteBijection.mk n)) (speciesMulAction F n)).obj X :=
    Quotient.mk _ (φ, c)
  let η : F ⟶ L ⋙ sigmaSymmetricTensorFunctor F :=
    { app := fun n ↦ ↾fun c ↦
        (⟨n.len, mkQ n.len ULift.up c⟩ : (sigmaSymmetricTensorFunctor F).obj (L.obj n))
      naturality := fun {n m} e ↦ ConcreteCategory.hom_ext _ _ fun c ↦ by
        obtain rfl := TauCeti.FiniteBijection.eq_of_hom e
        let σ : Equiv.Perm (Fin n.len) := e.toEquiv
        refine Sigma.ext rfl (heq_of_eq ?_)
        let upN : Fin n.len → L.obj n := ULift.up
        have harg : (fun a : Fin n.len ↦ (L.map e ∘ upN) (σ.symm a)) = upN :=
          funext fun a ↦ congrArg ULift.up (Equiv.apply_symm_apply σ a)
        have hsm : c = @SMul.smul _ _ (speciesMulAction F n.len).toSMul σ.symm (F.map e c) :=
          (@inv_smul_smul (Equiv.Perm (Fin n.len)) _ _ (speciesMulAction F n.len) σ c).symm
        change mkQ n.len upN (F.map e c) = mkQ n.len (L.map e ∘ upN) c
        exact ((@symmetricTensorFunctor_mk_eq_iff _ _ _ _ _
          (speciesMulAction F n.len) _ (L.map e ∘ upN) upN c (F.map e c)).2
          ⟨σ.symm, harg, hsm⟩).symm }
  let toSig : analyticFunctor F ⟶ sigmaSymmetricTensorFunctor F :=
    Functor.descOfIsLeftKanExtension (L := L) (F' := analyticFunctor F) (F := F)
      (analyticFunctorUnit F) (sigmaSymmetricTensorFunctor F) η
  let fromSig : sigmaSymmetricTensorFunctor F ⟶ analyticFunctor F :=
    { app := fun X ↦ ↾fun p ↦
        @Quotient.lift _ _ (@tensorOrbitSetoid (Equiv.Perm (Fin p.1)) _ (Fin p.1) _
          (F.obj (TauCeti.FiniteBijection.mk p.1)) (speciesMulAction F p.1) X)
          (fun r ↦ (analyticFunctor F).map (↾fun x : ULift.{u} (Fin p.1) ↦ r.1 x.down)
            ((analyticFunctorUnit F).app (TauCeti.FiniteBijection.mk p.1) r.2))
          (fun r₁ r₂ h ↦ by
            obtain ⟨σ, h₁, h₂⟩ := (@tensorOrbitSetoid_iff' _ _ _ _ _
              (speciesMulAction F p.1) _ r₁ r₂).1 h
            let eσ : TauCeti.FiniteBijection.mk p.1 ⟶ TauCeti.FiniteBijection.mk p.1 :=
              TauCeti.FiniteBijection.Hom.mk σ
            have h₂' : r₁.2 = F.map eσ r₂.2 := h₂
            have hnat := ConcreteCategory.congr_hom ((analyticFunctorUnit F).naturality eσ) r₂.2
            exact (congrArg ((analyticFunctor F).map (↾fun x : ULift.{u} (Fin p.1) ↦ r₁.1 x.down) ∘
                (analyticFunctorUnit F).app (TauCeti.FiniteBijection.mk p.1)) h₂').trans
              ((congrArg ((analyticFunctor F).map
                (↾fun x : ULift.{u} (Fin p.1) ↦ r₁.1 x.down)) hnat).trans
                (((analyticFunctor F).map_comp_apply (L.map eσ)
                  (↾fun x : ULift.{u} (Fin p.1) ↦ r₁.1 x.down)
                  ((analyticFunctorUnit F).app _ r₂.2)).symm.trans
                  (congrArg (fun g ↦ (analyticFunctor F).map g _)
                    (ConcreteCategory.hom_ext _ _ fun ⟨i⟩ ↦ congrFun h₁ i))))) p.2
      naturality := fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun ⟨n, q⟩ ↦ by
        induction q using Quotient.inductionOn' with
        | h r =>
          exact (analyticFunctor F).map_comp_apply (↾fun x : ULift.{u} (Fin n) ↦ r.1 x.down) f
            ((analyticFunctorUnit F).app (TauCeti.FiniteBijection.mk n) r.2) }
  refine ⟨toSig, fromSig, ?_, ?_⟩
  · refine (analyticFunctor F).hom_ext_of_isLeftKanExtension (analyticFunctorUnit F) _ _ ?_
    ext n c
    have hfac : toSig.app (L.obj n) ((analyticFunctorUnit F).app n c) = η.app n c :=
      ConcreteCategory.congr_hom
        ((analyticFunctor F).descOfIsLeftKanExtension_fac_app
          (analyticFunctorUnit F) (sigmaSymmetricTensorFunctor F) η n) c
    change fromSig.app (L.obj n) (toSig.app (L.obj n) ((analyticFunctorUnit F).app n c)) =
      (analyticFunctorUnit F).app n c
    exact (congrArg (fromSig.app (L.obj n)) hfac).trans
      (ConcreteCategory.congr_hom ((analyticFunctor F).map_id (L.obj n))
        ((analyticFunctorUnit F).app n c))
  · apply NatTrans.ext; funext X; apply ConcreteCategory.hom_ext; rintro ⟨n, q⟩
    induction q using Quotient.inductionOn' with
    | h r =>
      have hnat : toSig.app X
          ((analyticFunctor F).map (↾fun x : ULift.{u} (Fin n) ↦ r.1 x.down)
            ((analyticFunctorUnit F).app (TauCeti.FiniteBijection.mk n) r.2)) =
          (sigmaSymmetricTensorFunctor F).map (↾fun x : ULift.{u} (Fin n) ↦ r.1 x.down)
            (toSig.app (L.obj (TauCeti.FiniteBijection.mk n))
              ((analyticFunctorUnit F).app (TauCeti.FiniteBijection.mk n) r.2)) :=
        NatTrans.naturality_apply toSig (↾fun x : ULift.{u} (Fin n) ↦ r.1 x.down)
          ((analyticFunctorUnit F).app (TauCeti.FiniteBijection.mk n) r.2)
      have hfac : toSig.app (L.obj (TauCeti.FiniteBijection.mk n))
          ((analyticFunctorUnit F).app (TauCeti.FiniteBijection.mk n) r.2) =
          η.app (TauCeti.FiniteBijection.mk n) r.2 :=
        ConcreteCategory.congr_hom
          ((analyticFunctor F).descOfIsLeftKanExtension_fac_app
            (analyticFunctorUnit F) (sigmaSymmetricTensorFunctor F) η
            (TauCeti.FiniteBijection.mk n)) r.2
      exact hnat.trans ((congrArg ((sigmaSymmetricTensorFunctor F).map
        (↾fun x : ULift.{u} (Fin n) ↦ r.1 x.down)) hfac).trans rfl)
end AnalyticFunctors

section CosetBridgeAndComparison
universe w v₁ v₂ u

private lemma eqToHom_symm_eq_iff {α β : Type u} (h : α = β) (a : α) (b : β) :
    (eqToHom h.symm : β ⟶ α) b = a ↔ (eqToHom h : α ⟶ β) a = b := by subst h; exact eq_comm

/-- Pointwise equivalence `(symmetricTensorFunctor G A (G ⧸ H)).obj X ≃
(actionQuotientFunctor H A).obj X`. -/
def symmetricTensorCosetEquiv (G : Type w) [Group G] (H : Subgroup G) (A : Type v₁)
    [MulAction G A] (X : Type u) :
    (symmetricTensorFunctor.{w, v₁, w, u} G A (G ⧸ H)).obj X ≃
      (actionQuotientFunctor.{w, v₁, u} H A).obj X where
  toFun := Quotient.lift (fun p ↦ Quotient.lift (fun g₀ ↦ Quotient.mk _ (fun a ↦ p.1 (g₀ • a)))
    (fun g₁ g₂ hab ↦ Quotient.sound ((powerOrbitSetoid_iff' _ _).2
      ⟨⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hab⟩, funext fun a ↦ by
        change p.1 (g₁ • ((g₁⁻¹ * g₂) • a)) = p.1 (g₂ • a); rw [← mul_smul, mul_inv_cancel_left]⟩))
    p.2) fun p₁ p₂ h ↦ by
      obtain ⟨k, h₁, h₂⟩ := (tensorOrbitSetoid_iff' p₁ p₂).1 h
      rcases p₁ with ⟨φ₁, q₁⟩; rcases p₂ with ⟨φ₂, q₂⟩
      induction q₁ using Quotient.inductionOn' with
      | h g₁ => induction q₂ using Quotient.inductionOn' with
        | h g₂ =>
          exact Quotient.sound ((powerOrbitSetoid_iff' _ _).2
            ⟨⟨g₁⁻¹ * (k * g₂), QuotientGroup.leftRel_apply.mp (Quotient.exact h₂)⟩,
              funext fun a ↦ by
                change φ₁ (g₁ • ((g₁⁻¹ * (k * g₂)) • a)) = φ₂ (g₂ • a)
                rw [← mul_smul, mul_inv_cancel_left, mul_smul]; exact congrFun h₁ (g₂ • a)⟩)
  invFun := Quotient.lift (fun φ ↦ Quotient.mk _ (φ, QuotientGroup.mk (1 : G))) fun φ₁ φ₂ h ↦
    let ⟨h₀, hh₀⟩ := (powerOrbitSetoid_iff' φ₁ φ₂).1 h
    Quotient.sound ((tensorOrbitSetoid_iff' _ _).2 ⟨(h₀ : G), hh₀,
      Quotient.sound (QuotientGroup.leftRel_apply.mpr
        (show (1 : G)⁻¹ * ((h₀ : G) * 1) ∈ H by rw [inv_one, one_mul, mul_one]; exact h₀.2))⟩)
  left_inv := fun q ↦ Quotient.inductionOn' q fun ⟨φ, qg⟩ ↦ by
    induction qg using Quotient.inductionOn' with
    | h g => exact Quotient.sound ((tensorOrbitSetoid_iff' _ _).2 ⟨g⁻¹, funext fun a ↦ by
        simp [← mul_smul], (congrArg QuotientGroup.mk (inv_mul_cancel g)).symm⟩)
  right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ Quotient.sound
    ((powerOrbitSetoid_iff' _ _).2 ⟨(1 : H), funext fun _ ↦ by simp⟩)
/-- Naturality of `symmetricTensorCosetEquiv`. -/
lemma symmetricTensorCosetEquiv_naturality (G : Type w) [Group G] (H : Subgroup G) (A : Type v₁)
    [MulAction G A] {X Y : Type u} (f : X ⟶ Y)
    (q : (symmetricTensorFunctor.{w, v₁, w, u} G A (G ⧸ H)).obj X) :
    (actionQuotientFunctor.{w, v₁, u} H A).map f (symmetricTensorCosetEquiv G H A X q) =
      symmetricTensorCosetEquiv G H A Y
        ((symmetricTensorFunctor.{w, v₁, w, u} G A (G ⧸ H)).map f q) := by
  refine Quotient.inductionOn' q fun ⟨_, qg⟩ ↦ ?_
  induction qg using Quotient.inductionOn' with | h _ => rfl
/-- Coset bridge `X^A ⊗_G (G ⧸ H) ≅ X^A / H` when `G` and `A` live in `Type u`. -/
def symmetricTensorCosetIso (G : Type u) [Group G] (H : Subgroup G) (A : Type u) [MulAction G A] :
    symmetricTensorFunctor.{u, u, u, u} G A (G ⧸ H) ≅ actionQuotientFunctor.{u, u, u} H A :=
  NatIso.ofComponents (fun X ↦ (symmetricTensorCosetEquiv G H A X).toIso)
    fun f ↦ ConcreteCategory.hom_ext _ _ fun q ↦
      (symmetricTensorCosetEquiv_naturality G H A f q).symm
/-- Finite coset bridge `X^n ⊗_{S_n} (S_n ⧸ H) ≅ X^n / H` for any subgroup `H ≤ S_n`. -/
def symmetricTensorFinCosetIso (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :
    symmetricTensorFunctor.{0, 0, 0, u} (Equiv.Perm (Fin n)) (Fin n)
        (Equiv.Perm (Fin n) ⧸ H) ≅ actionQuotientFunctor.{0, 0, u} H (Fin n) :=
  NatIso.ofComponents (fun X ↦ (symmetricTensorCosetEquiv _ H (Fin n) X).toIso)
    fun f ↦ ConcreteCategory.hom_ext _ _ fun q ↦
      (symmetricTensorCosetEquiv_naturality _ H (Fin n) f q).symm

/-- Pointwise orbit decomposition of `X^A ⊗_G C` into `∑_{ω : C / G} X^A / Stab(ω.out)`. -/
noncomputable def symmetricTensorOrbitEquiv (G : Type w) [Group G] (A : Type v₁) [MulAction G A]
    (C : Type v₂) [MulAction G C] (X : Type u) :
    (symmetricTensorFunctor.{w, v₁, v₂, u} G A C).obj X ≃
      Σ ω : MulAction.orbitRel.Quotient G C,
        (actionQuotientFunctor.{w, v₁, u} (MulAction.stabilizer G ω.out) A).obj X :=
  let Ω := MulAction.orbitRel.Quotient G C
  let actOrb : MulAction G (Σ ω : Ω, G ⧸ MulAction.stabilizer G ω.out) :=
    { smul := fun g p ↦ ⟨p.1, g • p.2⟩
      one_smul := fun ⟨_, q⟩ ↦ Sigma.ext rfl (heq_of_eq (one_smul G q))
      mul_smul := fun g h ⟨_, q⟩ ↦ Sigma.ext rfl (heq_of_eq (mul_smul g h q)) }
  let eC := MulAction.selfEquivSigmaOrbitsQuotientStabilizer G C
  have heC : ∀ (g : G) (c : C), eC (g • c) = @SMul.smul _ _ actOrb.toSMul g (eC c) := fun g c ↦ by
    have hsymm : ∀ (ω : Ω) (q : G ⧸ MulAction.stabilizer G ω.out),
        eC.symm ⟨ω, g • q⟩ = g • eC.symm ⟨ω, q⟩ := fun ω q ↦ by
      induction q using Quotient.inductionOn' with
      | h h₀ => exact MulAction.ofQuotientStabilizer_smul G ω.out g h₀
    calc
      eC (g • c) = eC (g • eC.symm (eC c)) := by rw [eC.symm_apply_apply]
      _ = eC (eC.symm ⟨(eC c).1, g • (eC c).2⟩) := by rw [← hsymm (eC c).1 (eC c).2]
      _ = ⟨(eC c).1, g • (eC c).2⟩ := eC.apply_symm_apply _
  ((@symmetricTensorEquivOfEquiv G G _ _ A A _ _ C _ _ actOrb
    (MulEquiv.refl G) (Equiv.refl A) eC (fun _ _ ↦ rfl) heC X).trans
    (@symmetricTensorSigmaEquiv G _ A _ Ω (fun ω ↦ G ⧸ MulAction.stabilizer G ω.out)
      (fun _ ↦ inferInstance) actOrb (fun _ _ _ ↦ rfl) X)).trans
    (Equiv.sigmaCongrRight fun ω ↦ symmetricTensorCosetEquiv G (MulAction.stabilizer G ω.out) A X)
/-- Naturality of `symmetricTensorOrbitEquiv`. -/
lemma symmetricTensorOrbitEquiv_naturality (G : Type w) [Group G] (A : Type v₁) [MulAction G A]
    (C : Type v₂) [MulAction G C] {X Y : Type u} (f : X ⟶ Y)
    (q : (symmetricTensorFunctor.{w, v₁, v₂, u} G A C).obj X) :
    (symmetricTensorOrbitEquiv G A C Y
      ((symmetricTensorFunctor.{w, v₁, v₂, u} G A C).map f q)) =
      ⟨(symmetricTensorOrbitEquiv G A C X q).1,
        (actionQuotientFunctor.{w, v₁, u}
          (MulAction.stabilizer G (symmetricTensorOrbitEquiv G A C X q).1.out) A).map f
          (symmetricTensorOrbitEquiv G A C X q).2⟩ := by
  refine Quotient.inductionOn' q fun p ↦ Sigma.ext rfl (heq_of_eq ?_)
  exact (symmetricTensorCosetEquiv_naturality G
    (MulAction.stabilizer G (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G C p.2).1.out)
    A f (Quotient.mk _ (p.1, (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G C p.2).2))).symm
/-- Orbit decomposition `X^A ⊗_G C ≅ ∐_{ω : C/G} X^A / Stab(ω.out)` in `Type u`. -/
noncomputable def symmetricTensorOrbitIso (G : Type u) [Group G] (A : Type u) [MulAction G A]
    (C : Type u) [MulAction G C] :
    symmetricTensorFunctor.{u, u, u, u} G A C ≅ ∐ fun ω : MulAction.orbitRel.Quotient G C ↦
      actionQuotientFunctor.{u, u, u} (MulAction.stabilizer G ω.out) A :=
  let Fω : MulAction.orbitRel.Quotient G C → Type u ⥤ Type u := fun ω ↦
    actionQuotientFunctor.{u, u, u} (MulAction.stabilizer G ω.out) A
  sigmaIsoCoprod Fω (symmetricTensorFunctor.{u, u, u, u} G A C)
    (fun X ↦ (symmetricTensorOrbitEquiv G A C X).symm)
    fun {X Y} f ω (q : (Fω ω).obj X) ↦ by
      have h := symmetricTensorOrbitEquiv_naturality G A C f
        ((symmetricTensorOrbitEquiv G A C X).symm ⟨ω, q⟩)
      rw [(symmetricTensorOrbitEquiv G A C X).apply_symm_apply] at h
      exact ((Equiv.symm_apply_eq (symmetricTensorOrbitEquiv G A C Y)).2 h.symm).symm

/-- Extended divided power series and classical analytic functors determine the same class of
endofunctors on `Type u`. -/
theorem analyticFunctor_iff_extendedDividedPower (T : Type u ⥤ Type u) :
    (∃ F : Species.{u}, Nonempty (T ≅ analyticFunctor F)) ↔
      ∃ (I : ℕ → Type u) (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))),
        Nonempty (T ≅ extendedDividedPowerFunctor I G) := by
  constructor
  · rintro ⟨F, ⟨hT⟩⟩
    let actF (n : ℕ) := speciesMulAction F n
    let orbF (n : ℕ) (X : Type u) := @symmetricTensorOrbitEquiv (Equiv.Perm (Fin n)) _ (Fin n) _
      (F.obj (TauCeti.FiniteBijection.mk n)) (actF n) X
    let I (n : ℕ) := @MulAction.orbitRel.Quotient (Equiv.Perm (Fin n))
      (F.obj (TauCeti.FiniteBijection.mk n)) _ (actF n)
    let G (n : ℕ) (ω : I n) := @MulAction.stabilizer (Equiv.Perm (Fin n))
      (F.obj (TauCeti.FiniteBijection.mk n)) _ (actF n) ω.out
    refine ⟨I, G, ⟨hT ≪≫ analyticFunctorIsoSigmaTensor F ≪≫ NatIso.ofComponents (fun X ↦
      eqToIso (sigmaSymmetricTensorFunctor_obj F X) ≪≫
      (Equiv.sigmaCongrRight fun n ↦ orbF n X).toIso ≪≫
      eqToIso (extendedDividedPowerFunctor_obj I G X).symm)
      fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun ⟨n, q⟩ ↦ by
        have hnat := @symmetricTensorOrbitEquiv_naturality (Equiv.Perm (Fin n)) _ (Fin n) _
          (F.obj (TauCeti.FiniteBijection.mk n)) (actF n) X Y f q
        have hmk := extendedDividedPowerFunctor_map_mk I G f n (orbF n X q).1 (orbF n X q).2
        have hX : (eqToHom (extendedDividedPowerFunctor_obj I G X).symm)
            (⟨n, orbF n X q⟩ : Σ n, Σ ω : I n,
              (actionQuotientFunctor.{0, 0, u} (G n ω) (Fin n)).obj X) = _ :=
          (eqToHom_symm_eq_iff (extendedDividedPowerFunctor_obj I G X) _ _).2 rfl
        have hY : (eqToHom (extendedDividedPowerFunctor_obj I G Y).symm)
            (⟨n, orbF n Y ((@symmetricTensorFunctor _ _ _ _ _ (actF n)).map f q)⟩ :
              Σ n, Σ ω : I n, (actionQuotientFunctor.{0, 0, u} (G n ω) (Fin n)).obj Y) = _ :=
          (eqToHom_symm_eq_iff (extendedDividedPowerFunctor_obj I G Y) _ _).2
            (by dsimp only [I, G]; rw [hnat]; rfl)
        change (eqToHom (extendedDividedPowerFunctor_obj I G Y).symm)
            (⟨n, orbF n Y ((@symmetricTensorFunctor _ _ _ _ _ (actF n)).map f q)⟩ :
              Σ n, Σ ω : I n, (actionQuotientFunctor.{0, 0, u} (G n ω) (Fin n)).obj Y) =
          (extendedDividedPowerFunctor I G).map f
            ((eqToHom (extendedDividedPowerFunctor_obj I G X).symm)
              (⟨n, orbF n X q⟩ : Σ n, Σ ω : I n,
                (actionQuotientFunctor.{0, 0, u} (G n ω) (Fin n)).obj X))
        rw [hX, hY]; exact hmk.symm⟩⟩
  · rintro ⟨I, G, ⟨hT⟩⟩
    let C : ℕ → Type u := fun n ↦ Σ i : I n, Equiv.Perm (Fin n) ⧸ G n i
    let instC : ∀ n, MulAction (Equiv.Perm (Fin n)) (C n) := fun n ↦
      { smul := fun σ p ↦ ⟨p.1, σ • p.2⟩
        one_smul := fun ⟨_, q⟩ ↦ Sigma.ext rfl (heq_of_eq (one_smul _ q))
        mul_smul := fun σ τ ⟨_, q⟩ ↦ Sigma.ext rfl (heq_of_eq (mul_smul σ τ q)) }
    let F : Species.{u} := @Species.ofSeq C instC
    let eSig (X : Type u) :
        (Σ n, Σ i : I n, (actionQuotientFunctor.{0, 0, u} (G n i) (Fin n)).obj X) ≃
          (sigmaSymmetricTensorFunctor F).obj X :=
      Equiv.sigmaCongrRight fun n ↦
        ((Equiv.sigmaCongrRight fun i ↦ (symmetricTensorCosetEquiv (Equiv.Perm (Fin n)) (G n i)
          (Fin n) X).symm).trans ((@symmetricTensorSigmaEquiv (Equiv.Perm (Fin n)) _ (Fin n) _
            (I n) (fun i ↦ Equiv.Perm (Fin n) ⧸ G n i) (fun _ ↦ inferInstance) (instC n)
            (fun _ _ _ ↦ rfl) X).symm)).trans (@symmetricTensorEquivOfEquiv (Equiv.Perm (Fin n))
            (Equiv.Perm (Fin n)) _ _ (Fin n) (Fin n) _ _ (C n)
            (F.obj (TauCeti.FiniteBijection.mk n)) (instC n) (speciesMulAction F n)
            (MulEquiv.refl _) (Equiv.refl _) (Equiv.refl _)
            (fun _ _ ↦ rfl) (fun σ c ↦ @Species.ofSeq_map_self C instC n σ c) X)
    refine ⟨F, ⟨hT ≪≫ (NatIso.ofComponents (fun X ↦
      eqToIso (extendedDividedPowerFunctor_obj I G X) ≪≫ (eSig X).toIso)
      fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun ⟨n, i, q⟩ ↦ by
        induction q using Quotient.inductionOn' with
        | h φ =>
          have hmk := extendedDividedPowerFunctor_map_mk I G f n i (Quotient.mk _ φ)
          change (eSig Y) ((eqToIso (extendedDividedPowerFunctor_obj I G Y)).hom
            ((extendedDividedPowerFunctor I G).map f ⟨n, i, Quotient.mk _ φ⟩)) =
            (sigmaSymmetricTensorFunctor F).map f ((eSig X)
              ((eqToIso (extendedDividedPowerFunctor_obj I G X)).hom ⟨n, i, Quotient.mk _ φ⟩))
          rw [hmk]; rfl) ≪≫ (analyticFunctorIsoSigmaTensor F).symm⟩⟩

/-- Every power series functor is isomorphic to an analytic functor. -/
theorem powerSeriesFunctor_isAnalytic (C : ℕ → Type u) :
    ∃ F : Species.{u}, Nonempty (powerSeriesFunctor C ≅ analyticFunctor F) :=
  (analyticFunctor_iff_extendedDividedPower (powerSeriesFunctor C)).2
    ⟨C, fun _ _ ↦ ⊥, ⟨(extendedDividedPowerFunctor_ofPowerSeries_iso C).symm⟩⟩

/-- Every divided power series functor is isomorphic to an analytic functor. -/
theorem dividedPowerSeriesFunctor_isAnalytic (C : ℕ → Type u) :
    ∃ F : Species.{u}, Nonempty (dividedPowerSeriesFunctor C ≅ analyticFunctor F) :=
  (analyticFunctor_iff_extendedDividedPower (dividedPowerSeriesFunctor C)).2
    ⟨C, fun _ _ ↦ ⊤, ⟨(extendedDividedPowerFunctor_ofDividedPowerSeries_iso C).symm⟩⟩

/-- Canonical block embedding `S_n × S_m →* S_{n+m}` via `finSumFinEquiv`. -/
def blockPermHom (n m : ℕ) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin m) →* Equiv.Perm (Fin (n + m)) where
  toFun p := finSumFinEquiv.symm.trans ((p.1.sumCongr p.2).trans finSumFinEquiv)
  map_one' := Equiv.ext fun i ↦ by induction i using Fin.addCases <;> simp
  map_mul' p₁ p₂ := Equiv.ext fun i ↦ by
    induction i using Fin.addCases <;> simp [Equiv.Perm.mul_apply]
/-- Subgroup `S_n × S_m ≤ S_{n+m}` acting separately on the first `n` and last `m` coordinates. -/
def blockPermSubgroup (n m : ℕ) : Subgroup (Equiv.Perm (Fin (n + m))) := (blockPermHom n m).range
/-- Index of `S_n × S_m` in `S_{n+m}` is `(n + m).choose n`. -/
theorem natCard_quotient_blockPermSubgroup (n m : ℕ) :
    Nat.card (Equiv.Perm (Fin (n + m)) ⧸ blockPermSubgroup n m) = Nat.choose (n + m) n := by
  have hinj : Function.Injective (blockPermHom n m) := fun p₁ p₂ h ↦
    Prod.ext
      (Equiv.ext fun i ↦ by
        simpa [blockPermHom, finSumFinEquiv_symm_apply_castAdd] using
          congrArg (fun σ ↦ finSumFinEquiv.symm (σ (Fin.castAdd m i))) h)
      (Equiv.ext fun j ↦ by
        simpa [blockPermHom, finSumFinEquiv_symm_apply_natAdd] using
          congrArg (fun σ ↦ finSumFinEquiv.symm (σ (Fin.natAdd n j))) h)
  have hsub : Nat.card (blockPermSubgroup n m) = n.factorial * m.factorial := by
    change Nat.card (Set.range (blockPermHom n m)) = _
    rw [← Nat.card_congr (Equiv.ofInjective (blockPermHom n m) hinj), Nat.card_prod]
    simp [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have htot := Subgroup.card_eq_card_quotient_mul_card_subgroup (blockPermSubgroup n m)
  rw [hsub, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at htot
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m)
  rw [Nat.add_sub_cancel_left, mul_assoc] at hch
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos n.factorial_pos m.factorial_pos)
    (htot.symm.trans hch.symm)
/-- Product of divided powers `X^{[n]} × X^{[m]}` as `X^{n+m} / (S_n × S_m)` and
`X^{n+m} ⊗_{S_{n+m}} (S_{n+m} ⧸ (S_n × S_m))`. -/
noncomputable def dividedPower_prod_coset_iso (n m : ℕ) :
    dividedPowerFunctor.{u} n ⨯ dividedPowerFunctor.{u} m ≅
      symmetricTensorFunctor.{0, 0, 0, u} (Equiv.Perm (Fin (n + m))) (Fin (n + m))
        (Equiv.Perm (Fin (n + m)) ⧸ blockPermSubgroup n m) := by
  let e := finSumFinEquiv (m := n) (n := m)
  let prodEqv (X : Type u) :
      (dividedPowerFunctor.{u} n).obj X × (dividedPowerFunctor.{u} m).obj X ≃
        (actionQuotientFunctor.{0, 0, u} (blockPermSubgroup n m) (Fin (n + m))).obj X :=
    { toFun := fun ⟨q₁, q₂⟩ ↦ Quotient.lift₂ (fun φ ψ ↦ Quotient.mk (powerOrbitSetoid _ _ X)
        (fun k ↦ Sum.elim φ ψ (e.symm k))) (fun φ₁ ψ₁ φ₂ ψ₂ h₁ h₂ ↦ by
          obtain ⟨σ, hσ⟩ := (powerOrbitSetoid_iff' φ₁ φ₂).1 h₁
          obtain ⟨τ, hτ⟩ := (powerOrbitSetoid_iff' ψ₁ ψ₂).1 h₂
          refine Quotient.sound ((powerOrbitSetoid_iff' _ _).2
            ⟨⟨blockPermHom n m (σ, τ), (σ, τ), rfl⟩, funext fun k ↦ ?_⟩)
          induction k using Fin.addCases with
          | left i => change Sum.elim φ₁ ψ₁ (e.symm (blockPermHom n m (σ, τ) (Fin.castAdd m i))) = _
                      simp [e, blockPermHom, finSumFinEquiv_symm_apply_castAdd, ← hσ]
          | right j => change Sum.elim φ₁ ψ₁ (e.symm (blockPermHom n m (σ, τ) (Fin.natAdd n j))) = _
                       simp [e, blockPermHom, finSumFinEquiv_symm_apply_natAdd, ← hτ]) q₁ q₂
      invFun := Quotient.lift (fun χ ↦ (Quotient.mk _ (fun i ↦ χ (Fin.castAdd m i)),
        Quotient.mk _ (fun j ↦ χ (Fin.natAdd n j)))) fun χ₁ χ₂ h ↦ by
        obtain ⟨⟨gval, ⟨σ, τ⟩, hg⟩, hχ⟩ := (powerOrbitSetoid_iff' χ₁ χ₂).1 h
        refine Prod.ext (Quotient.sound ((powerOrbitSetoid_iff' _ _).2 ⟨σ, funext fun i ↦ ?_⟩))
          (Quotient.sound ((powerOrbitSetoid_iff' _ _).2 ⟨τ, funext fun j ↦ ?_⟩))
        · have hsm : gval (Fin.castAdd m i) = Fin.castAdd m (σ i) := by
            rw [← hg]; simp [blockPermHom, finSumFinEquiv_symm_apply_castAdd]
          rw [← congrFun hχ (Fin.castAdd m i)]; exact congrArg χ₁ hsm.symm
        · have hsm : gval (Fin.natAdd n j) = Fin.natAdd n (τ j) := by
            rw [← hg]; simp [blockPermHom, finSumFinEquiv_symm_apply_natAdd]
          rw [← congrFun hχ (Fin.natAdd n j)]; exact congrArg χ₁ hsm.symm
      left_inv := fun ⟨q₁, q₂⟩ ↦ Quotient.inductionOn₂' q₁ q₂ fun φ ψ ↦ Prod.ext
        (congrArg (Quotient.mk _) (funext fun i ↦ by simp [e, finSumFinEquiv_symm_apply_castAdd]))
        (congrArg (Quotient.mk _) (funext fun j ↦ by simp [e, finSumFinEquiv_symm_apply_natAdd]))
      right_inv := Quotient.ind fun χ ↦ congrArg (Quotient.mk _) (funext fun k ↦ by
        induction k using Fin.addCases <;> simp [e, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd]) }
  let F₁ := dividedPowerFunctor.{u} n; let F₂ := dividedPowerFunctor.{u} m
  let isoAct : F₁ ⨯ F₂ ≅
      actionQuotientFunctor.{0, 0, u} (blockPermSubgroup n m) (Fin (n + m)) :=
    NatIso.ofComponents (fun X ↦ ((FunctorToTypes.binaryProductEquiv F₁ F₂ X).trans
      (prodEqv X)).toIso) fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        obtain ⟨⟨(q₁ : F₁.obj X), (q₂ : F₂.obj X)⟩, rfl⟩ :=
          (FunctorToTypes.binaryProductEquiv F₁ F₂ X).symm.surjective p
        let z := (FunctorToTypes.binaryProductEquiv F₁ F₂ X).symm (q₁, q₂)
        have h1 : ((FunctorToTypes.binaryProductEquiv F₁ F₂ Y) ((F₁ ⨯ F₂).map f z)).1 =
            F₁.map f q₁ := (NatTrans.naturality_apply (Limits.prod.fst : F₁ ⨯ F₂ ⟶ F₁) f z).trans
          (congrArg (fun x ↦ F₁.map f x) (congrArg Prod.fst
            ((FunctorToTypes.binaryProductEquiv F₁ F₂ X).apply_symm_apply (q₁, q₂))))
        have h2 : ((FunctorToTypes.binaryProductEquiv F₁ F₂ Y) ((F₁ ⨯ F₂).map f z)).2 =
            F₂.map f q₂ := (NatTrans.naturality_apply (Limits.prod.snd : F₁ ⨯ F₂ ⟶ F₂) f z).trans
          (congrArg (fun x ↦ F₂.map f x) (congrArg Prod.snd
            ((FunctorToTypes.binaryProductEquiv F₁ F₂ X).apply_symm_apply (q₁, q₂))))
        have h12 : (FunctorToTypes.binaryProductEquiv F₁ F₂ Y) ((F₁ ⨯ F₂).map f z) =
            (F₁.map f q₁, F₂.map f q₂) := Prod.ext h1 h2
        change prodEqv Y ((FunctorToTypes.binaryProductEquiv F₁ F₂ Y) ((F₁ ⨯ F₂).map f z)) =
          (actionQuotientFunctor.{0, 0, u} (blockPermSubgroup n m) (Fin (n + m))).map f
            (prodEqv X ((FunctorToTypes.binaryProductEquiv F₁ F₂ X) z))
        dsimp only [z]; rw [h12,
          (FunctorToTypes.binaryProductEquiv F₁ F₂ X).apply_symm_apply (q₁, q₂)]
        dsimp only [F₁, F₂] at q₁ q₂ ⊢
        refine Quotient.inductionOn₂' q₁ q₂ fun φ ψ ↦ congrArg (Quotient.mk _) (funext fun k ↦ ?_)
        induction k using Fin.addCases <;> simp [e, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd]
  exact isoAct ≪≫ (symmetricTensorFinCosetIso (n + m) (blockPermSubgroup n m)).symm
end CosetBridgeAndComparison

section GeneralizedAnalyticFunctors
universe u

/-- Data for a generalized analytic functor `X ↦ ∑_{i ∈ I} X^{A_i} ⊗_{G_i} C_i`. -/
structure GeneralizedAnalyticData : Type (u + 1) where
  /-- Index set of symmetric tensor terms. -/
  I : Type u
  /-- Group `G_i` acting on `A_i` and `C_i` for each term `i ∈ I`. -/
  G : I → Type u
  /-- Group structure on each `G_i`. -/
  [group : ∀ i, Group (G i)]
  /-- Exponent set `A_i` of each term. -/
  A : I → Type u
  /-- Left `G_i`-action on `A_i`. -/
  [mulActionA : ∀ i, MulAction (G i) (A i)]
  /-- Coefficient set `C_i` of each term. -/
  C : I → Type u
  /-- Left `G_i`-action on `C_i`. -/
  [mulActionC : ∀ i, MulAction (G i) (C i)]
/-- Group instance on `E.G i`. -/
instance instGroupGeneralizedAnalyticData (E : GeneralizedAnalyticData.{u}) (i : E.I) :
    Group (E.G i) := E.group i
/-- Left `E.G i`-action instance on `E.A i`. -/
instance instMulActionAGeneralizedAnalyticData (E : GeneralizedAnalyticData.{u}) (i : E.I) :
    MulAction (E.G i) (E.A i) := E.mulActionA i
/-- Left `E.G i`-action instance on `E.C i`. -/
instance instMulActionCGeneralizedAnalyticData (E : GeneralizedAnalyticData.{u}) (i : E.I) :
    MulAction (E.G i) (E.C i) := E.mulActionC i

/-- Generalized analytic functor `X ↦ ∑_{i ∈ E.I} (E.A i → X) ⊗_{E.G i} E.C i`. -/
def generalizedAnalyticFunctor (E : GeneralizedAnalyticData.{u}) : Type u ⥤ Type u where
  obj X := Σ i : E.I, (symmetricTensorFunctor.{u, u, u, u} (E.G i) (E.A i) (E.C i)).obj X
  map f := ↾fun p ↦ ⟨p.1, (symmetricTensorFunctor (E.G p.1) (E.A p.1) (E.C p.1)).map f p.2⟩
  map_id X := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ConcreteCategory.congr_hom ((symmetricTensorFunctor _ _ _).map_id X) p.2
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ConcreteCategory.congr_hom ((symmetricTensorFunctor _ _ _).map_comp f g) p.2
/-- Object action of `generalizedAnalyticFunctor`. -/
@[simp, grind =] lemma generalizedAnalyticFunctor_obj (E : GeneralizedAnalyticData.{u})
    (X : Type u) : (generalizedAnalyticFunctor E).obj X =
      Σ i : E.I, (symmetricTensorFunctor.{u, u, u, u} (E.G i) (E.A i) (E.C i)).obj X := rfl
/-- Morphism action of `generalizedAnalyticFunctor`. -/
@[grind =] lemma generalizedAnalyticFunctor_map_mk (E : GeneralizedAnalyticData.{u})
    {X Y : Type u} (f : X ⟶ Y) (i : E.I)
    (q : (symmetricTensorFunctor.{u, u, u, u} (E.G i) (E.A i) (E.C i)).obj X) :
    (generalizedAnalyticFunctor E).map f ⟨i, q⟩ =
      ⟨i, (symmetricTensorFunctor.{u, u, u, u} (E.G i) (E.A i) (E.C i)).map f q⟩ := rfl
/-- Every generalized analytic functor is taut. -/
theorem isTaut_generalizedAnalyticFunctor (E : GeneralizedAnalyticData.{u}) :
    IsTaut (generalizedAnalyticFunctor E) :=
  isTaut_sigma_equiv (fun i ↦ symmetricTensorFunctor.{u, u, u, u} (E.G i) (E.A i) (E.C i))
    (generalizedAnalyticFunctor E)
    (fun i ↦ isTaut_symmetricTensorFunctor (E.G i) (E.A i) (E.C i))
    (fun _ ↦ Equiv.refl _) fun _ _ _ ↦ rfl

/-- Embed `PolynomialFunctor.{u, u}` into `GeneralizedAnalyticData` using trivial groups `PUnit`. -/
def polynomialToGeneralizedAnalyticData (P : PolynomialFunctor.{u, u}) :
    GeneralizedAnalyticData.{u} where
  I := P.pos; G _ := PUnit.{u + 1}; group _ := inferInstance; A := P.dir
  mulActionA _ := { smul := fun _ a ↦ a, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  C _ := PUnit.{u + 1}
  mulActionC _ := { smul := fun _ c ↦ c, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }

/-- Natural isomorphism
`generalizedAnalyticFunctor (polynomialToGeneralizedAnalyticData P) ≅ P.eval`. -/
noncomputable def generalizedAnalyticFunctor_ofPolynomial_iso (P : PolynomialFunctor.{u, u}) :
    generalizedAnalyticFunctor (polynomialToGeneralizedAnalyticData P) ≅ P.eval.{u, u, u} :=
  let E := polynomialToGeneralizedAnalyticData P
  NatIso.ofComponents (fun X ↦
    (Equiv.sigmaCongrRight fun i ↦
      have : Subsingleton (E.G i) := inferInstanceAs (Subsingleton PUnit.{u + 1})
      have : Subsingleton (E.C i) := inferInstanceAs (Subsingleton PUnit.{u + 1})
      have : Nonempty (E.C i) := ⟨PUnit.unit⟩
      (@symmetricTensorSubsingletonEquiv (E.G i) _ (E.A i) _ (E.C i) _ _ _ X).trans
        (actionQuotientEquivOfSubsingleton (E.G i) (E.A i) X)).toIso)
    fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨_, q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl

/-- Every polynomial functor is generalized analytic. -/
theorem polynomialFunctor_isGeneralizedAnalytic (P : PolynomialFunctor.{u, u}) :
    ∃ E : GeneralizedAnalyticData.{u},
      Nonempty (P.eval.{u, u, u} ≅ generalizedAnalyticFunctor E) :=
  ⟨polynomialToGeneralizedAnalyticData P, ⟨(generalizedAnalyticFunctor_ofPolynomial_iso P).symm⟩⟩

/-- Generalized analytic functors and generalized divided power series determine the same class of
endofunctors on `Type u`. -/
theorem generalizedAnalytic_iff_generalizedDividedPower (T : Type u ⥤ Type u) :
    (∃ E : GeneralizedAnalyticData.{u}, Nonempty (T ≅ generalizedAnalyticFunctor E)) ↔
      ∃ (I : Type u) (G : I → Type u) (_ : ∀ i, Group (G i))
        (A : I → Type u) (_ : ∀ i, MulAction (G i) (A i)),
        Nonempty (T ≅ generalizedDividedPowerFunctor.{u, u, u, u} I G A) := by
  constructor
  · rintro ⟨E, ⟨hT⟩⟩
    let I := Σ i : E.I, MulAction.orbitRel.Quotient (E.G i) (E.C i)
    let G : I → Type u := fun p ↦ ↥(MulAction.stabilizer (E.G p.1) p.2.out)
    let A : I → Type u := fun p ↦ E.A p.1
    refine ⟨I, G, inferInstance, A, inferInstance, ⟨hT ≪≫ NatIso.ofComponents (fun X ↦
      eqToIso (generalizedAnalyticFunctor_obj E X) ≪≫
      ((Equiv.sigmaCongrRight fun i ↦ symmetricTensorOrbitEquiv (E.G i) (E.A i) (E.C i) X).trans
        (Equiv.sigmaAssoc.{u, u, u} (α := E.I)
          (β := fun i ↦ MulAction.orbitRel.Quotient (E.G i) (E.C i)) fun i ω ↦
          (actionQuotientFunctor.{u, u, u} (MulAction.stabilizer (E.G i) ω.out)
            (E.A i)).obj X).symm).toIso ≪≫
      eqToIso (generalizedDividedPowerFunctor_obj I G A X).symm)
      fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun ⟨i, q⟩ ↦ by
        have hnat := symmetricTensorOrbitEquiv_naturality (E.G i) (E.A i) (E.C i) f q
        let oX := symmetricTensorOrbitEquiv (E.G i) (E.A i) (E.C i) X q
        let oY := symmetricTensorOrbitEquiv (E.G i) (E.A i) (E.C i) Y
          ((symmetricTensorFunctor (E.G i) (E.A i) (E.C i)).map f q)
        have hmk := generalizedDividedPowerFunctor_map_mk I G A f ⟨i, oX.1⟩ oX.2
        have hX : (eqToHom (generalizedDividedPowerFunctor_obj I G A X).symm)
            (⟨⟨i, oX.1⟩, oX.2⟩ : Σ p : I,
              (actionQuotientFunctor.{u, u, u} (G p) (A p)).obj X) = _ :=
          (eqToHom_symm_eq_iff (generalizedDividedPowerFunctor_obj I G A X) _ _).2 rfl
        have hY : (eqToHom (generalizedDividedPowerFunctor_obj I G A Y).symm)
            (⟨⟨i, oY.1⟩, oY.2⟩ : Σ p : I,
              (actionQuotientFunctor.{u, u, u} (G p) (A p)).obj Y) = _ :=
          (eqToHom_symm_eq_iff (generalizedDividedPowerFunctor_obj I G A Y) _ _).2
            (by dsimp only [oY, oX, I, G, A]; rw [hnat]; rfl)
        change (eqToHom (generalizedDividedPowerFunctor_obj I G A Y).symm)
            (⟨⟨i, oY.1⟩, oY.2⟩ : Σ p : I,
              (actionQuotientFunctor.{u, u, u} (G p) (A p)).obj Y) =
          (generalizedDividedPowerFunctor.{u, u, u, u} I G A).map f
            ((eqToHom (generalizedDividedPowerFunctor_obj I G A X).symm)
              (⟨⟨i, oX.1⟩, oX.2⟩ : Σ p : I,
                (actionQuotientFunctor.{u, u, u} (G p) (A p)).obj X))
        rw [hX, hY]; exact hmk.symm⟩⟩
  · rintro ⟨I, G, hGroup, A, hAct, ⟨hT⟩⟩
    let E : GeneralizedAnalyticData.{u} :=
      { I := I, G := G, group := hGroup, A := A, mulActionA := hAct
        C := fun _ ↦ PUnit.{u + 1}
        mulActionC := fun _ ↦
          { smul := fun _ c ↦ c, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl } }
    let eAn (X : Type u) :
        (Σ i : I, (actionQuotientFunctor.{u, u, u} (G i) (A i)).obj X) ≃
          (generalizedAnalyticFunctor E).obj X :=
      Equiv.sigmaCongrRight fun i ↦
        have : Subsingleton (E.C i) := inferInstanceAs (Subsingleton PUnit.{u + 1})
        have : Nonempty (E.C i) := ⟨PUnit.unit⟩
        (@symmetricTensorSubsingletonEquiv (G i) _ (A i) _ (E.C i)
          (E.mulActionC i) _ _ X).symm
    refine ⟨E, ⟨hT ≪≫ NatIso.ofComponents (fun X ↦
      eqToIso (generalizedDividedPowerFunctor_obj I G A X) ≪≫ (eAn X).toIso)
      fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun ⟨i, q⟩ ↦ by
        induction q using Quotient.inductionOn' with
        | h φ =>
          have hmk := generalizedDividedPowerFunctor_map_mk I G A f i (Quotient.mk _ φ)
          change (eAn Y) ((eqToIso (generalizedDividedPowerFunctor_obj I G A Y)).hom
            ((generalizedDividedPowerFunctor.{u, u, u, u} I G A).map f ⟨i, Quotient.mk _ φ⟩)) =
            (generalizedAnalyticFunctor E).map f ((eAn X)
              ((eqToIso (generalizedDividedPowerFunctor_obj I G A X)).hom ⟨i, Quotient.mk _ φ⟩))
          rw [hmk]; rfl⟩⟩
end GeneralizedAnalyticFunctors

end Papers.arxiv_2407_21129
