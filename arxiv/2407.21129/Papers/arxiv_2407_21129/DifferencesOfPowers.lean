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

public import Papers.arxiv_2407_21129.DifferenceOperator
public import Papers.arxiv_2407_21129.PolynomialAndDividedPower

import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Set
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Differences of Polynomial and Divided Power Functors

Sections 4.1–4.2 of Robert Paré, *Taut functors and the difference operator* (`arXiv:2407.21129`,
`Section4.tex:1–228`): polynomial differences (`deltaPowerFunctorIso`, `deltaPolynomialFunctorIso`,
`card_finset_card_eq`, `deltaFinPowerIso`, `prop_polyDiff`), group-action quotient differences
(`\label{Prop-QuoDiff}`, `deltaActionQuotientTransversalIso`, `deltaActionQuotientIso`, plus
`Section4.tex:165` check `not_iso_delta_actionQuotient_printed_rhs`), divided power differences
(`deltaDividedPowerFinIso`, `deltaDividedPowerSeriesFunctorIso`, `deltaDividedPowerNatIso`), and
`\label{Cor-DivPowSeriesDiff}`.
-/

public section
namespace Papers.arxiv_2407_21129
open CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits
open PaperLib.CategoryTheory

section TautInstances
universe uA uB w v₁ v₂ v u
instance instIsTautPolynomialFunctor (P : PolynomialFunctor.{uA, uB}) :
    IsTaut (P.eval.{uA, uB, u}) :=
  isTaut_polynomialFunctor P
instance instIsTautPowerSeriesFunctor (C : ℕ → Type u) : IsTaut (powerSeriesFunctor C) :=
  isTaut_powerSeriesFunctor C
instance instIsTautFinitaryPolynomialFunctor (d : ℕ) (C : Fin (d + 1) → Type u) :
    IsTaut (finitaryPolynomialFunctor d C) := isTaut_finitaryPolynomialFunctor d C
instance instIsTautActionQuotientFunctor (G : Type w) [Group G] (A : Type v) [MulAction G A] :
    IsTaut (actionQuotientFunctor.{w, v, u} G A) := isTaut_actionQuotientFunctor G A
instance instIsTautDividedPowerSeriesFunctor (C : ℕ → Type u) :
    IsTaut (dividedPowerSeriesFunctor C) := isTaut_dividedPowerSeriesFunctor C
instance instIsTautExtendedDividedPowerFunctor (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) :
    IsTaut (extendedDividedPowerFunctor I G) := isTaut_extendedDividedPowerFunctor I G
instance instIsTautGeneralizedDividedPowerFunctor (I : Type v₁) (G : I → Type w)
    [∀ i, Group (G i)] (A : I → Type v₂) [∀ i, MulAction (G i) (A i)] :
    IsTaut (generalizedDividedPowerFunctor.{w, v₁, v₂, u} I G A) :=
  isTaut_generalizedDividedPowerFunctor I G A

/-- Pointwise sum endofunctor `X ↦ F₁ X ⊕ F₂ X`. -/
def sumEndo (F₁ F₂ : Type u ⥤ Type u) : Type u ⥤ Type u where
  obj X := F₁.obj X ⊕ F₂.obj X; map f := ↾Sum.map (F₁.map f) (F₂.map f)
  map_id _ := by ext (_ | _) <;> simp
  map_comp _ _ := by ext (_ | _) <;> simp

/-- Natural isomorphism identifying `sumEndo F₁ F₂` with the binary coproduct `F₁ ⨿ F₂`. -/
noncomputable def sumEndoIsoCoprod (F₁ F₂ : Type u ⥤ Type u) : sumEndo F₁ F₂ ≅ F₁ ⨿ F₂ :=
  let inl : F₁ ⟶ sumEndo F₁ F₂ := { app := fun _ ↦ ↾Sum.inl }
  let inr : F₂ ⟶ sumEndo F₁ F₂ := { app := fun _ ↦ ↾Sum.inr }
  (BinaryCofan.IsColimit.mk (BinaryCofan.mk inl inr)
    (fun {T} (α : F₁ ⟶ T) (β : F₂ ⟶ T) ↦
      ({ app := fun X ↦ ↾Sum.elim (α.app X) (β.app X)
         naturality := fun _ _ f ↦ by
           ext (x | y)
           · exact NatTrans.naturality_apply α f x
           · exact NatTrans.naturality_apply β f y } : sumEndo F₁ F₂ ⟶ T))
    (fun _ _ ↦ by ext _ _; rfl) (fun _ _ ↦ by ext _ _; rfl) fun _ _ _ h₁ h₂ ↦ by
      ext X (x | y); exacts [ConcreteCategory.congr_hom (congr_app h₁ X) x,
        ConcreteCategory.congr_hom (congr_app h₂ X) y]).coconePointUniqueUpToIso
    (colimit.isColimit (pair F₁ F₂))

/-- Pointwise constant-product endofunctor `X ↦ C × F X`. -/
def constProdEndo (C : Type u) (F : Type u ⥤ Type u) : Type u ⥤ Type u where
  obj X := C × F.obj X; map f := ↾fun p ↦ (p.1, F.map f p.2)

/-- Natural isomorphism identifying `constProdEndo C F` with `const C ⨯ F`. -/
noncomputable def constProdEndoIsoProd (C : Type u) (F : Type u ⥤ Type u) :
    constProdEndo C F ≅ (Functor.const (Type u)).obj C ⨯ F :=
  let fst : constProdEndo C F ⟶ (Functor.const (Type u)).obj C := { app := fun _ ↦ ↾Prod.fst }
  let snd : constProdEndo C F ⟶ F := { app := fun _ ↦ ↾Prod.snd }
  (BinaryFan.IsLimit.mk (BinaryFan.mk fst snd)
    (fun α β ↦ { app := fun X ↦ ↾fun z ↦ (α.app X z, β.app X z)
                 naturality := fun X Y f ↦ by
                   ext z; dsimp [BinaryFan.mk, constProdEndo]; exact Prod.ext
                     (by simp [NatTrans.naturality_apply α f z])
                     (NatTrans.naturality_apply β f z) })
    (fun _ _ ↦ by ext _ _; rfl) (fun _ _ ↦ by ext _ _; rfl) fun _ _ _ h₁ h₂ ↦ by
      ext X z; have hf := ConcreteCategory.congr_hom (congr_app h₁ X) z
      have hs := ConcreteCategory.congr_hom (congr_app h₂ X) z
      dsimp [constProdEndo, fst, snd] at hf hs ⊢; exact Prod.ext hf hs).conePointUniqueUpToIso
    (limit.isLimit (pair ((Functor.const (Type u)).obj C) F))

/-- Equivalence of subtype carriers associated to equal subsets. -/
def setEqEquiv {α : Type v} {s t : Set α} (h : s = t) : s ≃ t where
  toFun x := ⟨x.1, h ▸ x.2⟩; invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl; right_inv _ := rfl
end TautInstances

section PolynomialDifferences
universe w v u

/-- The type $P' A = \{ S \subseteq A \mid S \neq A \}$ of proper subsets of $A$. -/
abbrev ProperSubset (A : Type v) : Type v := { S : Set A // S ≠ Set.univ }
/-- Support $\{ a \in A \mid \phi(a) \neq \mathrm{inr}\ * \}$ of $\phi : A \to X \oplus 1$. -/
@[expose] def shiftSupport {A : Type v} {X : Type u} (φ : A → X ⊕ PUnit.{u + 1}) : Set A :=
  { a : A | (φ a).isLeft = true }
@[simp] lemma mem_shiftSupport_iff {A : Type v} {X : Type u} (φ : A → X ⊕ PUnit.{u + 1}) (a : A) :
    a ∈ shiftSupport φ ↔ (φ a).isLeft = true := Iff.rfl

lemma not_mem_range_inl_iff_support_ne_univ {A : Type v} {X : Type u} (φ : A → X ⊕ PUnit.{u + 1}) :
    (¬ ∃ ψ : A → X, (fun a ↦ (Sum.inl (ψ a) : X ⊕ PUnit.{u + 1})) = φ) ↔
      shiftSupport φ ≠ Set.univ := by
  refine ⟨fun hne huniv ↦ hne ?_, fun hne ⟨ψ, hψ⟩ ↦ hne (hψ ▸ Set.eq_univ_of_forall fun _ ↦ rfl)⟩
  have hall (a : A) : ∃ x : X, φ a = Sum.inl x :=
    Sum.isLeft_iff.mp (Set.eq_univ_iff_forall.mp huniv a)
  exact ⟨fun a ↦ (hall a).choose, funext fun a ↦ (hall a).choose_spec.symm⟩

/-- Extract the restricted map $S \to X$ on `shiftSupport φ`. -/
@[expose] noncomputable def shiftRestrict {A : Type v} {X : Type u} (φ : A → X ⊕ PUnit.{u + 1}) :
    shiftSupport φ → X := fun a ↦ (Sum.isLeft_iff.mp a.2).choose
lemma inl_shiftRestrict_eq {A : Type v} {X : Type u} (φ : A → X ⊕ PUnit.{u + 1})
    (a : shiftSupport φ) : (Sum.inl (shiftRestrict φ a) : X ⊕ PUnit.{u + 1}) = φ a.1 :=
  (Sum.isLeft_iff.mp a.2).choose_spec.symm

/-- Extend a partial map $\psi : S \to X$ on $S \subseteq A$ by $\mathrm{inr}\ *$ outside $S$. -/
@[expose] noncomputable def shiftExtend {A : Type v} {X : Type u} (S : Set A) (ψ : S → X) :
    A → X ⊕ PUnit.{u + 1} := fun a ↦ by
  classical exact if ha : a ∈ S then Sum.inl (ψ ⟨a, ha⟩) else Sum.inr PUnit.unit
@[simp] lemma shiftExtend_of_mem {A : Type v} {X : Type u} (S : Set A) (ψ : S → X) {a : A}
    (ha : a ∈ S) : shiftExtend S ψ a = Sum.inl (ψ ⟨a, ha⟩) := by classical simp [shiftExtend, ha]
@[simp] lemma shiftExtend_of_notMem {A : Type v} {X : Type u} (S : Set A) (ψ : S → X) {a : A}
    (ha : a ∉ S) : shiftExtend S ψ a = Sum.inr PUnit.unit := by classical simp [shiftExtend, ha]
@[simp] lemma shiftSupport_shiftExtend {A : Type v} {X : Type u} (S : Set A) (ψ : S → X) :
    shiftSupport (shiftExtend S ψ) = S := by ext a; by_cases ha : a ∈ S <;> simp [ha]
@[simp] lemma shiftExtend_shiftRestrict {A : Type v} {X : Type u} (φ : A → X ⊕ PUnit.{u + 1}) :
    shiftExtend (shiftSupport φ) (shiftRestrict φ) = φ := by
  funext a; by_cases ha : a ∈ shiftSupport φ
  · exact (shiftExtend_of_mem _ _ ha).trans (inl_shiftRestrict_eq φ ⟨a, ha⟩)
  · rw [shiftExtend_of_notMem _ _ ha]
    rcases h : φ a with _ | ⟨⟩; exacts [False.elim (ha (by simp [h])), rfl]
lemma sumMap_comp_shiftExtend {A : Type v} {X Y : Type u} (f : X → Y) (S : Set A) (ψ : S → X) :
    Sum.map f id ∘ shiftExtend S ψ = shiftExtend S (f ∘ ψ) := by
  funext a; by_cases ha : a ∈ S <;> simp [ha]

/-- Canonical decomposition of `(X + 1)^A \ X^A` as `Σ S : ProperSubset A, (S.1 → X)`. -/
noncomputable def shiftPowerComplementEquiv (A : Type v) (X : Type u) :
    { φ : A → X ⊕ PUnit.{u + 1} //
        ¬ ∃ ψ : A → X, (fun a ↦ (Sum.inl (ψ a) : X ⊕ PUnit.{u + 1})) = φ } ≃
      Σ S : ProperSubset A, (S.1 → X) where
  toFun φ := ⟨⟨shiftSupport φ.1, (not_mem_range_inl_iff_support_ne_univ φ.1).1 φ.2⟩,
    shiftRestrict φ.1⟩
  invFun p := ⟨shiftExtend p.1.1 p.2, (not_mem_range_inl_iff_support_ne_univ _).2
    (by rw [shiftSupport_shiftExtend]; exact p.1.2)⟩
  left_inv φ := Subtype.ext (shiftExtend_shiftRestrict φ.1)
  right_inv := fun ⟨⟨S, _⟩, ψ⟩ ↦ by
    refine Sigma.ext (Subtype.ext (shiftSupport_shiftExtend S ψ)) ?_
    have hcast : ∀ (T : Set A) (hT : T = S) (g : T → X)
        (hg : ∀ a : T, g a = ψ ⟨a.1, hT ▸ a.2⟩), g ≍ ψ := by
      rintro _ rfl g hg; exact heq_of_eq (funext hg)
    exact hcast _ (shiftSupport_shiftExtend S ψ) _ fun a ↦ Sum.inl.inj
      ((inl_shiftRestrict_eq _ a).trans (shiftExtend_of_mem S ψ _))

/-- Natural isomorphism $\Delta[X^A] \cong \sum_{S \subsetneq A} X^S$ (`Section4.tex:24`). -/
noncomputable def deltaPowerFunctorIso (A : Type u) :
    delta (powerFunctor.{u, u} A) ≅
      ∐ fun S : { S : Set A // S ≠ Set.univ } ↦ powerFunctor.{u, u} S.1 :=
  sigmaIsoCoprod (fun S : ProperSubset A ↦ powerFunctor.{u, u} S.1)
    (delta (powerFunctor.{u, u} A)) (fun X ↦ (shiftPowerComplementEquiv A X).symm)
    fun {_ _} f S ψ ↦ Subtype.ext (sumMap_comp_shiftExtend f S.1 ψ)

/-- Construct `delta H₁ ≅ H₂` from natural sigma decompositions of `H₁` and `H₂`. -/
noncomputable def deltaOfSigmaEquiv {I : Type w}
    (F : I → Type u ⥤ Type u) [∀ i, IsTaut (F i)] (H₁ H₂ : Type u ⥤ Type u) [IsTaut H₁]
    (e₁ : ∀ X, (Σ i : I, (F i).obj X) ≃ H₁.obj X)
    (h₁ : ∀ {X Y : Type u} (f : X ⟶ Y) (i : I) (x : (F i).obj X),
      H₁.map f (e₁ X ⟨i, x⟩) = e₁ Y ⟨i, (F i).map f x⟩)
    (e₂ : ∀ X, H₂.obj X ≃ Σ i : I, (delta (F i)).obj X)
    (h₂ : ∀ {X Y : Type u} (f : X ⟶ Y) (z : H₂.obj X),
      e₂ Y (H₂.map f z) = ⟨(e₂ X z).1, (delta (F (e₂ X z).1)).map f (e₂ X z).2⟩) :
    delta H₁ ≅ H₂ := by
  let dFwd (X : Type u) (p : Σ i : I, (delta (F i)).obj X) : (delta H₁).obj X :=
    ⟨e₁ (X ⊕ PUnit.{u + 1}) ⟨p.1, p.2.1⟩, fun ⟨z, hz⟩ ↦ by
      obtain ⟨⟨i₀, w₀⟩, rfl⟩ := (e₁ X).surjective z
      have hz₂ := (e₁ (X ⊕ PUnit.{u + 1})).injective
        ((h₁ (shiftInclusion.app X : X ⟶ X ⊕ PUnit.{u + 1}) i₀ w₀).symm.trans hz)
      obtain rfl : i₀ = p.1 := congrArg Sigma.fst hz₂
      exact p.2.2 ⟨w₀, eq_of_heq (Sigma.ext_iff.mp hz₂).2⟩⟩
  have hdBij (X : Type u) : Function.Bijective (dFwd X) :=
    ⟨fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h ↦ by
      have hs := (e₁ (X ⊕ PUnit.{u + 1})).injective (congrArg Subtype.val h)
      obtain rfl : i₁ = i₂ := congrArg Sigma.fst hs
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.ext_iff.mp hs).2))),
     fun y ↦ by
      obtain ⟨⟨i₀, y₀⟩, hy₀⟩ := (e₁ (X ⊕ PUnit.{u + 1})).surjective y.1
      refine ⟨⟨i₀, ⟨y₀, fun ⟨w, hw⟩ ↦ y.2 ⟨e₁ X ⟨i₀, w⟩, ?_⟩⟩⟩, Subtype.ext hy₀⟩
      have := h₁ (shiftInclusion.app X : X ⟶ X ⊕ PUnit.{u + 1}) i₀ w
      rw [hw] at this; exact this.trans hy₀⟩
  exact (NatIso.ofComponents (fun X ↦ ((e₂ X).trans (Equiv.ofBijective (dFwd X) (hdBij X))).toIso)
    fun {_ _} f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
      change dFwd _ (e₂ _ (H₂.map f z)) = (delta H₁).map f (dFwd _ (e₂ _ z)); rw [h₂ f z]
      exact Subtype.ext (h₁ (shiftFunctor.map f) (e₂ _ z).1 (e₂ _ z).2.1).symm).symm

/-- Polynomial functor representing $\Delta[P]$ for `P : PolynomialFunctor.{u, u}`
(`Section4.tex:39`). -/
def polynomialDiff (P : PolynomialFunctor.{u, u}) : PolynomialFunctor.{u, u} :=
  ⟨Σ i : P.pos, ProperSubset (P.dir i), fun p ↦ p.2.1⟩

/-- Natural isomorphism $\Delta[P] \cong \sum_{i \in I} \sum_{S \subsetneq A_i} X^S$
(`Section4.tex:39`). -/
noncomputable def deltaPolynomialFunctorIso (P : PolynomialFunctor.{u, u}) :
    delta (P.eval.{u, u, u}) ≅ (polynomialDiff P).eval.{u, u, u} :=
  deltaOfSigmaEquiv (fun i : P.pos ↦ powerFunctor.{u, u} (P.dir i))
    (P.eval.{u, u, u}) ((polynomialDiff P).eval.{u, u, u}) (fun _ ↦ Equiv.refl _) (fun _ _ _ ↦ rfl)
    (fun X ↦ (Equiv.sigmaAssoc _).trans
      (Equiv.sigmaCongrRight fun i ↦ (shiftPowerComplementEquiv (P.dir i) X).symm))
    fun f ⟨⟨i, S⟩, ψ⟩ ↦ congrArg (Sigma.mk i) (Subtype.ext (sumMap_comp_shiftExtend f S.1 ψ).symm)

/-- The number of $k$-element subsets of $\mathrm{Fin}\ n$ is $\binom{n}{k}$ (`Section4.tex:47`). -/
theorem card_finset_card_eq (n : ℕ) (k : Fin n) :
    Fintype.card { S : Finset (Fin n) // S.card = k.1 } = Nat.choose n k.1 := by
  simp [Fintype.card_fin]

private noncomputable def setFinToFinset {n : ℕ} (S : Set (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (· ∈ S)
@[simp] private lemma mem_setFinToFinset {n : ℕ} (S : Set (Fin n)) (i : Fin n) :
    i ∈ setFinToFinset S ↔ i ∈ S := by classical simp [setFinToFinset]
@[simp] private lemma coe_setFinToFinset {n : ℕ} (S : Set (Fin n)) :
    ((setFinToFinset S : Finset (Fin n)) : Set (Fin n)) = S := by ext i; simp
@[simp] private lemma setFinToFinset_coe {n : ℕ} (s : Finset (Fin n)) :
    setFinToFinset (s : Set (Fin n)) = s := by ext i; simp
private lemma setFinToFinset_card_lt {n : ℕ} (S : ProperSubset (Fin n)) :
    (setFinToFinset S.1).card < n := by
  have hne : setFinToFinset S.1 ≠ Finset.univ := fun hu ↦ S.2 <|
    Set.eq_univ_of_forall fun i ↦ (mem_setFinToFinset S.1 i).mp (hu ▸ Finset.mem_univ i)
  exact lt_of_le_of_ne (by simpa using (setFinToFinset S.1).card_le_univ) fun hc ↦
    hne (Finset.eq_univ_of_card _ (by simpa using hc))
private noncomputable def properSubsetFinCardEquiv (n : ℕ) :
    (Σ k : Fin n, { S : Finset (Fin n) // S.card = k.1 }) ≃ ProperSubset (Fin n) where
  toFun p := ⟨(p.2.1 : Set (Fin n)), fun hu ↦ (ne_of_lt p.1.2) <| p.2.2.symm.trans <| by
    rw [show p.2.1 = Finset.univ from Finset.eq_univ_iff_forall.mpr fun i ↦
      Finset.mem_coe.mp (Set.eq_univ_iff_forall.mp hu i), Finset.card_univ, Fintype.card_fin]⟩
  invFun S := ⟨⟨(setFinToFinset S.1).card, setFinToFinset_card_lt S⟩, setFinToFinset S.1, rfl⟩
  left_inv := fun ⟨k, s, hs⟩ ↦ by
    suffices ∀ (t : Finset (Fin n)) (ht : t.card < n), t = s →
        (⟨⟨t.card, ht⟩, t, rfl⟩ : Σ k : Fin n, { S : Finset (Fin n) // S.card = k.1 }) =
          ⟨k, s, hs⟩
      from this _ _ (setFinToFinset_coe s)
    rintro t ht rfl; obtain rfl : k = ⟨t.card, ht⟩ := Fin.ext hs.symm
    obtain rfl : hs = rfl := Subsingleton.elim _ _; rfl
  right_inv S := Subtype.ext (coe_setFinToFinset S.1)
private noncomputable def finPowerDeltaEquiv (n : ℕ) (X : Type u) :
    (Σ k : Fin n, { S : Finset (Fin n) // S.card = k.1 } × (Fin k.1 → X)) ≃
      (delta (powerFunctor.{0, u} (Fin n))).obj X :=
  (((Equiv.sigmaCongrRight fun _ ↦ (Equiv.sigmaEquivProd _ _).symm).trans
    (Equiv.sigmaAssoc (fun (k : Fin n) (_ : { S : Finset (Fin n) // S.card = k.1 }) ↦
      Fin k.1 → X)).symm).trans <|
    Equiv.sigmaCongr (properSubsetFinCardEquiv n) fun p ↦
      { toFun := fun φ a ↦ φ (p.2.1.equivFinOfCardEq p.2.2 ⟨a.1, a.2⟩)
        invFun := fun ψ j ↦ ψ ⟨(p.2.1.equivFinOfCardEq p.2.2 |>.symm j).1,
          (p.2.1.equivFinOfCardEq p.2.2 |>.symm j).2⟩
        left_inv := fun φ ↦ funext fun j ↦
          congrArg φ ((p.2.1.equivFinOfCardEq p.2.2).apply_symm_apply j)
        right_inv := fun ψ ↦ funext fun a ↦ congrArg ψ (Subtype.ext (by simp)) }).trans
    (shiftPowerComplementEquiv (Fin n) X).symm

/-- Finite power difference $\Delta[X^n] \cong \sum_{k=0}^{n-1} \binom{n}{k} X^k$
(`Section4.tex:47`). -/
noncomputable def deltaFinPowerIso (n : ℕ) :
    delta (powerFunctor.{u, u} (ULift.{u} (Fin n))) ≅ ∐ fun k : Fin n ↦
      (Functor.const (Type u)).obj (ULift.{u} { S : Finset (Fin n) // S.card = k.1 }) ⨯
        powerFunctor.{u, u} (ULift.{u} (Fin k.1)) := by
  let uFin (m : ℕ) : powerFunctor.{u, u} (ULift.{u} (Fin m)) ≅ powerFunctor.{0, u} (Fin m) :=
    NatIso.ofComponents (fun X ↦ Equiv.toIso
      ({ toFun := fun ψ i ↦ ψ (ULift.up i), invFun := fun φ i ↦ φ i.down,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        (powerFunctor.{u, u} (ULift.{u} (Fin m))).obj X ≃ (powerFunctor.{0, u} (Fin m)).obj X))
      fun _ ↦ rfl
  let F₀ (k : Fin n) := constProdEndo (ULift.{u} { S : Finset (Fin n) // S.card = k.1 })
    (powerFunctor.{0, u} (Fin k.1))
  have iso₀ : delta (powerFunctor.{0, u} (Fin n)) ≅ ∐ F₀ :=
    sigmaIsoCoprod F₀ (delta (powerFunctor.{0, u} (Fin n)))
      (fun X ↦ (Equiv.sigmaCongrRight fun _ ↦ Equiv.ulift.prodCongr (Equiv.refl _)).trans
        (finPowerDeltaEquiv n X))
      fun {_ _} f _ ⟨⟨S⟩, φ⟩ ↦ Subtype.ext (sumMap_comp_shiftExtend f (S.1 : Set (Fin n))
        (fun a ↦ φ (S.1.equivFinOfCardEq S.2 ⟨a.1, a.2⟩)))
  exact deltaMapIso (uFin n) ≪≫ iso₀ ≪≫ HasColimit.isoOfNatIso (Discrete.natIso fun ⟨k⟩ ↦
    constProdEndoIsoProd _ _ ≪≫ prod.mapIso (Iso.refl _) (uFin k.1).symm)

/-- Coefficient sequence of $\Delta[\sum_{n=0}^\infty C_n X^n]$ (`Section4.tex:63–64`). -/
def powerSeriesDiffCoeff (C : ℕ → Type u) (k : ℕ) : Type u :=
  Σ n : { m : ℕ // k + 1 ≤ m }, C n.1 × ULift.{u} { S : Finset (Fin n.1) // S.card = k }

/-- Natural isomorphism $\Delta[\sum_{n=0}^\infty C_n X^n] \cong \sum_{k=0}^\infty C'_k X^k$
(`\label{Prop-PolyDiff}` (2), `Section4.tex:63–64`). -/
noncomputable def deltaPowerSeriesFunctorIso (C : ℕ → Type u) :
    delta (powerSeriesFunctor C) ≅ powerSeriesFunctor (powerSeriesDiffCoeff C) :=
  let swap (X : Type u) : (powerSeriesFunctor (powerSeriesDiffCoeff C)).obj X ≃
      Σ p : (Σ n : ℕ, C n),
        Σ k : Fin p.1, { S : Finset (Fin p.1) // S.card = k.1 } × (Fin k.1 → X) :=
    { toFun := fun ⟨k, ⟨⟨n, hkn⟩, c, ⟨S⟩⟩, φ⟩ ↦ ⟨⟨n, c⟩, ⟨k, hkn⟩, S, φ⟩
      invFun := fun ⟨⟨n, c⟩, ⟨k, hkn⟩, S, φ⟩ ↦ ⟨k, ⟨⟨n, hkn⟩, c, ⟨S⟩⟩, φ⟩
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _, ⟨_⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ ↦ rfl }
  deltaOfSigmaEquiv (fun p : Σ n : ℕ, C n ↦ powerFunctor.{0, u} (Fin p.1))
    (powerSeriesFunctor C) (powerSeriesFunctor (powerSeriesDiffCoeff C))
    (fun _ ↦ { toFun := fun ⟨⟨n, c⟩, φ⟩ ↦ ⟨n, c, φ⟩, invFun := fun ⟨n, c, φ⟩ ↦ ⟨⟨n, c⟩, φ⟩,
               left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl })
    (fun _ ⟨_, _⟩ _ ↦ rfl)
    (fun X ↦ (swap X).trans (Equiv.sigmaCongrRight fun p ↦ finPowerDeltaEquiv p.1 X))
    fun f ⟨_, ⟨⟨n, _⟩, c, ⟨S⟩⟩, φ⟩ ↦ congrArg (Sigma.mk (⟨n, c⟩ : Σ n : ℕ, C n))
      (Subtype.ext (sumMap_comp_shiftExtend f (S.1 : Set (Fin n))
        (fun a ↦ φ (S.1.equivFinOfCardEq S.2 ⟨a.1, a.2⟩))).symm)

/-- Coefficient sequence of $\Delta[\sum_{n \le d} C_n X^n]$ (`\label{Prop-PolyDiff}` (3)). -/
def finitaryPolynomialDiffCoeff (d : ℕ) (C : Fin (d + 1) → Type u) (k : Fin (d + 1)) : Type u :=
  Σ m : { m : Fin (d + 1) // k.1 < m.1 }, C m.1 × ULift.{u} { S : Finset (Fin m.1) // S.card = k.1 }

/-- Natural isomorphism $\Delta[\sum_{n \le d} C_n X^n] \cong \sum_{k \le d} C'_k X^k$
(`\label{Prop-PolyDiff}` (3), `Section4.tex:66–67`). -/
noncomputable def deltaFinitaryPolynomialFunctorIso (d : ℕ) (C : Fin (d + 1) → Type u) :
    delta (finitaryPolynomialFunctor d C) ≅
      finitaryPolynomialFunctor d (finitaryPolynomialDiffCoeff d C) :=
  let swap (X : Type u) : (finitaryPolynomialFunctor d (finitaryPolynomialDiffCoeff d C)).obj X ≃
      Σ p : (Σ m : Fin (d + 1), C m), Σ k : Fin p.1.1,
        { S : Finset (Fin p.1.1) // S.card = k.1 } × (Fin k.1 → X) :=
    { toFun := fun ⟨k, ⟨⟨m, hkm⟩, c, ⟨S⟩⟩, φ⟩ ↦ ⟨⟨m, c⟩, ⟨k.1, hkm⟩, S, φ⟩
      invFun := fun ⟨⟨m, c⟩, ⟨k, hkm⟩, S, φ⟩ ↦ ⟨⟨k, lt_trans hkm m.2⟩, ⟨⟨m, hkm⟩, c, ⟨S⟩⟩, φ⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _, ⟨_⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ ↦ rfl }
  deltaOfSigmaEquiv (fun p : Σ m : Fin (d + 1), C m ↦ powerFunctor.{0, u} (Fin p.1.1))
    (finitaryPolynomialFunctor d C) (finitaryPolynomialFunctor d (finitaryPolynomialDiffCoeff d C))
    (fun _ ↦ { toFun := fun ⟨⟨m, c⟩, φ⟩ ↦ ⟨m, c, φ⟩, invFun := fun ⟨m, c, φ⟩ ↦ ⟨⟨m, c⟩, φ⟩,
               left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl })
    (fun _ ⟨_, _⟩ _ ↦ rfl)
    (fun X ↦ (swap X).trans (Equiv.sigmaCongrRight fun p ↦ finPowerDeltaEquiv p.1.1 X))
    fun f ⟨_, ⟨⟨m, _⟩, c, ⟨S⟩⟩, φ⟩ ↦ congrArg (Sigma.mk (⟨m, c⟩ : Σ m : Fin (d + 1), C m))
      (Subtype.ext (sumMap_comp_shiftExtend f (S.1 : Set (Fin m.1))
        (fun a ↦ φ (S.1.equivFinOfCardEq S.2 ⟨a.1, a.2⟩))).symm)

/-- `\label{Prop-PolyDiff}` (1)–(3) (`Section4.tex:55–71`): polynomial functors, power series
functors, and finitary polynomial functors are each closed under `delta`. -/
theorem prop_polyDiff :
    (∀ P : PolynomialFunctor.{u, u}, ∃ Q : PolynomialFunctor.{u, u},
      Nonempty (delta (P.eval.{u, u, u}) ≅ Q.eval.{u, u, u})) ∧
    (∀ C : ℕ → Type u, ∃ C', Nonempty (delta (powerSeriesFunctor C) ≅ powerSeriesFunctor C')) ∧
    (∀ (d : ℕ) (C : Fin (d + 1) → Type u), ∃ (d' : ℕ) (C' : Fin (d' + 1) → Type u),
      Nonempty (delta (finitaryPolynomialFunctor d C) ≅ finitaryPolynomialFunctor d' C')) :=
  ⟨fun P ↦ ⟨polynomialDiff P, ⟨deltaPolynomialFunctorIso P⟩⟩,
   fun C ↦ ⟨powerSeriesDiffCoeff C, ⟨deltaPowerSeriesFunctorIso C⟩⟩,
   fun d C ↦ ⟨d, finitaryPolynomialDiffCoeff d C, ⟨deltaFinitaryPolynomialFunctorIso d C⟩⟩⟩
end PolynomialDifferences

section ActionQuotientAndDividedPowers
universe w v u

/-- Divided power functor $X \mapsto X^{[A]} = X^A / S_A$ (`Section2.tex:394`). -/
abbrev setDividedPowerFunctor (A : Type v) : Type u ⥤ Type (max u v) :=
  actionQuotientFunctor.{v, v, u} (Equiv.Perm A) A
/-- Conjugate permutations along an equivalence `e : α ≃ β`. -/
def permCongrMulEquiv {α : Type v} {β : Type w} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toFun σ := e.symm.trans (σ.trans e); invFun τ := e.trans (τ.trans e.symm)
  left_inv _ := Equiv.ext fun _ ↦ by simp
  right_inv _ := Equiv.ext fun _ ↦ by simp
  map_mul' _ _ := Equiv.ext fun _ ↦ by simp [Equiv.Perm.mul_apply]
lemma permCongr_symm_smul {α : Type v} {β : Type w} (e : α ≃ β) (τ : Equiv.Perm β) (b : β) :
    e.symm (τ • b) = (permCongrMulEquiv e).symm τ • e.symm b := by
  simp [permCongrMulEquiv, Equiv.Perm.smul_def]

/-- Elementwise left `G`-action on `ProperSubset A` (`Section4.tex:150–156`). -/
@[expose, instance_reducible]
def properSubsetMulAction (G : Type w) [Group G] (A : Type v) [MulAction G A] :
    MulAction G (ProperSubset A) where
  smul g B := ⟨(g • ·) '' B.1, fun huniv ↦ B.2 <| Set.eq_univ_of_forall fun a ↦ by
    obtain ⟨b, hb, hab⟩ := Set.eq_univ_iff_forall.mp huniv (g • a)
    exact (show b = a by simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hab) ▸ hb⟩
  one_smul B := Subtype.ext (by change (1 • ·) '' B.1 = B.1; ext a; simp)
  mul_smul g₁ g₂ B := Subtype.ext <| by
    change ((g₁ * g₂) • ·) '' B.1 = (g₁ • ·) '' ((g₂ • ·) '' B.1); ext a; simp only [Set.mem_image]
    exact ⟨fun ⟨b, hb, hab⟩ ↦ ⟨g₂ • b, ⟨b, hb, rfl⟩, (mul_smul g₁ g₂ b).symm.trans hab⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hab⟩ ↦ ⟨b, hb, (mul_smul g₁ g₂ b).trans hab⟩⟩

/-- Quotient of `ProperSubset A` by the elementwise `G`-action (`Section4.tex:157`). -/
abbrev OrbitProperSubset (G : Type w) [Group G] (A : Type v) [MulAction G A] : Type v :=
  @MulAction.orbitRel.Quotient G (ProperSubset A) _ (properSubsetMulAction G A)
/-- Stabilizer subgroup $\mathrm{Stab}(B) = \{ g \in G \mid g B = B \}$ (`Section4.tex:167`). -/
def ProperSubsetStabilizer (G : Type w) [Group G] {A : Type v} [MulAction G A]
    (B : ProperSubset A) : Subgroup G :=
  @MulAction.stabilizer G (ProperSubset A) _ (properSubsetMulAction G A) B
theorem mem_properSubsetStabilizer_iff {G : Type w} [Group G] {A : Type v} [MulAction G A]
    {B : ProperSubset A} {g : G} : g ∈ ProperSubsetStabilizer G B ↔ (g • ·) '' B.1 = B.1 := by
  let _ : MulAction G (ProperSubset A) := properSubsetMulAction G A
  exact MulAction.mem_stabilizer_iff.trans Subtype.ext_iff
lemma smul_mem_iff_of_image_eq {G : Type w} [Group G] {A : Type v} [MulAction G A]
    {S T : Set A} {g : G} (hg : (g • ·) '' S = T) (a : A) : g • a ∈ T ↔ a ∈ S := by
  rw [← hg]; exact ⟨fun ⟨b, hb, hab⟩ ↦
    (show b = a by simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hab) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
instance instMulActionProperSubsetStabilizer (G : Type w) [Group G] {A : Type v} [MulAction G A]
    (B : ProperSubset A) : MulAction (ProperSubsetStabilizer G B) B.1 where
  smul g b := ⟨g.1 • b.1,
    (Set.ext_iff.mp (mem_properSubsetStabilizer_iff.mp g.2) (g.1 • b.1)).mp ⟨b.1, b.2, rfl⟩⟩
  one_smul b := Subtype.ext (one_smul G b.1)
  mul_smul g₁ g₂ b := Subtype.ext (mul_smul g₁.1 g₂.1 b.1)

/-- `S ⊆ ProperSubset A` is an orbit transversal if every proper subset lies in a unique orbit. -/
@[expose] def IsOrbitTransversal (G : Type w) [Group G] {A : Type v} [MulAction G A]
    (S : Set (ProperSubset A)) : Prop :=
  ∀ B : ProperSubset A, ∃! B₀ : S, ∃ g : G, (g • ·) '' B₀.1.1 = B.1

private lemma not_mem_range_actionQuotient_inl_iff {G : Type w} [Group G] {A : Type v}
    [MulAction G A] {X : Type u} (φ : A → X ⊕ PUnit.{u + 1}) :
    Quotient.mk (powerOrbitSetoid G A (X ⊕ PUnit.{u + 1})) φ ∉
      Set.range ((actionQuotientFunctor.{w, v, u} G A).map (shiftInclusion.app X)) ↔
      shiftSupport φ ≠ Set.univ := by
  refine ⟨fun hne huniv ↦ ?_, fun hne ⟨q, hq⟩ ↦ Quotient.inductionOn' q (fun ψ hq ↦ ?_) hq⟩
  · obtain ⟨ψ, rfl⟩ := Classical.not_not.mp
      ((not_mem_range_inl_iff_support_ne_univ φ).not_left.mpr huniv)
    exact hne ⟨Quotient.mk _ ψ, rfl⟩
  · obtain ⟨g, hg⟩ := (actionQuotientFunctor_mk_eq_iff (Sum.inl ∘ ψ) φ).1 hq
    exact hne (Set.eq_univ_of_forall fun a ↦ by rw [← hg]; rfl)
private noncomputable def actionQuotientTransversalFwd (G : Type w) [Group G] (A : Type v)
    [MulAction G A] (S : Set (ProperSubset A)) (X : Type u)
    (p : Σ B : S, (actionQuotientFunctor.{w, v, u} (ProperSubsetStabilizer G B.1) B.1.1).obj X) :
    { q : (actionQuotientFunctor.{w, v, u} G A).obj (X ⊕ PUnit.{u + 1}) //
      q ∉ Set.range ((actionQuotientFunctor.{w, v, u} G A).map (shiftInclusion.app X)) } :=
  Quotient.liftOn' p.2 (fun ψ ↦ ⟨Quotient.mk (powerOrbitSetoid G A _) (shiftExtend p.1.1.1 ψ),
    (not_mem_range_actionQuotient_inl_iff _).2 (by rw [shiftSupport_shiftExtend]; exact p.1.1.2)⟩)
    fun ψ₁ ψ₂ hψ ↦ Subtype.ext <| by
      obtain ⟨k, hk⟩ := (powerOrbitSetoid_iff' ψ₁ ψ₂).1 hψ
      refine (actionQuotientFunctor_mk_eq_iff _ _).2 ⟨k.1, funext fun a ↦ ?_⟩
      have hmem := smul_mem_iff_of_image_eq (mem_properSubsetStabilizer_iff.mp k.2) a
      by_cases ha : a ∈ p.1.1.1
      · rw [shiftExtend_of_mem _ _ (hmem.2 ha), shiftExtend_of_mem _ _ ha]
        exact congrArg Sum.inl ((congrArg ψ₁ rfl).trans (congrFun hk ⟨a, ha⟩))
      · rw [shiftExtend_of_notMem _ _ (mt hmem.1 ha), shiftExtend_of_notMem _ _ ha]

/-- Pointwise equivalence for `\label{Prop-QuoDiff}` parameterized by any orbit transversal `S`. -/
noncomputable def deltaActionQuotientTransversalEquiv (G : Type w) [Group G] (A : Type v)
    [MulAction G A] (S : Set (ProperSubset A)) (hS : IsOrbitTransversal G S) (X : Type u) :
    (Σ B : S, (actionQuotientFunctor.{w, v, u} (ProperSubsetStabilizer G B.1) B.1.1).obj X) ≃
      { q : (actionQuotientFunctor.{w, v, u} G A).obj (X ⊕ PUnit.{u + 1}) //
        q ∉ Set.range ((actionQuotientFunctor.{w, v, u} G A).map (shiftInclusion.app X)) } := by
  refine Equiv.ofBijective (actionQuotientTransversalFwd G A S X) ⟨?_, ?_⟩
  · rintro ⟨B₁, q₁⟩ ⟨B₂, q₂⟩ h; refine Quotient.inductionOn₂' q₁ q₂ (fun ψ₁ ψ₂ h ↦ ?_) h
    obtain ⟨g, hg⟩ := (actionQuotientFunctor_mk_eq_iff
      (shiftExtend B₁.1.1 ψ₁) (shiftExtend B₂.1.1 ψ₂)).1 (congrArg Subtype.val h)
    have himg : (g • ·) '' B₂.1.1 = B₁.1.1 := Set.ext fun x ↦
      ⟨fun ⟨b, hb, hbx⟩ ↦ hbx ▸ by
        have hb' := congrFun hg b; rw [shiftExtend_of_mem _ _ hb] at hb'
        by_contra hnb; rw [shiftExtend_of_notMem _ _ hnb] at hb'; exact Sum.inr_ne_inl hb',
       fun hx ↦ ⟨g⁻¹ • x, by
        have hx' := congrFun hg (g⁻¹ • x); rw [smul_inv_smul, shiftExtend_of_mem _ _ hx] at hx'
        by_contra hnb; rw [shiftExtend_of_notMem _ _ hnb] at hx'; exact Sum.inl_ne_inr hx',
        smul_inv_smul g x⟩⟩
    obtain rfl : B₂ = B₁ := (hS B₁.1).unique ⟨g, himg⟩ ⟨1, by ext a; simp⟩
    refine Sigma.ext rfl (heq_of_eq ((actionQuotientFunctor_mk_eq_iff ψ₁ ψ₂).2
      ⟨⟨g, mem_properSubsetStabilizer_iff.mpr himg⟩, funext fun b ↦ ?_⟩))
    have hb' := congrFun hg b.1
    have hgb : g • b.1 ∈ B₂.1.1 := (Set.ext_iff.mp himg (g • b.1)).mp ⟨b.1, b.2, rfl⟩
    rw [shiftExtend_of_mem _ _ hgb, shiftExtend_of_mem _ _ b.2] at hb'; exact Sum.inl.inj hb'
  · rintro ⟨q, hq⟩; refine Quotient.inductionOn' q (fun φ hq ↦ ?_) hq
    obtain ⟨B₀, ⟨g, hg⟩, _⟩ := hS ⟨shiftSupport φ, (not_mem_range_actionQuotient_inl_iff φ).1 hq⟩
    have hg' : (g • ·) '' B₀.1.1 = shiftSupport φ := hg
    let ψ : B₀.1.1 → X := fun b ↦
      shiftRestrict φ ⟨g • b.1, (Set.ext_iff.mp hg' (g • b.1)).mp ⟨b.1, b.2, rfl⟩⟩
    refine ⟨⟨B₀, Quotient.mk _ ψ⟩, Subtype.ext ((actionQuotientFunctor_mk_eq_iff _ _).2
      ⟨g⁻¹, funext fun a ↦ ?_⟩)⟩
    have hmem : g⁻¹ • a ∈ B₀.1.1 ↔ a ∈ shiftSupport φ :=
      (smul_mem_iff_of_image_eq hg' (g⁻¹ • a)).symm.trans (by rw [smul_inv_smul])
    by_cases ha : a ∈ shiftSupport φ
    · rw [shiftExtend_of_mem _ _ (hmem.2 ha)]; dsimp only [ψ]
      rw [inl_shiftRestrict_eq]; exact congrArg φ (smul_inv_smul g a)
    · rw [shiftExtend_of_notMem _ _ (mt hmem.1 ha)]
      rcases hz : φ a with _ | ⟨⟩; exacts [False.elim (ha (by simp [hz])), rfl]

/-- `\label{Prop-QuoDiff}` (`Section4.tex:161–170`), transversal form:
$\Delta[X^A / G] \cong \sum_{B \in S} X^B / \mathrm{Stab}(B)$. -/
noncomputable def deltaActionQuotientTransversalIso (G : Type w) [Group G] (A : Type u)
    [MulAction G A] (S : Set (ProperSubset A)) (hS : IsOrbitTransversal G S) :
    delta (actionQuotientFunctor.{w, u, u} G A) ≅
      ∐ fun B : S ↦ actionQuotientFunctor.{w, u, u} (ProperSubsetStabilizer G B.1) B.1.1 :=
  sigmaIsoCoprod
    (fun B : S ↦ actionQuotientFunctor.{w, u, u} (ProperSubsetStabilizer G B.1) B.1.1)
    (delta (actionQuotientFunctor.{w, u, u} G A)) (deltaActionQuotientTransversalEquiv G A S hS)
    fun {_ _} f B q ↦ Quotient.inductionOn' q fun ψ ↦
      Subtype.ext (congrArg (Quotient.mk _) (sumMap_comp_shiftExtend f B.1.1 ψ))

lemma isOrbitTransversal_range_out (G : Type w) [Group G] (A : Type v) [MulAction G A] :
    IsOrbitTransversal G (Set.range (Quotient.out : OrbitProperSubset G A → ProperSubset A)) := by
  let _ : MulAction G (ProperSubset A) := properSubsetMulAction G A
  intro B; let o : OrbitProperSubset G A := Quotient.mk _ B
  obtain ⟨g₀, hg₀⟩ : ∃ g : G, g • o.out = B := Quotient.exact (Quotient.out_eq o).symm
  refine ⟨⟨o.out, o, rfl⟩, ⟨g₀, congrArg Subtype.val hg₀⟩, fun ⟨_, o', rfl⟩ ⟨g, hg⟩ ↦ ?_⟩
  apply Subtype.ext; dsimp only; congr 1
  exact (Quotient.out_eq o').symm.trans
    (Quotient.sound (s := @MulAction.orbitRel G (ProperSubset A) _ _) ⟨g, Subtype.ext hg⟩).symm

/-- `\label{Prop-QuoDiff}` (`Section4.tex:161–170`), orbit-quotient form. -/
noncomputable def deltaActionQuotientIso (G : Type w) [Group G] (A : Type u) [MulAction G A] :
    delta (actionQuotientFunctor.{w, u, u} G A) ≅ ∐ fun o : OrbitProperSubset G A ↦
      actionQuotientFunctor.{w, u, u} (ProperSubsetStabilizer G o.out) o.out.1 :=
  let S := Set.range (Quotient.out : OrbitProperSubset G A → ProperSubset A)
  let F (B : S) := actionQuotientFunctor.{w, u, u} (ProperSubsetStabilizer G B.1) B.1.1
  sigmaIsoCoprod (fun o : OrbitProperSubset G A ↦ F ⟨o.out, o, rfl⟩)
    (delta (actionQuotientFunctor.{w, u, u} G A))
    (fun X ↦ (Equiv.sigmaCongrLeft (β := fun B : S ↦ (F B).obj X)
      (Equiv.ofInjective Quotient.out Quotient.out_injective)).trans
      (deltaActionQuotientTransversalEquiv G A S (isOrbitTransversal_range_out G A) X))
    fun {_ _} f o q ↦ Quotient.inductionOn' q fun ψ ↦
      Subtype.ext (congrArg (Quotient.mk _) (sumMap_comp_shiftExtend f o.out.1 ψ))

/-- Trivial `PUnit` action on `ULift Bool` for the `\label{Prop-QuoDiff}` counterexample. -/
local instance instMulActionPUnitULiftBool : MulAction PUnit.{u + 1} (ULift.{u} Bool) where
  smul _ a := a; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Counterexample to the printed RHS $\sum_{B \in S} A^B / \mathrm{Stab}(B)$ of
`\label{Prop-QuoDiff}` (`Section4.tex:165`) on $G = 1$, $|A| = 2$, $X = \emptyset$. -/
theorem not_iso_delta_actionQuotient_printed_rhs :
    Nat.card ((delta (actionQuotientFunctor.{u, u, u} PUnit.{u + 1} (ULift.{u} Bool))).obj
        PEmpty.{u + 1}) = 1 ∧
      ∀ (S : Set (ProperSubset (ULift.{u} Bool))), IsOrbitTransversal PUnit.{u + 1} S →
        Nat.card (Σ B : S, (actionQuotientFunctor.{u, u, u}
            (ProperSubsetStabilizer PUnit.{u + 1} B.1) B.1.1).obj (ULift.{u} Bool)) = 5 ∧
          IsEmpty (delta (actionQuotientFunctor.{u, u, u} PUnit.{u + 1} (ULift.{u} Bool)) ≅
            ∐ fun B : S ↦ (Functor.const (Type u)).obj ((actionQuotientFunctor.{u, u, u}
              (ProperSubsetStabilizer PUnit.{u + 1} B.1) B.1.1).obj (ULift.{u} Bool))) := by
  let A := ULift.{u} Bool
  have hLHS : Nat.card ((delta (actionQuotientFunctor.{u, u, u} PUnit.{u + 1} A)).obj
      PEmpty.{u + 1}) = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    have hsub : Subsingleton (PEmpty.{u + 1} ⊕ PUnit.{u + 1}) := ⟨fun a b ↦ by
      rcases a with h | ⟨⟩; · exact h.elim
      rcases b with h | ⟨⟩; exacts [h.elim, rfl]⟩
    exact ⟨⟨fun x y ↦ Subtype.ext (Quotient.inductionOn₂' x.1 y.1 fun _ _ ↦
      congrArg (Quotient.mk _) (funext fun _ ↦ hsub.elim _ _))⟩,
      ⟨⟨Quotient.mk _ (fun _ ↦ Sum.inr PUnit.unit), fun ⟨q, hq⟩ ↦
        Quotient.inductionOn' q (fun ψ _ ↦ PEmpty.elim (ψ (ULift.up false))) hq⟩⟩⟩
  refine ⟨hLHS, fun S hS ↦ ?_⟩
  have hS_univ : S = Set.univ := Set.eq_univ_of_forall fun B ↦ by
    obtain ⟨B₀, ⟨_, hg⟩, _⟩ := hS B
    exact (Subtype.ext ((Set.image_id B₀.1.1).symm.trans hg) : B₀.1 = B) ▸ B₀.2
  have hRHS : Nat.card (Σ B : S, (actionQuotientFunctor.{u, u, u}
      (ProperSubsetStabilizer PUnit.{u + 1} B.1) B.1.1).obj A) = 5 := by
    classical
    let inlFn : (A → A) → (A → A ⊕ PUnit.{u + 1}) := fun ψ a ↦ Sum.inl (ψ a)
    let eTot : (Σ B : S, (actionQuotientFunctor.{u, u, u}
        (ProperSubsetStabilizer PUnit.{u + 1} B.1) B.1.1).obj A) ≃ ↥((Set.range inlFn)ᶜ) :=
      ((Equiv.sigmaCongrRight fun (B : S) ↦ actionQuotientEquivOfSubsingleton
          (ProperSubsetStabilizer PUnit.{u + 1} B.1) B.1.1 A).trans
        (Equiv.sigmaCongrLeft (β := fun B : ProperSubset A ↦ B.1 → A)
          ((setEqEquiv hS_univ).trans (Equiv.Set.univ _)))).trans
        (shiftPowerComplementEquiv A A).symm
    rw [Nat.card_congr eTot, Nat.card_eq_fintype_card, Fintype.card_compl_set,
      Set.card_range_of_injective fun ψ₁ ψ₂ h ↦ funext fun a ↦ Sum.inl.inj (congrFun h a)]
    simp [A]
  refine ⟨hRHS, ⟨fun eIso ↦ ?_⟩⟩
  let Fconst (B : S) := (Functor.const (Type u)).obj
    ((actionQuotientFunctor.{u, u, u} (ProperSubsetStabilizer PUnit.{u + 1} B.1) B.1.1).obj A)
  let Gconst : Type u ⥤ Type u :=
    { obj := fun _ ↦ Σ B : S, (Fconst B).obj PEmpty.{u + 1}, map := fun _ ↦ 𝟙 _ }
  let isoSig := sigmaIsoCoprod Fconst Gconst (fun _ ↦ Equiv.refl _) (fun _ _ _ ↦ rfl)
  have h15 := Nat.card_congr ((eIso ≪≫ isoSig.symm).app PEmpty.{u + 1}).toEquiv
  change Nat.card ((delta (actionQuotientFunctor PUnit.{u + 1} A)).obj PEmpty.{u + 1}) =
    Nat.card (Σ B : S, (actionQuotientFunctor (ProperSubsetStabilizer PUnit.{u + 1} B.1)
      B.1.1).obj A) at h15
  rw [hLHS, hRHS] at h15; omega

/-- Build a permutation of `A` mapping `S` onto `T` from equivalences `S ≃ T` and `Sᶜ ≃ Tᶜ`. -/
noncomputable def permOfSetEquiv {A : Type v} {S T : Set A} (e₁ : S ≃ T) (e₂ : ↥(Sᶜ) ≃ ↥(Tᶜ)) :
    { σ : Equiv.Perm A // (σ • ·) '' S = T } :=
  let : DecidablePred (· ∈ S) := Classical.decPred _
  let : DecidablePred (· ∈ T) := Classical.decPred _
  let σ : Equiv.Perm A :=
    (Equiv.Set.sumCompl S).symm.trans ((e₁.sumCongr e₂).trans (Equiv.Set.sumCompl T))
  ⟨σ, Set.ext fun x ↦ ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ by
      change σ a ∈ T; dsimp [σ]; rw [Equiv.Set.sumCompl_symm_apply_of_mem ha]; exact (e₁ _).2,
    fun hx ↦ ⟨(e₁.symm ⟨x, hx⟩).1, (e₁.symm ⟨x, hx⟩).2, by
      change σ (e₁.symm ⟨x, hx⟩).1 = x; dsimp [σ]
      rw [Equiv.Set.sumCompl_symm_apply_of_mem (e₁.symm ⟨x, hx⟩).2]; simp⟩⟩⟩
@[simp] lemma permOfSetEquiv_apply_mem {A : Type v} {S T : Set A} (e₁ : S ≃ T)
    (e₂ : ↥(Sᶜ) ≃ ↥(Tᶜ)) (a : S) : (permOfSetEquiv e₁ e₂).1 a.1 = (e₁ a).1 := by
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  let _ : DecidablePred (· ∈ T) := Classical.decPred _
  dsimp [permOfSetEquiv]; rw [Equiv.Set.sumCompl_symm_apply a]; rfl
@[simp] lemma permOfSetEquiv_apply_compl {A : Type v} {S T : Set A} (e₁ : S ≃ T)
    (e₂ : ↥(Sᶜ) ≃ ↥(Tᶜ)) (a : ↥(Sᶜ)) : (permOfSetEquiv e₁ e₂).1 a.1 = (e₂ a).1 := by
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  let _ : DecidablePred (· ∈ T) := Classical.decPred _
  dsimp [permOfSetEquiv]; rw [Equiv.Set.sumCompl_symm_apply_compl a]; rfl
lemma exists_perm_image_eq_iff {A : Type v} {S T : Set A} :
    (∃ σ : Equiv.Perm A, (σ • ·) '' S = T) ↔ Nonempty (S ≃ T) ∧ Nonempty (↥(Sᶜ) ≃ ↥(Tᶜ)) :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨⟨{
      toFun := fun x ↦ ⟨σ x.1, (Set.ext_iff.mp hσ (σ x.1)).mp ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨σ.symm y.1, (smul_mem_iff_of_image_eq hσ (σ.symm y.1)).1
        (by simp [Equiv.Perm.smul_def])⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }⟩,
    ⟨{ toFun := fun x ↦ ⟨σ x.1, fun hy ↦ x.2 ((smul_mem_iff_of_image_eq hσ x.1).1 hy)⟩
       invFun := fun y ↦ ⟨σ.symm y.1, fun hx ↦ y.2 <| by
         simpa using (Set.ext_iff.mp hσ (σ (σ.symm y.1))).mp ⟨σ.symm y.1, hx, rfl⟩⟩
       left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
       right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }⟩⟩,
   fun ⟨⟨e₁⟩, ⟨e₂⟩⟩ ↦ ⟨(permOfSetEquiv e₁ e₂).1, (permOfSetEquiv e₁ e₂).2⟩⟩

/-- `ProperSubsetStabilizer (Equiv.Perm A) B` acts on `B.1` with the same orbits as `Perm B.1`. -/
noncomputable def permStabilizerActionQuotientEquiv {A : Type v} (B : ProperSubset A)
    (X : Type u) :
    (actionQuotientFunctor.{v, v, u} (ProperSubsetStabilizer (Equiv.Perm A) B) B.1).obj X ≃
      (setDividedPowerFunctor.{v, u} B.1).obj X where
  toFun := Quotient.map id fun ψ₁ ψ₂ h ↦ by
    obtain ⟨g, hg⟩ := (powerOrbitSetoid_iff' ψ₁ ψ₂).1 h
    have hgB := mem_properSubsetStabilizer_iff.mp g.2
    exact (powerOrbitSetoid_iff' ψ₁ ψ₂).2 ⟨{
      toFun := fun b ↦ ⟨g.1 b.1, (Set.ext_iff.mp hgB (g.1 b.1)).mp ⟨b.1, b.2, rfl⟩⟩
      invFun := fun b ↦ ⟨g.1.symm b.1,
        (smul_mem_iff_of_image_eq hgB (g.1.symm b.1)).1 (by simp [Equiv.Perm.smul_def])⟩
      left_inv := fun b ↦ Subtype.ext (g.1.symm_apply_apply b.1)
      right_inv := fun b ↦ Subtype.ext (g.1.apply_symm_apply b.1) },
      funext fun a ↦ (congrArg ψ₁ rfl).trans (congrFun hg a)⟩
  invFun := Quotient.map id fun ψ₁ ψ₂ h ↦ by
    obtain ⟨τ, hτ⟩ := (powerOrbitSetoid_iff' ψ₁ ψ₂).1 h
    let p := permOfSetEquiv τ (Equiv.refl ↥(B.1ᶜ))
    refine (powerOrbitSetoid_iff' ψ₁ ψ₂).2 ⟨⟨p.1, mem_properSubsetStabilizer_iff.mpr p.2⟩, ?_⟩
    funext b; rw [← hτ]; exact congrArg ψ₁ (Subtype.ext (permOfSetEquiv_apply_mem _ _ b))
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := Quotient.ind fun _ ↦ rfl

/-- Initial proper subset `{ i : Fin n | i.1 < k.1 }` of `Fin n`. -/
def finInitProperSubset {n : ℕ} (k : Fin n) : ProperSubset (Fin n) :=
  ⟨{ i : Fin n | i.1 < k.1 }, fun hu ↦ lt_irrefl k.1 (Set.eq_univ_iff_forall.mp hu ⟨k.1, k.2⟩)⟩
/-- Canonical equivalence `(finInitProperSubset k).1 ≃ Fin k.1`. -/
def finInitEquiv {n : ℕ} (k : Fin n) : (finInitProperSubset k).1 ≃ Fin k.1 where
  toFun i := ⟨i.1.1, i.2⟩; invFun j := ⟨⟨j.1, lt_trans j.2 k.2⟩, j.2⟩
  left_inv _ := rfl; right_inv _ := rfl
lemma isOrbitTransversal_finInit (n : ℕ) :
    IsOrbitTransversal (Equiv.Perm (Fin n)) (Set.range (@finInitProperSubset n)) := by
  intro B; classical
  let s := setFinToFinset B.1; let k : Fin n := ⟨s.card, setFinToFinset_card_lt B⟩
  have hcardB : Fintype.card B.1 = k.1 :=
    (Fintype.card_congr (setEqEquiv (coe_setFinToFinset B.1).symm)).trans (Fintype.card_coe s)
  have hcardInit (j : Fin n) : Fintype.card (finInitProperSubset j).1 = j.1 :=
    (Fintype.card_congr (finInitEquiv j)).trans (Fintype.card_fin j.1)
  have hex : ∃ σ : Equiv.Perm (Fin n), (σ • ·) '' (finInitProperSubset k).1 = B.1 := by
    refine exists_perm_image_eq_iff.mpr ⟨⟨Fintype.equivOfCardEq ((hcardInit k).trans hcardB.symm)⟩,
      ⟨Fintype.equivOfCardEq ?_⟩⟩
    have h1 := Fintype.card_compl_set (finInitProperSubset k).1
    have h2 := Fintype.card_compl_set B.1
    rw [hcardInit k] at h1; rw [hcardB] at h2; exact h1.trans h2.symm
  refine ⟨⟨finInitProperSubset k, k, rfl⟩, hex, fun ⟨_, k', rfl⟩ hσ ↦ ?_⟩
  obtain ⟨⟨eB⟩, _⟩ := exists_perm_image_eq_iff.mp hσ; apply Subtype.ext; dsimp only; congr 1
  exact Fin.ext ((hcardInit k').symm.trans ((Fintype.card_congr eB).trans hcardB))
lemma finInitProperSubset_injective (n : ℕ) : Function.Injective (@finInitProperSubset n) :=
  fun k₁ k₂ h ↦ by
    classical
    have hc (j : Fin n) : Fintype.card (finInitProperSubset j).1 = j.1 :=
      (Fintype.card_congr (finInitEquiv j)).trans (Fintype.card_fin j.1)
    exact Fin.ext ((hc k₁).symm.trans
      ((Fintype.card_congr (setEqEquiv (congrArg Subtype.val h))).trans (hc k₂)))
private noncomputable def dividedPowerFinDeltaEquiv (n : ℕ) (X : Type u) :
    (Σ k : Fin n, (dividedPowerFunctor.{u} k.1).obj X) ≃
      (delta (dividedPowerFunctor.{u} n)).obj X :=
  let S := Set.range (@finInitProperSubset n)
  ((Equiv.sigmaCongrRight fun k ↦
      (actionQuotientEquivOfEquiv (permCongrMulEquiv (finInitEquiv k)).symm
      (finInitEquiv k).symm (permCongr_symm_smul (finInitEquiv k)) X).trans
      (permStabilizerActionQuotientEquiv (finInitProperSubset k) X).symm).trans
    (Equiv.sigmaCongrLeft (β := fun B : S ↦ (actionQuotientFunctor.{0, 0, u}
        (ProperSubsetStabilizer (Equiv.Perm (Fin n)) B.1) B.1.1).obj X)
      (Equiv.ofInjective (@finInitProperSubset n) (finInitProperSubset_injective n)))).trans
    (deltaActionQuotientTransversalEquiv.{0, 0, u} (Equiv.Perm (Fin n)) (Fin n) S
      (isOrbitTransversal_finInit n) X)

/-- Finite divided power difference $\Delta[X^{[n]}] \cong \sum_{k=0}^{n-1} X^{[k]}$
(`Section4.tex:93`). -/
noncomputable def deltaDividedPowerFinIso (n : ℕ) :
    delta (dividedPowerFunctor.{u} n) ≅ ∐ fun k : Fin n ↦ dividedPowerFunctor.{u} k.1 :=
  sigmaIsoCoprod (fun k : Fin n ↦ dividedPowerFunctor.{u} k.1) (delta (dividedPowerFunctor.{u} n))
    (dividedPowerFinDeltaEquiv n) fun {_ _} f k q ↦ Quotient.inductionOn' q fun ψ ↦
      Subtype.ext (congrArg (Quotient.mk _)
        (sumMap_comp_shiftExtend f (finInitProperSubset k).1 (ψ ∘ finInitEquiv k)))

/-- Coefficient sequence of $\Delta[\sum_{n=0}^\infty C_n X^{[n]}]$ (`Section4.tex:107`). -/
def dividedPowerSeriesDiffCoeff (C : ℕ → Type u) (n : ℕ) : Type u :=
  Σ i : { m : ℕ // n + 1 ≤ m }, C i.1

/-- Natural isomorphism $\Delta[\sum_{n=0}^\infty C_n X^{[n]}] \cong
\sum_{n=0}^\infty (\sum_{i=n+1}^\infty C_i) X^{[n]}$ (`Section4.tex:104–116`). -/
noncomputable def deltaDividedPowerSeriesFunctorIso (C : ℕ → Type u) :
    delta (dividedPowerSeriesFunctor C) ≅
      dividedPowerSeriesFunctor (dividedPowerSeriesDiffCoeff C) :=
  let swap (X : Type u) : (dividedPowerSeriesFunctor (dividedPowerSeriesDiffCoeff C)).obj X ≃
      Σ p : (Σ n : ℕ, C n), Σ k : Fin p.1, (dividedPowerFunctor.{u} k.1).obj X :=
    { toFun := fun ⟨k, ⟨⟨n, hkn⟩, c⟩, q⟩ ↦ ⟨⟨n, c⟩, ⟨k, hkn⟩, q⟩
      invFun := fun ⟨⟨n, c⟩, ⟨k, hkn⟩, q⟩ ↦ ⟨k, ⟨⟨n, hkn⟩, c⟩, q⟩
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl }
  deltaOfSigmaEquiv (fun p : Σ n : ℕ, C n ↦ dividedPowerFunctor.{u} p.1)
    (dividedPowerSeriesFunctor C) (dividedPowerSeriesFunctor (dividedPowerSeriesDiffCoeff C))
    (fun _ ↦ { toFun := fun ⟨⟨n, c⟩, q⟩ ↦ ⟨n, c, q⟩, invFun := fun ⟨n, c, q⟩ ↦ ⟨⟨n, c⟩, q⟩,
               left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl })
    (fun _ ⟨_, _⟩ _ ↦ rfl)
    (fun X ↦ (swap X).trans (Equiv.sigmaCongrRight fun p ↦ dividedPowerFinDeltaEquiv p.1 X))
    fun f ⟨k, ⟨⟨n, hkn⟩, c⟩, q⟩ ↦ Quotient.inductionOn' q fun ψ ↦
      congrArg (Sigma.mk (⟨n, c⟩ : Σ n : ℕ, C n)) (Subtype.ext (congrArg (Quotient.mk _)
        (sumMap_comp_shiftExtend f (finInitProperSubset ⟨k, hkn⟩).1
          (ψ ∘ finInitEquiv ⟨k, hkn⟩)).symm))

/-- Proposition (`Section4.tex:111–116`): divided power series are closed under `delta`. -/
theorem dividedPowerSeriesFunctor_delta_closed (C : ℕ → Type u) :
    ∃ C' : ℕ → Type u,
      Nonempty (delta (dividedPowerSeriesFunctor C) ≅ dividedPowerSeriesFunctor C') :=
  ⟨dividedPowerSeriesDiffCoeff C, ⟨deltaDividedPowerSeriesFunctorIso C⟩⟩

private def natOrbitRep : ℕ ⊕ ℕ → ProperSubset ℕ
  | Sum.inl 0 => ⟨{ i : ℕ | Even i }, fun hu ↦ Nat.not_even_one (Set.eq_univ_iff_forall.mp hu 1)⟩
  | Sum.inl (m + 1) => ⟨{ i : ℕ | m + 1 ≤ i }, fun hu ↦
      not_le_of_gt (Nat.succ_pos m) (Set.eq_univ_iff_forall.mp hu 0)⟩
  | Sum.inr n => ⟨{ i : ℕ | i < n }, fun hu ↦ lt_irrefl n (Set.eq_univ_iff_forall.mp hu n)⟩
private def natOrbitRepInlEquiv : ∀ m : ℕ, (natOrbitRep (Sum.inl m)).1 ≃ ℕ
  | 0 => { toFun := fun i ↦ i.1 / 2, invFun := fun k ↦ ⟨2 * k, ⟨k, by omega⟩⟩
           left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ Subtype.ext (by dsimp only; omega)
           right_inv := fun _ ↦ by dsimp only; omega }
  | m + 1 => { toFun := fun i ↦ i.1 - (m + 1)
               invFun := fun k ↦ ⟨m + 1 + k, by dsimp [natOrbitRep]; omega⟩
               left_inv := fun ⟨_, hi⟩ ↦ Subtype.ext (by dsimp [natOrbitRep] at hi ⊢; omega)
               right_inv := fun _ ↦ by dsimp only; omega }
private noncomputable def natInfiniteSetEquiv {s : Set ℕ} (hs : s.Infinite) : s ≃ ℕ :=
  Classical.choice
    (Function.Embedding.antisymm ⟨Subtype.val, Subtype.val_injective⟩ hs.natEmbedding)
private lemma natOrbitRep_inl_infinite (m : ℕ) : (natOrbitRep (Sum.inl m)).1.Infinite :=
  Set.infinite_coe_iff.mp (Infinite.of_injective _ (natOrbitRepInlEquiv m).symm.injective)
private lemma natOrbitRep_inl_zero_compl_infinite : ((natOrbitRep (Sum.inl 0)).1ᶜ).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
    (fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) ↦ by omega) fun _ ⟨_, _⟩ ↦ by omega
private lemma natOrbitRep_inl_succ_compl_finite (m : ℕ) :
    ((natOrbitRep (Sum.inl (m + 1))).1ᶜ).Finite ∧
      Set.ncard ((natOrbitRep (Sum.inl (m + 1))).1ᶜ) = m + 1 := by
  have heq : (natOrbitRep (Sum.inl (m + 1))).1ᶜ = ↑(Finset.range (m + 1)) := by
    ext i; simp [natOrbitRep]
  rw [heq]; exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset, Finset.card_range]⟩
private lemma natOrbitRep_inr_finite (n : ℕ) :
    (natOrbitRep (Sum.inr n)).1.Finite ∧ Set.ncard (natOrbitRep (Sum.inr n)).1 = n := by
  have heq : (natOrbitRep (Sum.inr n)).1 = ↑(Finset.range n) := by ext i; simp [natOrbitRep]
  rw [heq]; exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset, Finset.card_range]⟩
private lemma finite_equiv_of_ncard_eq {S T : Set ℕ} (hS : S.Finite) (hT : T.Finite)
    (hc : S.ncard = T.ncard) : Nonempty (S ≃ T) := by
  have := hS.fintype; have := hT.fintype; refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [← Set.toFinset_card, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card',
    ← Set.ncard_eq_toFinset_card', hc]
private lemma ncard_eq_of_equiv {S T : Set ℕ} (hS : S.Finite) (hT : T.Finite) (e : S ≃ T) :
    S.ncard = T.ncard := by
  have := hS.fintype; have := hT.fintype
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    Set.toFinset_card, Set.toFinset_card]
  exact Fintype.card_congr e
private lemma natOrbitRep_eq_of_equiv {s' s : ℕ ⊕ ℕ} (eB : (natOrbitRep s').1 ≃ (natOrbitRep s).1)
    (eC : ↥((natOrbitRep s').1ᶜ) ≃ ↥((natOrbitRep s).1ᶜ)) : s' = s := by
  rcases s' with m' | n' <;> rcases s with m | n
  · rcases m' with _ | m' <;> rcases m with _ | m
    · rfl
    · have : Finite ↥((natOrbitRep (Sum.inl (m + 1))).1ᶜ) :=
        (natOrbitRep_inl_succ_compl_finite m).1
      exact False.elim (natOrbitRep_inl_zero_compl_infinite (Finite.of_equiv _ eC.symm))
    · have : Finite ↥((natOrbitRep (Sum.inl (m' + 1))).1ᶜ) :=
        (natOrbitRep_inl_succ_compl_finite m').1
      exact False.elim (natOrbitRep_inl_zero_compl_infinite (Finite.of_equiv _ eC))
    · have hc := ncard_eq_of_equiv (natOrbitRep_inl_succ_compl_finite m').1
        (natOrbitRep_inl_succ_compl_finite m).1 eC
      rw [(natOrbitRep_inl_succ_compl_finite m').2, (natOrbitRep_inl_succ_compl_finite m).2] at hc
      exact congrArg Sum.inl hc
  · have : Finite (natOrbitRep (Sum.inr n)).1 := (natOrbitRep_inr_finite n).1
    exact False.elim (natOrbitRep_inl_infinite m' (Finite.of_equiv _ eB.symm))
  · have : Finite (natOrbitRep (Sum.inr n')).1 := (natOrbitRep_inr_finite n').1
    exact False.elim (natOrbitRep_inl_infinite m (Finite.of_equiv _ eB))
  · have hc := ncard_eq_of_equiv (natOrbitRep_inr_finite n').1 (natOrbitRep_inr_finite n).1 eB
    rw [(natOrbitRep_inr_finite n').2, (natOrbitRep_inr_finite n).2] at hc
    exact congrArg Sum.inr hc
private lemma natOrbitRep_injective : Function.Injective natOrbitRep := fun _ _ h ↦
  natOrbitRep_eq_of_equiv (setEqEquiv (congrArg Subtype.val h))
    (setEqEquiv (congrArg (fun x : ProperSubset ℕ ↦ x.1ᶜ) h))
private lemma isOrbitTransversal_natOrbitRep :
    IsOrbitTransversal (Equiv.Perm ℕ) (Set.range natOrbitRep) := by
  intro B
  have hex : ∃ s : ℕ ⊕ ℕ, ∃ σ : Equiv.Perm ℕ, (σ • ·) '' (natOrbitRep s).1 = B.1 := by
    by_cases hfin : B.1.Finite
    · let n := B.1.ncard
      have hcInf : B.1ᶜ.Infinite := fun hcf ↦
        Set.infinite_univ (by rw [← Set.union_compl_self B.1]; exact hfin.union hcf)
      have hrInf : ((natOrbitRep (Sum.inr n)).1ᶜ).Infinite := fun hrf ↦ Set.infinite_univ
        (by rw [← Set.union_compl_self (natOrbitRep (Sum.inr n)).1]
            exact (natOrbitRep_inr_finite n).1.union hrf)
      exact ⟨Sum.inr n, exists_perm_image_eq_iff.mpr
        ⟨finite_equiv_of_ncard_eq (natOrbitRep_inr_finite n).1 hfin (natOrbitRep_inr_finite n).2,
         ⟨(natInfiniteSetEquiv hrInf).trans (natInfiniteSetEquiv hcInf).symm⟩⟩⟩
    · by_cases hcfin : B.1ᶜ.Finite
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_of_gt ((Set.ncard_pos hcfin).2 (Set.nonempty_compl.2 B.2)))
        exact ⟨Sum.inl (m + 1), exists_perm_image_eq_iff.mpr
          ⟨⟨(natOrbitRepInlEquiv (m + 1)).trans (natInfiniteSetEquiv hfin).symm⟩,
           finite_equiv_of_ncard_eq (natOrbitRep_inl_succ_compl_finite m).1 hcfin
             ((natOrbitRep_inl_succ_compl_finite m).2.trans hm.symm)⟩⟩
      · exact ⟨Sum.inl 0, exists_perm_image_eq_iff.mpr
          ⟨⟨(natOrbitRepInlEquiv 0).trans (natInfiniteSetEquiv hfin).symm⟩,
           ⟨(natInfiniteSetEquiv natOrbitRep_inl_zero_compl_infinite).trans
             (natInfiniteSetEquiv hcfin).symm⟩⟩⟩
  obtain ⟨s, hσ⟩ := hex; refine ⟨⟨natOrbitRep s, s, rfl⟩, hσ, fun ⟨_, s', rfl⟩ hτ ↦ ?_⟩
  obtain ⟨⟨eB₁⟩, ⟨eC₁⟩⟩ := exists_perm_image_eq_iff.mp hτ
  obtain ⟨⟨eB₂⟩, ⟨eC₂⟩⟩ := exists_perm_image_eq_iff.mp hσ
  exact Subtype.ext (congrArg natOrbitRep
    (natOrbitRep_eq_of_equiv (eB₁.trans eB₂.symm) (eC₁.trans eC₂.symm)))

/-- Infinite divided power difference (`Section4.tex:139–141`). -/
noncomputable def deltaDividedPowerNatIso :
    delta (setDividedPowerFunctor.{0, u} ℕ) ≅
      ((Functor.const (Type u)).obj (ULift.{u} ℕ) ⨯ setDividedPowerFunctor.{0, u} ℕ) ⨿
        ∐ fun n : ℕ ↦ dividedPowerFunctor.{u} n := by
  let S := Set.range natOrbitRep; let DN := setDividedPowerFunctor.{0, u} ℕ
  let DF : ℕ → Type u ⥤ Type u := fun n ↦ dividedPowerFunctor.{u} n
  let eInr (n : ℕ) : (natOrbitRep (Sum.inr n)).1 ≃ Fin n :=
    { toFun := fun i ↦ ⟨i.1, i.2⟩, invFun := fun j ↦ ⟨j.1, j.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let H_inr : Type u ⥤ Type u := dividedPowerSeriesFunctor fun _ ↦ PUnit.{u + 1}
  let H := sumEndo (constProdEndo (ULift.{u} ℕ) DN) H_inr
  let β (X : Type u) : ℕ ⊕ ℕ → Type u := fun s ↦ (actionQuotientFunctor.{0, 0, u}
    (ProperSubsetStabilizer (Equiv.Perm ℕ) (natOrbitRep s)) (natOrbitRep s).1).obj X
  let eSum (X : Type u) : H.obj X ≃ (Σ m : ℕ, β X (Sum.inl m)) ⊕ Σ n : ℕ, β X (Sum.inr n) :=
    (((Equiv.ulift.prodCongr (Equiv.refl (DN.obj X))).trans
      (Equiv.sigmaEquivProd ℕ (DN.obj X)).symm).trans
        (Equiv.sigmaCongrRight fun m ↦ (actionQuotientEquivOfEquiv
          (permCongrMulEquiv (natOrbitRepInlEquiv m)).symm (natOrbitRepInlEquiv m).symm
          (permCongr_symm_smul (natOrbitRepInlEquiv m)) X).trans
          (permStabilizerActionQuotientEquiv (natOrbitRep (Sum.inl m)) X).symm)).sumCongr
      ((Equiv.sigmaCongrRight fun n ↦ (Equiv.punitProd ((DF n).obj X)).trans <|
        (actionQuotientEquivOfEquiv (permCongrMulEquiv (eInr n)).symm (eInr n).symm
          (permCongr_symm_smul (eInr n)) X).trans
          (permStabilizerActionQuotientEquiv (natOrbitRep (Sum.inr n)) X).symm))
  let eX (X : Type u) : H.obj X ≃ (delta DN).obj X :=
    ((eSum X).trans (Equiv.sumSigmaDistrib (β X)).symm).trans <|
      (Equiv.sigmaCongrLeft (β := fun B : S ↦ (actionQuotientFunctor.{0, 0, u}
          (ProperSubsetStabilizer (Equiv.Perm ℕ) B.1) B.1.1).obj X)
        (Equiv.ofInjective natOrbitRep natOrbitRep_injective)).trans
        (deltaActionQuotientTransversalEquiv.{0, 0, u} (Equiv.Perm ℕ) ℕ S
          isOrbitTransversal_natOrbitRep X)
  have isoH : H ≅ delta DN := NatIso.ofComponents (fun X ↦ (eX X).toIso) fun {_ _} f ↦ by
    ext x; rcases x with ⟨⟨m⟩, q⟩ | ⟨n, ⟨⟩, q⟩
    · refine Quotient.inductionOn' q fun ψ ↦ congrArg (Quotient.mk _)
        (sumMap_comp_shiftExtend f (natOrbitRep (Sum.inl m)).1 (ψ ∘ natOrbitRepInlEquiv m)).symm
    · refine Quotient.inductionOn' q fun ψ ↦ congrArg (Quotient.mk _)
        (sumMap_comp_shiftExtend f (natOrbitRep (Sum.inr n)).1 (ψ ∘ eInr n)).symm
  have isoInr : H_inr ≅ ∐ DF := sigmaIsoCoprod DF H_inr
    (fun X ↦ Equiv.sigmaCongrRight fun n ↦ (Equiv.punitProd ((DF n).obj X)).symm) fun _ _ _ ↦ rfl
  exact isoH.symm ≪≫ sumEndoIsoCoprod _ _ ≪≫ coprod.mapIso (constProdEndoIsoProd _ _) isoInr

/-- Universe-lifted version of $\Delta[X^{[\mathbb{N}]}]$ on `ULift.{u} ℕ`. -/
noncomputable def deltaDividedPowerULiftNatIso :
    delta (setDividedPowerFunctor.{u, u} (ULift.{u} ℕ)) ≅
      ((Functor.const (Type u)).obj (ULift.{u} ℕ) ⨯ setDividedPowerFunctor.{u, u} (ULift.{u} ℕ)) ⨿
        ∐ fun n : ULift.{u} ℕ ↦ setDividedPowerFunctor.{u, u} (ULift.{u} (Fin n.down)) := by
  let isoN : setDividedPowerFunctor.{u, u} (ULift.{u} ℕ) ≅ setDividedPowerFunctor.{0, u} ℕ :=
    NatIso.ofComponents (fun X ↦ (actionQuotientEquivOfEquiv
      (permCongrMulEquiv Equiv.ulift) Equiv.ulift (fun _ _ ↦ rfl) X).toIso)
      fun _ ↦ by ext q; refine Quotient.inductionOn' q fun _ ↦ rfl
  let DF : ℕ → Type u ⥤ Type u := fun n ↦ dividedPowerFunctor.{u} n
  let DU : ULift.{u} ℕ → Type u ⥤ Type u :=
    fun n ↦ setDividedPowerFunctor.{u, u} (ULift.{u} (Fin n.down))
  let H_inr : Type u ⥤ Type u := dividedPowerSeriesFunctor fun _ ↦ PUnit.{u + 1}
  have isoFin1 : H_inr ≅ ∐ DF := sigmaIsoCoprod DF H_inr
    (fun X ↦ Equiv.sigmaCongrRight fun n ↦ (Equiv.punitProd ((DF n).obj X)).symm) fun _ _ _ ↦ rfl
  have isoFin2 : H_inr ≅ ∐ DU := sigmaIsoCoprod DU H_inr
    (fun X ↦ (Equiv.sigmaCongrLeft Equiv.ulift).trans (Equiv.sigmaCongrRight fun n ↦
      (actionQuotientEquivOfEquiv (permCongrMulEquiv Equiv.ulift) Equiv.ulift
        (fun _ _ ↦ rfl) X).trans
        (Equiv.punitProd ((DF n).obj X)).symm)) fun _ ⟨_⟩ q ↦ Quotient.inductionOn' q fun _ ↦ rfl
  exact deltaMapIso isoN ≪≫ deltaDividedPowerNatIso ≪≫
    coprod.mapIso (prod.mapIso (Iso.refl _) isoN.symm) (isoFin1.symm ≪≫ isoFin2)

/-- Index type for the difference of `generalizedDividedPowerFunctor I G A`. -/
abbrev GeneralizedDividedPowerDiffIndex (I : Type u) (G : I → Type u) [∀ i, Group (G i)]
    (A : I → Type u) [∀ i, MulAction (G i) (A i)] : Type u :=
  Σ i : I, OrbitProperSubset (G i) (A i)

/-- Stabilizer group family for the difference of `generalizedDividedPowerFunctor I G A`. -/
noncomputable abbrev generalizedDividedPowerDiffGroup (I : Type u) (G : I → Type u)
    [∀ i, Group (G i)] (A : I → Type u) [∀ i, MulAction (G i) (A i)]
    (p : GeneralizedDividedPowerDiffIndex I G A) : Type u :=
  ProperSubsetStabilizer (G p.1) p.2.out

/-- Exponent set family for the difference of `generalizedDividedPowerFunctor I G A`. -/
noncomputable abbrev generalizedDividedPowerDiffSet (I : Type u) (G : I → Type u)
    [∀ i, Group (G i)] (A : I → Type u) [∀ i, MulAction (G i) (A i)]
    (p : GeneralizedDividedPowerDiffIndex I G A) : Type u :=
  p.2.out.1

/-- Natural isomorphism witnessing closure of `generalizedDividedPowerFunctor` under `delta`. -/
noncomputable def deltaGeneralizedDividedPowerFunctorIso (I : Type u) (G : I → Type u)
    [∀ i, Group (G i)] (A : I → Type u) [∀ i, MulAction (G i) (A i)] :
    delta (generalizedDividedPowerFunctor.{u, u, u, u} I G A) ≅
      generalizedDividedPowerFunctor.{u, u, u, u} (GeneralizedDividedPowerDiffIndex I G A)
        (generalizedDividedPowerDiffGroup I G A) (generalizedDividedPowerDiffSet I G A) :=
  let S (i : I) :=
    Set.range (Quotient.out : OrbitProperSubset (G i) (A i) → ProperSubset (A i))
  let F (i : I) (B : S i) :=
    actionQuotientFunctor.{u, u, u} (ProperSubsetStabilizer (G i) B.1) B.1.1
  deltaOfSigmaEquiv (fun i : I ↦ actionQuotientFunctor.{u, u, u} (G i) (A i))
    (generalizedDividedPowerFunctor.{u, u, u, u} I G A)
    (generalizedDividedPowerFunctor.{u, u, u, u} (GeneralizedDividedPowerDiffIndex I G A)
      (generalizedDividedPowerDiffGroup I G A) (generalizedDividedPowerDiffSet I G A))
    (fun _ ↦ Equiv.refl _) (fun _ _ _ ↦ rfl)
    (fun X ↦ (Equiv.sigmaAssoc _).trans (Equiv.sigmaCongrRight fun i ↦
      (Equiv.sigmaCongrLeft (β := fun B : S i ↦ (F i B).obj X)
        (Equiv.ofInjective Quotient.out Quotient.out_injective)).trans
        (deltaActionQuotientTransversalEquiv (G i) (A i) (S i)
          (isOrbitTransversal_range_out (G i) (A i)) X)))
    fun f ⟨⟨i, o⟩, q⟩ ↦ Quotient.inductionOn' q fun ψ ↦
      congrArg (Sigma.mk i) (Subtype.ext (congrArg (Quotient.mk _)
        (sumMap_comp_shiftExtend f o.out.1 ψ).symm))

/-- `\label{Cor-DivPowSeriesDiff}` (`Section4.tex:220–226`): generalized divided power series
are closed under `delta`. -/
theorem generalizedDividedPowerFunctor_delta_closed (I : Type u) (G : I → Type u)
    [∀ i, Group (G i)] (A : I → Type u) [∀ i, MulAction (G i) (A i)] :
    ∃ (I' : Type u) (G' : I' → Type u) (_ : ∀ i', Group (G' i'))
      (A' : I' → Type u) (_ : ∀ i', MulAction (G' i') (A' i')),
      Nonempty (delta (generalizedDividedPowerFunctor.{u, u, u, u} I G A) ≅
        generalizedDividedPowerFunctor.{u, u, u, u} I' G' A') :=
  ⟨GeneralizedDividedPowerDiffIndex I G A, generalizedDividedPowerDiffGroup I G A, inferInstance,
    generalizedDividedPowerDiffSet I G A, inferInstance,
    ⟨deltaGeneralizedDividedPowerFunctorIso I G A⟩⟩

private noncomputable def finSubsetCardEquiv {n k : ℕ} (B : ProperSubset (Fin n))
    (hk : (setFinToFinset B.1).card = k) : B.1 ≃ Fin k :=
  ({ toFun := fun a ↦ ⟨a.1, (mem_setFinToFinset B.1 a.1).mpr a.2⟩
     invFun := fun a ↦ ⟨a.1, (mem_setFinToFinset B.1 a.1).mp a.2⟩
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } : B.1 ≃ setFinToFinset B.1).trans
    ((setFinToFinset B.1).equivFinOfCardEq hk)
private def actionImageSubgroup (H : Type w) [Group H] {B : Type v} [MulAction H B]
    {k : ℕ} (eB : B ≃ Fin k) : Subgroup (Equiv.Perm (Fin k)) :=
  ({ toFun := fun h : H ↦ eB.symm.trans ((MulAction.toPerm h).trans eB),
     map_one' := Equiv.ext fun _ ↦ by simp
     map_mul' := fun _ _ ↦ Equiv.ext fun _ ↦ by simp [Equiv.Perm.mul_apply, mul_smul] } :
    H →* Equiv.Perm (Fin k)).range
private def actionQuotientEquivImageSubgroup (H : Type w) [Group H] {B : Type v} [MulAction H B]
    {k : ℕ} (eB : B ≃ Fin k) (X : Type u) :
    (actionQuotientFunctor.{w, v, u} H B).obj X ≃
      (actionQuotientFunctor.{0, 0, u} (actionImageSubgroup H eB) (Fin k)).obj X where
  toFun := Quotient.lift (fun ψ ↦ Quotient.mk _ (fun i ↦ ψ (eB.symm i))) fun ψ₁ ψ₂ h ↦ by
    obtain ⟨g, hg⟩ := (powerOrbitSetoid_iff' ψ₁ ψ₂).1 h
    refine Quotient.sound ((powerOrbitSetoid_iff' _ _).2 ⟨⟨_, g, rfl⟩, funext fun i ↦ ?_⟩)
    change ψ₁ (eB.symm (eB (g • eB.symm i))) = ψ₂ (eB.symm i)
    rw [eB.symm_apply_apply]; exact congrFun hg (eB.symm i)
  invFun := Quotient.lift (fun φ ↦ Quotient.mk _ (fun b ↦ φ (eB b))) fun φ₁ φ₂ h ↦ by
    obtain ⟨⟨_, g, rfl⟩, hg⟩ := (powerOrbitSetoid_iff' φ₁ φ₂).1 h
    refine Quotient.sound ((powerOrbitSetoid_iff' _ _).2 ⟨g, funext fun b ↦ ?_⟩)
    have hb := congrFun hg (eB b)
    change φ₁ (eB (g • eB.symm (eB b))) = φ₂ (eB b) at hb; rwa [eB.symm_apply_apply] at hb
  left_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (funext fun _ ↦ by simp)
  right_inv := Quotient.ind fun _ ↦ congrArg (Quotient.mk _) (funext fun _ ↦ by simp)

/-- Index family for the difference of `extendedDividedPowerFunctor I G`. -/
def ExtendedDividedPowerDiffIndex (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) (k : ℕ) : Type u :=
  Σ n : ℕ, PLift (k + 1 ≤ n) × Σ i : I n,
    ULift.{u} { o : OrbitProperSubset (G n i) (Fin n) // (setFinToFinset o.out.1).card = k }

/-- Subgroup family for the difference of `extendedDividedPowerFunctor I G`. -/
noncomputable def extendedDividedPowerDiffGroup (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) (k : ℕ)
    (p : ExtendedDividedPowerDiffIndex I G k) : Subgroup (Equiv.Perm (Fin k)) :=
  actionImageSubgroup (ProperSubsetStabilizer (G p.1 p.2.2.1)
    p.2.2.2.down.1.out) (finSubsetCardEquiv p.2.2.2.down.1.out p.2.2.2.down.2)

/-- Natural isomorphism witnessing closure of `extendedDividedPowerFunctor` under `delta`. -/
noncomputable def deltaExtendedDividedPowerFunctorIso (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) :
    delta (extendedDividedPowerFunctor I G) ≅
      extendedDividedPowerFunctor (ExtendedDividedPowerDiffIndex I G)
        (extendedDividedPowerDiffGroup I G) := by
  let S (n : ℕ) (i : I n) :=
    Set.range (Quotient.out : OrbitProperSubset (G n i) (Fin n) → ProperSubset (Fin n))
  let swap (X : Type u) :
      (extendedDividedPowerFunctor (ExtendedDividedPowerDiffIndex I G)
        (extendedDividedPowerDiffGroup I G)).obj X ≃
      Σ p : (Σ n : ℕ, I n), Σ o : OrbitProperSubset (G p.1 p.2) (Fin p.1),
        (actionQuotientFunctor.{0, 0, u}
          (ProperSubsetStabilizer (G p.1 p.2) o.out) o.out.1).obj X :=
    { toFun := fun ⟨_, ⟨n, ⟨_⟩, i, ⟨⟨o, hk⟩⟩⟩, q⟩ ↦ ⟨⟨n, i⟩, o,
        (actionQuotientEquivImageSubgroup (ProperSubsetStabilizer (G n i) o.out)
          (finSubsetCardEquiv o.out hk) X).symm q⟩
      invFun := fun ⟨⟨n, i⟩, o, q'⟩ ↦ ⟨(setFinToFinset o.out.1).card,
        ⟨n, ⟨setFinToFinset_card_lt o.out⟩, i, ULift.up ⟨o, rfl⟩⟩,
        actionQuotientEquivImageSubgroup (ProperSubsetStabilizer (G n i) o.out)
          (finSubsetCardEquiv o.out rfl) X q'⟩
      left_inv := fun ⟨_, ⟨_, ⟨_⟩, _, ⟨⟨_, hk⟩⟩⟩, q⟩ ↦ by
        subst hk; exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
          ((actionQuotientEquivImageSubgroup _ _ X).apply_symm_apply q))))
      right_inv := fun ⟨⟨_, _⟩, _, q'⟩ ↦ Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq
        ((actionQuotientEquivImageSubgroup _ _ X).symm_apply_apply q')))) }
  exact deltaOfSigmaEquiv
    (fun p : Σ n : ℕ, I n ↦ actionQuotientFunctor.{0, 0, u} (G p.1 p.2) (Fin p.1))
    (extendedDividedPowerFunctor I G)
    (extendedDividedPowerFunctor (ExtendedDividedPowerDiffIndex I G)
      (extendedDividedPowerDiffGroup I G))
    (fun _ ↦ { toFun := fun ⟨⟨n, i⟩, q⟩ ↦ ⟨n, i, q⟩, invFun := fun ⟨n, i, q⟩ ↦ ⟨⟨n, i⟩, q⟩,
               left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl })
    (fun _ ⟨_, _⟩ _ ↦ rfl)
    (fun X ↦ (swap X).trans (Equiv.sigmaCongrRight fun p ↦
      (Equiv.sigmaCongrLeft (β := fun B : S p.1 p.2 ↦ (actionQuotientFunctor.{0, 0, u}
          (ProperSubsetStabilizer (G p.1 p.2) B.1) B.1.1).obj X)
        (Equiv.ofInjective Quotient.out Quotient.out_injective)).trans
        (deltaActionQuotientTransversalEquiv.{0, 0, u} (G p.1 p.2) (Fin p.1) (S p.1 p.2)
          (isOrbitTransversal_range_out (G p.1 p.2) (Fin p.1)) X)))
    fun f ⟨_, ⟨n, ⟨_⟩, i, ⟨⟨o, hk⟩⟩⟩, q⟩ ↦ Quotient.inductionOn' q fun ψ ↦
      congrArg (Sigma.mk (⟨n, i⟩ : Σ n : ℕ, I n)) (Subtype.ext (congrArg (Quotient.mk _)
        (sumMap_comp_shiftExtend f o.out.1 (ψ ∘ finSubsetCardEquiv o.out hk)).symm))

/-- Extended divided power series functors are closed under `delta`. -/
theorem extendedDividedPowerFunctor_delta_closed (I : ℕ → Type u)
    (G : ∀ n, I n → Subgroup (Equiv.Perm (Fin n))) :
    ∃ (I' : ℕ → Type u) (G' : ∀ k, I' k → Subgroup (Equiv.Perm (Fin k))),
      Nonempty (delta (extendedDividedPowerFunctor I G) ≅ extendedDividedPowerFunctor I' G') :=
  ⟨ExtendedDividedPowerDiffIndex I G, extendedDividedPowerDiffGroup I G,
    ⟨deltaExtendedDividedPowerFunctorIso I G⟩⟩
end ActionQuotientAndDividedPowers
end Papers.arxiv_2407_21129
