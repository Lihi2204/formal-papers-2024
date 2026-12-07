module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Ali Farjami, Krishna
   Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang, "Obligations and
   permissions, algebraically", arXiv:2403.03148 (v2), https://arxiv.org/abs/2403.03148. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.MatrixLogic.Consequence
public import PaperLib.ModelTheory.UniversalAlgebra.Variety

/-!
# Selfextensional Logics, Generalized Models, and Logics with Disjunction

This module formalizes Section 2.1 of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v2`), working over canonical term algebras `L.Term P`, consequence relations
`MatrixLogic.SetFmlaRelation L P`, congruences `FirstOrder.Language.Congruence`, and equational
varieties `FirstOrder.Language.classHSP` from `PaperLib`.

## Main declarations

- `Papers.arxiv_2403_03148.IsConsequenceRelation`,
  `Papers.arxiv_2403_03148.LogicEquiv`,
  `Papers.arxiv_2403_03148.IsSelfextensional`,
  `Papers.arxiv_2403_03148.LindenbaumTarskiAlgebra`: Tarskian consequence relations without
  a finitariness restriction, selfextensionality, and Lindenbaum–Tarski quotient algebras.
- `Papers.arxiv_2403_03148.IsClosureSystem`, `Papers.arxiv_2403_03148.IsLFilter`,
  `Papers.arxiv_2403_03148.IsGModel`, `Papers.arxiv_2403_03148.gModelRel`,
  `Papers.arxiv_2403_03148.fregeRel`, `Papers.arxiv_2403_03148.algClass`,
  `Papers.arxiv_2403_03148.intrinsicVariety`,
  `Papers.arxiv_2403_03148.algClass_subset_intrinsicVariety`: generalized models, Frege
  relations, Font–Jansana reduction along strict surjective homomorphisms, and `Alg(L) ⊆ K_L`.
- `Papers.arxiv_2403_03148.HasConjProp`, `Papers.arxiv_2403_03148.HasDisjProp`,
  `Papers.arxiv_2403_03148.HasStrongDisjProp`, `Papers.arxiv_2403_03148.HasWeakNeg`,
  `Papers.arxiv_2403_03148.HasCoImpProp`, `Papers.arxiv_2403_03148.lemma2_1_1`,
  `Papers.arxiv_2403_03148.lemma2_1_2`, `Papers.arxiv_2403_03148.lemma2_1_3`: metalogical
  connective properties and Lemma 2.1.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v2`), Section 2.1
  (`ssec:selfextensional`): consequence relations, selfextensionality, generalized models, Frege
  relations, `Alg(L) ⊆ K_L`, connective properties, and Lemma 2.1 (`lemma:antitonicity of neg`).

## Formalization Notes

None (see `DisjunctiveLogics.lean` and `README.md#formalization-notes` regarding `IsFullGModel`
vs. `IsFontJansanaFullGModel` in Corollary A.12).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2403_03148

open FirstOrder FirstOrder.Language MatrixLogic
open CategoryTheory (Bundled)

/-! ### Consequence Relations, Selfextensionality, and Lindenbaum–Tarski Algebras -/

section ConsequenceRelations

variable {L : Language.{u, v}} {P : Type w}

/-- A structural Tarskian consequence relation `(Fm, ⊢)` satisfying reflexivity (a), monotonicity
(b), cut/transitivity (c), and substitution invariance (d), without imposing finitariness. -/
class IsConsequenceRelation (R : SetFmlaRelation L P) : Prop where
  /-- (a) Reflexivity: `φ ∈ Γ → Γ ⊢ φ`. -/
  refl : ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, φ ∈ Γ → R Γ φ
  /-- (b) Monotonicity: `Γ ⊢ φ → Γ ⊆ Δ → Δ ⊢ φ`. -/
  mono : ∀ ⦃Γ Δ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, R Γ φ → Γ ⊆ Δ → R Δ φ
  /-- (c) Transitivity / Cut: if `Δ ⊢ φ` and `Γ ⊢ ψ` for all `ψ ∈ Δ`, then `Γ ⊢ φ`. -/
  trans : ∀ ⦃Γ Δ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄, R Δ φ → (∀ ψ ∈ Δ, R Γ ψ) → R Γ φ
  /-- (d) Structurality: `Γ ⊢ φ → σ[Γ] ⊢ σ(φ)`. -/
  subst_invariance : ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄ (σ : P → L.Term P),
    R Γ φ → R ((fun ψ ↦ ψ.subst σ) '' Γ) (φ.subst σ)

/-- Every finitary `MatrixLogic.IsSetFmlaLogic` is an `IsConsequenceRelation`. -/
instance (priority := 100) isConsequenceRelation_of_isSetFmlaLogic
    (R : SetFmlaRelation L P) [IsSetFmlaLogic R] : IsConsequenceRelation R where
  refl := IsSetFmlaLogic.refl
  mono := IsSetFmlaLogic.mono
  trans := IsSetFmlaLogic.trans
  subst_invariance := IsSetFmlaLogic.subst_invariance

/-- Consequence closure operator `Cn(Γ) := {ψ | Γ ⊢ ψ}`. -/
def cn (R : SetFmlaRelation L P) (Γ : Set (L.Term P)) : Set (L.Term P) :=
  {ψ | R Γ ψ}

/-- Definitional characterization of `cn`. -/
@[simp, grind =]
theorem mem_cn_iff (R : SetFmlaRelation L P) (Γ : Set (L.Term P)) (ψ : L.Term P) :
    ψ ∈ cn R Γ ↔ R Γ ψ := Iff.rfl

/-- `Γ ⊆ Cn(Γ)` in any consequence relation. -/
theorem subset_cn (R : SetFmlaRelation L P) [IsConsequenceRelation R] (Γ : Set (L.Term P)) :
    Γ ⊆ cn R Γ := fun _ h ↦ IsConsequenceRelation.refl (R := R) h

/-- Monotonicity of `Cn`. -/
theorem cn_mono (R : SetFmlaRelation L P) [IsConsequenceRelation R] {Γ Δ : Set (L.Term P)}
    (h : Γ ⊆ Δ) : cn R Γ ⊆ cn R Δ := fun _ hφ ↦ IsConsequenceRelation.mono (R := R) hφ h

/-- Cut characterization `Δ ⊆ Cn(Γ) → Cn(Δ) ⊆ Cn(Γ)`. -/
theorem cn_subset_of_subset_cn (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    {Γ Δ : Set (L.Term P)} (h : Δ ⊆ cn R Γ) : cn R Δ ⊆ cn R Γ :=
  fun _ hφ ↦ IsConsequenceRelation.trans (R := R) hφ h

/-- Single-premise inclusion `Cn(φ) ⊆ Cn(ψ) ↔ ψ ⊢ φ`. -/
theorem cn_singleton_subset_iff (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    (φ ψ : L.Term P) : cn R {φ} ⊆ cn R {ψ} ↔ R {ψ} φ :=
  ⟨fun h ↦ h (IsConsequenceRelation.refl (R := R) (Set.mem_singleton φ)),
   fun h ↦ cn_subset_of_subset_cn R fun _ hx ↦ by
     rcases Set.mem_singleton_iff.mp hx with rfl; exact h⟩

/-- Structurality on singletons: `φ ⊢ ψ → σ(φ) ⊢ σ(ψ)`. -/
theorem deriv_subst (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    {φ ψ : L.Term P} (σ : P → L.Term P) (h : R {φ} ψ) : R {φ.subst σ} (ψ.subst σ) := by
  simpa only [Set.image_singleton] using IsConsequenceRelation.subst_invariance σ h

/-- Cut on singletons: `φ ⊢ ψ → ψ ⊢ χ → φ ⊢ χ`. -/
theorem deriv_trans_singleton (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    {φ ψ χ : L.Term P} (h1 : R {φ} ψ) (h2 : R {ψ} χ) : R {φ} χ :=
  IsConsequenceRelation.trans h2 fun _ h ↦ by
    rcases Set.mem_singleton_iff.mp h with rfl; exact h1

/-- Interderivability relation `φ ≡ ψ` iff `φ ⊢ ψ` and `ψ ⊢ φ`. -/
def LogicEquiv (R : SetFmlaRelation L P) (φ ψ : L.Term P) : Prop :=
  R {φ} ψ ∧ R {ψ} φ

/-- Definitional unfolding of `LogicEquiv`. -/
theorem logicEquiv_iff (R : SetFmlaRelation L P) (φ ψ : L.Term P) :
    LogicEquiv R φ ψ ↔ R {φ} ψ ∧ R {ψ} φ := Iff.rfl

/-- `LogicEquiv R` is an equivalence relation on `L.Term P`. -/
theorem logicEquiv_equivalence (R : SetFmlaRelation L P) [IsConsequenceRelation R] :
    Equivalence (LogicEquiv R) where
  refl _ := ⟨IsConsequenceRelation.refl (Set.mem_singleton _),
    IsConsequenceRelation.refl (Set.mem_singleton _)⟩
  symm h := ⟨h.2, h.1⟩
  trans h1 h2 :=
    ⟨deriv_trans_singleton R h1.1 h2.1, deriv_trans_singleton R h2.2 h1.2⟩

/-- `LogicEquiv R` is invariant under substitution. -/
theorem logicEquiv_subst (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    {φ ψ : L.Term P} (σ : P → L.Term P) (h : LogicEquiv R φ ψ) :
    LogicEquiv R (φ.subst σ) (ψ.subst σ) :=
  ⟨deriv_subst R σ h.1, deriv_subst R σ h.2⟩

/-- A relation `R` is selfextensional when `LogicEquiv R` is a congruence of `L.Term P`. -/
def IsSelfextensional (R : SetFmlaRelation L P) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) {x y : Fin n → L.Term P},
    (∀ i, LogicEquiv R (x i) (y i)) → LogicEquiv R (Term.func f x) (Term.func f y)

/-- Arbitrary terms preserve `LogicEquiv R` when replacing variables in a selfextensional logic. -/
theorem logicEquiv_subst_congr (R : SetFmlaRelation L P)
    (hself : IsSelfextensional R) (δ : L.Term P) {σ₁ σ₂ : P → L.Term P}
    (h : ∀ p, LogicEquiv R (σ₁ p) (σ₂ p)) : LogicEquiv R (δ.subst σ₁) (δ.subst σ₂) := by
  induction δ with
  | var p => exact h p
  | func f ts ih => exact hself f ih

/-- Congruence induced by `LogicEquiv R` on `L.Term P` for a selfextensional logic `R`. -/
def ltCongruence (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    (hself : IsSelfextensional R) : L.Congruence (L.Term P) where
  r := LogicEquiv R
  iseqv := logicEquiv_equivalence R
  fun_equiv' f _ _ h := hself f h

/-- Lindenbaum–Tarski algebra `Fm = (L.Term P / ≡)` of a selfextensional logic `R`. -/
abbrev LindenbaumTarskiAlgebra (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    (hself : IsSelfextensional R) : Type (max u w) :=
  (ltCongruence R hself).Quotient

/-- Quotient map `L.Term P → LindenbaumTarskiAlgebra R hself`. -/
def ltMk (R : SetFmlaRelation L P) [IsConsequenceRelation R] (hself : IsSelfextensional R)
    (φ : L.Term P) : LindenbaumTarskiAlgebra R hself :=
  (ltCongruence R hself).quotMk φ

/-- Order relation `[φ] ≤ [ψ] ↔ φ ⊢ ψ` on `LindenbaumTarskiAlgebra R hself`. -/
def ltLe (R : SetFmlaRelation L P) [IsConsequenceRelation R] (hself : IsSelfextensional R) :
    LindenbaumTarskiAlgebra R hself → LindenbaumTarskiAlgebra R hself → Prop :=
  Quotient.lift₂ (fun φ ψ ↦ R {φ} ψ) fun _ _ _ _ hφ hψ ↦ propext ⟨
    fun h ↦ deriv_trans_singleton R hφ.2 (deriv_trans_singleton R h hψ.1),
    fun h ↦ deriv_trans_singleton R hφ.1 (deriv_trans_singleton R h hψ.2)⟩

/-- Partial order on `LindenbaumTarskiAlgebra R hself` induced by `⊢`. -/
@[instance_reducible]
def ltPartialOrder (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    (hself : IsSelfextensional R) : PartialOrder (LindenbaumTarskiAlgebra R hself) where
  le := ltLe R hself
  le_refl x := by
    induction x using Quotient.ind with
    | _ φ => exact IsConsequenceRelation.refl (Set.mem_singleton φ)
  le_trans x y z hxy hyz := by
    induction x using Quotient.ind with | _ φ =>
    induction y using Quotient.ind with | _ ψ =>
    induction z using Quotient.ind with | _ χ =>
    exact deriv_trans_singleton R hxy hyz
  le_antisymm x y hxy hyx := by
    induction x using Quotient.ind with | _ φ =>
    induction y using Quotient.ind with | _ ψ =>
    exact Quotient.sound ⟨hxy, hyx⟩

/-- On `LindenbaumTarskiAlgebra`, `ltLe` on representatives reduces to singleton entailment. -/
@[simp]
theorem ltLe_mk_iff (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    (hself : IsSelfextensional R) (φ ψ : L.Term P) :
    ltLe R hself (ltMk R hself φ) (ltMk R hself ψ) ↔ R {φ} ψ := Iff.rfl

/-- Canonical quotient evaluation homomorphism sends `φ` to `[φ]`. -/
@[simp]
theorem ltMk_realize_var (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    (hself : IsSelfextensional R) (φ : L.Term P) :
    φ.realize (fun p ↦ ltMk R hself (Term.var p)) = ltMk R hself φ := by
  have hhom : (fun p ↦ ltMk R hself (Term.var p)) =
      ⇑(ltCongruence R hself).quotMk ∘ Term.var := rfl
  rw [hhom, HomClass.realize_term (ltCongruence R hself).quotMk, Term.realize_var_id]
  rfl

end ConsequenceRelations

/-! ### `L`-Filters, Generalized Models, Frege Relations, and Varieties -/

section ModelsAndVarieties

variable {L : Language.{u, v}} {P : Type w}

/-- A collection `G : Set (Set A)` is a closure system over `A` if it is closed under arbitrary
intersections (including `Set.univ`). -/
def IsClosureSystem {A : Type*} (G : Set (Set A)) : Prop :=
  ∀ S ⊆ G, ⋂₀ S ∈ G

/-- Every closure system contains `Set.univ`. -/
theorem IsClosureSystem.univ_mem {A : Type*} {G : Set (Set A)} (hG : IsClosureSystem G) :
    Set.univ ∈ G := by
  simpa only [Set.sInter_empty] using hG ∅ (Set.empty_subset G)

/-- A subset `F ⊆ A` is an `R`-filter of an `L`-algebra `A` when `F` is closed under all
`L`-homomorphic evaluations of valid deductions `Γ ⊢ φ`. -/
def IsLFilter (R : SetFmlaRelation L P) (A : Type*) [L.Structure A] (F : Set A) : Prop :=
  ∀ ⦃Γ : Set (L.Term P)⦄ ⦃φ : L.Term P⦄ (h : L.Term P →[L] A),
    R Γ φ → h '' Γ ⊆ F → h φ ∈ F

/-- The collection `Fi_L(A)` of all `L`-filters of `A`. -/
def lFilters (R : SetFmlaRelation L P) (A : Type*) [L.Structure A] : Set (Set A) :=
  {F | IsLFilter R A F}

/-- `lFilters R A` is a closure system over `A`. -/
theorem isClosureSystem_lFilters (R : SetFmlaRelation L P) (A : Type*) [L.Structure A] :
    IsClosureSystem (lFilters R A) := by
  intro S hS Γ φ h hΓ hsub F hFS
  exact hS hFS h hΓ fun _ ⟨γ, hγ, heq⟩ ↦ heq ▸ hsub ⟨γ, hγ, rfl⟩ F hFS

/-- A generalized model (g-model) of `R` on `A` is a closure system `G ⊆ Fi_L(A)`. -/
def IsGModel (R : SetFmlaRelation L P) (A : Type*) [L.Structure A] (G : Set (Set A)) : Prop :=
  IsClosureSystem G ∧ G ⊆ lFilters R A

/-- Consequence relation `⊨_G` induced by a family `G : Set (Set A)` of truth sets. -/
def gModelRel {L : Language.{u, v}} {P : Type w} (A : Type*) [L.Structure A]
    (G : Set (Set A)) : SetFmlaRelation L P :=
  fun Γ φ ↦ ∀ (h : L.Term P →[L] A), ∀ F ∈ G, h '' Γ ⊆ F → h φ ∈ F

/-- For any `R`-filter family, `⊢ ⊆ ⊨_{Fi_L(A)}`. -/
theorem le_gModelRel_lFilters (R : SetFmlaRelation L P) (A : Type*) [L.Structure A]
    {Γ : Set (L.Term P)} {φ : L.Term P} (h : R Γ φ) :
    gModelRel A (lFilters R A) Γ φ :=
  fun _ _ hF hsub ↦ hF _ h hsub

/-- Monotonicity of `gModelRel` in reverse filter inclusion (`G ⊆ Fi_L(A)` implies
`⊨_{Fi_L(A)} ⊆ ⊨_G`). -/
theorem gModelRel_anti (A : Type*) [L.Structure A] {G₁ G₂ : Set (Set A)}
    (hG : G₁ ⊆ G₂) {Γ : Set (L.Term P)} {φ : L.Term P}
    (h : gModelRel A G₂ Γ φ) : gModelRel A G₁ Γ φ :=
  fun k F hF hsub ↦ h k F (hG hF) hsub

/-- A g-model `(A, G)` is full (in §2.1's literal sense) when `⊢ = ⊨_G`. -/
def IsFullGModel (R : SetFmlaRelation L P) (A : Type*) [L.Structure A]
    (G : Set (Set A)) : Prop :=
  IsGModel R A G ∧ gModelRel A G = R

/-- The Frege relation `≡_G` of a family `G ⊆ Set A`: `a ≡_G b` iff `∀ F ∈ G, a ∈ F ↔ b ∈ F`. -/
def fregeRel {A : Type*} (G : Set (Set A)) (a b : A) : Prop :=
  ∀ F ∈ G, a ∈ F ↔ b ∈ F

/-- `fregeRel G` is always an equivalence relation. -/
theorem fregeRel_equivalence {A : Type*} (G : Set (Set A)) : Equivalence (fregeRel G) where
  refl _ _ _ := Iff.rfl
  symm h F hF := (h F hF).symm
  trans h1 h2 F hF := (h1 F hF).trans (h2 F hF)

/-- `G₁ ⊆ G₂` implies `≡_{G₂} ⊆ ≡_{G₁}`. -/
theorem fregeRel_anti {A : Type*} {G₁ G₂ : Set (Set A)} (hG : G₁ ⊆ G₂) {a b : A}
    (h : fregeRel G₂ a b) : fregeRel G₁ a b :=
  fun F hF ↦ h F (hG hF)

/-- Predicate stating that a relation `r` on `A` is an `L`-congruence. -/
def IsCongruenceRel (L : Language.{u, v}) {A : Type*} [L.Structure A]
    (r : A → A → Prop) : Prop :=
  Equivalence r ∧ ∀ {n : ℕ} (f : L.Functions n) {x y : Fin n → A},
    (∀ i, r (x i) (y i)) → r (Structure.funMap f x) (Structure.funMap f y)

/-- Font–Jansana Proposition 2.40: along a surjective strict homomorphism `f : (A, G_A) → (B, G_B)`
between g-matrices (meaning `G_A = {f ⁻¹' F | F ∈ G_B}`), the Frege relation `≡_{G_A}` is an
`L`-congruence on `A` iff `≡_{G_B}` is an `L`-congruence on `B`. -/
theorem strictSurjHom_fregeRel_congr_iff {A B : Type*} [L.Structure A] [L.Structure B]
    (f : A →[L] B) (hf : Function.Surjective f) (GA : Set (Set A)) (GB : Set (Set B))
    (hstrict : GA = (fun F ↦ f ⁻¹' F) '' GB) :
    IsCongruenceRel L (fregeRel GA) ↔ IsCongruenceRel L (fregeRel GB) := by
  have hrel : ∀ a₁ a₂ : A, fregeRel GA a₁ a₂ ↔ fregeRel GB (f a₁) (f a₂) := by
    intro a₁ a₂
    simp only [fregeRel, hstrict, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Set.mem_preimage]
  refine ⟨fun ⟨_, hconA⟩ ↦ ⟨fregeRel_equivalence GB, ?_⟩,
    fun ⟨_, hconB⟩ ↦ ⟨fregeRel_equivalence GA, ?_⟩⟩
  · intro n g x y hxy
    choose x₀ hx₀ using fun i ↦ hf (x i)
    choose y₀ hy₀ using fun i ↦ hf (y i)
    have hx' : x = f ∘ x₀ := funext fun i ↦ (hx₀ i).symm
    have hy' : y = f ∘ y₀ := funext fun i ↦ (hy₀ i).symm
    rw [hx', hy', ← f.map_fun g x₀, ← f.map_fun g y₀, ← hrel]
    exact hconA g fun i ↦ (hrel _ _).mpr (by simpa only [hx₀, hy₀] using hxy i)
  · intro n g x y hxy
    rw [hrel, f.map_fun g x, f.map_fun g y]
    exact hconB g fun i ↦ (hrel _ _).mp (hxy i)

/-- Context-equivalence relation generating the Tarski congruence `Ω̃(A, G)`. -/
def tarskiContextRel (L : Language.{u, v}) {A : Type*} [L.Structure A]
    (G : Set (Set A)) (a b : A) : Prop :=
  ∀ (t : L.Term (Option ℕ)) (c : ℕ → A),
    fregeRel G (t.realize (fun o ↦ Option.elim o a c)) (t.realize (fun o ↦ Option.elim o b c))

/-- `tarskiContextRel` is an equivalence relation. -/
theorem tarskiContextRel_equivalence (L : Language.{u, v}) {A : Type*} [L.Structure A]
    (G : Set (Set A)) : Equivalence (tarskiContextRel L G) where
  refl _ _ _ := (fregeRel_equivalence G).refl _
  symm h t c := (fregeRel_equivalence G).symm (h t c)
  trans h1 h2 t c := (fregeRel_equivalence G).trans (h1 t c) (h2 t c)

/-- `tarskiContextRel` respects all `L`-function symbols. -/
theorem tarskiContextRel_fun_equiv (L : Language.{u, v}) {A : Type*} [L.Structure A]
    (G : Set (Set A)) {n : ℕ} (f : L.Functions n) {x y : Fin n → A}
    (h : ∀ i, tarskiContextRel L G (x i) (y i)) :
    tarskiContextRel L G (Structure.funMap f x) (Structure.funMap f y) := by
  intro t c
  let z : ℕ → Fin n → A := fun k i ↦ if i.1 < k then y i else x i
  have hstep : ∀ k (hk : k ≤ n),
      fregeRel G (t.realize (fun o ↦ Option.elim o (Structure.funMap f x) c))
        (t.realize (fun o ↦ Option.elim o (Structure.funMap f (z k)) c)) := by
    intro k hk
    induction k with
    | zero =>
      have hz0 : z 0 = x :=
        funext fun i ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.not_lt_zero _)
      rw [hz0]
      exact (fregeRel_equivalence G).refl _
    | succ m ih =>
      have hmn : m < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨m, hmn⟩
      let argTerm : Fin n → L.Term (Option ℕ) := fun i ↦
        if i.1 = m then Term.var none else Term.var (some i.1)
      let t' : L.Term (Option ℕ) := t.subst (fun o ↦ Option.elim o (Term.func f argTerm)
        (fun j ↦ Term.var (some (n + j))))
      let c' : ℕ → A := fun j ↦ if hj : j < n then z m ⟨j, hj⟩ else c (j - n)
      have hreal : ∀ a : A, t'.realize (fun o ↦ Option.elim o a c') =
          t.realize (fun o ↦ Option.elim o (Structure.funMap f
            (fun i ↦ if i.1 = m then a else z m i)) c) := by
        intro a
        rw [Term.realize_subst]
        congr 1; ext opt
        cases opt with
        | none =>
          simp only [Option.elim_none, Term.realize_func]
          congr 1; ext i
          dsimp only [argTerm]
          by_cases heq : i.1 = m
          · simp [heq]
          · simp [heq, c', i.2]
        | some j =>
          simp only [Option.elim_some, Term.realize_var, c',
            dite_eq_right_iff.mpr fun hj ↦ absurd hj (Nat.not_lt.mpr (Nat.le_add_right n j)),
            Nat.add_sub_cancel_left]
      have hx_eq : (fun i : Fin n ↦ if i.1 = m then x idx else z m i) = z m := by
        ext i; dsimp only [z]
        by_cases hm : i.1 = m
        · have hi : idx = i := Fin.ext hm.symm
          simp [hm, hi]
        · simp [hm]
      have hy_eq : (fun i : Fin n ↦ if i.1 = m then y idx else z m i) = z (m + 1) := by
        ext i; dsimp only [z]
        by_cases hm : i.1 = m
        · have hi : idx = i := Fin.ext hm.symm
          simp [hm, hi]
        · have hiff : i.1 < m ↔ i.1 < m + 1 := by omega
          simp [hm, hiff]
      have hmid := h idx t' c'
      rw [hreal (x idx), hreal (y idx), hx_eq, hy_eq] at hmid
      exact (fregeRel_equivalence G).trans (ih (Nat.le_of_lt hmn)) hmid
  have hzn : z n = y := funext fun i ↦ ite_eq_left_iff.mpr fun hlt ↦ absurd i.2 hlt
  simpa only [hzn] using hstep n (le_refl n)

/-- The Tarski congruence `Ω̃(A, G)` is the largest `L`-congruence contained in `≡_G`. -/
def tarskiCongruence (L : Language.{u, v}) {A : Type*} [L.Structure A] (G : Set (Set A)) :
    L.Congruence A :=
  { r := tarskiContextRel L G
    iseqv := tarskiContextRel_equivalence L G
    fun_equiv' := fun f _ _ h ↦ tarskiContextRel_fun_equiv L G f h }

/-- Every pair related by `tarskiCongruence L G` belongs to `fregeRel G`. -/
theorem tarskiCongruence_le_fregeRel (L : Language.{u, v}) {A : Type*} [L.Structure A]
    (G : Set (Set A)) {a b : A} (h : tarskiCongruence L G a b) : fregeRel G a b :=
  h (Term.var none) (fun _ ↦ a)

/-- Universal property of `tarskiCongruence`: any congruence `θ ≤ ≡_G` satisfies `θ ≤ Ω̃(G)`. -/
theorem le_tarskiCongruence_of_le_fregeRel (L : Language.{u, v}) {A : Type*} [L.Structure A]
    (G : Set (Set A)) {θ : L.Congruence A} (hθ : ∀ a b, θ a b → fregeRel G a b) :
    θ ≤ tarskiCongruence L G := by
  intro a b hab t c
  refine hθ _ _ ?_
  induction t with
  | var opt =>
    cases opt with
    | none => exact hab
    | some j => exact θ.refl (c j)
  | func f ts ih => exact θ.fun_equiv f ih

/-- Every `F ∈ G` is saturated under `tarskiCongruence L G`. -/
theorem tarskiCongruence_saturated {A : Type*} [L.Structure A] {G : Set (Set A)}
    {F : Set A} (hF : F ∈ G) {a b : A} (hab : tarskiCongruence L G a b) : a ∈ F ↔ b ∈ F :=
  tarskiCongruence_le_fregeRel L G hab F hF

/-- A g-model `(A, G)` is Font–Jansana full when `⊨_G = ⊢` and its reduction modulo `Ω̃(G)`
has filter family equal to `Fi_L(A / Ω̃(G))`. -/
def IsFontJansanaFullGModel (R : SetFmlaRelation L P) (A : Type*) [L.Structure A]
    (G : Set (Set A)) : Prop :=
  IsFullGModel R A G ∧
    (fun F ↦ (tarskiCongruence L G).quotMk ⁻¹' F) ''
      lFilters R (tarskiCongruence L G).Quotient = G

/-- A logic `R` is fully selfextensional (in §2.1's literal definition) if `≡_G` is an
`L`-congruence on every full g-model `(A, G)`. -/
def IsFullySelfextensional (R : SetFmlaRelation L P) : Prop :=
  ∀ {A : Type (max u w)} [L.Structure A] (G : Set (Set A)),
    IsFullGModel R A G → IsCongruenceRel L (fregeRel G)

/-- The canonical algebraic counterpart `Alg(L) = {A | ≡_{Fi_L(A)} = Δ_A}`. -/
def algClass (R : SetFmlaRelation L P) : Set (Bundled.{max u w} L.Structure) :=
  {A : Bundled.{max u w} L.Structure | ∀ a b : A, fregeRel (lFilters R A) a b → a = b}

/-- The intrinsic variety `K_L = V({Fm}) = HSP({Fm})` generated by the Lindenbaum–Tarski
algebra of a selfextensional logic `R`. -/
def intrinsicVariety (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    (hself : IsSelfextensional R) : Set (Bundled.{max u w} L.Structure) :=
  classHSP {Bundled.of (c := L.Structure) (LindenbaumTarskiAlgebra R hself)}

/-- On `LindenbaumTarskiAlgebra R hself`, a `L.Term P`-equation holds iff `φ ≡ ψ`. -/
theorem lt_satisfiesEquation_iff (R : SetFmlaRelation L P) [IsConsequenceRelation R]
    (hself : IsSelfextensional R) (φ ψ : L.Term P) :
    SatisfiesEquation (LindenbaumTarskiAlgebra R hself) φ ψ ↔ LogicEquiv R φ ψ := by
  rw [satisfiesEquation_iff]
  refine ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (fun p ↦ ltMk R hself (Term.var p))
    rw [ltMk_realize_var, ltMk_realize_var] at hv
    exact Quotient.exact hv
  · choose σ hσ using fun p ↦ (ltCongruence R hself).quotMk_surjective (v p)
    have hv : v = ⇑(ltCongruence R hself).quotMk ∘ σ := funext fun p ↦ (hσ p).symm
    have hreal : ∀ t : L.Term P, t.realize v = ltMk R hself (t.subst σ) := fun t ↦ by
      rw [hv, HomClass.realize_term (ltCongruence R hself).quotMk,
        Term.realize_term_eq_subst]
      rfl
    rw [hreal φ, hreal ψ]
    exact Quotient.sound (logicEquiv_subst R σ h)

/-- Any finite index type `Fin n` embeds into an infinite type `P`. -/
theorem exists_embedding_fin_to_infinite (n : ℕ) (P : Type w) [Infinite P] :
    ∃ f : Fin n ↪ P, n = 0 ∨ ∃ g : P → Fin n, ∀ i, g (f i) = i := by
  classical
  cases n with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, Or.inl rfl⟩
  | succ m =>
    have hf := Infinite.natEmbedding P
    let f : Fin (m + 1) ↪ P :=
      ⟨fun i ↦ hf i.1, fun i j hij ↦ Fin.ext (hf.injective hij)⟩
    let g : P → Fin (m + 1) := Function.invFun f
    exact ⟨f, Or.inr ⟨g, Function.leftInverse_invFun f.injective⟩⟩

/-- For an algebraic language and infinite variable set `P`, an algebra `A` lies in
`K_L = HSP({Fm})` iff it satisfies all identities `φ ≈ ψ` with `φ ≡ ψ`. -/
theorem mem_intrinsicVariety_iff [L.IsAlgebraic] [Infinite P] (R : SetFmlaRelation L P)
    [IsConsequenceRelation R] (hself : IsSelfextensional R)
    {A : Bundled.{max u w} L.Structure} :
    A ∈ intrinsicVariety R hself ↔
      ∀ φ ψ : L.Term P, LogicEquiv R φ ψ → SatisfiesEquation A φ ψ := by
  dsimp only [intrinsicVariety]
  rw [← modelsFinEquations_finEquationalTheory_eq_classHSP, mem_modelsFinEquations_iff]
  constructor
  · intro hA φ ψ hEq
    refine (forall_finEquationalTheory_iff_forall_equationalCongruence
      {Bundled.of (c := L.Structure) (LindenbaumTarskiAlgebra R hself)} A).mp hA P φ ψ ?_
    refine equationalCongruence_rel.mpr fun B hB ↦ ?_
    rcases Set.mem_singleton_iff.mp hB with rfl
    exact (lt_satisfiesEquation_iff R hself φ ψ).mpr hEq
  · intro hA ⟨n, t₁, t₂⟩ he
    obtain ⟨f, hfg⟩ := exists_embedding_fin_to_infinite n P
    have heFm : SatisfiesEquation (LindenbaumTarskiAlgebra R hself) t₁ t₂ :=
      (mem_finEquationalTheory_iff.mp he) _ (Set.mem_singleton _)
    have hEq : LogicEquiv R (t₁.relabel f) (t₂.relabel f) := by
      rw [← lt_satisfiesEquation_iff R hself, satisfiesEquation_iff]
      intro u
      simpa only [Term.realize_relabel] using (satisfiesEquation_iff.mp heFm) (u ∘ f)
    have hAsat := satisfiesEquation_iff.mp (hA (t₁.relabel f) (t₂.relabel f) hEq)
    rw [satisfiesEquation_iff]
    intro v
    rcases hfg with rfl | ⟨g, hgf⟩
    · have hu := hAsat (fun _ ↦ t₁.realize v)
      simpa only [Term.realize_relabel, show (fun _ : P ↦ t₁.realize v) ∘ f = v from
        funext fun i ↦ Fin.elim0 i] using hu
    · have hstep := hAsat (v ∘ g)
      simpa only [Term.realize_relabel, Function.comp_assoc,
        show g ∘ f = id from funext hgf, Function.comp_id] using hstep

/-- Every algebra in `Alg(L)` belongs to the intrinsic variety `K_L` (`Alg(L) ⊆ K_L`). -/
theorem algClass_subset_intrinsicVariety [L.IsAlgebraic] [Infinite P]
    (R : SetFmlaRelation L P) [IsConsequenceRelation R] (hself : IsSelfextensional R) :
    algClass R ⊆ intrinsicVariety R hself := by
  intro A hA
  refine (mem_intrinsicVariety_iff R hself).mpr fun φ ψ hEq ↦ ?_
  rw [satisfiesEquation_iff]
  intro v
  let h : L.Term P →[L] A := Term.evalHom v
  refine hA (φ.realize v) (ψ.realize v) fun F hF ↦ ?_
  exact ⟨fun h1 ↦ hF h hEq.1 (by
      simpa only [Set.image_singleton, Set.singleton_subset_iff, h, Term.evalHom_apply] using h1),
    fun h2 ↦ hF h hEq.2 (by
      simpa only [Set.image_singleton, Set.singleton_subset_iff, h, Term.evalHom_apply] using h2)⟩

end ModelsAndVarieties

/-! ### Metalogical Connective Properties and Lemma 2.1 -/

section ConnectiveProperties

variable {L : Language.{u, v}} {P : Type w}

/-- Nullary formula instantiation `c.subst Empty.elim : L.Term P`. -/
def applyNullary (c : L.Term Empty) : L.Term P :=
  c.subst Empty.elim

@[simp, grind =]
theorem subst_applyNullary (c : L.Term Empty) (σ : P → L.Term P) :
    (applyNullary c).subst σ = applyNullary c := by
  simp only [applyNullary, Term.subst_subst]
  exact congrArg c.subst (funext fun e ↦ Empty.elim e)

@[simp, grind =]
theorem realize_applyNullary {M : Type*} [L.Structure M] (c : L.Term Empty) (v : P → M) :
    (applyNullary c).realize v = c.realize Empty.elim := by
  simp only [applyNullary, Term.realize_subst]
  exact congrArg c.realize (funext fun e ↦ Empty.elim e)

/-- Conjunction property `(∧_P)` for `andT`: `Cn(φ ∧ ψ) = Cn({φ, ψ})`. -/
def HasConjProp (R : SetFmlaRelation L P) (andT : L.Term (Fin 2)) : Prop :=
  ∀ φ ψ : L.Term P, cn R {andT.applyBin φ ψ} = cn R {φ, ψ}

/-- Disjunction property `(∨_P)` for `orT`: `Cn(φ ∨ ψ) = Cn(φ) ∩ Cn(ψ)`. -/
def HasDisjProp (R : SetFmlaRelation L P) (orT : L.Term (Fin 2)) : Prop :=
  ∀ φ ψ : L.Term P, cn R {orT.applyBin φ ψ} = cn R {φ} ∩ cn R {ψ}

/-- Strong disjunction property `(∨_S)` for `orT`: `Cn(Γ, φ ∨ ψ) = Cn(Γ, φ) ∩ Cn(Γ, ψ)`. -/
def HasStrongDisjProp (R : SetFmlaRelation L P) (orT : L.Term (Fin 2)) : Prop :=
  ∀ (Γ : Set (L.Term P)) (φ ψ : L.Term P),
    cn R (insert (orT.applyBin φ ψ) Γ) = cn R (insert φ Γ) ∩ cn R (insert ψ Γ)

/-- Strong disjunction property implies `(∨_P)`. -/
theorem HasStrongDisjProp.to_hasDisjProp {R : SetFmlaRelation L P} {orT : L.Term (Fin 2)}
    (h : HasStrongDisjProp R orT) : HasDisjProp R orT := fun φ ψ ↦ by
  simpa using h ∅ φ ψ

/-- Verum property `(⊤_P)` for `topT`: `Cn(⊤) = Cn(∅)`. -/
def HasTopProp (R : SetFmlaRelation L P) (topT : L.Term Empty) : Prop :=
  cn R {applyNullary topT} = cn R ∅

/-- Weak verum property `(⊤_W)` for `topT`: `∀ φ, ⊤ ∈ Cn(φ)`. -/
def HasWeakTopProp (R : SetFmlaRelation L P) (topT : L.Term Empty) : Prop :=
  ∀ φ : L.Term P, applyNullary topT ∈ cn R {φ}

/-- `(⊤_P)` implies `(⊤_W)`. -/
theorem HasTopProp.to_hasWeakTopProp {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {topT : L.Term Empty} (h : HasTopProp R topT) : HasWeakTopProp R topT := fun φ ↦ by
  have h0 : applyNullary topT ∈ cn R (∅ : Set (L.Term P)) := by
    rw [← h]; exact subset_cn R _ (Set.mem_singleton _)
  exact cn_mono R (Set.empty_subset {φ}) h0

/-- Falsum property `(⊥_P)` for `botT`: `Cn(⊥) = Fm`. -/
def HasBotProp (R : SetFmlaRelation L P) (botT : L.Term Empty) : Prop :=
  cn R {applyNullary botT} = Set.univ

/-- Weak negation property `(¬_W)` for `negT`: `ψ ∈ Cn(φ) → ¬φ ∈ Cn(¬ψ)`. -/
def HasWeakNeg (R : SetFmlaRelation L P) (negT : L.Term Unit) : Prop :=
  ∀ φ ψ : L.Term P, ψ ∈ cn R {φ} → negT.applyUnary φ ∈ cn R {negT.applyUnary ψ}

/-- Right-involutive negation property `(¬_Ir)`: `Cn(¬¬φ) ⊆ Cn(φ)`. -/
def HasRightInvolNeg (R : SetFmlaRelation L P) (negT : L.Term Unit) : Prop :=
  ∀ φ : L.Term P, cn R {negT.applyUnary (negT.applyUnary φ)} ⊆ cn R {φ}

/-- Left-involutive negation property `(¬_Il)`: `Cn(φ) ⊆ Cn(¬¬φ)`. -/
def HasLeftInvolNeg (R : SetFmlaRelation L P) (negT : L.Term Unit) : Prop :=
  ∀ φ : L.Term P, cn R {φ} ⊆ cn R {negT.applyUnary (negT.applyUnary φ)}

/-- Involutive negation property `(¬_I)`: `¬_Il ∧ ¬_Ir`. -/
def HasInvolNeg (R : SetFmlaRelation L P) (negT : L.Term Unit) : Prop :=
  HasLeftInvolNeg R negT ∧ HasRightInvolNeg R negT

/-- Absurd negation property `(¬_A)`: `Cn(φ, ¬φ) = Fm`. -/
def HasAbsurdNeg (R : SetFmlaRelation L P) (negT : L.Term Unit) : Prop :=
  ∀ φ : L.Term P, cn R {φ, negT.applyUnary φ} = Set.univ

/-- Pseudo negation property `(¬_P)`: `∧_P ∧ ∀ φ ψ, ¬ψ ∈ Cn(φ, ¬(φ ∧ ψ))`. -/
def HasPseudoNeg (R : SetFmlaRelation L P) (andT : L.Term (Fin 2)) (negT : L.Term Unit) : Prop :=
  HasConjProp R andT ∧
    ∀ φ ψ : L.Term P, negT.applyUnary ψ ∈ cn R {φ, negT.applyUnary (andT.applyBin φ ψ)}

/-- Excluded middle property `(~_A)`: `Cn(φ) ∩ Cn(¬φ) = Cn(∅)`. -/
def HasExclMiddle (R : SetFmlaRelation L P) (negT : L.Term Unit) : Prop :=
  ∀ φ : L.Term P, cn R {φ} ∩ cn R {negT.applyUnary φ} = cn R ∅

/-- Pseudo co-negation property `(~_P)`: `∨_P ∧ ∀ φ ψ, φ ∨ ¬(φ ∨ ψ) ∈ Cn(¬ψ)`. -/
def HasPseudoCoNeg (R : SetFmlaRelation L P) (orT : L.Term (Fin 2))
    (negT : L.Term Unit) : Prop :=
  HasDisjProp R orT ∧
    ∀ φ ψ : L.Term P, orT.applyBin φ (negT.applyUnary (orT.applyBin φ ψ)) ∈
      cn R {negT.applyUnary ψ}

/-- Strong negation property `(¬_S)`: `Cn(φ, ψ) = Fm → ¬ψ ∈ Cn(φ)`. -/
def HasStrongNeg (R : SetFmlaRelation L P) (negT : L.Term Unit) : Prop :=
  ∀ φ ψ : L.Term P, cn R {φ, ψ} = Set.univ → negT.applyUnary ψ ∈ cn R {φ}

/-- Weak deduction-detachment property `(→_P)`: `ψ ∈ Cn(χ, φ) ↔ φ → ψ ∈ Cn(χ)`. -/
def HasWeakDedProp (R : SetFmlaRelation L P) (impT : L.Term (Fin 2)) : Prop :=
  ∀ χ φ ψ : L.Term P, ψ ∈ cn R {χ, φ} ↔ impT.applyBin φ ψ ∈ cn R {χ}

/-- Co-implication property `(⪽_P)`: `χ ∈ Cn(φ ⪽ ψ) ↔ Cn(χ) ∩ Cn(ψ) ⊆ Cn(φ)`. -/
def HasCoImpProp (R : SetFmlaRelation L P) (coimpT : L.Term (Fin 2)) : Prop :=
  ∀ φ ψ χ : L.Term P, χ ∈ cn R {coimpT.applyBin φ ψ} ↔ cn R {χ} ∩ cn R {ψ} ⊆ cn R {φ}

/-- Lemma 2.1(1): under `∧_P`, `∨_P`, and `¬_W`, `¬φ ∨ ¬ψ ⊢ ¬(φ ∧ ψ)`. -/
theorem lemma2_1_1 {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {andT orT : L.Term (Fin 2)} {negT : L.Term Unit}
    (hand : HasConjProp R andT) (hor : HasDisjProp R orT) (hneg : HasWeakNeg R negT)
    (φ ψ : L.Term P) :
    R {orT.applyBin (negT.applyUnary φ) (negT.applyUnary ψ)}
      (negT.applyUnary (andT.applyBin φ ψ)) := by
  have h1 : φ ∈ cn R {andT.applyBin φ ψ} := by
    rw [hand]; exact subset_cn R _ (Set.mem_insert φ _)
  have h2 : ψ ∈ cn R {andT.applyBin φ ψ} := by
    rw [hand]; exact subset_cn R _ (Set.mem_insert_of_mem φ (Set.mem_singleton ψ))
  have hn1 : negT.applyUnary (andT.applyBin φ ψ) ∈ cn R {negT.applyUnary φ} := hneg _ _ h1
  have hn2 : negT.applyUnary (andT.applyBin φ ψ) ∈ cn R {negT.applyUnary ψ} := hneg _ _ h2
  have hmem : negT.applyUnary (andT.applyBin φ ψ) ∈
      cn R {negT.applyUnary φ} ∩ cn R {negT.applyUnary ψ} := ⟨hn1, hn2⟩
  rw [← hor] at hmem
  exact hmem

/-- Lemma 2.1(2): under `∧_P`, `∨_P`, `¬_W`, and `¬_Il`, `¬(φ ∧ ψ) ⊢ ¬φ ∨ ¬ψ`. -/
theorem lemma2_1_2 {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {andT orT : L.Term (Fin 2)} {negT : L.Term Unit}
    (hand : HasConjProp R andT) (hor : HasDisjProp R orT) (hneg : HasWeakNeg R negT)
    (hil : HasLeftInvolNeg R negT) (φ ψ : L.Term P) :
    R {negT.applyUnary (andT.applyBin φ ψ)}
      (orT.applyBin (negT.applyUnary φ) (negT.applyUnary ψ)) := by
  let disj := orT.applyBin (negT.applyUnary φ) (negT.applyUnary ψ)
  have hil_deriv : ∀ χ : L.Term P, R {negT.applyUnary (negT.applyUnary χ)} χ := fun χ ↦
    (cn_singleton_subset_iff R χ _).mp (hil χ)
  have hφ0 : disj ∈ cn R {negT.applyUnary φ} := by
    have hmem := subset_cn R {disj} (Set.mem_singleton disj)
    rw [hor] at hmem
    exact hmem.1
  have hψ0 : disj ∈ cn R {negT.applyUnary ψ} := by
    have hmem := subset_cn R {disj} (Set.mem_singleton disj)
    rw [hor] at hmem
    exact hmem.2
  have hn1 : negT.applyUnary (negT.applyUnary φ) ∈ cn R {negT.applyUnary disj} := hneg _ _ hφ0
  have hn2 : negT.applyUnary (negT.applyUnary ψ) ∈ cn R {negT.applyUnary disj} := hneg _ _ hψ0
  have hφ : R {negT.applyUnary disj} φ := deriv_trans_singleton R hn1 (hil_deriv φ)
  have hψ : R {negT.applyUnary disj} ψ := deriv_trans_singleton R hn2 (hil_deriv ψ)
  have hand_mem : andT.applyBin φ ψ ∈ cn R {negT.applyUnary disj} := by
    have hpair : andT.applyBin φ ψ ∈ cn R {φ, ψ} := by
      rw [← hand]; exact subset_cn R _ (Set.mem_singleton _)
    refine IsConsequenceRelation.trans (R := R) hpair fun u hu ↦ ?_
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact hφ
    · rcases Set.mem_singleton_iff.mp hu with rfl; exact hψ
  have hnn : negT.applyUnary (negT.applyUnary disj) ∈
      cn R {negT.applyUnary (andT.applyBin φ ψ)} :=
    hneg _ _ hand_mem
  exact deriv_trans_singleton R hnn (hil_deriv disj)

/-- Lemma 2.1(3): under `∧_P` and `∨_S`, `α ∧ (β ∨ γ) ⊢ (α ∧ β) ∨ (α ∧ γ)`. -/
theorem lemma2_1_3 {R : SetFmlaRelation L P} [IsConsequenceRelation R]
    {andT orT : L.Term (Fin 2)} (hand : HasConjProp R andT) (hor : HasStrongDisjProp R orT)
    (α β γ : L.Term P) :
    R {andT.applyBin α (orT.applyBin β γ)}
      (orT.applyBin (andT.applyBin α β) (andT.applyBin α γ)) := by
  let rhs := orT.applyBin (andT.applyBin α β) (andT.applyBin α γ)
  have horP := hor.to_hasDisjProp
  have hleft : rhs ∈ cn R {andT.applyBin α β} := by
    have hmem := subset_cn R {rhs} (Set.mem_singleton rhs)
    rw [horP] at hmem
    exact hmem.1
  have hright : rhs ∈ cn R {andT.applyBin α γ} := by
    have hmem := subset_cn R {rhs} (Set.mem_singleton rhs)
    rw [horP] at hmem
    exact hmem.2
  rw [hand] at hleft hright
  have hleft' : rhs ∈ cn R (insert β {α}) :=
    cn_mono R (by intro x hx; rcases hx with rfl | rfl <;> simp) hleft
  have hright' : rhs ∈ cn R (insert γ {α}) :=
    cn_mono R (by intro x hx; rcases hx with rfl | rfl <;> simp) hright
  have hmid : rhs ∈ cn R (insert (orT.applyBin β γ) {α}) := by
    rw [hor]; exact ⟨hleft', hright'⟩
  have hfin : rhs ∈ cn R {α, orT.applyBin β γ} :=
    cn_mono R (by intro x hx; rcases hx with rfl | rfl <;> simp) hmid
  rw [← hand] at hfin
  exact hfin

end ConnectiveProperties

end Papers.arxiv_2403_03148

