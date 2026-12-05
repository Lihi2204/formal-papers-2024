module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuznetsov Evgeny, "Etale algebras over
   finite Heyting algebras", arXiv:2410.23442 (v1), https://arxiv.org/abs/2410.23442. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Heyting.Term
public import Papers.arxiv_2410_23442.Defs

/-!
# The Étale Axiom, Strict Esakia Morphisms, and Stone Copresheaves

This module formalizes Section 4.1 (`main.tex` lines 454–536 and
the first three arrows of Figure 1) of Kuznetsov Evgeny, *Étale algebras
over finite Heyting algebras*, `arXiv:2410.23442v1`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Étale axiom in $\mathbf{\acute{E}t}(H)$ (`\label{etaleAxiomInEtalevariety}`,
  `main.tex` lines 455–464)**: every étale algebra over a finite Heyting algebra $H$ validates
  the étale identity $(\acute{E}t)_H$ (`IsEtaleHeytingHom.validatesEtaleAxiom`), yielding a full
  and faithful inclusion functor
  $\mathbf{\acute{E}t}(H) \hookrightarrow \mathcal{V}_{(\acute{E}t)_H}$ (`etaleToAxiomFunctor`,
  `etaleToAxiomFullyFaithful`).
- **Auxiliary Heyting bi-implication lemmas (`\label{aux-lemma-1-identity}`, `main.tex` lines
  468–481)**: local equality $y \wedge x =
  y \wedge z$ implies $y \le (x \Leftrightarrow z)$ (`le_bihimp_of_inf_eq`), and covering $\top$
  by elements locally identifying $x$ with constants $c(h_y)$ implies $(\acute{E}t)_H$ at $x$
  (`isLUB_bihimp_top_of_isLUB_top`, `iSup_bihimp_eq_top_of_sSup_eq_top`).
- **Poset characterization of strict $p$-morphisms
  (`\label{strictEsakiasAreEquivalentToHalgsWithEtaleAxiom}`, `main.tex` lines 483–497)**: a
  $p$-morphism $f : X' \to X$ between posets is strict if and only if its inverse-image Heyting
  homomorphism $f^* : \mathbf{Up}(X) \to \mathbf{Up}(X')$ validates
  $(\acute{E}t)_{\mathbf{Up}(X)}$ (`upsetPreimageHeytingHom`,
  `isStrictPMorphism_iff_validatesEtaleAxiom_upset`,
  `isStrictPMorphism_iff_iSup_bihimp_upset_eq_top`).
- **Esakia duality for $\mathcal{V}_{(\acute{E}t)_H}$
  (`\label{Fin_strictEsakiasAreEquivalentToHalgsWithEtaleAxiom}`, `main.tex` lines 500–505)**: an
  Esakia morphism $f : X' \to X$ over a finite Esakia space $X$ is strict if and only if
  $f^* : H_X \to H_{X'}$ validates $(\acute{E}t)_{H_X}$
  (`isStrictPMorphism_iff_validatesEtaleAxiom_comap`), establishing the dual equivalences between
  $\mathbf{LH}_{\mathbf{E}}/X$ and $\mathcal{V}_{(\acute{E}t)_{H_X}}$
  (`esakiaLocalHomeoDualEquivAxiomAlg`, `axiomAlgDualEquivEsakiaLocalHomeo`).
- **Grothendieck equivalence with Stone copresheaves
  (`\label{equivalenceOfStricEsakiaAndStonePresheaves}`, `main.tex` lines 510–535)**: for a
  finite Esakia space $X$, the fiber functor $\Phi : \mathbf{LH}_{\mathbf{E}}/X \to \mathbf{S}^X$
  (`esakiaToStonePresheaf`) and the Grothendieck construction $\Psi : \mathbf{S}^X \to
  \mathbf{LH}_{\mathbf{E}}/X$ (`GrothendieckSpace`, `stonePresheafToEsakia`) form an equivalence
  of categories (`esakiaLocalHomeoEquivStonePresheaf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_23442

open CategoryTheory
open scoped symmDiff Topology

universe u

/-! ### Proposition 4.3: Étale algebras over a finite Heyting algebra validate $(\acute{E}t)_H$ -/

private theorem map_bihimp_apply {A B : Type*} [HeytingAlgebra A] [HeytingAlgebra B]
    (f : HeytingHom A B) (x y : A) : f (x ⇔ y) = f x ⇔ f y := by
  simp only [bihimp_def, map_inf, map_himp]

private theorem map_finset_sup_heyting {ι A B : Type*} [HeytingAlgebra A] [HeytingAlgebra B]
    (f : HeytingHom A B) (s : Finset ι) (g : ι → A) :
    f (s.sup g) = s.sup (fun i ↦ f (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih => simp [ih]

/-- The identity Heyting homomorphism $1_H : H \to H$ validates the étale axiom
$(\acute{E}t)_H$. -/
theorem validatesEtaleAxiom_id (H : Type*) [HeytingAlgebra H] :
    ValidatesEtaleAxiom (HeytingHom.id H) := by
  rw [validatesEtaleAxiom_iff]
  intro x
  refine ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
  exact hb ⟨x, by simp⟩

/-- Validation of $(\acute{E}t)_H$ is preserved under arbitrary products of Heyting
$H$-algebras. -/
theorem ValidatesEtaleAxiom.pi {H : Type*} [HeytingAlgebra H] {ι : Type*} {A : ι → Type*}
    [∀ i, HeytingAlgebra (A i)] {c : ∀ i, HeytingHom H (A i)}
    (hc : ∀ i, ValidatesEtaleAxiom (c i)) : ValidatesEtaleAxiom (HeytingHom.pi c) := by
  rw [validatesEtaleAxiom_iff]
  intro x
  refine ⟨fun _ _ ↦ le_top, fun b hb i ↦ ?_⟩
  apply ((validatesEtaleAxiom_iff.mp (hc i)) (x i)).2
  rintro _ ⟨h, rfl⟩
  exact hb ⟨h, rfl⟩ i

/-- Over a finite Heyting algebra $H$, validation of $(\acute{E}t)_H$ is inherited by
$H$-subalgebras. -/
theorem ValidatesEtaleAxiom.of_injective {H A B : Type*} [HeytingAlgebra H] [Finite H]
    [HeytingAlgebra A] [HeytingAlgebra B] {cA : HeytingHom H A} {cB : HeytingHom H B}
    (hcB : ValidatesEtaleAxiom cB) (e : HeytingHom A B) (he : Function.Injective e)
    (hcomp : e.comp cA = cB) : ValidatesEtaleAxiom cA := by
  cases nonempty_fintype H
  rw [validatesEtaleAxiom_iff_finset_sup] at hcB ⊢
  intro x
  apply he
  rw [map_finset_sup_heyting, map_top]
  have hcongr : (fun h : H ↦ e (x ⇔ cA h)) = fun h : H ↦ e x ⇔ cB h := by
    ext h; rw [map_bihimp_apply, ← hcomp, HeytingHom.comp_apply]
  rw [hcongr, hcB (e x)]

/-- Over a finite Heyting algebra $H$, validation of $(\acute{E}t)_H$ is preserved by surjective
$H$-homomorphisms. -/
theorem ValidatesEtaleAxiom.of_surjective {H A B : Type*} [HeytingAlgebra H] [Finite H]
    [HeytingAlgebra A] [HeytingAlgebra B] {cB : HeytingHom H B} {cA : HeytingHom H A}
    (hcB : ValidatesEtaleAxiom cB) (q : HeytingHom B A) (hq : Function.Surjective q)
    (hcomp : q.comp cB = cA) : ValidatesEtaleAxiom cA := by
  cases nonempty_fintype H
  rw [validatesEtaleAxiom_iff_finset_sup] at hcB ⊢
  intro x
  obtain ⟨y, rfl⟩ := hq x
  have hcongr : (fun h : H ↦ q y ⇔ cA h) = fun h : H ↦ q (y ⇔ cB h) := by
    ext h; rw [map_bihimp_apply, ← hcomp, HeytingHom.comp_apply]
  rw [hcongr, ← map_finset_sup_heyting, hcB y, map_top]

/-- Validation of $(\acute{E}t)_H$ is invariant under order isomorphisms of the base Heyting
algebra $H$. -/
theorem ValidatesEtaleAxiom.congr_base {H H' A : Type*} [HeytingAlgebra H] [HeytingAlgebra H']
    [HeytingAlgebra A] (e : H ≃o H') {c : HeytingHom H A} (hc : ValidatesEtaleAxiom c) :
    ValidatesEtaleAxiom (c.comp (orderIsoToHeytingHom e.symm)) := by
  rw [validatesEtaleAxiom_iff] at hc ⊢
  intro x
  have hrange : (Set.range fun h' : H' ↦ x ⇔ (c.comp (orderIsoToHeytingHom e.symm)) h') =
      Set.range fun h : H ↦ x ⇔ c h := by
    ext a
    simp only [Set.mem_range, HeytingHom.comp_apply, orderIsoToHeytingHom_apply]
    exact ⟨fun ⟨h', hh'⟩ ↦ ⟨e.symm h', hh'⟩, fun ⟨h, hh⟩ ↦ ⟨e h, by simpa using hh⟩⟩
  rw [hrange]
  exact hc x

/-- If $H$ is a finite Heyting algebra, then every étale $H$-algebra in $\mathbf{\acute{E}t}(H)$
validates the étale identity $(\acute{E}t)_H$. -/
theorem IsEtaleHeytingHom.validatesEtaleAxiom {H A : Type u} [HeytingAlgebra H] [Finite H]
    [HeytingAlgebra A] {c : HeytingHom H A} (hc : IsEtaleHeytingHom c) :
    ValidatesEtaleAxiom c := by
  suffices ∀ {B : Type u} [HeytingAlgebra B] (d : HeytingHom H B),
      InductiveEtaleHeytingHom d → ValidatesEtaleAxiom d from
    this c ((isEtaleHeytingHom_iff_inductiveEtaleHeytingHom c).mp hc)
  intro _ _ _ hd
  induction hd with
  | id => exact validatesEtaleAxiom_id H
  | pi _ ih => exact ValidatesEtaleAxiom.pi ih
  | subalgebra e he hcomp _ ih => exact ih.of_injective e he hcomp
  | quotient q hq hcomp _ ih => exact ih.of_surjective q hq hcomp

/-- Full subcategory inclusion functor $\mathbf{\acute{E}t}(H) \hookrightarrow
\mathcal{V}_{(\acute{E}t)_H}$ for a finite Heyting algebra $H$. -/
@[expose] def etaleToAxiomFunctor (H : Type u) [HeytingAlgebra H] [Finite H] :
    EtaleHeytingAlg H ⥤ EtaleAxiomAlg H where
  obj A := ⟨A.alg, A.hom, A.etale.validatesEtaleAxiom⟩
  map f := ⟨f.right, f.w⟩

theorem etaleToAxiomFunctor_obj {H : Type u} [HeytingAlgebra H] [Finite H]
    (A : EtaleHeytingAlg H) :
    (etaleToAxiomFunctor H).obj A = ⟨A.alg, A.hom, A.etale.validatesEtaleAxiom⟩ := by rfl
@[simp, grind =] theorem etaleToAxiomFunctor_obj_alg {H : Type u} [HeytingAlgebra H] [Finite H]
    (A : EtaleHeytingAlg H) : ((etaleToAxiomFunctor H).obj A).alg = A.alg := by rfl
@[simp, grind =] theorem etaleToAxiomFunctor_obj_hom {H : Type u} [HeytingAlgebra H] [Finite H]
    (A : EtaleHeytingAlg H) : ((etaleToAxiomFunctor H).obj A).hom = A.hom := by rfl
@[simp, grind =] theorem etaleToAxiomFunctor_map_right {H : Type u} [HeytingAlgebra H] [Finite H]
    {A B : EtaleHeytingAlg H} (f : A ⟶ B) :
    ((etaleToAxiomFunctor H).map f).right = f.right := by rfl

/-- The inclusion functor $\mathbf{\acute{E}t}(H) \hookrightarrow \mathcal{V}_{(\acute{E}t)_H}$
is full and faithful. -/
def etaleToAxiomFullyFaithful (H : Type u) [HeytingAlgebra H] [Finite H] :
    (etaleToAxiomFunctor H).FullyFaithful where
  preimage f := ⟨f.right, f.w⟩

/-- Fullness of `etaleToAxiomFunctor H`. -/
instance instFullEtaleToAxiomFunctor (H : Type u) [HeytingAlgebra H] [Finite H] :
    (etaleToAxiomFunctor H).Full := (etaleToAxiomFullyFaithful H).full

/-- Faithfulness of `etaleToAxiomFunctor H`. -/
instance instFaithfulEtaleToAxiomFunctor (H : Type u) [HeytingAlgebra H] [Finite H] :
    (etaleToAxiomFunctor H).Faithful := (etaleToAxiomFullyFaithful H).faithful

/-! ### Lemmas 4.4 and 4.5: Auxiliary Heyting bi-implication identities -/

/-- If $y \wedge x = y \wedge z$ in a Heyting algebra, then $y \le (x \Leftrightarrow z)$. -/
theorem le_bihimp_of_inf_eq {H : Type*} [HeytingAlgebra H] {x y z : H} (h : y ⊓ x = y ⊓ z) :
    y ≤ x ⇔ z := by
  rw [bihimp_def, le_inf_iff, le_himp_iff, le_himp_iff]
  exact ⟨h.symm ▸ inf_le_right, h ▸ inf_le_right⟩

/-- If $\top \in A$ is the least upper bound of a subset $G \subseteq A$ and for every $y \in G$
there exists $h_y \in H$ with $y \wedge x = y \wedge c(h_y)$, then $\top$ is the least upper bound
of $\{x \Leftrightarrow c(h) \mid h \in H\}$. -/
theorem isLUB_bihimp_top_of_isLUB_top {H A : Type*} [HeytingAlgebra H] [HeytingAlgebra A]
    (c : HeytingHom H A) {x : A} {G : Set A} (hG : IsLUB G (⊤ : A))
    (hloc : ∀ y ∈ G, ∃ h : H, y ⊓ x = y ⊓ c h) :
    IsLUB (Set.range fun h : H ↦ x ⇔ c h) (⊤ : A) := by
  refine ⟨fun _ _ ↦ le_top, fun b hb ↦ hG.2 fun y hy ↦ ?_⟩
  obtain ⟨h, hyh⟩ := hloc y hy
  exact (le_bihimp_of_inf_eq hyh).trans (hb ⟨h, rfl⟩)

/-- Complete Heyting algebra form of the local-constant covering lemma: if $\bigsqcup G = \top$
in $A$ and for every $y \in G$ there exists $h_y \in H$ with $y \wedge x = y \wedge c(h_y)$, then
$\bigsqcup_{h \in H} (x \Leftrightarrow c(h)) = \top$. -/
theorem iSup_bihimp_eq_top_of_sSup_eq_top {H A : Type*} [HeytingAlgebra H] [Order.Frame A]
    (c : HeytingHom H A) {x : A} {G : Set A} (hG : sSup G = ⊤)
    (hloc : ∀ y ∈ G, ∃ h : H, y ⊓ x = y ⊓ c h) :
    (⨆ h : H, x ⇔ c h) = ⊤ := by
  have hlub := isLUB_bihimp_top_of_isLUB_top c (hG ▸ isLUB_sSup G) hloc
  exact top_le_iff.mp (hlub.2 (by rintro _ ⟨h, rfl⟩; exact le_iSup (fun h : H ↦ x ⇔ c h) h))

/-- Global criterion for `ValidatesEtaleAxiom`: if every $x \in A$ admits a join cover $G$ of
$\top$ on which $x$ locally agrees with constants from $H$, then $c$ validates
$(\acute{E}t)_H$. -/
theorem validatesEtaleAxiom_of_isLUB_top {H A : Type*} [HeytingAlgebra H] [HeytingAlgebra A]
    (c : HeytingHom H A)
    (h : ∀ x : A, ∃ G : Set A, IsLUB G (⊤ : A) ∧ ∀ y ∈ G, ∃ h : H, y ⊓ x = y ⊓ c h) :
    ValidatesEtaleAxiom c :=
  validatesEtaleAxiom_iff.mpr fun x ↦
    let ⟨_, hG, hloc⟩ := h x
    isLUB_bihimp_top_of_isLUB_top c hG hloc

/-! ### Proposition 4.6: Strict $p$-morphisms and the upset Heyting algebra -/

/-- Direct image under a $p$-morphism preserves upper sets. -/
theorem IsPMorphism.isUpperSet_image {X' X : Type*} [Preorder X'] [Preorder X] {f : X' → X}
    (hf : IsPMorphism f) {S : Set X'} (hS : IsUpperSet S) : IsUpperSet (f '' S) := by
  rintro z₁ z₂ hz ⟨x₁, hx₁, rfl⟩
  obtain ⟨x₂, hx₁₂, rfl⟩ := hasBackCondition_iff.mp hf.hasBackCondition hz
  exact ⟨x₂, hS hx₁₂ hx₁, rfl⟩

/-- Inverse-image Heyting algebra homomorphism $f^* : \mathbf{Up}(X) \to \mathbf{Up}(X')$ induced
by a $p$-morphism $f : X' \to X$, where $\mathbf{Up}(X)$ is `OrderDual (UpperSet X)` ordered by
subset inclusion. -/
def upsetPreimageHeytingHom {X' X : Type*} [Preorder X'] [Preorder X] {f : X' → X}
    (hf : IsPMorphism f) :
    HeytingHom (OrderDual (UpperSet X)) (OrderDual (UpperSet X')) where
  toFun W := OrderDual.toDual
    ⟨f ⁻¹' ((OrderDual.ofDual W : UpperSet X) : Set X),
      (OrderDual.ofDual W).upper.preimage hf.monotone⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' U V := by
    apply OrderDual.ofDual.injective
    ext x
    change f x ∈ (OrderDual.ofDual (U ⇨ V) : UpperSet X) ↔
      x ∈ (OrderDual.ofDual (OrderDual.toDual ⟨f ⁻¹' _, _⟩ ⇨
        OrderDual.toDual ⟨f ⁻¹' _, _⟩) : UpperSet X')
    rw [UpperSet.mem_ofDual_himp_iff, UpperSet.mem_ofDual_himp_iff]
    refine ⟨fun h y hxy hyU ↦ h (hf.monotone hxy) hyU, fun h z hfxz hzU ↦ ?_⟩
    obtain ⟨y, hxy, rfl⟩ := hasBackCondition_iff.mp hf.hasBackCondition hfxz
    exact h hxy hzU

theorem upsetPreimageHeytingHom_def {X' X : Type*} [Preorder X'] [Preorder X] {f : X' → X}
    (hf : IsPMorphism f) (W : OrderDual (UpperSet X)) :
    upsetPreimageHeytingHom hf W =
      OrderDual.toDual ⟨f ⁻¹' ((OrderDual.ofDual W : UpperSet X) : Set X),
        (OrderDual.ofDual W).upper.preimage hf.monotone⟩ := by rfl

@[simp, grind =] theorem mem_ofDual_upsetPreimageHeytingHom_iff {X' X : Type*} [Preorder X']
    [Preorder X] {f : X' → X} (hf : IsPMorphism f) (W : OrderDual (UpperSet X)) (x : X') :
    x ∈ (OrderDual.ofDual (upsetPreimageHeytingHom hf W) : UpperSet X') ↔
      f x ∈ (OrderDual.ofDual W : UpperSet X) := by
  rw [upsetPreimageHeytingHom_def]; rfl

/-- A $p$-morphism $f : X' \to X$ between partially ordered sets is a strict $p$-morphism if and
only if its inverse-image Heyting homomorphism $f^* : \mathbf{Up}(X) \to \mathbf{Up}(X')$
validates the étale axiom $(\acute{E}t)_{\mathbf{Up}(X)}$. -/
theorem isStrictPMorphism_iff_validatesEtaleAxiom_upset {X' X : Type*} [PartialOrder X']
    [PartialOrder X] {f : X' → X} (hf : IsPMorphism f) :
    IsStrictPMorphism f ↔ ValidatesEtaleAxiom (upsetPreimageHeytingHom hf) := by
  refine ⟨fun hstrict ↦ ?_, fun hval ↦ ?_⟩
  · apply validatesEtaleAxiom_of_isLUB_top
    intro U
    refine ⟨Set.range fun y : X' ↦ OrderDual.toDual (UpperSet.Ici y), ?_, ?_⟩
    · refine ⟨fun _ _ ↦ le_top, fun B hB z _ ↦ hB ⟨z, rfl⟩ (Set.mem_Ici.mpr le_rfl)⟩
    · rintro _ ⟨y, rfl⟩
      let S : Set X' := Set.Ici y ∩ ((OrderDual.ofDual U : UpperSet X') : Set X')
      have hS : IsUpperSet S := (IsUpperSet.Ici y).inter (OrderDual.ofDual U).upper
      refine ⟨OrderDual.toDual ⟨f '' S, hf.isUpperSet_image hS⟩, ?_⟩
      apply OrderDual.ofDual.injective
      ext z
      change (y ≤ z ∧ z ∈ (OrderDual.ofDual U : UpperSet X')) ↔
        (y ≤ z ∧ z ∈ (OrderDual.ofDual (upsetPreimageHeytingHom hf _) : UpperSet X'))
      rw [mem_ofDual_upsetPreimageHeytingHom_iff]
      refine ⟨fun ⟨hyz, hzU⟩ ↦ ⟨hyz, z, ⟨hyz, hzU⟩, rfl⟩,
        fun ⟨hyz, z', ⟨hyz', hz'U⟩, hfz⟩ ↦ ⟨hyz, ?_⟩⟩
      exact (hstrict.eq_of_le_of_map_eq hyz' hyz hfz) ▸ hz'U
  · rw [isStrictPMorphism_iff_isPMorphism_and_injOn_Ici]
    refine ⟨hf, ?_⟩
    suffices hle : ∀ {y y₁ y₂ : X'}, y ≤ y₁ → y ≤ y₂ → f y₁ = f y₂ → y₁ ≤ y₂ from
      fun y y₁ hy₁ y₂ hy₂ hfy ↦ le_antisymm (hle hy₁ hy₂ hfy) (hle hy₂ hy₁ hfy.symm)
    intro y y₁ y₂ hy₁ hy₂ hfy
    let U : OrderDual (UpperSet X') := OrderDual.toDual (UpperSet.Ici y₁)
    let V : OrderDual (UpperSet X') := OrderDual.toDual
      ⟨⋃ W : OrderDual (UpperSet X),
        ((OrderDual.ofDual (U ⇔ upsetPreimageHeytingHom hf W) : UpperSet X') : Set X'),
        isUpperSet_iUnion fun W ↦
          UpperSet.upper (OrderDual.ofDual (U ⇔ upsetPreimageHeytingHom hf W))⟩
    have htop : (⊤ : OrderDual (UpperSet X')) ≤ V :=
      ((validatesEtaleAxiom_iff.mp hval) U).2 <| by
        rintro _ ⟨W, rfl⟩ z hz; exact Set.mem_iUnion.mpr ⟨W, hz⟩
    obtain ⟨W, hyW⟩ := Set.mem_iUnion.mp (htop (Set.mem_univ y))
    rw [bihimp_def] at hyW
    obtain ⟨hWU, hUW⟩ :
        y ∈ (OrderDual.ofDual (upsetPreimageHeytingHom hf W ⇨ U) : UpperSet X') ∧
          y ∈ (OrderDual.ofDual (U ⇨ upsetPreimageHeytingHom hf W) : UpperSet X') := hyW
    rw [UpperSet.mem_ofDual_himp_iff] at hUW hWU
    have hy₁W : f y₁ ∈ (OrderDual.ofDual W : UpperSet X) :=
      (mem_ofDual_upsetPreimageHeytingHom_iff hf W y₁).mp (hUW hy₁ (Set.mem_Ici.mpr le_rfl))
    have hy₂W : y₂ ∈ (OrderDual.ofDual (upsetPreimageHeytingHom hf W) : UpperSet X') :=
      (mem_ofDual_upsetPreimageHeytingHom_iff hf W y₂).mpr (hfy ▸ hy₁W)
    exact hWU hy₂ hy₂W

/-- Explicit complete-lattice join formulation of the strict $p$-morphism criterion: a
$p$-morphism $f : X' \to X$ between posets is strict if and only if
$\bigsqcup_{W \in \mathbf{Up}(X)} (U \Leftrightarrow f^*(W)) = \top$ holds in $\mathbf{Up}(X')$
for every upset $U$ of $X'$. -/
theorem isStrictPMorphism_iff_iSup_bihimp_upset_eq_top {X' X : Type*} [PartialOrder X']
    [PartialOrder X] {f : X' → X} (hf : IsPMorphism f) :
    IsStrictPMorphism f ↔
      ∀ U : OrderDual (UpperSet X'), (⨆ W : OrderDual (UpperSet X),
        U ⇔ upsetPreimageHeytingHom hf W) = ⊤ :=
  (isStrictPMorphism_iff_validatesEtaleAxiom_upset hf).trans
    (validatesEtaleAxiom_iff_iSup (upsetPreimageHeytingHom hf))

/-! ### Corollary 4.7: Duality of $\mathbf{LH}_{\mathbf{E}}/X$ and $\mathcal{V}_{(\acute{E}t)_H}$ -/

/-- Every finite compact partially ordered Priestley space carries the discrete topology. -/
theorem discreteTopology_of_finite_priestley (X : Type*) [PartialOrder X] [TopologicalSpace X]
    [CompactSpace X] [PriestleySpace X] [Finite X] : DiscreteTopology X := by
  have := (priestleySpace_t2_and_isZeroDimensional (X := X)).1
  exact Finite.instDiscreteTopology

/-- An Esakia morphism $f : X' \to X$ over a finite compact Esakia space $X$ is a strict
$p$-morphism if and only if its dual Heyting homomorphism $f^* : H_X \to H_{X'}$ validates the
étale identity $(\acute{E}t)_{H_X}$. -/
theorem isStrictPMorphism_iff_validatesEtaleAxiom_comap {X' X : Type*} [PartialOrder X']
    [TopologicalSpace X'] [EsakiaSpace X'] [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] [Finite X] (f : EsakiaHom X' X) :
    IsStrictPMorphism f ↔ ValidatesEtaleAxiom f.comapHeytingHom := by
  have : DiscreteTopology X := discreteTopology_of_finite_priestley X
  have : Finite (ClopenUpperSet X) := (esakiaSpace_finite_iff_clopenUpperSet_finite X).mp ‹_›
  cases nonempty_fintype (ClopenUpperSet X)
  rw [validatesEtaleAxiom_iff_finset_sup]
  refine ⟨fun hstrict U ↦ ?_, fun hval ↦ ?_⟩
  · apply SetLike.ext
    intro y
    refine ⟨fun _ ↦ ClopenUpperSet.mem_top y, fun _ ↦ ClopenUpperSet.mem_finsetSup_iff.mpr ?_⟩
    let S : Set X' := Set.Ici y ∩ (U : Set X')
    have hS : IsUpperSet S := (IsUpperSet.Ici y).inter U.upper
    refine ⟨ClopenUpperSet.ofIsClopen (f '' S) (isClopen_discrete _)
      ((EsakiaHom.isPMorphism f).isUpperSet_image hS), Finset.mem_univ _, ?_⟩
    rw [bihimp_def, ClopenUpperSet.mem_inf_iff, ClopenUpperSet.mem_himp_iff,
      ClopenUpperSet.mem_himp_iff]
    refine ⟨fun z hyz hzW ↦ ?_, fun z hyz hzU ↦ ?_⟩
    · rw [EsakiaHom.mem_comapHeytingHom_iff, ClopenUpperSet.mem_ofIsClopen_iff] at hzW
      obtain ⟨z', ⟨hyz', hz'U⟩, hfz⟩ := hzW
      exact (hstrict.eq_of_le_of_map_eq hyz' hyz hfz) ▸ hz'U
    · rw [EsakiaHom.mem_comapHeytingHom_iff, ClopenUpperSet.mem_ofIsClopen_iff]
      exact ⟨z, ⟨hyz, hzU⟩, rfl⟩
  · rw [isStrictPMorphism_iff_isPMorphism_and_injOn_Ici]
    refine ⟨EsakiaHom.isPMorphism f, ?_⟩
    suffices hle : ∀ {y y₁ y₂ : X'}, y ≤ y₁ → y ≤ y₂ → f y₁ = f y₂ → y₁ ≤ y₂ from
      fun y y₁ hy₁ y₂ hy₂ hfy ↦ le_antisymm (hle hy₁ hy₂ hfy) (hle hy₂ hy₁ hfy.symm)
    intro y y₁ y₂ hy₁ hy₂ hfy
    by_contra hnotle
    obtain ⟨U₀, hU₀_cl, hU₀_up, hy₁U₀, hy₂U₀⟩ := PriestleySpace.priestley hnotle
    let U : ClopenUpperSet X' := ClopenUpperSet.ofIsClopen U₀ hU₀_cl hU₀_up
    have hy_top : y ∈ Finset.univ.sup (fun W : ClopenUpperSet X ↦ U ⇔ f.comapHeytingHom W) := by
      rw [hval U]; exact ClopenUpperSet.mem_top y
    obtain ⟨W, -, hyW⟩ := ClopenUpperSet.mem_finsetSup_iff.mp hy_top
    rw [bihimp_def, ClopenUpperSet.mem_inf_iff, ClopenUpperSet.mem_himp_iff,
      ClopenUpperSet.mem_himp_iff] at hyW
    have hy₁W : f y₁ ∈ W := EsakiaHom.mem_comapHeytingHom_iff.mp
      (hyW.2 y₁ hy₁ (ClopenUpperSet.mem_ofIsClopen_iff.mpr hy₁U₀))
    have hy₂W : y₂ ∈ f.comapHeytingHom W := EsakiaHom.mem_comapHeytingHom_iff.mpr (hfy ▸ hy₁W)
    exact hy₂U₀ (ClopenUpperSet.mem_ofIsClopen_iff.mp (hyW.1 y₂ hy₂ hy₂W))

private theorem comapHeytingHom_evalEsakiaIso_symm {X : Type*} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] [EsakiaSpace X] (U : ClopenUpperSet X) :
    ((EsakiaSpace.evalEsakiaIso X).symm.toEsakiaHom).comapHeytingHom U =
      HeytingSpectrum.clopenUpperSetEquiv (ClopenUpperSet X) U := by
  apply SetLike.ext
  intro P
  rw [EsakiaHom.mem_comapHeytingHom_iff, EsakiaIso.toEsakiaHom_apply,
    EsakiaSpace.mem_evalEsakiaIso_symm_iff, HeytingSpectrum.mem_clopenUpperSetEquiv_iff]

/-- Canonical Esakia morphism $\mathrm{Spec}(A) \to X$ dual to a Heyting $H_X$-algebra
$B : H_X \to A$. -/
noncomputable def EtaleAxiomAlg.baseEsakiaHom {X : EsakiaCat.{u}}
    (B : EtaleAxiomAlg (ClopenUpperSet X)) : EsakiaHom (HeytingSpectrum B.alg) X :=
  (EsakiaSpace.evalEsakiaIso X).symm.toEsakiaHom.comp (HeytingSpectrum.comap B.hom.hom)

theorem EtaleAxiomAlg.baseEsakiaHom_def {X : EsakiaCat.{u}}
    (B : EtaleAxiomAlg (ClopenUpperSet X)) :
    B.baseEsakiaHom =
      (EsakiaSpace.evalEsakiaIso X).symm.toEsakiaHom.comp (HeytingSpectrum.comap B.hom.hom) := by
  rfl

theorem EtaleAxiomAlg.comapHeytingHom_baseEsakiaHom {X : EsakiaCat.{u}}
    (B : EtaleAxiomAlg (ClopenUpperSet X)) :
    B.baseEsakiaHom.comapHeytingHom =
      (orderIsoToHeytingHom (HeytingSpectrum.clopenUpperSetEquiv B.alg)).comp B.hom.hom := by
  ext U : 1
  rw [baseEsakiaHom_def, EsakiaHom.comapHeytingHom_comp, HeytingHom.comp_apply,
    comapHeytingHom_evalEsakiaIso_symm,
    HeytingSpectrum.comapHeytingHom_comap_clopenUpperSetEquiv, HeytingHom.comp_apply,
    orderIsoToHeytingHom_apply]

theorem EtaleAxiomAlg.isStrictPMorphism_baseEsakiaHom {X : EsakiaCat.{u}}
    (B : EtaleAxiomAlg (ClopenUpperSet X)) [Finite X] : IsStrictPMorphism B.baseEsakiaHom := by
  have : Finite (ClopenUpperSet X) := (esakiaSpace_finite_iff_clopenUpperSet_finite X).mp ‹_›
  rw [isStrictPMorphism_iff_validatesEtaleAxiom_comap, comapHeytingHom_baseEsakiaHom]
  exact B.valid.of_surjective
    (orderIsoToHeytingHom (HeytingSpectrum.clopenUpperSetEquiv B.alg))
    (fun U ↦ ⟨(HeytingSpectrum.clopenUpperSetEquiv B.alg).symm U, by simp⟩) rfl

/-- Contravariant clopen-upset functor from $\mathbf{LH}_{\mathbf{E}}/X$ to
$\mathcal{V}_{(\acute{E}t)_{H_X}}$ over a finite Esakia space $X$. -/
@[expose] def esakiaLocalHomeoToAxiomAlg (X : EsakiaCat.{u}) [Finite X] :
    (EsakiaLocalHomeoOver X)ᵒᵖ ⥤ EtaleAxiomAlg (ClopenUpperSet X) where
  obj A :=
    { alg := HeytAlg.of (ClopenUpperSet A.unop.dom)
      hom := HeytAlg.ofHom A.unop.hom.hom.comapHeytingHom
      valid := (isStrictPMorphism_iff_validatesEtaleAxiom_comap A.unop.hom.hom).mp A.unop.strict }
  map {A₁ A₂} g :=
    { right := HeytAlg.ofHom g.unop.left.hom.comapHeytingHom
      w := HeytAlg.hom_ext <| by
        have hw : (g.unop.left ≫ A₁.unop.hom).hom = A₂.unop.hom.hom :=
          congrArg EsakiaCat.Hom.hom g.unop.w
        change g.unop.left.hom.comapHeytingHom.comp A₁.unop.hom.hom.comapHeytingHom =
          A₂.unop.hom.hom.comapHeytingHom
        rw [← EsakiaHom.comapHeytingHom_comp, ← EsakiaCat.hom_comp, hw] }
  map_id _ := EtaleAxiomAlg.hom_ext (HeytAlg.hom_ext EsakiaHom.comapHeytingHom_id)
  map_comp _ _ := EtaleAxiomAlg.hom_ext (HeytAlg.hom_ext (EsakiaHom.comapHeytingHom_comp _ _))

@[simp, grind =] theorem esakiaLocalHomeoToAxiomAlg_obj_alg {X : EsakiaCat.{u}}
    (A : (EsakiaLocalHomeoOver X)ᵒᵖ) [Finite X] :
    ((esakiaLocalHomeoToAxiomAlg X).obj A).alg = HeytAlg.of (ClopenUpperSet A.unop.dom) := by rfl
@[simp, grind =] theorem esakiaLocalHomeoToAxiomAlg_obj_hom {X : EsakiaCat.{u}}
    (A : (EsakiaLocalHomeoOver X)ᵒᵖ) [Finite X] :
    ((esakiaLocalHomeoToAxiomAlg X).obj A).hom =
      HeytAlg.ofHom A.unop.hom.hom.comapHeytingHom := by rfl
@[simp, grind =] theorem esakiaLocalHomeoToAxiomAlg_map_right {X : EsakiaCat.{u}}
    {A₁ A₂ : (EsakiaLocalHomeoOver X)ᵒᵖ} (g : A₁ ⟶ A₂) [Finite X] :
    ((esakiaLocalHomeoToAxiomAlg X).map g).right =
      HeytAlg.ofHom g.unop.left.hom.comapHeytingHom := by rfl

/-- Contravariant Heyting-spectrum functor from $\mathcal{V}_{(\acute{E}t)_{H_X}}$ to
$\mathbf{LH}_{\mathbf{E}}/X$ over a finite Esakia space $X$. -/
noncomputable def axiomAlgToEsakiaLocalHomeo (X : EsakiaCat.{u}) [Finite X] :
    EtaleAxiomAlg (ClopenUpperSet X) ⥤ (EsakiaLocalHomeoOver X)ᵒᵖ where
  obj B := Opposite.op
    { dom := EsakiaCat.of (HeytingSpectrum B.alg)
      hom := EsakiaCat.ofHom B.baseEsakiaHom
      strict := B.isStrictPMorphism_baseEsakiaHom }
  map {B₁ B₂} m := Opposite.op
    { left := EsakiaCat.ofHom (HeytingSpectrum.comap m.right.hom)
      w := EsakiaCat.hom_ext <| by
        have hw : m.right.hom.comp B₁.hom.hom = B₂.hom.hom :=
          congrArg HeytAlg.Hom.hom m.w
        change B₁.baseEsakiaHom.comp (HeytingSpectrum.comap m.right.hom) = B₂.baseEsakiaHom
        simp only [EtaleAxiomAlg.baseEsakiaHom_def, EsakiaHom.comp_assoc,
          ← HeytingSpectrum.comap_comp, hw] }
  map_id _ := Quiver.Hom.unop_inj (EsakiaLocalHomeoOver.hom_ext
    (EsakiaCat.hom_ext HeytingSpectrum.comap_id))
  map_comp _ _ := Quiver.Hom.unop_inj (EsakiaLocalHomeoOver.hom_ext
    (EsakiaCat.hom_ext (HeytingSpectrum.comap_comp _ _)))

private noncomputable def evalUnitIsoObj {X : EsakiaCat.{u}} [Finite X]
    (A : EsakiaLocalHomeoOver X) :
    ((axiomAlgToEsakiaLocalHomeo X).obj
      ((esakiaLocalHomeoToAxiomAlg X).obj (Opposite.op A))).unop ≅ A :=
  EsakiaLocalHomeoOver.Iso.mk
    (EsakiaCat.Iso.mk (EsakiaSpace.evalEsakiaIso A.dom).symm) <| EsakiaCat.ext fun P ↦ by
      let P' : HeytingSpectrum (ClopenUpperSet A.dom) := P
      apply EsakiaSpace.evalSpectrum_injective
      change EsakiaSpace.evalSpectrum
          (A.hom.hom ((EsakiaSpace.evalOrderIso A.dom).symm P')) =
        EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso X).symm
          (HeytingSpectrum.comap A.hom.hom.comapHeytingHom P'))
      have hA : EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso A.dom).symm P') = P' :=
        (EsakiaSpace.evalOrderIso A.dom).apply_symm_apply P'
      have hX : EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso X).symm
          (HeytingSpectrum.comap A.hom.hom.comapHeytingHom P')) =
        HeytingSpectrum.comap A.hom.hom.comapHeytingHom P' :=
        (EsakiaSpace.evalOrderIso X).apply_symm_apply _
      rw [← EsakiaSpace.comap_comapHeytingHom_evalSpectrum A.hom.hom, hA, hX]

@[simp] private theorem evalUnitIsoObj_hom_left {X : EsakiaCat.{u}} [Finite X]
    (A : EsakiaLocalHomeoOver X) :
    (evalUnitIsoObj A).hom.left =
      (EsakiaCat.Iso.mk (EsakiaSpace.evalEsakiaIso A.dom).symm).hom :=
  EsakiaLocalHomeoOver.Iso.mk_hom_left _ _

/-- Dual equivalence between strict Esakia morphisms $\mathbf{LH}_{\mathbf{E}}/X$ over a finite
Esakia space $X$ and Heyting $H_X$-algebras $\mathcal{V}_{(\acute{E}t)_{H_X}}$ validating the
étale identity. -/
noncomputable def esakiaLocalHomeoDualEquivAxiomAlg (X : EsakiaCat.{u}) [Finite X] :
    (EsakiaLocalHomeoOver X)ᵒᵖ ≌ EtaleAxiomAlg (ClopenUpperSet X) where
  functor := esakiaLocalHomeoToAxiomAlg X
  inverse := axiomAlgToEsakiaLocalHomeo X
  unitIso := NatIso.ofComponents
    (fun A ↦ (evalUnitIsoObj A.unop).op)
    (fun {A₁ A₂} g ↦ Quiver.Hom.unop_inj <| EsakiaLocalHomeoOver.hom_ext <|
      EsakiaCat.ext fun P ↦ by
        let P' : HeytingSpectrum (ClopenUpperSet A₂.unop.dom) := P
        simp only [Functor.id_map, Functor.comp_map, Iso.op_hom, unop_comp, Quiver.Hom.unop_op,
          EsakiaLocalHomeoOver.comp_left, evalUnitIsoObj_hom_left]
        apply EsakiaSpace.evalSpectrum_injective
        have h1 : EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso A₁.unop.dom).symm
            (HeytingSpectrum.comap g.unop.left.hom.comapHeytingHom P')) =
            HeytingSpectrum.comap g.unop.left.hom.comapHeytingHom P' :=
          (EsakiaSpace.evalOrderIso A₁.unop.dom).apply_symm_apply _
        have h2 : EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso A₂.unop.dom).symm P') = P' :=
          (EsakiaSpace.evalOrderIso A₂.unop.dom).apply_symm_apply P'
        change EsakiaSpace.evalSpectrum
            (g.unop.left.hom ((EsakiaSpace.evalOrderIso A₂.unop.dom).symm P')) =
          EsakiaSpace.evalSpectrum ((EsakiaSpace.evalOrderIso A₁.unop.dom).symm
            (HeytingSpectrum.comap g.unop.left.hom.comapHeytingHom P'))
        rw [h1, ← EsakiaSpace.comap_comapHeytingHom_evalSpectrum g.unop.left.hom, h2])
  counitIso := NatIso.ofComponents
    (fun B ↦ EtaleAxiomAlg.Iso.mk
      (HeytAlg.Iso.mk (HeytingSpectrum.clopenUpperSetEquiv B.alg)).symm <| by
        ext U
        change (HeytingSpectrum.clopenUpperSetEquiv B.alg).symm
          (B.baseEsakiaHom.comapHeytingHom U) = B.hom.hom U
        rw [B.comapHeytingHom_baseEsakiaHom, HeytingHom.comp_apply, orderIsoToHeytingHom_apply,
          OrderIso.symm_apply_apply])
    (fun {B₁ B₂} m ↦ EtaleAxiomAlg.hom_ext <| HeytAlg.ext fun U ↦ by
      simp only [Functor.id_map, Functor.comp_map, EtaleAxiomAlg.comp_right,
        EtaleAxiomAlg.Iso.mk_hom_right]
      change (HeytingSpectrum.clopenUpperSetEquiv B₂.alg).symm
          ((HeytingSpectrum.comap m.right.hom).comapHeytingHom U) =
        m.right.hom ((HeytingSpectrum.clopenUpperSetEquiv B₁.alg).symm U)
      apply (HeytingSpectrum.clopenUpperSetEquiv B₂.alg).injective
      rw [OrderIso.apply_symm_apply]
      conv_lhs => rw [← (HeytingSpectrum.clopenUpperSetEquiv B₁.alg).apply_symm_apply U]
      exact HeytingSpectrum.comapHeytingHom_comap_clopenUpperSetEquiv m.right.hom _)
  functor_unitIso_comp A := EtaleAxiomAlg.hom_ext <| HeytAlg.ext fun U ↦ by
    let U' : ClopenUpperSet A.unop.dom := U
    simp only [Functor.comp_obj, NatIso.ofComponents_hom_app, Iso.op_hom,
      EtaleAxiomAlg.comp_right, EtaleAxiomAlg.Iso.mk_hom_right]
    have heval : ((evalUnitIsoObj A.unop).hom.left.hom).comapHeytingHom U' =
        ((EsakiaSpace.evalEsakiaIso A.unop.dom).symm.toEsakiaHom).comapHeytingHom U' :=
      congrArg
        (fun k : EsakiaCat.of (HeytingSpectrum (ClopenUpperSet A.unop.dom)) ⟶ A.unop.dom ↦
          k.hom.comapHeytingHom U')
        (evalUnitIsoObj_hom_left A.unop)
    exact (congrArg (HeytingSpectrum.clopenUpperSetEquiv (ClopenUpperSet A.unop.dom)).symm
      (heval.trans (comapHeytingHom_evalEsakiaIso_symm U'))).trans
      ((HeytingSpectrum.clopenUpperSetEquiv (ClopenUpperSet A.unop.dom)).symm_apply_apply U')

@[simp, grind =] theorem esakiaLocalHomeoDualEquivAxiomAlg_functor
    (X : EsakiaCat.{u}) [Finite X] :
    (esakiaLocalHomeoDualEquivAxiomAlg X).functor = esakiaLocalHomeoToAxiomAlg X := by rfl
@[simp, grind =] theorem esakiaLocalHomeoDualEquivAxiomAlg_inverse
    (X : EsakiaCat.{u}) [Finite X] :
    (esakiaLocalHomeoDualEquivAxiomAlg X).inverse = axiomAlgToEsakiaLocalHomeo X := by rfl

/-- Equivalence of equational categories $\mathcal{V}_{(\acute{E}t)_H} \simeq
\mathcal{V}_{(\acute{E}t)_{H'}}$ induced by an order isomorphism $H \simeq_{\mathrm{o}} H'$. -/
def EtaleAxiomAlg.congrBase {H H' : Type u} [HeytingAlgebra H] [HeytingAlgebra H'] (e : H ≃o H') :
    EtaleAxiomAlg H ≌ EtaleAxiomAlg H' where
  functor :=
    { obj A := ⟨A.alg, HeytAlg.ofHom (orderIsoToHeytingHom e.symm) ≫ A.hom, A.valid.congr_base e⟩
      map f := ⟨f.right, by rw [Category.assoc, f.w]⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj B := ⟨B.alg, HeytAlg.ofHom (orderIsoToHeytingHom e) ≫ B.hom, by
        have he : e.symm.symm = e := OrderIso.symm_symm e
        rw [← he]
        exact B.valid.congr_base e.symm⟩
      map g := ⟨g.right, by rw [Category.assoc, g.w]⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := NatIso.ofComponents
    (fun A ↦ EtaleAxiomAlg.Iso.mk (Iso.refl A.alg) <| by
      dsimp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom]
      rw [Category.comp_id, ← Category.assoc]
      have hid : HeytAlg.ofHom (orderIsoToHeytingHom e) ≫
          HeytAlg.ofHom (orderIsoToHeytingHom e.symm) = 𝟙 (HeytAlg.of H) := by
        ext h; simp
      rw [hid, Category.id_comp])
    (fun f ↦ EtaleAxiomAlg.hom_ext <| by
      simp only [Functor.id_map, Functor.comp_map, EtaleAxiomAlg.comp_right,
        EtaleAxiomAlg.Iso.mk_hom_right, Iso.refl_hom]
      change f.right ≫ 𝟙 _ = 𝟙 _ ≫ f.right
      rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents
    (fun B ↦ EtaleAxiomAlg.Iso.mk (Iso.refl B.alg) <| by
      dsimp only [Functor.id_obj, Functor.comp_obj, Iso.refl_hom]
      rw [Category.comp_id, ← Category.assoc]
      have hid : HeytAlg.ofHom (orderIsoToHeytingHom e.symm) ≫
          HeytAlg.ofHom (orderIsoToHeytingHom e) = 𝟙 (HeytAlg.of H') := by
        ext h'; simp
      rw [hid, Category.id_comp])
    (fun g ↦ EtaleAxiomAlg.hom_ext <| by
      simp only [Functor.id_map, Functor.comp_map, EtaleAxiomAlg.comp_right,
        EtaleAxiomAlg.Iso.mk_hom_right, Iso.refl_hom]
      change g.right ≫ 𝟙 _ = 𝟙 _ ≫ g.right
      rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp A := EtaleAxiomAlg.hom_ext <| by
    simp only [Functor.comp_obj, NatIso.ofComponents_hom_app, EtaleAxiomAlg.comp_right,
      EtaleAxiomAlg.Iso.mk_hom_right, Iso.refl_hom, EtaleAxiomAlg.id_right]
    exact Category.id_comp _

/-- Dual equivalence between $\mathcal{V}_{(\acute{E}t)_H}$ for a finite Heyting algebra $H$ and
$\mathbf{LH}_{\mathbf{E}}/X_H$ over its Esakia dual space $X_H = \mathrm{Spec}(H)$. -/
noncomputable def axiomAlgDualEquivEsakiaLocalHomeo (H : Type u) [HeytingAlgebra H] [Finite H] :
    (EtaleAxiomAlg H)ᵒᵖ ≌ EsakiaLocalHomeoOver (EsakiaCat.of (HeytingSpectrum H)) :=
  have : Finite (HeytingSpectrum H) := (heytingAlgebra_finite_iff_heytingSpectrum_finite H).mp ‹_›
  (EtaleAxiomAlg.congrBase (HeytingSpectrum.clopenUpperSetEquiv H)).op.trans <|
    (esakiaLocalHomeoDualEquivAxiomAlg (EsakiaCat.of (HeytingSpectrum H))).op.symm.trans
      (CategoryTheory.opOpEquivalence (EsakiaLocalHomeoOver (EsakiaCat.of (HeytingSpectrum H))))

/-! ### Proposition 4.8: Equivalence of $\mathbf{LH}_{\mathbf{E}}/X$ and $\mathbf{S}^X$ -/

namespace EsakiaLocalHomeoOver

variable {X : EsakiaCat.{u}}

/-- Unique order-lifting transition map $f^*(x_1) \to f^*(x_2)$ along $x_1 \le x_2$ for a strict
Esakia morphism $f : Y \to X$. -/
noncomputable def fiberLift (A : EsakiaLocalHomeoOver X) {x₁ x₂ : X} (h : x₁ ≤ x₂)
    (p : {y : A.dom // A.hom y = x₁}) : {y : A.dom // A.hom y = x₂} :=
  let hex := ((isStrictPMorphism_iff.mp A.strict).2 (p.2.symm ▸ h : A.hom p.1 ≤ x₂)).exists
  ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩

theorem fiberLift_le (A : EsakiaLocalHomeoOver X) {x₁ x₂ : X} (h : x₁ ≤ x₂)
    (p : {y : A.dom // A.hom y = x₁}) : p.1 ≤ (A.fiberLift h p).1 :=
  (Classical.choose_spec
    (((isStrictPMorphism_iff.mp A.strict).2 (p.2.symm ▸ h : A.hom p.1 ≤ x₂)).exists)).1

@[simp, grind =] theorem fiberLift_hom (A : EsakiaLocalHomeoOver X) {x₁ x₂ : X} (h : x₁ ≤ x₂)
    (p : {y : A.dom // A.hom y = x₁}) : A.hom (A.fiberLift h p).1 = x₂ :=
  (A.fiberLift h p).2

/-- Characterization of `fiberLift` by the partial order on $A.\mathrm{dom}$: for $p \in f^*(x_1)$
and $q \in f^*(x_2)$ with $x_1 \le x_2$, $A.\mathrm{fiberLift}\ h\ p = q$ if and only if
$p.1 \le q.1$. -/
@[simp] theorem fiberLift_eq_iff (A : EsakiaLocalHomeoOver X) {x₁ x₂ : X} (h : x₁ ≤ x₂)
    (p : {y : A.dom // A.hom y = x₁}) (q : {y : A.dom // A.hom y = x₂}) :
    A.fiberLift h p = q ↔ p.1 ≤ q.1 := by
  refine ⟨fun heq ↦ heq ▸ A.fiberLift_le h p, fun hpq ↦ Subtype.ext ?_⟩
  exact A.strict.eq_of_le_of_map_eq (A.fiberLift_le h p) hpq ((A.fiberLift h p).2.trans q.2.symm)

@[simp, grind =] theorem fiberLift_rfl (A : EsakiaLocalHomeoOver X) {x : X}
    (p : {y : A.dom // A.hom y = x}) : A.fiberLift (le_refl x) p = p :=
  (A.fiberLift_eq_iff (le_refl x) p p).mpr le_rfl

@[simp, grind =] theorem fiberLift_trans (A : EsakiaLocalHomeoOver X) {x₁ x₂ x₃ : X}
    (h₁ : x₁ ≤ x₂) (h₂ : x₂ ≤ x₃) (p : {y : A.dom // A.hom y = x₁}) :
    A.fiberLift h₂ (A.fiberLift h₁ p) = A.fiberLift (h₁.trans h₂) p :=
  ((A.fiberLift_eq_iff (h₁.trans h₂) p _).mpr
    ((A.fiberLift_le h₁ p).trans (A.fiberLift_le h₂ (A.fiberLift h₁ p)))).symm

/-- Over a finite Esakia space $X$, every fiber
$\{y \in A.\mathrm{dom} \mid A.\mathrm{hom}(y) = x\}$ is clopen in $A.\mathrm{dom}$. -/
theorem isClopen_fiber (A : EsakiaLocalHomeoOver X) [Finite X] (x : X) :
    IsClopen {y : A.dom | A.hom y = x} := by
  have : DiscreteTopology X := discreteTopology_of_finite_priestley X
  exact (isClopen_discrete ({x} : Set X)).preimage (map_continuous A.hom.hom)

/-- Over a finite Esakia space $X$, every fiber transition map `A.fiberLift h` is continuous. -/
theorem continuous_fiberLift (A : EsakiaLocalHomeoOver X) [Finite X] {x₁ x₂ : X} (h : x₁ ≤ x₂) :
    Continuous (A.fiberLift h) := by
  have hcl₂ : IsClopen {y : A.dom | A.hom y = x₂} := A.isClopen_fiber x₂
  have : CompactSpace {y : A.dom // A.hom y = x₂} :=
    isCompact_iff_compactSpace.mp hcl₂.isClosed.isCompact
  have : T2Space A.dom := (priestleySpace_t2_and_isZeroDimensional (X := A.dom)).1
  have : TotallyDisconnectedSpace A.dom := priestleySpace_totallyDisconnectedSpace (X := A.dom)
  have hStone : IsStoneSpace {y : A.dom // A.hom y = x₂} :=
    isStoneSpace_iff_compact_t2_totallyDisconnected.mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  have hBasis : TopologicalSpace.IsTopologicalBasis
      {C : Set {y : A.dom // A.hom y = x₂} | IsClopen C} :=
    isZeroDimensional_iff.mp (isStoneSpace_iff.mp hStone).2.2
  rw [hBasis.continuous_iff]
  intro C hC
  have himg_cl : IsClopen (Subtype.val '' C : Set A.dom) :=
    ⟨hcl₂.isClosed.isClosedMap_subtype_val C hC.isClosed,
      hcl₂.isOpen.isOpenMap_subtype_val C hC.isOpen⟩
  have hlow_cl : IsClopen (lowerClosure (Subtype.val '' C : Set A.dom) : Set A.dom) :=
    EsakiaSpace.isClopen_lowerClosure_of_isClopen himg_cl
  have hpre : A.fiberLift h ⁻¹' C =
      Subtype.val ⁻¹' (lowerClosure (Subtype.val '' C : Set A.dom) : Set A.dom) := by
    ext p
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure]
    refine ⟨fun hpC ↦ ⟨(A.fiberLift h p).1, ⟨A.fiberLift h p, hpC, rfl⟩, A.fiberLift_le h p⟩,
      fun ⟨_, ⟨q, hqC, rfl⟩, hpq⟩ ↦ ?_⟩
    rwa [(A.fiberLift_eq_iff h p q).mpr hpq]
  rw [hpre]
  exact hlow_cl.isOpen.preimage continuous_subtype_val

/-- Fiber Stone space $f^{-1}(\{x\}) \in \mathbf{S}$ of an Esakia local homeomorphism over a
finite Esakia space $X$. -/
@[expose] def fiberProfinite (A : EsakiaLocalHomeoOver X) [Finite X] (x : X) : Profinite.{u} :=
  have : CompactSpace {y : A.dom // A.hom y = x} :=
    isCompact_iff_compactSpace.mp (A.isClopen_fiber x).isClosed.isCompact
  have : T2Space A.dom := (priestleySpace_t2_and_isZeroDimensional (X := A.dom)).1
  have : TotallyDisconnectedSpace A.dom := priestleySpace_totallyDisconnectedSpace (X := A.dom)
  Profinite.of {y : A.dom // A.hom y = x}

theorem coe_fiberProfinite (A : EsakiaLocalHomeoOver X) [Finite X] (x : X) :
    (A.fiberProfinite x : Type u) = {y : A.dom // A.hom y = x} := rfl

/-- Bundled `Profinite` transition morphism between fibers along $x_1 \le x_2$. -/
noncomputable def fiberProfiniteMap (A : EsakiaLocalHomeoOver X) [Finite X] {x₁ x₂ : X}
    (h : x₁ ≤ x₂) : A.fiberProfinite x₁ ⟶ A.fiberProfinite x₂ :=
  have : CompactSpace {y : A.dom // A.hom y = x₁} :=
    isCompact_iff_compactSpace.mp (A.isClopen_fiber x₁).isClosed.isCompact
  have : CompactSpace {y : A.dom // A.hom y = x₂} :=
    isCompact_iff_compactSpace.mp (A.isClopen_fiber x₂).isClosed.isCompact
  have : T2Space A.dom := (priestleySpace_t2_and_isZeroDimensional (X := A.dom)).1
  have : TotallyDisconnectedSpace A.dom := priestleySpace_totallyDisconnectedSpace (X := A.dom)
  CompHausLike.ofHom _ ⟨A.fiberLift h, A.continuous_fiberLift h⟩

@[simp, grind =] theorem fiberProfiniteMap_apply (A : EsakiaLocalHomeoOver X) [Finite X]
    {x₁ x₂ : X} (h : x₁ ≤ x₂) (p : A.fiberProfinite x₁) :
    A.fiberProfiniteMap h p = A.fiberLift h p := by rfl

/-- Bundled `Profinite` morphism on fibers over $x$ induced by a morphism $g : A \to B$ in
`EsakiaLocalHomeoOver X`. -/
def homFiberProfiniteApp {A B : EsakiaLocalHomeoOver X} (g : A ⟶ B) [Finite X] (x : X) :
    A.fiberProfinite x ⟶ B.fiberProfinite x :=
  let cm : C({y : A.dom // A.hom y = x}, {y : B.dom // B.hom y = x}) :=
    ⟨fun p ↦ ⟨g.left p.1, (congrArg (fun k ↦ k p.1) g.w).trans p.2⟩,
      ((map_continuous g.left.hom).comp continuous_subtype_val).subtype_mk
        fun p ↦ (congrArg (fun k ↦ k p.1) g.w).trans p.2⟩
  have : CompactSpace {y : A.dom // A.hom y = x} :=
    isCompact_iff_compactSpace.mp (A.isClopen_fiber x).isClosed.isCompact
  have : CompactSpace {y : B.dom // B.hom y = x} :=
    isCompact_iff_compactSpace.mp (B.isClopen_fiber x).isClosed.isCompact
  have : T2Space A.dom := (priestleySpace_t2_and_isZeroDimensional (X := A.dom)).1
  have : T2Space B.dom := (priestleySpace_t2_and_isZeroDimensional (X := B.dom)).1
  have : TotallyDisconnectedSpace A.dom := priestleySpace_totallyDisconnectedSpace (X := A.dom)
  have : TotallyDisconnectedSpace B.dom := priestleySpace_totallyDisconnectedSpace (X := B.dom)
  CompHausLike.ofHom _ cm

@[simp, grind =] theorem homFiberProfiniteApp_val {A B : EsakiaLocalHomeoOver X}
    (g : A ⟶ B) [Finite X] (x : X) (p : A.fiberProfinite x) :
    (homFiberProfiniteApp g x p).1 = g.left p.1 := by rfl

/-- Stone-space-valued fiber copresheaf $F_A : X \to \mathbf{S}$ associated to a strict Esakia
morphism $A$ over a finite Esakia space $X$. -/
@[expose] noncomputable def toPresheafObj (A : EsakiaLocalHomeoOver X) [Finite X] :
    X ⥤ Profinite.{u} where
  obj x := A.fiberProfinite x
  map u := A.fiberProfiniteMap (leOfHom u)
  map_id x := by
    ext p
    change A.fiberProfiniteMap (leOfHom (𝟙 x)) p = p
    rw [A.fiberProfiniteMap_apply]
    exact A.fiberLift_rfl p
  map_comp u v := by
    ext p
    change A.fiberProfiniteMap (leOfHom (u ≫ v)) p =
      A.fiberProfiniteMap (leOfHom v) (A.fiberProfiniteMap (leOfHom u) p)
    rw [A.fiberProfiniteMap_apply, A.fiberProfiniteMap_apply, A.fiberProfiniteMap_apply]
    exact (A.fiberLift_trans (leOfHom u) (leOfHom v) p).symm

/-- Natural transformation $F_A \to F_B$ induced by a morphism $g : A \to B$ in
`EsakiaLocalHomeoOver X`. -/
noncomputable def toPresheafMap {A B : EsakiaLocalHomeoOver X} (g : A ⟶ B) [Finite X] :
    A.toPresheafObj ⟶ B.toPresheafObj where
  app x := homFiberProfiniteApp g x
  naturality {x₁ x₂} u := by
    ext p
    let p' : {y : A.dom // A.hom y = x₁} := p
    have hle : (homFiberProfiniteApp g x₁ p').1 ≤
        (homFiberProfiniteApp g x₂ (A.fiberLift (leOfHom u) p')).1 :=
      g.left.hom.monotone' (A.fiberLift_le (leOfHom u) p')
    exact ((B.fiberLift_eq_iff (leOfHom u) (homFiberProfiniteApp g x₁ p')
      (homFiberProfiniteApp g x₂ (A.fiberLift (leOfHom u) p'))).mpr hle).symm

end EsakiaLocalHomeoOver

/-- Fiber functor $\Phi : \mathbf{LH}_{\mathbf{E}}/X \to \mathbf{S}^X$ sending a strict Esakia
morphism $f : Y \to X$ over a finite Esakia space $X$ to its Stone-space-valued fiber copresheaf
$x \mapsto f^{-1}(\{x\})$. -/
@[expose] noncomputable def esakiaToStonePresheaf (X : EsakiaCat.{u}) [Finite X] :
    EsakiaLocalHomeoOver X ⥤ (X ⥤ Profinite.{u}) where
  obj A := A.toPresheafObj
  map g := EsakiaLocalHomeoOver.toPresheafMap g
  map_id A := by
    ext x p
    exact Subtype.ext (congrArg (fun k : A.dom ⟶ A.dom ↦ k p.1) (EsakiaLocalHomeoOver.id_left A))
  map_comp {A B C} f g := by
    ext x p
    exact Subtype.ext
      (congrArg (fun k : A.dom ⟶ C.dom ↦ k p.1) (EsakiaLocalHomeoOver.comp_left f g))

theorem esakiaToStonePresheaf_obj_obj {X : EsakiaCat.{u}} (A : EsakiaLocalHomeoOver X)
    [Finite X] (x : X) :
    ((esakiaToStonePresheaf X).obj A).obj x = A.fiberProfinite x := rfl

@[simp, grind =] theorem esakiaToStonePresheaf_obj_map_apply {X : EsakiaCat.{u}}
    (A : EsakiaLocalHomeoOver X) [Finite X] {x₁ x₂ : X} (u : x₁ ⟶ x₂)
    (p : A.fiberProfinite x₁) :
    ((esakiaToStonePresheaf X).obj A).map u p = A.fiberLift (leOfHom u) p :=
  A.fiberProfiniteMap_apply (leOfHom u) p

@[simp, grind =] theorem esakiaToStonePresheaf_map_app_val {X : EsakiaCat.{u}}
    {A B : EsakiaLocalHomeoOver X} (g : A ⟶ B) [Finite X] (x : X)
    (p : A.fiberProfinite x) :
    (((esakiaToStonePresheaf X).map g).app x p).1 = g.left p.1 := by
  exact EsakiaLocalHomeoOver.homFiberProfiniteApp_val g x p

/-- Total space $\int F = \coprod_{x \in X} F(x)$ of the Grothendieck construction for a
Stone-space-valued copresheaf $F : X \to \mathbf{S}$, defined as a dedicated structure so its
Grothendieck partial order stays disjoint from `Sigma.instPartialOrder`. -/
@[ext]
structure GrothendieckSpace {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u}) where
  /-- Base point in $X$. -/
  fst : X
  /-- Element of the Stone fiber $F(\mathrm{fst})$. -/
  snd : F.obj fst

namespace GrothendieckSpace

variable {X : EsakiaCat.{u}}

/-- Canonical fiber inclusion $F(x) \to \int F$. -/
@[expose] def mkFiber (F : X ⥤ Profinite.{u}) (x : X) (ξ : F.obj x) : GrothendieckSpace F :=
  ⟨x, ξ⟩

theorem mkFiber_def (F : X ⥤ Profinite.{u}) (x : X) : mkFiber F x = fun ξ ↦ ⟨x, ξ⟩ := by rfl
@[simp, grind =] theorem mkFiber_fst (F : X ⥤ Profinite.{u}) (x : X) (ξ : F.obj x) :
    (mkFiber F x ξ).fst = x := by rfl
@[simp, grind =] theorem mkFiber_snd (F : X ⥤ Profinite.{u}) (x : X) (ξ : F.obj x) :
    (mkFiber F x ξ).snd = ξ := by rfl

/-- Canonical bijection between `GrothendieckSpace F` and the dependent sum $\Sigma x, F(x)$. -/
def equivSigma (F : X ⥤ Profinite.{u}) : GrothendieckSpace F ≃ Σ x : X, F.obj x where
  toFun p := ⟨p.fst, p.snd⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equivSigma_apply (F : X ⥤ Profinite.{u}) (p : GrothendieckSpace F) :
    equivSigma F p = ⟨p.fst, p.snd⟩ := by rfl
@[simp, grind =] theorem equivSigma_symm_apply (F : X ⥤ Profinite.{u}) (p : Σ x : X, F.obj x) :
    (equivSigma F).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Disjoint-union Stone topology on `GrothendieckSpace F`, induced from $\Sigma x, F(x)$. -/
instance instTopologicalSpace (F : X ⥤ Profinite.{u}) : TopologicalSpace (GrothendieckSpace F) :=
  TopologicalSpace.induced (equivSigma F) instTopologicalSpaceSigma

/-- Canonical homeomorphism between `GrothendieckSpace F` and the topological coproduct
$\Sigma x : X, F(x)$. -/
def homeomorphSigma (F : X ⥤ Profinite.{u}) : GrothendieckSpace F ≃ₜ Σ x : X, F.obj x where
  toEquiv := equivSigma F
  continuous_toFun := continuous_iff_le_induced.mpr le_rfl
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =] theorem homeomorphSigma_apply (F : X ⥤ Profinite.{u}) (p : GrothendieckSpace F) :
    homeomorphSigma F p = ⟨p.fst, p.snd⟩ := by rfl
@[simp, grind =] theorem homeomorphSigma_symm_apply (F : X ⥤ Profinite.{u})
    (p : Σ x : X, F.obj x) : (homeomorphSigma F).symm p = ⟨p.1, p.2⟩ := by rfl

theorem continuous_mkFiber (F : X ⥤ Profinite.{u}) (x : X) : Continuous (mkFiber F x) :=
  (homeomorphSigma F).symm.continuous.comp continuous_sigmaMk

@[simp, grind =] theorem isOpen_iff {F : X ⥤ Profinite.{u}} {S : Set (GrothendieckSpace F)} :
    IsOpen S ↔ ∀ x : X, IsOpen (mkFiber F x ⁻¹' S) := by
  rw [← (homeomorphSigma F).symm.isOpen_preimage, isOpen_sigma_iff]
  rfl

@[simp, grind =] theorem isClosed_iff {F : X ⥤ Profinite.{u}} {S : Set (GrothendieckSpace F)} :
    IsClosed S ↔ ∀ x : X, IsClosed (mkFiber F x ⁻¹' S) := by
  simp only [← isOpen_compl_iff, isOpen_iff]; rfl

@[simp, grind =] theorem isClopen_iff {F : X ⥤ Profinite.{u}} {S : Set (GrothendieckSpace F)} :
    IsClopen S ↔ ∀ x : X, IsClopen (mkFiber F x ⁻¹' S) := by
  rw [IsClopen, isClosed_iff, isOpen_iff, ← forall_and]
  rfl

theorem continuous_iff {F : X ⥤ Profinite.{u}} {Z : Type*} [TopologicalSpace Z]
    {g : GrothendieckSpace F → Z} :
    Continuous g ↔ ∀ x : X, Continuous (g ∘ mkFiber F x) := by
  simp only [continuous_def, isOpen_iff, Set.preimage_comp]
  exact ⟨fun h x U hU ↦ h U hU x, fun h U hU x ↦ h x U hU⟩

/-- Over a finite base $X$, `GrothendieckSpace F` is compact. -/
instance instCompactSpace (F : X ⥤ Profinite.{u}) [Finite X] :
    CompactSpace (GrothendieckSpace F) :=
  (homeomorphSigma F).symm.compactSpace

/-- Grothendieck partial order on $\int F$: $(x_1, \xi_1) \le (x_2, \xi_2)$ iff $x_1 \le x_2$ and
$F(x_1 \le x_2)(\xi_1) = \xi_2$. -/
instance instPartialOrder (F : X ⥤ Profinite.{u}) : PartialOrder (GrothendieckSpace F) where
  le p q := ∃ h : p.fst ≤ q.fst, F.map (homOfLE h) p.snd = q.snd
  le_refl p := ⟨le_rfl, by simp⟩
  le_trans p q r := by
    rintro ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩
    refine ⟨h₁.trans h₂, ?_⟩
    have hcomp : homOfLE (h₁.trans h₂) = homOfLE h₁ ≫ homOfLE h₂ := rfl
    rw [hcomp, F.map_comp]
    change (F.map (homOfLE h₂)) ((F.map (homOfLE h₁)) p.snd) = r.snd
    rw [heq₁, heq₂]
  le_antisymm p q := by
    rintro ⟨h₁, heq₁⟩ ⟨h₂, _⟩
    obtain ⟨x, ξ₁⟩ := p
    obtain ⟨y, ξ₂⟩ := q
    have hxy : x = y := le_antisymm h₁ h₂
    subst hxy
    congr 1
    simpa using heq₁

theorem le_def {F : X ⥤ Profinite.{u}} (p q : GrothendieckSpace F) :
    (p ≤ q) = (∃ h : p.fst ≤ q.fst, F.map (homOfLE h) p.snd = q.snd) := by rfl

@[simp, grind =] theorem le_iff {F : X ⥤ Profinite.{u}} {p q : GrothendieckSpace F} :
    p ≤ q ↔ ∃ h : p.fst ≤ q.fst, F.map (homOfLE h) p.snd = q.snd := by rfl

/-- Priestley separation on `GrothendieckSpace F`. -/
instance instPriestleySpace (F : X ⥤ Profinite.{u}) : PriestleySpace (GrothendieckSpace F) where
  priestley {p q} hpq := by
    by_cases h : p.fst ≤ q.fst
    · have hne : F.map (homOfLE h) p.snd ≠ q.snd := fun heq ↦ hpq ⟨h, heq⟩
      have hTS : TotallySeparatedSpace (F.obj q.fst) :=
        totallyDisconnectedSpace_iff_totallySeparatedSpace.mp inferInstance
      obtain ⟨C₀, hC₀, hpC₀, hqC₀⟩ := totallySeparatedSpace_iff_exists_isClopen.mp hTS hne
      refine ⟨{r | ∀ h' : r.fst ≤ q.fst, F.map (homOfLE h') r.snd ∈ C₀}, ?_, ?_, ?_, ?_⟩
      · rw [isClopen_iff]
        intro x
        by_cases hx : x ≤ q.fst
        · have heq : mkFiber F x ⁻¹' {r | ∀ h' : r.fst ≤ q.fst, F.map (homOfLE h') r.snd ∈ C₀} =
              (F.map (homOfLE hx)) ⁻¹' C₀ :=
            Set.ext fun _ ↦ ⟨fun h' ↦ h' hx, fun h' _ ↦ h'⟩
          rw [heq]
          exact hC₀.preimage (F.map (homOfLE hx)).hom.hom.continuous
        · have heq : mkFiber F x ⁻¹' {r | ∀ h' : r.fst ≤ q.fst, F.map (homOfLE h') r.snd ∈ C₀} =
              Set.univ :=
            Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ h' ↦ False.elim (hx h')⟩
          rw [heq]
          exact isClopen_univ
      · rintro r₁ r₂ ⟨hr, hmap⟩ hr₁ h₂
        have hcomp : homOfLE (hr.trans h₂) = homOfLE hr ≫ homOfLE h₂ := rfl
        have hval := hr₁ (hr.trans h₂)
        rw [hcomp, F.map_comp] at hval
        change (F.map (homOfLE h₂)) ((F.map (homOfLE hr)) r₁.snd) ∈ C₀ at hval
        rwa [hmap] at hval
      · intro _; exact hpC₀
      · intro hq_mem
        exact hqC₀ (by simpa using hq_mem le_rfl)
    · refine ⟨{r | p.fst ≤ r.fst}, ?_, fun r₁ r₂ ⟨hr, _⟩ hp₁ ↦ hp₁.trans hr, le_rfl, h⟩
      rw [isClopen_iff]
      intro x
      by_cases hx : p.fst ≤ x
      · convert isClopen_univ; ext ξ; simp [hx]
      · convert isClopen_empty; ext ξ; simp [hx]

/-- Over a finite Esakia space $X$, `GrothendieckSpace F` is an Esakia space. -/
instance instEsakiaSpace (F : X ⥤ Profinite.{u}) [Finite X] :
    EsakiaSpace (GrothendieckSpace F) where
  isClopen_lowerClosure {C} hC := by
    rw [isClopen_iff] at hC ⊢
    intro x
    have heq : mkFiber F x ⁻¹' (lowerClosure C : Set (GrothendieckSpace F)) =
        ⋃ (z : X) (h : x ≤ z), (F.map (homOfLE h)) ⁻¹' (mkFiber F z ⁻¹' C) := by
      ext ξ
      simp only [Set.mem_preimage, SetLike.mem_coe, mem_lowerClosure, le_iff, mkFiber_fst,
        mkFiber_snd, Set.mem_iUnion]
      refine ⟨fun ⟨⟨z, ζ⟩, hqC, hxz, hmap⟩ ↦ ⟨z, hxz, ?_⟩,
        fun ⟨z, hxz, hzC⟩ ↦ ⟨⟨z, F.map (homOfLE hxz) ξ⟩, hzC, hxz, rfl⟩⟩
      dsimp only at hxz hmap
      have hmk : mkFiber F z (F.map (homOfLE hxz) ξ) = ⟨z, ζ⟩ :=
        congrArg (mkFiber F z) hmap
      rwa [hmk]
    rw [heq]
    exact isClopen_iUnion_of_finite fun z ↦
      isClopen_iUnion_of_finite fun h ↦
        (hC z).preimage (F.map (homOfLE h)).hom.hom.continuous

/-- Canonical projection $\pi_F : \int F \to X$. -/
def proj (F : X ⥤ Profinite.{u}) : GrothendieckSpace F → X := GrothendieckSpace.fst

theorem proj_def (F : X ⥤ Profinite.{u}) : proj F = GrothendieckSpace.fst := by rfl
@[simp, grind =] theorem proj_apply (F : X ⥤ Profinite.{u}) (p : GrothendieckSpace F) :
    proj F p = p.fst := by rfl

theorem continuous_proj (F : X ⥤ Profinite.{u}) : Continuous (proj F) :=
  continuous_iff.mpr fun _ ↦ continuous_const

theorem isStrictPMorphism_proj (F : X ⥤ Profinite.{u}) : IsStrictPMorphism (proj F) := by
  rw [isStrictPMorphism_iff]
  refine ⟨fun _ _ ⟨h, _⟩ ↦ h, fun p y hpy ↦ ?_⟩
  refine ⟨⟨y, F.map (homOfLE hpy) p.snd⟩, ⟨⟨hpy, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨y', ζ⟩ ⟨⟨_, hmap⟩, hy'⟩
  dsimp [proj] at hy'
  subst hy'
  congr 1
  exact hmap.symm

/-- Bundled Esakia morphism $\pi_F : \int F \to X$. -/
def projEsakiaHom (F : X ⥤ Profinite.{u}) : EsakiaHom (GrothendieckSpace F) X :=
  EsakiaHom.ofIsPMorphism (continuous_proj F) (isStrictPMorphism_proj F).isPMorphism

theorem coe_projEsakiaHom (F : X ⥤ Profinite.{u}) : ⇑(projEsakiaHom F) = proj F :=
  EsakiaHom.coe_ofIsPMorphism _ _

@[simp, grind =] theorem projEsakiaHom_apply (F : X ⥤ Profinite.{u}) (p : GrothendieckSpace F) :
    projEsakiaHom F p = p.fst :=
  EsakiaHom.ofIsPMorphism_apply _ _ p

/-- Action of a natural transformation $\gamma : F_1 \to F_2$ on Grothendieck spaces. -/
@[expose] def map {F₁ F₂ : X ⥤ Profinite.{u}} (γ : F₁ ⟶ F₂) (p : GrothendieckSpace F₁) :
    GrothendieckSpace F₂ :=
  ⟨p.fst, γ.app p.fst p.snd⟩

theorem map_def {F₁ F₂ : X ⥤ Profinite.{u}} (γ : F₁ ⟶ F₂) (p : GrothendieckSpace F₁) :
    map γ p = ⟨p.fst, γ.app p.fst p.snd⟩ := by rfl
@[simp, grind =] theorem map_fst {F₁ F₂ : X ⥤ Profinite.{u}} (γ : F₁ ⟶ F₂)
    (p : GrothendieckSpace F₁) : (map γ p).fst = p.fst := by rfl
@[simp, grind =] theorem map_snd {F₁ F₂ : X ⥤ Profinite.{u}} (γ : F₁ ⟶ F₂)
    (p : GrothendieckSpace F₁) : (map γ p).snd = γ.app p.fst p.snd := by rfl

/-- Bundled continuous order-preserving map $\int \gamma : \int F_1 \to \int F_2$. -/
def continuousOrderHomMap {F₁ F₂ : X ⥤ Profinite.{u}} (γ : F₁ ⟶ F₂) :
    GrothendieckSpace F₁ →Co GrothendieckSpace F₂ where
  toFun := map γ
  monotone' := by
    rintro p q ⟨h, hmap⟩
    refine ⟨h, ?_⟩
    have hnat : (γ.app p.fst ≫ F₂.map (homOfLE h)) p.snd =
        (F₁.map (homOfLE h) ≫ γ.app q.fst) p.snd :=
      congrArg (fun k ↦ k p.snd) (γ.naturality (homOfLE h)).symm
    change (F₂.map (homOfLE h)) ((γ.app p.fst) p.snd) = (γ.app q.fst) q.snd
    rw [← hmap]
    exact hnat
  continuous_toFun := continuous_iff.mpr fun x ↦
    (continuous_mkFiber F₂ x).comp (γ.app x).hom.hom.continuous

@[simp, grind =] theorem continuousOrderHomMap_apply {F₁ F₂ : X ⥤ Profinite.{u}} (γ : F₁ ⟶ F₂)
    (p : GrothendieckSpace F₁) : continuousOrderHomMap γ p = map γ p := by rfl

/-- Bundled Esakia morphism $\int \gamma : \int F_1 \to \int F_2$. -/
def mapEsakiaHom {F₁ F₂ : X ⥤ Profinite.{u}} (γ : F₁ ⟶ F₂) :
    EsakiaHom (GrothendieckSpace F₁) (GrothendieckSpace F₂) :=
  EsakiaHom.ofIsPMorphism (map_continuous (continuousOrderHomMap γ))
    (IsStrictPMorphism.of_comp (isStrictPMorphism_proj F₁) (isStrictPMorphism_proj F₂)
      (continuousOrderHomMap γ).monotone' (fun _ ↦ rfl)).isPMorphism

@[simp, grind =] theorem mapEsakiaHom_apply {F₁ F₂ : X ⥤ Profinite.{u}} (γ : F₁ ⟶ F₂)
    (p : GrothendieckSpace F₁) : mapEsakiaHom γ p = map γ p :=
  (EsakiaHom.ofIsPMorphism_apply _ _ p).trans (continuousOrderHomMap_apply γ p)

end GrothendieckSpace

/-- Grothendieck construction functor $\Psi : \mathbf{S}^X \to \mathbf{LH}_{\mathbf{E}}/X$ sending
a Stone copresheaf $F : X \to \mathbf{S}$ over a finite Esakia space $X$ to its canonical strict
projection $\pi_F : \coprod_{x \in X} F(x) \to X$. -/
@[expose] def stonePresheafToEsakia (X : EsakiaCat.{u}) [Finite X] :
    (X ⥤ Profinite.{u}) ⥤ EsakiaLocalHomeoOver X where
  obj F :=
    { dom := EsakiaCat.of (GrothendieckSpace F)
      hom := EsakiaCat.ofHom (GrothendieckSpace.projEsakiaHom F)
      strict := (GrothendieckSpace.coe_projEsakiaHom F).symm ▸
        GrothendieckSpace.isStrictPMorphism_proj F }
  map γ :=
    { left := EsakiaCat.ofHom (GrothendieckSpace.mapEsakiaHom γ)
      w := EsakiaCat.ext fun p ↦ by
        change GrothendieckSpace.projEsakiaHom _ (GrothendieckSpace.mapEsakiaHom γ p) =
          GrothendieckSpace.projEsakiaHom _ p
        simp }
  map_id _ := EsakiaLocalHomeoOver.hom_ext <| EsakiaCat.ext fun p ↦ by
    change GrothendieckSpace.mapEsakiaHom _ p = p
    rw [GrothendieckSpace.mapEsakiaHom_apply]
    ext <;> rfl
  map_comp f g := EsakiaLocalHomeoOver.hom_ext <| EsakiaCat.ext fun p ↦ by
    change GrothendieckSpace.mapEsakiaHom (f ≫ g) p =
      GrothendieckSpace.mapEsakiaHom g (GrothendieckSpace.mapEsakiaHom f p)
    simp only [GrothendieckSpace.mapEsakiaHom_apply]
    ext <;> rfl

theorem stonePresheafToEsakia_obj_dom {X : EsakiaCat.{u}} (F : X ⥤ Profinite.{u}) [Finite X] :
    ((stonePresheafToEsakia X).obj F).dom = EsakiaCat.of (GrothendieckSpace F) := rfl

@[simp, grind =] theorem stonePresheafToEsakia_obj_hom_apply {X : EsakiaCat.{u}}
    (F : X ⥤ Profinite.{u}) [Finite X] (p : GrothendieckSpace F) :
    ((stonePresheafToEsakia X).obj F).hom p = p.fst :=
  GrothendieckSpace.projEsakiaHom_apply F p

@[simp, grind =] theorem stonePresheafToEsakia_map_left_apply {X : EsakiaCat.{u}}
    {F₁ F₂ : X ⥤ Profinite.{u}} (γ : F₁ ⟶ F₂) [Finite X] (p : GrothendieckSpace F₁) :
    ((stonePresheafToEsakia X).map γ).left p = GrothendieckSpace.map γ p :=
  GrothendieckSpace.mapEsakiaHom_apply γ p

private noncomputable def grothendieckUnitEsakiaIso {X : EsakiaCat.{u}} [Finite X]
    (A : EsakiaLocalHomeoOver X) :
    EsakiaIso A.dom (GrothendieckSpace ((esakiaToStonePresheaf X).obj A)) := by
  let ΦA := (esakiaToStonePresheaf X).obj A
  let toFun : A.dom → GrothendieckSpace ΦA := fun y ↦ ⟨A.hom y, ⟨y, rfl⟩⟩
  let invFun : GrothendieckSpace ΦA → A.dom := fun p ↦ p.snd.1
  have hleft : Function.LeftInverse invFun toFun := fun _ ↦ rfl
  have hright : Function.RightInverse invFun toFun := fun ⟨_, ⟨_, hy⟩⟩ ↦ by subst hy; rfl
  have hcont_inv : Continuous invFun :=
    (GrothendieckSpace.continuous_iff (F := ΦA)).mpr fun _ ↦ continuous_subtype_val
  have hbij_inv : Function.Bijective invFun := ⟨hright.injective, hleft.surjective⟩
  have : T2Space A.dom := (priestleySpace_t2_and_isZeroDimensional (X := A.dom)).1
  let homeo := (homeomorphOfContinuousBijective hcont_inv hbij_inv).symm
  exact
    { toEquiv :=
        { toFun := toFun
          invFun := invFun
          left_inv := hleft
          right_inv := hright }
      map_rel_iff' := fun {y₁ y₂} ↦ by
        rw [GrothendieckSpace.le_iff]
        refine ⟨fun ⟨h, hlift⟩ ↦ ?_, fun hy ↦ ⟨A.hom.hom.monotone' hy, ?_⟩⟩
        · exact (A.fiberLift_eq_iff h ⟨y₁, rfl⟩ ⟨y₂, rfl⟩).mp hlift
        · exact (A.fiberLift_eq_iff (A.hom.hom.monotone' hy) ⟨y₁, rfl⟩ ⟨y₂, rfl⟩).mpr hy
      continuous_toFun := by
        have heq : toFun = ⇑homeo := funext fun y ↦ by
          apply hbij_inv.1
          rw [hleft y, ← homeomorphOfContinuousBijective_apply hcont_inv hbij_inv (homeo y)]
          exact ((homeomorphOfContinuousBijective hcont_inv hbij_inv).apply_symm_apply y).symm
        rw [heq]; exact homeo.continuous_toFun
      continuous_invFun := hcont_inv }

@[simp] private theorem grothendieckUnitEsakiaIso_apply {X : EsakiaCat.{u}} [Finite X]
    (A : EsakiaLocalHomeoOver X) (y : A.dom) :
    grothendieckUnitEsakiaIso A y = ⟨A.hom y, ⟨y, rfl⟩⟩ := rfl

private theorem grothendieckSpace_fiber_ext {X : EsakiaCat.{u}} [Finite X]
    (B : EsakiaLocalHomeoOver X) {x₁ x₂ : X}
    {s₁ : B.fiberProfinite x₁} {s₂ : B.fiberProfinite x₂}
    (hx : x₁ = x₂) (hs : s₁.1 = s₂.1) :
    (⟨x₁, s₁⟩ : GrothendieckSpace ((esakiaToStonePresheaf X).obj B)) = ⟨x₂, s₂⟩ := by
  subst hx
  exact congrArg (GrothendieckSpace.mk x₁) (Subtype.ext hs)

private noncomputable def grothendieckUnitIsoObj {X : EsakiaCat.{u}} [Finite X]
    (A : EsakiaLocalHomeoOver X) :
    A ≅ (esakiaToStonePresheaf X ⋙ stonePresheafToEsakia X).obj A :=
  EsakiaLocalHomeoOver.Iso.mk (EsakiaCat.Iso.mk (grothendieckUnitEsakiaIso A)) <|
    EsakiaCat.ext fun y ↦ by
      change ((stonePresheafToEsakia X).obj ((esakiaToStonePresheaf X).obj A)).hom
        (grothendieckUnitEsakiaIso A y) = A.hom y
      exact (stonePresheafToEsakia_obj_hom_apply ((esakiaToStonePresheaf X).obj A) _).trans
        (congrArg GrothendieckSpace.fst (grothendieckUnitEsakiaIso_apply A y))

@[simp] private theorem grothendieckUnitIsoObj_hom_left {X : EsakiaCat.{u}} [Finite X]
    (A : EsakiaLocalHomeoOver X) :
    (grothendieckUnitIsoObj A).hom.left = (EsakiaCat.Iso.mk (grothendieckUnitEsakiaIso A)).hom :=
  EsakiaLocalHomeoOver.Iso.mk_hom_left _ _

private noncomputable def grothendieckCounitHomeo {X : EsakiaCat.{u}} [Finite X]
    (F : X ⥤ Profinite.{u}) (x : X) :
    (((stonePresheafToEsakia X).obj F).fiberProfinite x : Type u) ≃ₜ F.obj x := by
  let Fib := (((stonePresheafToEsakia X).obj F).fiberProfinite x : Type u)
  let invFun : F.obj x → Fib := fun ξ ↦
    ⟨GrothendieckSpace.mkFiber F x ξ, stonePresheafToEsakia_obj_hom_apply F _⟩
  have hcont_inv : Continuous invFun :=
    (GrothendieckSpace.continuous_mkFiber F x).subtype_mk fun _ ↦
      stonePresheafToEsakia_obj_hom_apply F _
  let toFun : Fib → F.obj x := fun p ↦
    F.map (homOfLE ((stonePresheafToEsakia_obj_hom_apply F p.1).symm.trans p.2).le) p.1.snd
  have hleft : Function.LeftInverse toFun invFun := fun ξ ↦ by
    change (F.map (𝟙 x)) ξ = ξ; simp
  have hright : Function.RightInverse toFun invFun := by
    rintro ⟨q, hq⟩
    have hyx : q.fst = x := (stonePresheafToEsakia_obj_hom_apply F q).symm.trans hq
    rcases q with ⟨y, ζ⟩
    dsimp at hyx
    subst hyx
    apply Subtype.ext
    change GrothendieckSpace.mk y ((F.map (𝟙 y)) ζ) = GrothendieckSpace.mk y ζ
    congr 1
    simp
  have hbij_inv : Function.Bijective invFun := ⟨hleft.injective, hright.surjective⟩
  have : T2Space (GrothendieckSpace F) :=
    (priestleySpace_t2_and_isZeroDimensional (X := GrothendieckSpace F)).1
  let homeo := (homeomorphOfContinuousBijective hcont_inv hbij_inv).symm
  exact
    { toEquiv :=
        { toFun := toFun
          invFun := invFun
          left_inv := hright
          right_inv := hleft }
      continuous_toFun := by
        have heq : toFun = ⇑homeo := funext fun p ↦ by
          apply hleft.injective
          rw [hright p, ← homeomorphOfContinuousBijective_apply hcont_inv hbij_inv (homeo p)]
          exact ((homeomorphOfContinuousBijective hcont_inv hbij_inv).apply_symm_apply p).symm
        rw [heq]; exact homeo.continuous_toFun
      continuous_invFun := hcont_inv }

private theorem grothendieckCounitHomeo_eq_of_mk {X : EsakiaCat.{u}} [Finite X]
    (F : X ⥤ Profinite.{u}) (x : X)
    (p : ((stonePresheafToEsakia X).obj F).fiberProfinite x) (ξ : F.obj x)
    (hp : (p.1 : GrothendieckSpace F) = ⟨x, ξ⟩) :
    grothendieckCounitHomeo F x p = ξ := by
  have hsymm : p = (grothendieckCounitHomeo F x).symm ξ := Subtype.ext hp
  rw [hsymm]
  exact (grothendieckCounitHomeo F x).apply_symm_apply ξ

/-- Equivalence of categories between Esakia local homeomorphisms $\mathbf{LH}_{\mathbf{E}}/X$
over a finite Esakia space $X$ and Stone-space-valued copresheaves $\mathbf{S}^X$
(`X ⥤ Profinite`). -/
noncomputable def esakiaLocalHomeoEquivStonePresheaf (X : EsakiaCat.{u}) [Finite X] :
    EsakiaLocalHomeoOver X ≌ (X ⥤ Profinite.{u}) where
  functor := esakiaToStonePresheaf X
  inverse := stonePresheafToEsakia X
  unitIso := NatIso.ofComponents
    (fun A ↦ grothendieckUnitIsoObj A)
    (fun {A B} g ↦ EsakiaLocalHomeoOver.hom_ext <| EsakiaCat.ext fun y ↦ by
      simp only [Functor.id_map, Functor.comp_map, EsakiaLocalHomeoOver.comp_left,
        grothendieckUnitIsoObj_hom_left]
      change grothendieckUnitEsakiaIso B (g.left y) =
        ((stonePresheafToEsakia X).map ((esakiaToStonePresheaf X).map g)).left
          (grothendieckUnitEsakiaIso A y)
      rw [stonePresheafToEsakia_map_left_apply, grothendieckUnitEsakiaIso_apply,
        grothendieckUnitEsakiaIso_apply]
      exact grothendieckSpace_fiber_ext B (congrArg (fun k ↦ k y) g.w)
        (esakiaToStonePresheaf_map_app_val g (A.hom y) ⟨y, rfl⟩).symm)
  counitIso := NatIso.ofComponents
    (fun F ↦ NatIso.ofComponents
      (fun x ↦ CompHausLike.isoOfHomeo (grothendieckCounitHomeo F x))
      (fun {x₁ x₂} u ↦ by
        ext p
        let p' : ((stonePresheafToEsakia X).obj F).fiberProfinite x₁ := p
        let q : GrothendieckSpace F := p'.1
        have hq : (p'.1 : GrothendieckSpace F) = q := rfl
        have hyx : q.fst = x₁ := (stonePresheafToEsakia_obj_hom_apply F p'.1).symm.trans p'.2
        rcases q with ⟨y, ζ⟩
        dsimp at hyx
        subst hyx
        let r : ((stonePresheafToEsakia X).obj F).fiberProfinite x₂ :=
          ⟨GrothendieckSpace.mkFiber F x₂ (F.map u ζ), stonePresheafToEsakia_obj_hom_apply F _⟩
        have hpr : (p'.1 : GrothendieckSpace F) ≤ (r.1 : GrothendieckSpace F) :=
          hq.symm ▸ (GrothendieckSpace.le_iff (F := F)).mpr ⟨leOfHom u, rfl⟩
        have hlift : ((stonePresheafToEsakia X).obj F).fiberProfiniteMap (leOfHom u) p' = r := by
          rw [EsakiaLocalHomeoOver.fiberProfiniteMap_apply]
          exact (((stonePresheafToEsakia X).obj F).fiberLift_eq_iff (leOfHom u) p' r).mpr hpr
        change grothendieckCounitHomeo F x₂
            (((stonePresheafToEsakia X).obj F).fiberProfiniteMap (leOfHom u) p') =
          F.map u (grothendieckCounitHomeo F y p')
        rw [hlift, grothendieckCounitHomeo_eq_of_mk F x₂ r (F.map u ζ) rfl,
          grothendieckCounitHomeo_eq_of_mk F y p' ζ hq]))
    (fun {F₁ F₂} γ ↦ by
      ext x p
      let p' : ((stonePresheafToEsakia X).obj F₁).fiberProfinite x := p
      let q : GrothendieckSpace F₁ := p'.1
      have hq : (p'.1 : GrothendieckSpace F₁) = q := rfl
      have hyx : q.fst = x := (stonePresheafToEsakia_obj_hom_apply F₁ p'.1).symm.trans p'.2
      rcases q with ⟨y, ζ⟩
      dsimp at hyx
      subst hyx
      let p₂ := (((esakiaToStonePresheaf X).map ((stonePresheafToEsakia X).map γ)).app y) p'
      have hp₂ : (p₂.1 : GrothendieckSpace F₂) = ⟨y, γ.app y ζ⟩ := by
        have h1 := esakiaToStonePresheaf_map_app_val ((stonePresheafToEsakia X).map γ) y p'
        have h2 := stonePresheafToEsakia_map_left_apply γ p'.1
        exact h1.trans (h2.trans (by rw [hq]; rfl))
      change grothendieckCounitHomeo F₂ y p₂ = γ.app y (grothendieckCounitHomeo F₁ y p')
      rw [grothendieckCounitHomeo_eq_of_mk F₂ y p₂ (γ.app y ζ) hp₂,
        grothendieckCounitHomeo_eq_of_mk F₁ y p' ζ hq])
  functor_unitIso_comp A := by
    ext x p
    rcases p with ⟨y, rfl⟩
    simp only [Functor.comp_obj, NatIso.ofComponents_hom_app, NatTrans.comp_app, NatTrans.id_app]
    let p₂ := (((esakiaToStonePresheaf X).map (grothendieckUnitIsoObj A).hom).app (A.hom y))
      ⟨y, rfl⟩
    have hp₂ : (p₂.1 : GrothendieckSpace ((esakiaToStonePresheaf X).obj A)) =
        ⟨A.hom y, ⟨y, rfl⟩⟩ := by
      have h1 := esakiaToStonePresheaf_map_app_val (grothendieckUnitIsoObj A).hom (A.hom y)
        ⟨y, rfl⟩
      rw [grothendieckUnitIsoObj_hom_left] at h1
      exact h1
    exact grothendieckCounitHomeo_eq_of_mk ((esakiaToStonePresheaf X).obj A) (A.hom y) p₂
      ⟨y, rfl⟩ hp₂

@[simp, grind =] theorem esakiaLocalHomeoEquivStonePresheaf_functor
    (X : EsakiaCat.{u}) [Finite X] :
    (esakiaLocalHomeoEquivStonePresheaf X).functor = esakiaToStonePresheaf X := by rfl

@[simp, grind =] theorem esakiaLocalHomeoEquivStonePresheaf_inverse
    (X : EsakiaCat.{u}) [Finite X] :
    (esakiaLocalHomeoEquivStonePresheaf X).inverse = stonePresheafToEsakia X := by rfl

end Papers.arxiv_2410_23442
