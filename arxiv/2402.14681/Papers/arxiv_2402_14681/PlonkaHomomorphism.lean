module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystyna Mruczek-Nasieniewska, Mateusz
   Klonowski, "Decomposition of P{\l}onka sums into direct systems", arXiv:2402.14681,
   https://arxiv.org/abs/2402.14681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14681.IsolatedAlgebras

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Order

/-!
# Płonka Homomorphisms and Sound Sets of P-Homomorphisms

This module formalizes Section 3.2 of Mruczek-Nasieniewska and Klonowski, *Decomposition of Płonka
sums into direct systems* (`arXiv:2402.14681`).

## Main declarations

- `IsPHom`: Płonka homomorphisms (P-homomorphisms) between indexed subalgebras with respect to `M`.
- `compSub_iUnion_funMap_mem`: upward closure of `⋃_{i ≤ j} Aⱼ⁻`.
- `directSystem_hom_isPHom`: every transition map of a direct system is a P-homomorphism with
  respect to `PlonkaSum G f`.
- `comp_piecewiseFun_eq_piecewiseFun_comp`: iterated `piecewiseFun` identity for composition
  (generalized without needing `IsPHom` on the first map).
- `IsPHom.comp`: composition of P-homomorphisms is a P-homomorphism.
- `CovChain`, `compAlongChain`, `IsSoundPHomSet`, `IsSoundPHomSet.isPHom`,
  `IsSoundPHomSet.directedSystem`: sound sets of P-homomorphisms and their induced direct systems.

## Source correspondence

- Definition 18 (`def:P-homomorfizm`): `IsPHom`, `isPHom_def`, `isPHom_iff_or`.
- Fact 19 (`fa:warunki`): `compSub_iUnion_funMap_mem`.
- Fact 20 (`fa:varphi_ij->P-hom`): `directSystem_hom_isPHom`.
- Fact 21 (`fa.pomocniczy:h_ij+h_jk=P-homomorfizm`): `comp_piecewiseFun_eq_piecewiseFun_comp`.
- Fact 22 (`fa:h_ij+h_jk=P-homomorfizm`): `IsPHom.comp`.
- Definition 23 (`def:odpowiedni.P-homomorfizm`): `CovChain`, `compAlongChain`, `IsSoundPHomSet`,
  `IsSoundPHomSet.isPHom`, `IsSoundPHomSet.directedSystem`.
-/

public section

universe u v u₁ w

namespace Papers.arxiv_2402_14681

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section PHomDef

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
  {ι : Type u₁} [PartialOrder ι]

/-- A homomorphism `φ : A i →[L] A j` is a Płonka homomorphism (P-homomorphism) with respect to `M`
if `i ≤ j` and either `i = j` and `φ` acts as the identity, or `i < j` and
`funMap fn a = funMap fn (fun r ↦ piecewiseFun φ (a r))` whenever `funMap fn a ∈ ⋃_{j ≤ k} A k`. -/
@[expose] def IsPHom (A : ι → L.Substructure M) {i j : ι}
    (φ : A i →[L] A j) : Prop :=
  i ≤ j ∧
  (i = j → ∀ x : A i, (φ x : M) = x) ∧
  (i < j → ∀ {n : ℕ} (fn : L.Functions n) (a : Fin n → M),
    (∃ k : ι, j ≤ k ∧ funMap fn a ∈ A k) →
    funMap fn a = funMap fn (fun r ↦ piecewiseFun φ (a r)))

/-- Definitional equality for `IsPHom`. -/
theorem isPHom_def (A : ι → L.Substructure M) {i j : ι} (φ : A i →[L] A j) :
    IsPHom A φ =
      (i ≤ j ∧
       (i = j → ∀ x : A i, (φ x : M) = x) ∧
       (i < j → ∀ {n : ℕ} (fn : L.Functions n) (a : Fin n → M),
         (∃ k : ι, j ≤ k ∧ funMap fn a ∈ A k) →
         funMap fn a = funMap fn (fun r ↦ piecewiseFun φ (a r)))) := rfl

theorem isPHom_iff_or (A : ι → L.Substructure M) {i j : ι} (φ : A i →[L] A j) :
    IsPHom A φ ↔
      (i = j ∧ ∀ x : A i, (φ x : M) = x) ∨
      (i < j ∧ ∀ {n : ℕ} (fn : L.Functions n) (a : Fin n → M),
        (∃ k : ι, j ≤ k ∧ funMap fn a ∈ A k) →
        funMap fn a = funMap fn (fun r ↦ piecewiseFun φ (a r))) := by
  constructor
  · rintro ⟨hij, heq, hlt⟩
    rcases eq_or_lt_of_le hij with rfl | h
    · exact Or.inl ⟨rfl, heq rfl⟩
    · exact Or.inr ⟨h, hlt h⟩
  · rintro (⟨rfl, heq⟩ | ⟨hlt, hfun⟩)
    · exact ⟨le_rfl, fun _ ↦ heq, fun h ↦ absurd h (irrefl _)⟩
    · exact ⟨hlt.le, fun h ↦ absurd h (ne_of_lt hlt), fun _ ↦ hfun⟩

theorem isPHom_id (A : ι → L.Substructure M) (i : ι) :
    IsPHom A (Hom.id L (A i)) :=
  ⟨le_rfl, fun _ _ ↦ rfl, fun h ↦ absurd h (irrefl i)⟩

end PHomDef

section Warunki

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]

/-- In a finite frame `F`, if at least one argument `a l` lies in `⋃_{i ≤ j} Aⱼ⁻`, then
`funMap fn a ∈ ⋃_{i ≤ j} Aⱼ⁻`. -/
theorem compSub_iUnion_funMap_mem [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] (F : IsolatedFrame L M) (i : F.Elem)
    {n : ℕ} (fn : L.Functions n) (a : Fin n → M)
    (ha : ∃ l : Fin n, ∃ j : F.Elem, i ≤ j ∧ a l ∈ F.compSub hAr j) :
    ∃ j : F.Elem, i ≤ j ∧ funMap fn a ∈ F.compSub hAr j := by
  obtain ⟨l, j₀, hij₀, hl⟩ := ha
  have hj₀_eq : F.leastIdx (a l) = j₀ := (F.mem_compSub_iff_leastIdx hAr j₀ (a l)).mp hl
  let j₃ := F.leastIdx (funMap fn a)
  have hmem₃ : funMap fn a ∈ (j₃.1 : Set M) := F.mem_leastIdx (funMap fn a)
  have hal₃ : a l ∈ (j₃.1 : Set M) := j₃.1.isIsolated.mem_of_funMap_mem fn a hmem₃ l
  have hj₀_le_j₃ : j₀ ≤ j₃ := hj₀_eq ▸ F.leastIdx_le_of_mem hal₃
  exact ⟨j₃, le_trans hij₀ hj₀_le_j₃, (F.mem_compSub_iff_leastIdx hAr j₃ _).mpr rfl⟩

/-- Equivalent characterization of `x ∈ ⋃_{i ≤ j} Aⱼ⁻` as `i ≤ F.leastIdx x`. -/
theorem mem_compSub_iUnion_iff [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] (F : IsolatedFrame L M) (i : F.Elem) (x : M) :
    (∃ j : F.Elem, i ≤ j ∧ x ∈ F.compSub hAr j) ↔ i ≤ F.leastIdx x := by
  constructor
  · rintro ⟨j, hij, hxj⟩
    have hEq := (F.mem_compSub_iff_leastIdx hAr j x).mp hxj
    rwa [hEq]
  · intro hi
    exact ⟨F.leastIdx x, hi, (F.mem_compSub_iff_leastIdx hAr _ x).mpr rfl⟩

end Warunki

section DirectSystemPHom

variable {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty L.Constants]
  {ι : Type u₁} [SemilatticeSup ι]
  {G : ι → Type w} [∀ i, L.Structure (G i)]
  {f : ∀ i j, i ≤ j → G i →[L] G j}

omit [L.IsAlgebraic] [IsEmpty L.Constants] in
private lemma cast_hom_direct {i j k : ι} (hij : i ≤ j) (hjk : j = k) (x : G i) :
    cast (congrArg G hjk) (f i j hij x) = f i k (hij.trans (le_of_eq hjk)) x := by
  subst hjk; rfl

omit [L.IsAlgebraic] [IsEmpty L.Constants] [SemilatticeSup ι] in
private lemma cast_funMap_direct {n : ℕ} (fn : L.Functions n) {i j : ι} (hij : i = j)
    (x : Fin n → G i) :
    cast (congrArg G hij) (funMap fn x) =
      funMap fn (fun r ↦ cast (congrArg G hij) (x r)) := by
  subst hij; rfl

omit [L.IsAlgebraic] [IsEmpty L.Constants] in
private lemma apply_f_of_eq {m' : ι} {x y : PlonkaSum G f} (h : x = y)
    (hx : x.fst ≤ m') (hy : y.fst ≤ m') :
    f x.fst m' hx x.snd = f y.fst m' hy y.snd := by
  subst h; rfl

omit [L.IsAlgebraic] [IsEmpty L.Constants] in
private lemma apply_f_mk' {m' j : ι} {x : PlonkaSum G f} {y : G j}
    (h : x = PlonkaSum.mk' j y) (hx : x.fst ≤ m') (hj : j ≤ m') :
    f x.fst m' hx x.snd = f j m' hj y := by
  subst h; rfl

omit [L.IsAlgebraic] [IsEmpty L.Constants] in
private lemma apply_f_cast {m' i : ι} {x : PlonkaSum G f}
    (hx : x.fst = i) (hxm : x.fst ≤ m') (him : i ≤ m') :
    f x.fst m' hxm x.snd = f i m' him (cast (congrArg G hx) x.snd) := by
  rcases x with ⟨⟨u, y⟩⟩
  change u = i at hx
  subst hx
  rfl

/-- Every transition homomorphism `componentMap hij` of a direct system is a P-homomorphism with
respect to `PlonkaSum G f`. -/
theorem directSystem_hom_isPHom [DirectedSystem G (fun _ _ h ↦ f _ _ h)]
    {i j : ι} (hij : i ≤ j) :
    IsPHom (PlonkaSum.component G f) (PlonkaSum.componentMap (f := f) hij) := by
  refine ⟨hij, ?_, ?_⟩
  · rintro rfl x
    change ((PlonkaSum.componentMap (f := f) hij x : PlonkaSum.component G f i) :
      PlonkaSum G f) = x.1
    let _ := PlonkaSum.componentMap_directedSystem (G := G) (f := f)
    exact congrArg Subtype.val
      (DirectedSystem.map_self' (fun _ _ h ↦ PlonkaSum.componentMap (f := f) h) x)
  · intro hlt n fn a ⟨k, hjk, hfk⟩
    classical
    cases n with
    | zero => exact isEmptyElim fn
    | succ s =>
      rw [PlonkaSum.mem_component_iff, PlonkaSum.funMap_fst] at hfk
      let b : Fin (s + 1) → PlonkaSum G f := fun r ↦
        piecewiseFun (PlonkaSum.componentMap (f := f) hij) (a r)
      let m : ι := Finset.sup' Finset.univ Finset.univ_nonempty fun r ↦ (a r).fst
      let m' : ι := Finset.sup' Finset.univ Finset.univ_nonempty fun r ↦ (b r).fst
      have hjm : j ≤ m := le_trans hjk (le_of_eq hfk.symm)
      have hbfst : ∀ r : Fin (s + 1),
          (b r).fst = if (a r).fst = i then j else (a r).fst := fun r ↦ by
        by_cases hr : (a r).fst = i
        · simp only [hr, ↓reduceIte]
          change (piecewiseFun (PlonkaSum.componentMap (f := f) hij) (a r)).fst = j
          rw [piecewiseFun_of_mem _ (by exact hr)]
          rfl
        · simp only [hr, ↓reduceIte]
          change (piecewiseFun (PlonkaSum.componentMap (f := f) hij) (a r)).fst = (a r).fst
          rw [piecewiseFun_of_not_mem _ (by exact hr)]
      have hm_eq : m' = m := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun r _ ↦ ?_
          rw [hbfst r]
          split_ifs
          · exact hjm
          · exact Finset.le_sup' (fun r ↦ (a r).fst) (Finset.mem_univ r)
        · refine Finset.sup'_le _ _ fun r _ ↦ ?_
          have hle : (a r).fst ≤ (b r).fst := by
            rw [hbfst r]
            split_ifs with hr
            · exact hr ▸ hij
            · exact le_rfl
          exact le_trans hle (Finset.le_sup' (fun r ↦ (b r).fst) (Finset.mem_univ r))
      rw [PlonkaSum.funMap_eq, PlonkaSum.funMap_eq]
      refine PlonkaSum.mk'_eq_mk' hm_eq.symm ?_
      change cast (congrArg G hm_eq.symm)
          (funMap fn fun r ↦ f (a r).fst m _ (a r).snd) =
        funMap fn fun r ↦ f (b r).fst m' _ (b r).snd
      rw [cast_funMap_direct fn hm_eq.symm]
      congr 1
      funext r
      rw [cast_hom_direct _ hm_eq.symm]
      by_cases hr : (a r).fst = i
      · have hbr : b r = PlonkaSum.mk' j (f i j hij (cast (congrArg G hr) (a r).snd)) := by
          change piecewiseFun (PlonkaSum.componentMap (f := f) hij) (a r) = _
          rw [piecewiseFun_of_mem _ hr]
          rfl
        rw [apply_f_mk' hbr _ (hjm.trans (le_of_eq hm_eq.symm))]
        rw [DirectedSystem.map_map' (fun _ _ h ↦ f _ _ h)]
        exact apply_f_cast hr _ _
      · have hbr : b r = a r := piecewiseFun_of_not_mem _ hr
        exact (apply_f_of_eq hbr _ _).symm

end DirectSystemPHom

section Composition

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]

/-- For `j < k`, a homomorphism `φij : Aᵢ⁻ → Aⱼ⁻`, and a P-homomorphism `φjk : Aⱼ⁻ → Aₖ⁻`, if
`funMap fn a ∈ ⋃_{k ≤ p} Aₚ⁻`, then applying `piecewiseFun φjk` after `piecewiseFun φij` agrees
inside `funMap` with `piecewiseFun (φjk.comp φij)`. -/
theorem comp_piecewiseFun_eq_piecewiseFun_comp [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] (F : IsolatedFrame L M) {i j k : F.Elem}
    (hjk : j < k)
    (φij : F.compSub hAr i →[L] F.compSub hAr j)
    (φjk : F.compSub hAr j →[L] F.compSub hAr k)
    (hφjk : IsPHom (F.compSub hAr) φjk)
    {n : ℕ} (fn : L.Functions n) (a : Fin n → M)
    (hmem : ∃ p : F.Elem, k ≤ p ∧ funMap fn a ∈ F.compSub hAr p) :
    funMap fn (fun r ↦ piecewiseFun φjk (piecewiseFun φij (a r))) =
      funMap fn (fun r ↦ piecewiseFun (φjk.comp φij) (a r)) := by
  let b : Fin n → M := fun r ↦ piecewiseFun (φjk.comp φij) (a r)
  have hb_eq : ∀ r : Fin n, piecewiseFun φjk (b r) = piecewiseFun φjk (piecewiseFun φij (a r)) :=
    fun r ↦ by
      by_cases har : a r ∈ F.compSub hAr i
      · have hb_val : b r = (φjk (φij ⟨a r, har⟩) : M) := piecewiseFun_of_mem _ har
        have hdisj : Disjoint (F.compSub hAr j : Set M) (F.compSub hAr k : Set M) :=
          F.compSub_pairwise_disjoint hAr (ne_of_lt hjk)
        have hnot_j : b r ∉ F.compSub hAr j := by
          rw [hb_val]
          exact Set.disjoint_right.mp hdisj (φjk (φij ⟨a r, har⟩)).2
        rw [piecewiseFun_of_not_mem _ hnot_j, piecewiseFun_of_mem _ har,
          piecewiseFun_of_mem _ (φij ⟨a r, har⟩).2, hb_val]
      · have hb_val : b r = a r := piecewiseFun_of_not_mem _ har
        rw [hb_val, piecewiseFun_of_not_mem _ har]
  have hb_mem : ∃ p : F.Elem, k ≤ p ∧ funMap fn b ∈ F.compSub hAr p := by
    by_cases hex : ∃ r : Fin n, a r ∈ F.compSub hAr i
    · obtain ⟨r, hr⟩ := hex
      refine compSub_iUnion_funMap_mem hAr F k fn b ⟨r, k, le_rfl, ?_⟩
      rw [show b r = (φjk (φij ⟨a r, hr⟩) : M) from piecewiseFun_of_mem _ hr]
      exact (φjk (φij ⟨a r, hr⟩)).2
    · push Not at hex
      have hba : b = a := funext fun r ↦ piecewiseFun_of_not_mem _ (hex r)
      rwa [hba]
  have hstep := hφjk.2.2 hjk fn b hb_mem
  have hcomp : (fun r ↦ piecewiseFun φjk (b r)) =
      (fun r ↦ piecewiseFun φjk (piecewiseFun φij (a r))) := funext hb_eq
  exact (hstep.trans (congrArg (funMap fn) hcomp)).symm

/-- The composition of two P-homomorphisms between complement algebras `Aᵢ⁻ → Aⱼ⁻ → Aₖ⁻` is again
a P-homomorphism. -/
theorem IsPHom.comp [IsEmpty L.Constants] (hAr : HasArityGE2 L) [Finite (IsoSub L M)]
    (F : IsolatedFrame L M) {i j k : F.Elem}
    {φij : F.compSub hAr i →[L] F.compSub hAr j}
    {φjk : F.compSub hAr j →[L] F.compSub hAr k}
    (hφij : IsPHom (F.compSub hAr) φij)
    (hφjk : IsPHom (F.compSub hAr) φjk) :
    IsPHom (F.compSub hAr) (φjk.comp φij) := by
  have hij := hφij.1
  have hjk := hφjk.1
  refine ⟨le_trans hij hjk, ?_, ?_⟩
  · intro hik x
    have hij_eq : i = j := le_antisymm hij (hik.symm ▸ hjk)
    have hjk_eq : j = k := le_antisymm hjk (hik ▸ hij)
    have h1 : (φij x : M) = x := hφij.2.1 hij_eq x
    have hxmem : (x : M) ∈ F.compSub hAr j := hij_eq ▸ x.2
    have h2 : (φjk ⟨x.1, hxmem⟩ : M) = x := hφjk.2.1 hjk_eq ⟨x.1, hxmem⟩
    have hsub : φij x = ⟨x.1, hxmem⟩ := Subtype.ext h1
    change (φjk (φij x) : M) = x
    rw [hsub]
    exact h2
  · intro hik n fn a ha
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · have hid : ∀ x : F.compSub hAr i, φij x = x := fun x ↦ Subtype.ext (hφij.2.1 rfl x)
      have hcomp : (fun r ↦ piecewiseFun (φjk.comp φij) (a r)) =
          (fun r ↦ piecewiseFun φjk (a r)) := funext fun r ↦ by
        by_cases hr : a r ∈ F.compSub hAr i
        · rw [piecewiseFun_of_mem _ hr, piecewiseFun_of_mem _ hr]
          change (φjk (φij ⟨a r, hr⟩) : M) = (φjk ⟨a r, hr⟩ : M)
          rw [hid]
        · rw [piecewiseFun_of_not_mem _ hr, piecewiseFun_of_not_mem _ hr]
      rw [hcomp]
      exact hφjk.2.2 hik fn a ha
    · rcases eq_or_lt_of_le hjk with rfl | hjk_lt
      · have hid : ∀ x : F.compSub hAr j, (φjk x : M) = x := hφjk.2.1 rfl
        have hcomp : (fun r ↦ piecewiseFun (φjk.comp φij) (a r)) =
            (fun r ↦ piecewiseFun φij (a r)) := funext fun r ↦ by
          by_cases hr : a r ∈ F.compSub hAr i
          · rw [piecewiseFun_of_mem _ hr, piecewiseFun_of_mem _ hr]
            exact hid (φij ⟨a r, hr⟩)
          · rw [piecewiseFun_of_not_mem _ hr, piecewiseFun_of_not_mem _ hr]
        rw [hcomp]
        exact hφij.2.2 hij_lt fn a ha
      · have ha_j : ∃ p : F.Elem, j ≤ p ∧ funMap fn a ∈ F.compSub hAr p := by
          obtain ⟨p, hkp, hp⟩ := ha
          exact ⟨p, le_trans hjk hkp, hp⟩
        have h1 : funMap fn a = funMap fn (fun r ↦ piecewiseFun φij (a r)) :=
          hφij.2.2 hij_lt fn a ha_j
        have ha1_k : ∃ p : F.Elem, k ≤ p ∧
            funMap fn (fun r ↦ piecewiseFun φij (a r)) ∈ F.compSub hAr p := by
          rwa [← h1]
        have h2 := hφjk.2.2 hjk_lt fn (fun r ↦ piecewiseFun φij (a r)) ha1_k
        have h3 := comp_piecewiseFun_eq_piecewiseFun_comp hAr F hjk_lt φij φjk hφjk fn a ha
        exact h1.trans (h2.trans h3)

end Composition

section SoundPHomSet

/-- Finite covering chain `i ⋖ i₁ ⋖ ... ⋖ j` in a poset (`i < j`). -/
inductive CovChain {α : Type u₁} [Preorder α] : α → α → Type u₁
  | single {i j : α} (h : i ⋖ j) : CovChain i j
  | cons {i k j : α} (hik : i ⋖ k) (rest : CovChain k j) : CovChain i j

/-- True iff a `CovChain` consists of a single covering step `i ⋖ j` (no intermediate element). -/
@[expose] def CovChain.isSingle {α : Type u₁} [Preorder α] :
    ∀ {i j : α}, CovChain i j → Prop
  | _, _, .single _ => True
  | _, _, .cons _ _ => False

/-- Strict order relation implied by a covering chain `CovChain i j`. -/
theorem CovChain.lt {α : Type u₁} [Preorder α] : ∀ {i j : α}, CovChain i j → i < j
  | _, _, .single h => h.lt
  | _, _, .cons hik rest => lt_trans hik.lt rest.lt

/-- Concatenation of covering chains `i → j` and `j → k`. -/
def CovChain.append {α : Type u₁} [Preorder α] :
    ∀ {i j k : α}, CovChain i j → CovChain j k → CovChain i k
  | _, _, _, .single hij, c₂ => .cons hij c₂
  | _, _, _, .cons hik rest, c₂ => .cons hik (rest.append c₂)

/-- Every strict pair `i < j` in a finite poset is joined by a covering chain. -/
theorem exists_covChain_of_lt {α : Type u₁} [PartialOrder α] [Finite α] :
    ∀ {i j : α}, i < j → Nonempty (CovChain i j) := by
  classical
  let _ := Fintype.ofFinite α
  suffices h : ∀ (m : ℕ) (i j : α),
      (Finset.univ.filter fun x : α ↦ i < x ∧ x ≤ j).card = m → i < j → Nonempty (CovChain i j) by
    intro i j hij
    exact h _ i j rfl hij
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i j hcard hij
    let S : Finset α := Finset.univ.filter fun x : α ↦ i < x ∧ x ≤ j
    have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, le_rfl⟩⟩
    obtain ⟨k, hkS, hkmin⟩ := S.exists_minimal hSne
    have hk_mem := Finset.mem_filter.mp hkS
    have hik : i ⋖ k := by
      refine ⟨hk_mem.2.1, fun x hix hxk ↦ ?_⟩
      have hxS : x ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hix, le_trans (le_of_lt hxk) hk_mem.2.2⟩
      exact absurd (hkmin hxS (le_of_lt hxk)) (not_le_of_gt hxk)
    rcases eq_or_lt_of_le hk_mem.2.2 with rfl | hkj
    · exact ⟨CovChain.single hik⟩
    · let S' : Finset α := Finset.univ.filter fun x : α ↦ k < x ∧ x ≤ j
      have hsub : S' ⊂ S := by
        rw [Finset.ssubset_iff_of_subset (fun x hx ↦ by
          have hxm := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_trans hk_mem.2.1 hxm.2.1, hxm.2.2⟩)]
        exact ⟨k, hkS, fun hk' ↦ (lt_irrefl k (Finset.mem_filter.mp hk').2.1)⟩
      have hcard_lt : S'.card < m := hcard ▸ Finset.card_lt_card hsub
      obtain ⟨rest⟩ := ih S'.card hcard_lt k j rfl hkj
      exact ⟨CovChain.cons hik rest⟩

/-- Composition of homomorphisms along a covering chain `CovChain i j`. -/
def compAlongChain {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type u₁} [PartialOrder α] (S : α → L.Substructure M)
    (φ : ∀ ⦃i j : α⦄, i ≤ j → S i →[L] S j) :
    ∀ {i j : α}, CovChain i j → (S i →[L] S j)
  | _, _, .single h => φ h.le
  | _, _, .cons hik rest => (compAlongChain S φ rest).comp (φ hik.le)

theorem compAlongChain_append {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type u₁} [PartialOrder α] (S : α → L.Substructure M)
    (φ : ∀ ⦃i j : α⦄, i ≤ j → S i →[L] S j)
    {i j k : α} (c₁ : CovChain i j) (c₂ : CovChain j k) :
    compAlongChain S φ (c₁.append c₂) =
      (compAlongChain S φ c₂).comp (compAlongChain S φ c₁) := by
  induction c₁ with
  | single _ => rfl
  | cons _ _ ih =>
    simp only [CovChain.append, compAlongChain]
    rw [ih c₂]
    rfl

theorem compAlongChain_isPHom {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    [IsEmpty L.Constants] (hAr : HasArityGE2 L) [Finite (IsoSub L M)]
    (F : IsolatedFrame L M) (φ : ∀ ⦃i j : F.Elem⦄, i ≤ j → F.compSub hAr i →[L] F.compSub hAr j)
    (hcov : ∀ {i j : F.Elem} (h : i ⋖ j), IsPHom (F.compSub hAr) (φ h.le)) :
    ∀ {i j : F.Elem} (c : CovChain i j),
      IsPHom (F.compSub hAr) (compAlongChain (F.compSub hAr) φ c) := by
  intro i j c
  induction c with
  | single h => exact hcov h
  | cons hik rest ih => exact IsPHom.comp hAr F (hcov hik) ih

/-- A family `{φᵢⱼ}` over a frame `F` is a sound set of P-homomorphisms if every diagonal and
covering-edge map is a P-homomorphism with respect to `M`, and every non-covering strict pair
`φᵢⱼ` (`i < j`, `¬(i ⋖ j)`) equals the composition along some covering chain of length `≥ 2` and
along every covering chain from `i` to `j`. -/
@[expose] def IsSoundPHomSet {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    [IsEmpty L.Constants] (hAr : HasArityGE2 L) [Finite (IsoSub L M)]
    (F : IsolatedFrame L M)
    (φ : ∀ ⦃i j : F.Elem⦄, i ≤ j → F.compSub hAr i →[L] F.compSub hAr j) : Prop :=
  (∀ {i j : F.Elem} (hij : i ≤ j), (i = j ∨ i ⋖ j) → IsPHom (F.compSub hAr) (φ hij)) ∧
  (∀ {i j : F.Elem} (hij : i ≤ j), i < j → ¬(i ⋖ j) →
    (∃ c : CovChain i j, ¬c.isSingle ∧ φ hij = compAlongChain (F.compSub hAr) φ c) ∧
    (∀ c : CovChain i j, φ hij = compAlongChain (F.compSub hAr) φ c))

theorem isSoundPHomSet_of_directedSystem_isPHom {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] (F : IsolatedFrame L M)
    (φ : ∀ ⦃i j : F.Elem⦄, i ≤ j → F.compSub hAr i →[L] F.compSub hAr j)
    (hds : DirectedSystem (fun i ↦ F.compSub hAr i) (fun _ _ h ↦ φ h))
    (hph : ∀ {i j : F.Elem} (hij : i ≤ j), IsPHom (F.compSub hAr) (φ hij)) :
    IsSoundPHomSet hAr F φ := by
  let _ := hds
  have hchain : ∀ {i j : F.Elem} (c : CovChain i j),
      φ c.lt.le = compAlongChain (F.compSub hAr) φ c := by
    intro i j c
    induction c with
    | single _ => rfl
    | cons hik rest ih =>
      simp only [compAlongChain, ← ih]
      ext x
      exact congrArg Subtype.val
        (DirectedSystem.map_map' (fun _ _ h ↦ φ h) hik.le rest.lt.le x).symm
  refine ⟨fun hij _ ↦ hph hij, fun hij hlt hncov ↦ ?_⟩
  obtain ⟨c⟩ := exists_covChain_of_lt hlt
  refine ⟨⟨c, fun hs ↦ ?_, hchain c⟩, fun c' ↦ hchain c'⟩
  cases c with
  | single hcov => exact hncov hcov
  | cons _ _ => exact hs

/-- Every map `φ hij` in a sound set of P-homomorphisms is a P-homomorphism wrt `M`. -/
theorem IsSoundPHomSet.isPHom {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    [IsEmpty L.Constants] (hAr : HasArityGE2 L) [Finite (IsoSub L M)] {F : IsolatedFrame L M}
    {φ : ∀ ⦃i j : F.Elem⦄, i ≤ j → F.compSub hAr i →[L] F.compSub hAr j}
    (hsound : IsSoundPHomSet hAr F φ) {i j : F.Elem} (hij : i ≤ j) :
    IsPHom (F.compSub hAr) (φ hij) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact hsound.1 hij (Or.inl rfl)
  · by_cases hcov : i ⋖ j
    · exact hsound.1 hij (Or.inr hcov)
    · obtain ⟨⟨c, _, heq⟩, _⟩ := hsound.2 hij hlt hcov
      rw [heq]
      exact compAlongChain_isPHom hAr F φ (fun h ↦ hsound.1 h.le (Or.inr h)) c

/-- Every sound set of P-homomorphisms forms a `DirectedSystem`. -/
theorem IsSoundPHomSet.directedSystem {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Nonempty M] [IsEmpty L.Constants] (hAr : HasArityGE2 L) [Finite (IsoSub L M)]
    {F : IsolatedFrame L M}
    {φ : ∀ ⦃i j : F.Elem⦄, i ≤ j → F.compSub hAr i →[L] F.compSub hAr j}
    (hsound : IsSoundPHomSet hAr F φ) :
    DirectedSystem (fun i ↦ F.compSub hAr i) (fun _ _ h ↦ φ h) where
  map_self i x := Subtype.ext ((hsound.1 (le_refl i) (Or.inl rfl)).2.1 rfl x)
  map_map k j i hij hjk x := by
    rcases eq_or_lt_of_le hij with rfl | hij_lt
    · have hid : φ (le_refl i) x = x :=
        Subtype.ext ((hsound.1 (le_refl i) (Or.inl rfl)).2.1 rfl x)
      rw [hid]
    · rcases eq_or_lt_of_le hjk with rfl | hjk_lt
      · exact Subtype.ext ((hsound.1 (le_refl j) (Or.inl rfl)).2.1 rfl (φ hij x))
      · have hik_lt : i < k := lt_trans hij_lt hjk_lt
        have hik_ncov : ¬(i ⋖ k) := fun hcov ↦ hcov.2 hij_lt hjk_lt
        obtain ⟨c₁⟩ := exists_covChain_of_lt hij_lt
        obtain ⟨c₂⟩ := exists_covChain_of_lt hjk_lt
        have hc₁ : φ hij = compAlongChain (F.compSub hAr) φ c₁ := by
          by_cases hcov : i ⋖ j
          · cases c₁ with
            | single _ => rfl
            | cons hik rest => exact (hcov.2 hik.lt rest.lt).elim
          · exact (hsound.2 hij hij_lt hcov).2 c₁
        have hc₂ : φ hjk = compAlongChain (F.compSub hAr) φ c₂ := by
          by_cases hcov : j ⋖ k
          · cases c₂ with
            | single _ => rfl
            | cons hjl rest => exact (hcov.2 hjl.lt rest.lt).elim
          · exact (hsound.2 hjk hjk_lt hcov).2 c₂
        have hc₁₂ := (hsound.2 (le_trans hij hjk) hik_lt hik_ncov).2 (c₁.append c₂)
        have hcomp : φ (le_trans hij hjk) = (φ hjk).comp (φ hij) := by
          rw [hc₁₂, compAlongChain_append, ← hc₁, ← hc₂]
        exact congrArg (fun g : F.compSub hAr i →[L] F.compSub hAr k ↦ g x) hcomp.symm

end SoundPHomSet

end Papers.arxiv_2402_14681
