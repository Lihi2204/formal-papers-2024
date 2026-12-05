module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Vadym Myronyk,
   Roman Ivasiuk, "Compact subspaces of the space of separately continuous functions with the
   cross-uniform topology", arXiv:2406.05705 (v1), https://arxiv.org/abs/2406.05705v1, DOI:
   https://doi.org/10.1016/j.topol.2024.109047. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Baire.ProductBaire
public import Mathlib.Topology.Perfect
public import Papers.arxiv_2406_05705.CrossTopology

import PaperLib.Topology.Baire.StrongChoquet
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Evaluation Maps and Meagerness of $S_{cro}(X \times Y, Z)$

This module formalizes Section 3 of O. Maslyuchenko, V. Myronyk, and R. Ivasiuk, *Compact subspaces
of the space of separately continuous functions with the cross-uniform topology*
(`arXiv:2406.05705v1`), establishing separate continuity and everywhere discontinuity of the
evaluation maps on $S_{cro}(X \times Y, Z)$ and proving that $S_{cro}(X \times Y, Z)$ is meager in
itself.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `SeparatelyContinuousMap.evalMap`, `SeparatelyContinuousMap.evalLeft`,
  `SeparatelyContinuousMap.evalRight`, `SeparatelyContinuousMap.mem_nhds_crossOpenTopology_iff`,
  `SeparatelyContinuousMap.continuous_constMap`: evaluation maps on $X \times Y \times S$,
  $(X \times S) \times Y$, and $X \times (Y \times S)$, cross-open neighborhoods, and constant
  embeddings.
* `SeparatelyContinuousMap.isSeparatelyContinuous_evalLeft`,
  `SeparatelyContinuousMap.isSeparatelyContinuous_evalRight`,
  `SeparatelyContinuousMap.continuous_evalMap_fst`,
  `SeparatelyContinuousMap.continuous_evalMap_snd`,
  `SeparatelyContinuousMap.continuous_evalMap_thd`,
  `SeparatelyContinuousMap.evalFactor`, `SeparatelyContinuousMap.isSeparatelyContinuousPi_evalMap`:
  separate continuity of evaluation maps for regular codomains $Z$.
* `SeparatelyContinuousMap.not_continuousAt_evalMap`,
  `SeparatelyContinuousMap.not_continuousAt_evalLeft`,
  `SeparatelyContinuousMap.not_continuousAt_evalRight`: everywhere discontinuity on Tychonoff spaces
  without isolated points into a nontrivial Hausdorff real topological vector space.
* `SeparatelyContinuousMap.isMeagre_univ`, `SeparatelyContinuousMap.not_baireSpace`,
  `SeparatelyContinuousMap.isMeagre_univ_real`,
  `SeparatelyContinuousMap.isMeagre_univ_unitInterval`: meagerness of $S_{cro}(X \times Y, Z)$ and
  intended-domain and sharpness witnesses.

## Source correspondence

* `main.tex`, Section 3 (`lines 306–334`):
  - `lines 308–321` (Proposition 3.1):
    `SeparatelyContinuousMap.evalMap`, `SeparatelyContinuousMap.evalLeft`,
    `SeparatelyContinuousMap.evalRight`, `SeparatelyContinuousMap.isSeparatelyContinuous_evalLeft`,
    `SeparatelyContinuousMap.isSeparatelyContinuous_evalRight`,
    `SeparatelyContinuousMap.isSeparatelyContinuousPi_evalMap`,
    `SeparatelyContinuousMap.not_continuousAt_evalMap`,
    `SeparatelyContinuousMap.not_continuousAt_evalLeft`,
    `SeparatelyContinuousMap.not_continuousAt_evalRight`.
  - `lines 325–333` (Theorem 3.2):
    `SeparatelyContinuousMap.isMeagre_univ`, `SeparatelyContinuousMap.not_baireSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_05705

open Filter Function Set TopologicalSpace Topology
open scoped unitInterval

namespace SeparatelyContinuousMap

/-! ### 1. Evaluation maps and cross-open neighborhoods -/

section EvaluationMaps

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The three-variable evaluation map $e : X \times Y \times S_{cro}(X \times Y, Z) \to Z$,
given by $e(x, y, s) = s(x, y)$. -/
def evalMap (q : X × Y × SeparatelyContinuousMap X Y Z) : Z := q.2.2 (q.1, q.2.1)

/-- Definitional unfolding of `SeparatelyContinuousMap.evalMap`. -/
theorem evalMap_def (q : X × Y × SeparatelyContinuousMap X Y Z) :
    evalMap q = q.2.2 (q.1, q.2.1) := rfl

/-- Evaluation of `SeparatelyContinuousMap.evalMap` on an explicit triple. -/
@[simp, grind =]
theorem evalMap_apply (x : X) (y : Y) (s : SeparatelyContinuousMap X Y Z) :
    evalMap (x, y, s) = s (x, y) := rfl

/-- The left-grouped evaluation map $e_1 : (X \times S_{cro}(X \times Y, Z)) \times Y \to Z$,
given by $e_1((x, s), y) = s(x, y)$. -/
def evalLeft (q : (X × SeparatelyContinuousMap X Y Z) × Y) : Z := q.1.2 (q.1.1, q.2)

/-- Definitional unfolding of `SeparatelyContinuousMap.evalLeft`. -/
theorem evalLeft_def (q : (X × SeparatelyContinuousMap X Y Z) × Y) :
    evalLeft q = q.1.2 (q.1.1, q.2) := rfl

/-- Evaluation of `SeparatelyContinuousMap.evalLeft` on an explicit pair of pairs. -/
@[simp, grind =]
theorem evalLeft_apply (x : X) (s : SeparatelyContinuousMap X Y Z) (y : Y) :
    evalLeft ((x, s), y) = s (x, y) := rfl

/-- Evaluation of `SeparatelyContinuousMap.evalLeft` on a pair `(xTil, y)`. -/
theorem evalLeft_prod (xTil : X × SeparatelyContinuousMap X Y Z) (y : Y) :
    evalLeft (xTil, y) = xTil.2 (xTil.1, y) := rfl

/-- The right-grouped evaluation map $e_2 : X \times (Y \times S_{cro}(X \times Y, Z)) \to Z$,
given by $e_2(x, (y, s)) = s(x, y)$. -/
def evalRight (q : X × (Y × SeparatelyContinuousMap X Y Z)) : Z := q.2.2 (q.1, q.2.1)

/-- Definitional unfolding of `SeparatelyContinuousMap.evalRight`. -/
theorem evalRight_def (q : X × (Y × SeparatelyContinuousMap X Y Z)) :
    evalRight q = q.2.2 (q.1, q.2.1) := rfl

/-- Evaluation of `SeparatelyContinuousMap.evalRight` on an explicit pair of pairs. -/
@[simp, grind =]
theorem evalRight_apply (x : X) (y : Y) (s : SeparatelyContinuousMap X Y Z) :
    evalRight (x, (y, s)) = s (x, y) := rfl

/-- Evaluation of `SeparatelyContinuousMap.evalRight` on a pair `(x, yTil)`. -/
theorem evalRight_prod (x : X) (yTil : Y × SeparatelyContinuousMap X Y Z) :
    evalRight (x, yTil) = yTil.2 (x, yTil.1) := rfl

/-- Neighborhood characterization in the cross-open topology on `SeparatelyContinuousMap X Y Z` via
finite intersections of subbasic sets from `crossOpenSubbase`. -/
theorem mem_nhds_crossOpenTopology_iff {s : SeparatelyContinuousMap X Y Z}
    {U : Set (SeparatelyContinuousMap X Y Z)} :
    U ∈ 𝓝 s ↔
      ∃ ℱ : Set (Set (SeparatelyContinuousMap X Y Z)), ℱ.Finite ∧
        (∀ O ∈ ℱ, s ∈ O ∧ O ∈ crossOpenSubbase) ∧ ⋂₀ ℱ ⊆ U := by
  change U ∈ @nhds (SeparatelyContinuousMap X Y Z) crossOpenTopology s ↔ _
  rw [crossOpenTopology_eq_generateFrom, nhds_generateFrom, Filter.mem_biInf_principal]
  simp only [Set.mem_ofPred_eq, Set.sInter_eq_biInter]

end EvaluationMaps

section ConstContinuity

/-- Embedding points of $Z$ as constant maps $Z \to S_{cro}(X \times Y, Z)$ is continuous. -/
theorem continuous_constMap (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    {Z : Type*} [TopologicalSpace Z] :
    Continuous (const X Y : Z → SeparatelyContinuousMap X Y Z) := by
  change @Continuous Z (SeparatelyContinuousMap X Y Z) _ crossOpenTopology (const X Y)
  rw [crossOpenTopology_eq_generateFrom, continuous_generateFrom_iff]
  rintro U hU
  obtain ⟨A, -, W, hWo, rfl⟩ := mem_crossOpenSubbase_iff.mp hU
  rcases A.eq_empty_or_nonempty with rfl | ⟨p, hpA⟩
  · have hpre : (const X Y : Z → SeparatelyContinuousMap X Y Z) ⁻¹' crossOpenSet ∅ W =
        Set.univ := by ext z; simp [Set.MapsTo]
    exact hpre ▸ isOpen_univ
  · have hpre : (const X Y : Z → SeparatelyContinuousMap X Y Z) ⁻¹' crossOpenSet A W = W := by
      ext z; simp only [Set.mem_preimage, mem_crossOpenSet_iff, Set.MapsTo, const_apply]
      exact ⟨fun h ↦ h hpA, fun hz _ _ ↦ hz⟩
    rw [hpre]; exact hWo

end ConstContinuity

/-! ### 2. Separate continuity of evaluation maps (Proposition 3.1, part 1) -/

section SeparateContinuity

private lemma mem_closure_subtype_of_mem_closure_inter {E : Type*} [TopologicalSpace E]
    {C G : Set E} (hGC : G ⊆ C) {p : E} (hpC : p ∈ C) (hpG : p ∈ closure G) :
    (⟨p, hpC⟩ : C) ∈ closure ((↑) ⁻¹' G : Set C) := by
  have himg : ((↑) : C → E) '' ((↑) ⁻¹' G : Set C) = G := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hGC hx, hx⟩⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage, himg]
  exact hpG

private lemma exists_crossOpen_nhds_eval {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [RegularSpace Z]
    (x₀ : X) (y₀ : Y) (s₀ : SeparatelyContinuousMap X Y Z) {W₀ : Set Z}
    (hW₀o : IsOpen W₀) (hz₀ : s₀ (x₀, y₀) ∈ W₀) :
    ∃ (U : Set X) (V : Set Y) (O : Set (SeparatelyContinuousMap X Y Z)),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧ IsOpen O ∧ s₀ ∈ O ∧
      (∀ x ∈ U, ∀ s ∈ O, s (x, y₀) ∈ W₀) ∧
      (∀ y ∈ V, ∀ s ∈ O, s (x₀, y) ∈ W₀) := by
  obtain ⟨W, ⟨hs₀W, hWo⟩, hWcl⟩ :=
    (hasBasis_opens_closure (s₀ (x₀, y₀))).mem_iff.mp (hW₀o.mem_nhds hz₀)
  let U : Set X := (fun x : X ↦ s₀ (x, y₀)) ⁻¹' W
  let V : Set Y := (fun y : Y ↦ s₀ (x₀, y)) ⁻¹' W
  have hUo : IsOpen U := hWo.preimage (s₀.continuous_snd_fixed y₀)
  have hVo : IsOpen V := hWo.preimage (s₀.continuous_fst_fixed x₀)
  have hx₀U : x₀ ∈ U := hs₀W
  have hy₀V : y₀ ∈ V := hs₀W
  let p₀ : X × Y := (x₀, y₀)
  let C : Set (X × Y) := cross {p₀}
  let G : Set (X × Y) := (U ×ˢ V) ∩ C
  have hGC : G ⊆ C := Set.inter_subset_right
  have hGo : IsOpen ((↑) ⁻¹' G : Set C) := by
    have hpre : ((↑) ⁻¹' G : Set C) = ((↑) : C → X × Y) ⁻¹' (U ×ˢ V) := by ext ⟨q, _⟩; simp [G]
    exact hpre ▸ (hUo.prod hVo).preimage continuous_subtype_val
  let A : Set (X × Y) := closure G ∩ C
  have hA_cro : A ∈ croFamily X Y := ⟨C, cross_singleton_mem_crFamily p₀, G, hGC, hGo, rfl⟩
  have hs₀_maps : Set.MapsTo (fun r : C ↦ s₀ r.1) ((↑) ⁻¹' G : Set C) W := by
    rintro ⟨⟨x, y⟩, _⟩ ⟨⟨hxU, hyV⟩, hxyC⟩
    rcases mem_cross_singleton_iff.mp hxyC with hxc | hyc
    · change x = x₀ at hxc; subst hxc; exact hyV
    · change y = y₀ at hyc; subst hyc; exact hxU
  have hs₀A : s₀ ∈ crossOpenSet A W₀ := fun q ⟨hqG, hqC⟩ ↦ by
    have hq_cl : (⟨q, hqC⟩ : C) ∈ closure ((↑) ⁻¹' G : Set C) :=
      mem_closure_subtype_of_mem_closure_inter hGC hqC hqG
    have himg : (fun r : C ↦ s₀ r.1) '' closure ((↑) ⁻¹' G : Set C) ⊆ closure W :=
      (image_closure_subset_closure_image (s₀.continuous_restrict_cross p₀)).trans
        (closure_mono (Set.image_subset_iff.mpr hs₀_maps))
    exact hWcl (himg (Set.mem_image_of_mem _ hq_cl))
  refine ⟨U, V, crossOpenSet A W₀, hUo, hx₀U, hVo, hy₀V,
    isOpen_crossOpenSet hA_cro hW₀o, hs₀A, ?_, ?_⟩
  · intro x hxU s hsO
    exact hsO ⟨subset_closure ⟨⟨hxU, hy₀V⟩, mem_cross_singleton_iff.mpr (Or.inr rfl)⟩,
      mem_cross_singleton_iff.mpr (Or.inr rfl)⟩
  · intro y hyV s hsO
    exact hsO ⟨subset_closure ⟨⟨hx₀U, hyV⟩, mem_cross_singleton_iff.mpr (Or.inl rfl)⟩,
      mem_cross_singleton_iff.mpr (Or.inl rfl)⟩

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- When $Z$ is a regular space, the left-grouped evaluation map
`evalLeft : (X × S_{cro}(X × Y, Z)) × Y → Z` is separately continuous. -/
theorem isSeparatelyContinuous_evalLeft [RegularSpace Z] :
    IsSeparatelyContinuous (evalLeft (X := X) (Y := Y) (Z := Z)) := by
  refine ⟨fun xTil ↦ ?_, fun y₀ ↦ ?_⟩
  · simpa only [evalLeft_prod] using xTil.2.continuous_fst_fixed xTil.1
  · rw [continuous_iff_continuousAt]
    rintro ⟨x₀, s₀⟩
    refine (nhds_basis_opens (evalLeft ((x₀, s₀), y₀))).tendsto_right_iff.mpr
      fun W₀ ⟨hz₀, hW₀o⟩ ↦ ?_
    rw [evalLeft_apply] at hz₀
    obtain ⟨U, _, O, hUo, hx₀U, _, _, hOo, hs₀O, hUO, _⟩ :=
      exists_crossOpen_nhds_eval x₀ y₀ s₀ hW₀o hz₀
    refine mem_of_superset ((hUo.prod hOo).mem_nhds ⟨hx₀U, hs₀O⟩) ?_
    rintro ⟨x, s⟩ ⟨hxU, hsO⟩; exact hUO x hxU s hsO

/-- When $Z$ is a regular space, the right-grouped evaluation map
`evalRight : X × (Y × S_{cro}(X × Y, Z)) → Z` is separately continuous. -/
theorem isSeparatelyContinuous_evalRight [RegularSpace Z] :
    IsSeparatelyContinuous (evalRight (X := X) (Y := Y) (Z := Z)) := by
  refine ⟨fun x₀ ↦ ?_, fun yTil ↦ ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨y₀, s₀⟩
    refine (nhds_basis_opens (evalRight (x₀, (y₀, s₀)))).tendsto_right_iff.mpr
      fun W₀ ⟨hz₀, hW₀o⟩ ↦ ?_
    rw [evalRight_apply] at hz₀
    obtain ⟨_, V, O, _, _, hVo, hy₀V, hOo, hs₀O, _, hVO⟩ :=
      exists_crossOpen_nhds_eval x₀ y₀ s₀ hW₀o hz₀
    refine mem_of_superset ((hVo.prod hOo).mem_nhds ⟨hy₀V, hs₀O⟩) ?_
    rintro ⟨y, s⟩ ⟨hyV, hsO⟩; exact hVO y hyV s hsO
  · simpa only [evalRight_prod] using yTil.2.continuous_snd_fixed yTil.1

/-- Fixing $y \in Y$ and $s \in S_{cro}(X \times Y, Z)$, the slice
$x \mapsto \mathrm{evalMap}(x, y, s)$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_evalMap_fst (y : Y) (s : SeparatelyContinuousMap X Y Z) :
    Continuous (fun x : X ↦ evalMap (x, y, s)) := by
  simpa only [evalMap_apply] using s.continuous_snd_fixed y

/-- Fixing $x \in X$ and $s \in S_{cro}(X \times Y, Z)$, the slice
$y \mapsto \mathrm{evalMap}(x, y, s)$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_evalMap_snd (x : X) (s : SeparatelyContinuousMap X Y Z) :
    Continuous (fun y : Y ↦ evalMap (x, y, s)) := by
  simpa only [evalMap_apply] using s.continuous_fst_fixed x

/-- When $Z$ is a regular space, fixing $x \in X$ and $y \in Y$ yields a continuous evaluation map
$s \mapsto \mathrm{evalMap}(x, y, s)$ on $S_{cro}(X \times Y, Z)$. -/
@[continuity, fun_prop]
theorem continuous_evalMap_thd [RegularSpace Z] (x : X) (y : Y) :
    Continuous (fun s : SeparatelyContinuousMap X Y Z ↦ evalMap (x, y, s)) := by
  have hcomp : (fun s : SeparatelyContinuousMap X Y Z ↦ evalMap (x, y, s)) =
      (fun xTil : X × SeparatelyContinuousMap X Y Z ↦ evalLeft (xTil, y)) ∘ fun s ↦ (x, s) := by
    ext s; simp
  rw [hcomp]
  exact (isSeparatelyContinuous_evalLeft.continuous_snd_fixed y).comp
    (continuous_const.prodMk continuous_id)

end SeparateContinuity

section SeparateContinuityPi

universe u

/-- Three-factor type family `Fin 3 → Type u` indexing $X_0 \times X_1 \times X_2$ for
multi-variable separate continuity. -/
def evalFactor (X₀ X₁ X₂ : Type u) : Fin 3 → Type u
  | 0 => X₀
  | 1 => X₁
  | 2 => X₂

/-- Definitional unfolding of `evalFactor`. -/
theorem evalFactor_def (X₀ X₁ X₂ : Type u) (i : Fin 3) :
    evalFactor X₀ X₁ X₂ i = match i with | 0 => X₀ | 1 => X₁ | 2 => X₂ := rfl

/-- Value of `evalFactor` at index `0`. -/
@[simp, grind =]
theorem evalFactor_zero (X₀ X₁ X₂ : Type u) : evalFactor X₀ X₁ X₂ 0 = X₀ := rfl

/-- Value of `evalFactor` at index `1`. -/
@[simp, grind =]
theorem evalFactor_one (X₀ X₁ X₂ : Type u) : evalFactor X₀ X₁ X₂ 1 = X₁ := rfl

/-- Value of `evalFactor` at index `2`. -/
@[simp, grind =]
theorem evalFactor_two (X₀ X₁ X₂ : Type u) : evalFactor X₀ X₁ X₂ 2 = X₂ := rfl

/-- Coordinatewise `TopologicalSpace` instance on `evalFactor X₀ X₁ X₂`. -/
instance instTopologicalSpaceEvalFactor {X₀ X₁ X₂ : Type u}
    [t₀ : TopologicalSpace X₀] [t₁ : TopologicalSpace X₁] [t₂ : TopologicalSpace X₂] :
    ∀ i : Fin 3, TopologicalSpace (evalFactor X₀ X₁ X₂ i)
  | 0 => t₀
  | 1 => t₁
  | 2 => t₂

/-- Equivalence between `IsSeparatelyContinuousPi` on the dependent product
`∀ i : Fin 3, evalFactor X Y S i` and separate continuity in each of the three variables of
`evalMap`. -/
theorem isSeparatelyContinuousPi_evalMap_iff {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    IsSeparatelyContinuousPi
        (fun a : ∀ i : Fin 3, evalFactor X Y (SeparatelyContinuousMap X Y Z) i ↦
          evalMap (a 0, a 1, a 2)) ↔
      (∀ (y : Y) (s : SeparatelyContinuousMap X Y Z),
        Continuous (fun x : X ↦ evalMap (x, y, s))) ∧
      (∀ (x : X) (s : SeparatelyContinuousMap X Y Z),
        Continuous (fun y : Y ↦ evalMap (x, y, s))) ∧
      (∀ (x : X) (y : Y),
        Continuous (fun s : SeparatelyContinuousMap X Y Z ↦ evalMap (x, y, s))) := by
  rw [isSeparatelyContinuousPi_iff]
  constructor
  · intro h
    refine ⟨fun y s ↦ ?_, fun x s ↦ ?_, fun x y ↦ ?_⟩
    · rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
      · exact continuous_iff_continuousAt.mpr fun x ↦ IsEmpty.elim ‹_› x
      · let a : ∀ i : Fin 3, evalFactor X Y (SeparatelyContinuousMap X Y Z) i
          | 0 => x₀ | 1 => y | 2 => s
        simpa [a, Function.update] using h a 0
    · rcases isEmpty_or_nonempty Y with _ | ⟨⟨y₀⟩⟩
      · exact continuous_iff_continuousAt.mpr fun y ↦ IsEmpty.elim ‹_› y
      · let a : ∀ i : Fin 3, evalFactor X Y (SeparatelyContinuousMap X Y Z) i
          | 0 => x | 1 => y₀ | 2 => s
        simpa [a, Function.update] using h a 1
    · rcases isEmpty_or_nonempty (SeparatelyContinuousMap X Y Z) with _ | ⟨⟨s₀⟩⟩
      · exact continuous_iff_continuousAt.mpr fun s ↦ IsEmpty.elim ‹_› s
      · let a : ∀ i : Fin 3, evalFactor X Y (SeparatelyContinuousMap X Y Z) i
          | 0 => x | 1 => y | 2 => s₀
        simpa [a, Function.update] using h a 2
  · rintro ⟨h1, h2, h3⟩ a k
    fin_cases k
    · simpa [Function.update] using h1 (a 1) (a 2)
    · simpa [Function.update] using h2 (a 0) (a 2)
    · simpa [Function.update] using h3 (a 0) (a 1)

/-- When $Z$ is a regular space, the three-variable evaluation map on `evalFactor X Y S` satisfies
`IsSeparatelyContinuousPi`. -/
theorem isSeparatelyContinuousPi_evalMap {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [RegularSpace Z] :
    IsSeparatelyContinuousPi
      (fun a : ∀ i : Fin 3, evalFactor X Y (SeparatelyContinuousMap X Y Z) i ↦
        evalMap (a 0, a 1, a 2)) :=
  isSeparatelyContinuousPi_evalMap_iff.mpr
    ⟨fun y s ↦ continuous_evalMap_fst y s,
     fun x s ↦ continuous_evalMap_snd x s,
     fun x y ↦ continuous_evalMap_thd x y⟩

end SeparateContinuityPi

/-! ### 3. Everywhere discontinuity of evaluation maps (Proposition 3.1, part 2) -/

section EverywhereDiscontinuity

private lemma exists_mem_open_sdiff_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) {U A : Set X}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hAfin : A.Finite) :
    (U \ A).Nonempty := by
  by_contra hsub
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hsub
  obtain ⟨x, hxU⟩ := hUne
  have hAx_closed : IsClosed (A \ {x}) := hAfin.sdiff.isClosed
  have h_eq : U \ (A \ {x}) = {x} := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hyU, hy⟩ ↦ ?_, fun h ↦ h.symm ▸ ⟨hxU, fun hx ↦ hx.2 rfl⟩⟩
    by_contra hne; exact hy ⟨hsub hyU, hne⟩
  exact hX x (h_eq ▸ hUo.sdiff hAx_closed)

private lemma isClosed_cross_singleton {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] (c : X × Y) : IsClosed (cross {c}) := by
  rw [cross_singleton_eq]
  exact (isClosed_singleton.prod isClosed_univ).union (isClosed_univ.prod isClosed_singleton)

private lemma exists_closed_subset_cross_of_mem_crossOpenSubbase {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y] [TopologicalSpace Z]
    {M : Set (SeparatelyContinuousMap X Y Z)} (hM : M ∈ crossOpenSubbase) :
    ∃ (c : X × Y) (F : Set (X × Y)) (W : Set Z),
      F ⊆ cross {c} ∧ IsClosed F ∧ crossOpenSet F W = M := by
  obtain ⟨A, hA, W, _, rfl⟩ := mem_crossOpenSubbase_iff.mp hM
  obtain ⟨C, hC, G, _, _, rfl⟩ := mem_croFamily_iff.mp hA
  obtain ⟨c, rfl⟩ := mem_crFamily_iff.mp hC
  exact ⟨c, closure G ∩ cross {c}, W, Set.inter_subset_right,
    isClosed_closure.inter (isClosed_cross_singleton c), rfl⟩

private lemma not_isOpen_singleton_of_perfectSpace {X : Type*} [TopologicalSpace X] [PerfectSpace X]
    (x : X) : ¬ IsOpen ({x} : Set X) := fun h ↦ by
  obtain ⟨y, hy, hne⟩ := preperfect_iff_nhds.mp PerfectSpace.univ_preperfect x trivial {x}
    (h.mem_nhds rfl)
  exact hne hy.1

private def evalLeftHomeomorph (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] :
    (X × SeparatelyContinuousMap X Y Z) × Y ≃ₜ X × Y × SeparatelyContinuousMap X Y Z :=
  (Homeomorph.prodAssoc X (SeparatelyContinuousMap X Y Z) Y).trans
    (Homeomorph.prodCongr (Homeomorph.refl X)
      (Homeomorph.prodComm (SeparatelyContinuousMap X Y Z) Y))

/-- When $X$ and $Y$ are Tychonoff spaces without isolated points and $Z$ is a nontrivial Hausdorff
real topological vector space, the evaluation map `evalMap` is nowhere continuous. -/
theorem not_continuousAt_evalMap {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [Module ℝ Z] [ContinuousSMul ℝ Z] [T2Space Z] [Nontrivial Z]
    (q : X × Y × SeparatelyContinuousMap X Y Z) :
    ¬ ContinuousAt evalMap q := by
  classical
  rcases q with ⟨x₀, y₀, s₀⟩
  intro hcont
  obtain ⟨z₁, hz₁⟩ := exists_ne (s₀ (x₀, y₀))
  have hWo : IsOpen ({z₁}ᶜ : Set Z) := isClosed_singleton.isOpen_compl
  have hs₀W : evalMap (x₀, y₀, s₀) ∈ ({z₁}ᶜ : Set Z) := by
    simpa only [evalMap_apply, Set.mem_compl_iff, Set.mem_singleton_iff] using hz₁.symm
  have hpre : evalMap ⁻¹' ({z₁}ᶜ : Set Z) ∈ 𝓝 (x₀, (y₀, s₀)) := hcont (hWo.mem_nhds hs₀W)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U₀, hU₀, VO, hVO, hUVO⟩ := hpre
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hVO
  obtain ⟨V₀, hV₀, O₀, hO₀, hVO_sub⟩ := hVO
  obtain ⟨U, hUU₀, hUo, hx₀U⟩ := mem_nhds_iff.mp hU₀
  obtain ⟨V, hVV₀, hVo, hy₀V⟩ := mem_nhds_iff.mp hV₀
  obtain ⟨ℱ, hℱfin, hℱ, hℱO⟩ := mem_nhds_crossOpenTopology_iff.mp hO₀
  have hex : ∀ M : ℱ, ∃ (c : X × Y) (F : Set (X × Y)) (W : Set Z),
      F ⊆ cross {c} ∧ IsClosed F ∧ crossOpenSet F W = M.1 := fun M ↦
    exists_closed_subset_cross_of_mem_crossOpenSubbase (hℱ M.1 M.2).2
  choose c F W hF_sub hF_cl hM_eq using hex
  let _ : Finite ℱ := hℱfin.to_subtype
  obtain ⟨x₁, hx₁U, hx₁A⟩ :=
    exists_mem_open_sdiff_finite hX hUo ⟨x₀, hx₀U⟩ (Set.finite_range (fun M : ℱ ↦ (c M).1))
  obtain ⟨y₁, hy₁V, hy₁B⟩ :=
    exists_mem_open_sdiff_finite hY hVo ⟨y₀, hy₀V⟩ (Set.finite_range (fun M : ℱ ↦ (c M).2))
  let p₁ : X × Y := (x₁, y₁)
  let F_all : Set (X × Y) := ⋃ M : ℱ, F M
  have hF_all_cl : IsClosed F_all := by
    rw [show F_all = ⋃₀ Set.range (fun M : ℱ ↦ F M) by simp [F_all]]
    refine (Set.finite_range _).isClosed_sUnion ?_
    rintro _ ⟨M, rfl⟩; exact hF_cl M
  have hp₁_not : p₁ ∉ F_all := by
    rintro ⟨_, ⟨M, rfl⟩, hpM⟩
    rcases mem_cross_singleton_iff.mp (hF_sub M hpM) with h1 | h2
    · exact hx₁A ⟨M, h1.symm⟩
    · exact hy₁B ⟨M, h2.symm⟩
  obtain ⟨ψ, hψ_cont, hψ_p₁, hψ_F⟩ :=
    CompletelyRegularSpace.completely_regular p₁ F_all hF_all_cl hp₁_not
  let φ : C(X × Y, ℝ) :=
    ⟨fun p ↦ 1 - (ψ p : ℝ), continuous_const.sub (continuous_subtype_val.comp hψ_cont)⟩
  have hφ_p₁ : φ p₁ = 1 := by simp [φ, hψ_p₁]
  have hφ_F : ∀ p ∈ F_all, φ p = 0 := fun p hp ↦ by simp [φ, hψ_F hp]
  let d : SeparatelyContinuousMap X Y Z :=
    ofContinuousMap ⟨fun p ↦ φ p • (z₁ - s₀ p₁), φ.continuous.smul continuous_const⟩
  let s₁ : SeparatelyContinuousMap X Y Z := s₀ + d
  have hs₁_p₁ : s₁ p₁ = z₁ := by simp [s₁, d, hφ_p₁]
  have hs₁_F : ∀ p ∈ F_all, s₁ p = s₀ p := fun p hp ↦ by simp [s₁, d, hφ_F p hp]
  have hs₁_O₀ : s₁ ∈ O₀ := by
    refine hℱO fun M hMF ↦ ?_
    have hMeq : crossOpenSet (F ⟨M, hMF⟩) (W ⟨M, hMF⟩) = M := hM_eq ⟨M, hMF⟩
    rw [← hMeq, mem_crossOpenSet_iff]
    intro p hp
    rw [hs₁_F p (Set.mem_iUnion.mpr ⟨⟨M, hMF⟩, hp⟩)]
    have hs₀M : s₀ ∈ M := (hℱ M hMF).1
    rw [← hMeq, mem_crossOpenSet_iff] at hs₀M
    exact hs₀M hp
  have hev : evalMap (x₁, (y₁, s₁)) ∈ ({z₁}ᶜ : Set Z) :=
    hUVO ⟨hUU₀ hx₁U, hVO_sub ⟨hVV₀ hy₁V, hs₁_O₀⟩⟩
  rw [evalMap_apply, hs₁_p₁] at hev
  exact hev rfl

/-- When $X$ and $Y$ are Tychonoff spaces without isolated points and $Z$ is a nontrivial Hausdorff
real topological vector space, the left-grouped evaluation map `evalLeft` is nowhere continuous. -/
theorem not_continuousAt_evalLeft {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [Module ℝ Z] [ContinuousSMul ℝ Z] [T2Space Z] [Nontrivial Z]
    (q : (X × SeparatelyContinuousMap X Y Z) × Y) :
    ¬ ContinuousAt evalLeft q := by
  intro hcont
  have hcomp : evalLeft = evalMap ∘ evalLeftHomeomorph X Y Z := by ext ⟨⟨x, s⟩, y⟩; rfl
  rw [hcomp] at hcont
  exact not_continuousAt_evalMap hX hY (evalLeftHomeomorph X Y Z q)
    ((evalLeftHomeomorph X Y Z).isOpenEmbedding.continuousAt_iff.mp hcont)

/-- When $X$ and $Y$ are Tychonoff spaces without isolated points and $Z$ is a nontrivial Hausdorff
real topological vector space, the right-grouped evaluation map `evalRight` is nowhere
continuous. -/
theorem not_continuousAt_evalRight {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y] [T35Space Y]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y))
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [Module ℝ Z] [ContinuousSMul ℝ Z] [T2Space Z] [Nontrivial Z]
    (q : X × (Y × SeparatelyContinuousMap X Y Z)) :
    ¬ ContinuousAt evalRight q :=
  fun hcont ↦ not_continuousAt_evalMap hX hY q hcont

/-- Convenience variant of `not_continuousAt_evalMap` under `[PerfectSpace X] [PerfectSpace Y]`. -/
theorem not_continuousAt_evalMap_of_perfectSpace {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [PerfectSpace X]
    [TopologicalSpace Y] [T35Space Y] [PerfectSpace Y]
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [Module ℝ Z] [ContinuousSMul ℝ Z] [T2Space Z] [Nontrivial Z]
    (q : X × Y × SeparatelyContinuousMap X Y Z) :
    ¬ ContinuousAt evalMap q :=
  not_continuousAt_evalMap not_isOpen_singleton_of_perfectSpace
    not_isOpen_singleton_of_perfectSpace q

/-- Convenience variant of `not_continuousAt_evalLeft` under `[PerfectSpace X] [PerfectSpace Y]`. -/
theorem not_continuousAt_evalLeft_of_perfectSpace {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [PerfectSpace X]
    [TopologicalSpace Y] [T35Space Y] [PerfectSpace Y]
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [Module ℝ Z] [ContinuousSMul ℝ Z] [T2Space Z] [Nontrivial Z]
    (q : (X × SeparatelyContinuousMap X Y Z) × Y) :
    ¬ ContinuousAt evalLeft q :=
  not_continuousAt_evalLeft not_isOpen_singleton_of_perfectSpace
    not_isOpen_singleton_of_perfectSpace q

/-- Convenience variant of `not_continuousAt_evalRight` under `[PerfectSpace X] [PerfectSpace Y]`.
-/
theorem not_continuousAt_evalRight_of_perfectSpace {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [PerfectSpace X]
    [TopologicalSpace Y] [T35Space Y] [PerfectSpace Y]
    [AddCommGroup Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [Module ℝ Z] [ContinuousSMul ℝ Z] [T2Space Z] [Nontrivial Z]
    (q : X × (Y × SeparatelyContinuousMap X Y Z)) :
    ¬ ContinuousAt evalRight q :=
  not_continuousAt_evalRight not_isOpen_singleton_of_perfectSpace
    not_isOpen_singleton_of_perfectSpace q

end EverywhereDiscontinuity

/-! ### 4. Meagerness of $S_{cro}(X \times Y, Z)$ (Theorem 3.2) -/

section Meagerness

/-- If $X$ is a nonempty Choquet Tychonoff space without isolated points, $Y$ is a Tychonoff space
without isolated points that is first countable at some point, and $Z$ is a nontrivial metrizable
real topological vector space, then $S_{cro}(X \times Y, Z)$ is meager in itself. -/
theorem isMeagre_univ {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [Nonempty X]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) [IsChoquetSpace X]
    [TopologicalSpace Y] [T35Space Y]
    (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y)) (hY_cg : ∃ b : Y, (𝓝 b).IsCountablyGenerated)
    [AddCommGroup Z] [TopologicalSpace Z] [MetrizableSpace Z]
    [IsTopologicalAddGroup Z] [Module ℝ Z] [ContinuousSMul ℝ Z] [Nontrivial Z] :
    IsMeagre (Set.univ : Set (SeparatelyContinuousMap X Y Z)) := by
  by_contra hnot
  obtain ⟨B, hBo, hBne, -, hBBaire⟩ := exists_nonempty_isOpen_baireSpace_of_not_isMeagre hnot
  let _ : BaireSpace B := hBBaire
  let _ : Nonempty B := hBne.to_subtype
  obtain ⟨b, hb_cg⟩ := hY_cg
  let _ : (𝓝 b).IsCountablyGenerated := hb_cg
  let f : (X × B) → Y → Z := fun xTil y ↦ evalLeft ((xTil.1, xTil.2.1), y)
  have hfx : ∀ xTil : X × B, Continuous (f xTil) := fun xTil ↦ by
    simpa only [f, evalLeft_apply] using xTil.2.1.continuous_fst_fixed xTil.1
  have hfy : ∀ y : Y, Continuous (fun xTil : X × B ↦ f xTil y) := fun y ↦
    (isSeparatelyContinuous_evalLeft.continuous_snd_fixed y).comp
      (continuous_id.prodMap continuous_subtype_val)
  obtain ⟨⟨x₀, ⟨s₀, hs₀⟩⟩, hc⟩ :=
    exists_continuousAt_of_separatelyContinuous_of_baireSpace (b := b) hfx hfy
  let ι : (X × B) × Y → (X × SeparatelyContinuousMap X Y Z) × Y :=
    Prod.map (Prod.map id Subtype.val) id
  have hι : Topology.IsOpenEmbedding ι :=
    (Topology.IsOpenEmbedding.id.prodMap hBo.isOpenEmbedding_subtypeVal).prodMap
      Topology.IsOpenEmbedding.id
  rw [show Function.uncurry f = evalLeft ∘ ι from rfl] at hc
  exact not_continuousAt_evalLeft hX hY ((x₀, s₀), b) (hι.continuousAt_iff.mp hc)

/-- Under the hypotheses of `SeparatelyContinuousMap.isMeagre_univ`,
$S_{cro}(X \times Y, Z)$ is not a Baire space. -/
theorem not_baireSpace {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [Nonempty X]
    (hX : ∀ x : X, ¬ IsOpen ({x} : Set X)) [IsChoquetSpace X]
    [TopologicalSpace Y] [T35Space Y]
    (hY : ∀ y : Y, ¬ IsOpen ({y} : Set Y)) (hY_cg : ∃ b : Y, (𝓝 b).IsCountablyGenerated)
    [AddCommGroup Z] [TopologicalSpace Z] [MetrizableSpace Z]
    [IsTopologicalAddGroup Z] [Module ℝ Z] [ContinuousSMul ℝ Z] [Nontrivial Z] :
    ¬ BaireSpace (SeparatelyContinuousMap X Y Z) := fun _ ↦
  not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty (isMeagre_univ hX hY hY_cg (Z := Z))

/-- Convenience variant of `isMeagre_univ` under `[PerfectSpace X] [PerfectSpace Y]`. -/
theorem isMeagre_univ_of_perfectSpace {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [Nonempty X] [PerfectSpace X] [IsChoquetSpace X]
    [TopologicalSpace Y] [T35Space Y] [PerfectSpace Y]
    (hY_cg : ∃ b : Y, (𝓝 b).IsCountablyGenerated)
    [AddCommGroup Z] [TopologicalSpace Z] [MetrizableSpace Z]
    [IsTopologicalAddGroup Z] [Module ℝ Z] [ContinuousSMul ℝ Z] [Nontrivial Z] :
    IsMeagre (Set.univ : Set (SeparatelyContinuousMap X Y Z)) :=
  isMeagre_univ not_isOpen_singleton_of_perfectSpace not_isOpen_singleton_of_perfectSpace hY_cg

/-- Convenience variant of `not_baireSpace` under `[PerfectSpace X] [PerfectSpace Y]`. -/
theorem not_baireSpace_of_perfectSpace {X Y Z : Type*}
    [TopologicalSpace X] [T35Space X] [Nonempty X] [PerfectSpace X] [IsChoquetSpace X]
    [TopologicalSpace Y] [T35Space Y] [PerfectSpace Y]
    (hY_cg : ∃ b : Y, (𝓝 b).IsCountablyGenerated)
    [AddCommGroup Z] [TopologicalSpace Z] [MetrizableSpace Z]
    [IsTopologicalAddGroup Z] [Module ℝ Z] [ContinuousSMul ℝ Z] [Nontrivial Z] :
    ¬ BaireSpace (SeparatelyContinuousMap X Y Z) :=
  not_baireSpace not_isOpen_singleton_of_perfectSpace
    not_isOpen_singleton_of_perfectSpace hY_cg

end Meagerness

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete intended-domain non-vacuity witness:
$S_{cro}(\mathbb{R} \times \mathbb{R}, \mathbb{R})$ is meager in itself. -/
theorem isMeagre_univ_real :
    IsMeagre (Set.univ : Set (SeparatelyContinuousMap ℝ ℝ ℝ)) :=
  isMeagre_univ_of_perfectSpace ⟨0, inferInstance⟩

/-- Concrete non-vacuity witness: $S_{cro}(\mathbb{R} \times \mathbb{R}, \mathbb{R})$ is not a
Baire space. -/
theorem not_baireSpace_real :
    ¬ BaireSpace (SeparatelyContinuousMap ℝ ℝ ℝ) :=
  not_baireSpace_of_perfectSpace ⟨0, inferInstance⟩

/-- Compact-domain non-vacuity witness: $S_{cro}([0, 1] \times [0, 1], \mathbb{R})$ is meager in
itself. -/
theorem isMeagre_univ_unitInterval :
    IsMeagre (Set.univ : Set (SeparatelyContinuousMap unitInterval unitInterval ℝ)) :=
  have _ : IsChoquetSpace unitInterval :=
    (IsStrongChoquetSpace.of_r1Space_locallyCompactSpace (X := unitInterval)).isChoquetSpace
  isMeagre_univ_of_perfectSpace ⟨0, inferInstance⟩

/-- Sharpness witness for the no-isolated-points hypothesis on evaluation discontinuity: when
$X = \mathrm{PUnit}$ has an isolated point, `evalMap` on
$\mathrm{PUnit} \times Y \times S_{cro}(\mathrm{PUnit} \times Y, Z)$ is jointly continuous
whenever $Z$ is regular. -/
theorem continuous_evalMap_punit {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [RegularSpace Z] : Continuous (evalMap (X := PUnit) (Y := Y) (Z := Z)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀, s₀⟩
  refine (nhds_basis_opens (evalMap (x₀, y₀, s₀))).tendsto_right_iff.mpr fun W₀ ⟨hz₀, hW₀o⟩ ↦ ?_
  rw [evalMap_apply] at hz₀
  obtain ⟨W, ⟨hs₀W, hWo⟩, hWcl⟩ :=
    (hasBasis_opens_closure (s₀ (x₀, y₀))).mem_iff.mp (hW₀o.mem_nhds hz₀)
  let V : Set Y := (fun y : Y ↦ s₀ (PUnit.unit, y)) ⁻¹' W
  have hVo : IsOpen V := hWo.preimage (s₀.continuous_fst_fixed PUnit.unit)
  have hy₀V : y₀ ∈ V := hs₀W
  let p₀ : PUnit × Y := (PUnit.unit, y₀)
  let C : Set (PUnit × Y) := cross {p₀}
  have hC_eq : C = Set.univ := by ext ⟨x, y⟩; simp [C]
  let G : Set (PUnit × Y) := Set.univ ×ˢ V
  have hGC : G ⊆ C := by simp [hC_eq]
  have hGo : IsOpen ((↑) ⁻¹' G : Set C) :=
    (isOpen_univ.prod hVo).preimage continuous_subtype_val
  let A : Set (PUnit × Y) := closure G ∩ C
  have hA_cro : A ∈ croFamily PUnit Y := ⟨C, cross_singleton_mem_crFamily p₀, G, hGC, hGo, rfl⟩
  have hs₀_maps : Set.MapsTo (fun r : C ↦ s₀ r.1) ((↑) ⁻¹' G : Set C) W := by
    rintro ⟨⟨x, y⟩, _⟩ ⟨-, hyV⟩; exact hyV
  have hs₀A : s₀ ∈ crossOpenSet A W₀ := fun q ⟨hqG, hqC⟩ ↦ by
    have hq_cl : (⟨q, hqC⟩ : C) ∈ closure ((↑) ⁻¹' G : Set C) :=
      mem_closure_subtype_of_mem_closure_inter hGC hqC hqG
    have himg : (fun r : C ↦ s₀ r.1) '' closure ((↑) ⁻¹' G : Set C) ⊆ closure W :=
      (image_closure_subset_closure_image (s₀.continuous_restrict_cross p₀)).trans
        (closure_mono (Set.image_subset_iff.mpr hs₀_maps))
    exact hWcl (himg (Set.mem_image_of_mem _ hq_cl))
  refine mem_of_superset
    ((isOpen_univ.prod (hVo.prod (isOpen_crossOpenSet hA_cro hW₀o))).mem_nhds
      ⟨trivial, hy₀V, hs₀A⟩) ?_
  rintro ⟨x, y, s⟩ ⟨-, hyV, hsO⟩
  exact hsO ⟨subset_closure ⟨trivial, hyV⟩, hC_eq ▸ trivial⟩

/-- Sharpness witness for the no-isolated-points hypothesis on meagerness: on
$X = Y = \mathrm{Unit}$ with $Z = \mathbb{R}$,
$S_{cro}(\mathrm{Unit} \times \mathrm{Unit}, \mathbb{R})$ is homeomorphic to $\mathbb{R}$ and hence
is not meager. -/
theorem not_isMeagre_univ_punit :
    ¬ IsMeagre (Set.univ : Set (SeparatelyContinuousMap Unit Unit ℝ)) := by
  let e : ℝ ≃ₜ SeparatelyContinuousMap Unit Unit ℝ :=
    { toFun := const Unit Unit
      invFun := fun s ↦ s (Unit.unit, Unit.unit)
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ ext fun ⟨_, _⟩ ↦ rfl
      continuous_toFun := continuous_constMap Unit Unit
      continuous_invFun := continuous_evalMap_thd Unit.unit Unit.unit }
  exact @not_isMeagre_of_isOpen _ _ e.symm.isOpenEmbedding.baireSpace _ isOpen_univ
    Set.univ_nonempty

/-- Sharpness witness for `[Nonempty X]` in `SeparatelyContinuousMap.isMeagre_univ`: on
$X = \mathrm{Empty}$, $Y = \mathbb{R}$, and $Z = \mathbb{R}$, every hypothesis other than
`[Nonempty X]` holds, yet $S_{cro}(\mathrm{Empty} \times \mathbb{R}, \mathbb{R})$ is a singleton
and hence not meager. -/
theorem not_isMeagre_univ_empty :
    ¬ IsMeagre (Set.univ : Set (SeparatelyContinuousMap Empty ℝ ℝ)) := by
  let _ : Unique (SeparatelyContinuousMap Empty ℝ ℝ) :=
    ⟨⟨0⟩, fun s ↦ ext fun ⟨x, _⟩ ↦ Empty.elim x⟩
  let _ : BaireSpace (SeparatelyContinuousMap Empty ℝ ℝ) := baire_of_finite
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

/-- Sharpness witness for `[Nontrivial Z]` in `SeparatelyContinuousMap.isMeagre_univ`: on
$X = \mathbb{R}$, $Y = \mathbb{R}$, and $Z = \mathrm{Unit}$, every hypothesis other than
`[Nontrivial Z]` holds, yet $S_{cro}(\mathbb{R} \times \mathbb{R}, \mathrm{Unit})$ is a singleton
and hence not meager. -/
theorem not_isMeagre_univ_punit_codomain :
    ¬ IsMeagre (Set.univ : Set (SeparatelyContinuousMap ℝ ℝ Unit)) := by
  let _ : Unique (SeparatelyContinuousMap ℝ ℝ Unit) :=
    ⟨⟨const ℝ ℝ ()⟩, fun s ↦ ext fun _ ↦ rfl⟩
  let _ : BaireSpace (SeparatelyContinuousMap ℝ ℝ Unit) := baire_of_finite
  exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

end Witnesses

end SeparatelyContinuousMap

end Papers.arxiv_2406_05705
