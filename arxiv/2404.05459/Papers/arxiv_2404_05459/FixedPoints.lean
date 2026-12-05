module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinxiang Cao, Xiwei Wu, Yalun Liang, "A Coq
   Library of Sets for Teaching Denotational Semantics", arXiv:2404.05459,
   https://arxiv.org/abs/2404.05459, DOI: https://doi.org/10.4204/EPTCS.400.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2404_05459.Sets
public import Papers.arxiv_2404_05459.SetsEle

/-!
# Complete Lattices and Fixed Point Theorems for Unified Sets

This module formalizes the order-theoretic complete lattice properties and fixed point theorems
from Section 3 ("Applying fixed point theorems", `main.tex:502-531, 541`) of Cao, Wu, and Liang,
*"A Coq Library of Sets for Teaching Denotational Semantics"* (`arXiv:2404.05459`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2404_05459.SetsMonotone` and `Papers.arxiv_2404_05459.SetsOmegaContinuous`:
  monotonicity and ω-continuity predicates w.r.t. `Sets.included` and `SetsIndexed.indexedUnion`.
- `Papers.arxiv_2404_05459.IsSetsLUB` and `Papers.arxiv_2404_05459.IsSetsGLB`: least upper
  bound and greatest lower bound specifications under `Sets.included`.
- `Papers.arxiv_2404_05459.knasterTarskiLfp`, `Papers.arxiv_2404_05459.knasterTarskiGfp`, and
  `Papers.arxiv_2404_05459.kleeneLfp`: least and greatest fixed points via general intersection,
  general union, and countable iteration from `Sets.empty`.

## Main results

- `relation_inclusion_antisymm` (§3, `main.tex:515-530`): antisymmetry of inclusion on binary
  relations `State → State → Prop`.
- Complete-lattice least upper bound (`isSetsLUB_generalUnion`, `relation_complete_lattice_lub`)
  and greatest lower bound (`isSetsGLB_generalIntersect`) theorems (§3, `main.tex:510`).
- Knaster–Tarski least and greatest fixed point theorems (`knasterTarskiLfp_isFixedPt`,
  `knasterTarskiLfp_le`, `knasterTarskiGfp_isFixedPt`, `knasterTarskiGfp_ge`).
- Kleene fixed point theorem via natural-number induction (`kleeneLfp_isFixedPt`, `kleeneLfp_le`,
  `kleeneLfp_equiv_knasterTarskiLfp`; §3, `main.tex:541`).
- Exact bridges identifying `Sets.included`, `Sets.equiv`, `Sets.generalUnion`,
  `SetsIndexed.indexedUnion`, `knasterTarskiLfp`, and `kleeneLfp` on `State → State → Prop` with
  Mathlib's `CompleteLattice`, `OrderHom.lfp`, and `fixedPoints.lfp_eq_sSup_iterate`.
-/

public section

namespace Papers.arxiv_2404_05459

universe u v w

/-- Antisymmetry of set inclusion on binary state relations (`relation_inclusion_antisymm` in §3,
`main.tex:515-530`), proved directly via uncurried pair membership `(a, a₀) ∈ x`. -/
theorem relation_inclusion_antisymm {State : Type u} (x y : State → State → Prop)
    (hxy : Sets.included x y) (hyx : Sets.included y x) :
    Sets.equiv x y := by
  intro a a₀
  change SetsEle.mem (a, a₀) x ↔ SetsEle.mem (a, a₀) y
  exact ⟨hxy a a₀, hyx a a₀⟩

section AbstractFixedPoints

variable {T : Type u} [Sets T]

/-- Monotonicity of an endomap `f : T → T` w.r.t. `Sets.included`. -/
def SetsMonotone (f : T → T) : Prop :=
  ∀ ⦃x y : T⦄, Sets.included x y → Sets.included (f x) (f y)

/-- ω-continuity of an endomap `f : T → T`: preservation of countable ascending-chain unions. -/
def SetsOmegaContinuous [SetsIndexed ℕ T] (f : T → T) : Prop :=
  ∀ c : ℕ → T, (∀ n, Sets.included (c n) (c (n + 1))) →
    Sets.equiv (f (SetsIndexed.indexedUnion c)) (SetsIndexed.indexedUnion fun n ↦ f (c n))

/-- `u` is a least upper bound of a family `P : T → Prop` w.r.t. `Sets.included`. -/
def IsSetsLUB (P : T → Prop) (u : T) : Prop :=
  (∀ x, P x → Sets.included x u) ∧ (∀ y, (∀ x, P x → Sets.included x y) → Sets.included u y)

/-- `l` is a greatest lower bound of a family `P : T → Prop` w.r.t. `Sets.included`. -/
def IsSetsGLB (P : T → Prop) (l : T) : Prop :=
  (∀ x, P x → Sets.included l x) ∧ (∀ y, (∀ x, P x → Sets.included y x) → Sets.included y l)

/-- Knaster–Tarski least fixed point candidate `⋂ {x | f x ⊆ x}`. -/
def knasterTarskiLfp (f : T → T) : T :=
  Sets.generalIntersect fun x ↦ Sets.included (f x) x

/-- Knaster–Tarski greatest fixed point candidate `⋃ {x | x ⊆ f x}`. -/
def knasterTarskiGfp (f : T → T) : T :=
  Sets.generalUnion fun x ↦ Sets.included x (f x)

/-- Kleene least fixed point candidate `⋃_{n : ℕ} f^[n] ∅` (§3, `main.tex:541`). -/
def kleeneLfp [SetsIndexed ℕ T] (f : T → T) : T :=
  SetsIndexed.indexedUnion fun n : ℕ ↦ f^[n] Sets.empty

/-- Characterization of `SetsMonotone`. -/
theorem setsMonotone_iff {f : T → T} :
    SetsMonotone f ↔ ∀ ⦃x y : T⦄, Sets.included x y → Sets.included (f x) (f y) :=
  Iff.rfl

/-- Characterization of `SetsOmegaContinuous`. -/
theorem setsOmegaContinuous_iff [SetsIndexed ℕ T] {f : T → T} :
    SetsOmegaContinuous f ↔
      ∀ c : ℕ → T, (∀ n, Sets.included (c n) (c (n + 1))) →
        Sets.equiv (f (SetsIndexed.indexedUnion c)) (SetsIndexed.indexedUnion fun n ↦ f (c n)) :=
  Iff.rfl

/-- Membership characterization of `kleeneLfp`: an element lies in `kleeneLfp f` iff it lies in
some finite iterate `f^[n] ∅`. -/
theorem mem_kleeneLfp_iff {E : Type u} [SetsIndexed ℕ T] [SetsEle T E]
    [IsSetsEleIndexedLawful ℕ T E] (f : T → T) (e : E) :
    SetsEle.mem e (kleeneLfp f) ↔ ∃ n : ℕ, SetsEle.mem e (f^[n] Sets.empty) :=
  IsSetsEleIndexedLawful.mem_indexedUnion_iff e (fun n : ℕ ↦ f^[n] Sets.empty)

variable [IsSetsLawful T]

/-- Every family `P : T → Prop` has `Sets.generalUnion P` as its least upper bound under
`Sets.included` (§3, `main.tex:510`). -/
theorem isSetsLUB_generalUnion (P : T → Prop) : IsSetsLUB P (Sets.generalUnion P) :=
  ⟨fun x hx ↦ IsSetsLawful.included_generalUnion P x hx,
   fun y hy ↦ IsSetsLawful.generalUnion_included P y hy⟩

/-- Every family `P : T → Prop` has `Sets.generalIntersect P` as its greatest lower bound under
`Sets.included`. -/
theorem isSetsGLB_generalIntersect (P : T → Prop) : IsSetsGLB P (Sets.generalIntersect P) :=
  ⟨fun x hx ↦ IsSetsLawful.generalIntersect_included P x hx,
   fun y hy ↦ IsSetsLawful.included_generalIntersect P y hy⟩

/-- Least upper bounds are unique up to `Sets.equiv` by antisymmetry of `Sets.included`. -/
theorem isSetsLUB_unique {P : T → Prop} {u₁ u₂ : T}
    (h₁ : IsSetsLUB P u₁) (h₂ : IsSetsLUB P u₂) : Sets.equiv u₁ u₂ :=
  sets_included_antisymm (h₁.2 u₂ h₂.1) (h₂.2 u₁ h₁.1)

/-- Greatest lower bounds are unique up to `Sets.equiv` by antisymmetry of `Sets.included`. -/
theorem isSetsGLB_unique {P : T → Prop} {l₁ l₂ : T}
    (h₁ : IsSetsGLB P l₁) (h₂ : IsSetsGLB P l₂) : Sets.equiv l₁ l₂ :=
  sets_included_antisymm (h₂.2 l₁ h₁.1) (h₁.2 l₂ h₂.1)

/-- `(P(State × State), ⊆)` has least upper bounds for every family of binary relations
(§3, `main.tex:510`). -/
theorem relation_complete_lattice_lub {State : Type u}
    (P : (State → State → Prop) → Prop) :
    IsSetsLUB P (Sets.generalUnion P) :=
  isSetsLUB_generalUnion P

/-- `knasterTarskiLfp f` is below every pre-fixed point `f x ⊆ x`. -/
theorem knasterTarskiLfp_le {f : T → T} {x : T} (hx : Sets.included (f x) x) :
    Sets.included (knasterTarskiLfp f) x :=
  IsSetsLawful.generalIntersect_included (fun y ↦ Sets.included (f y) y) x hx

/-- Knaster–Tarski least fixed point theorem: for any monotone `f`, `f (lfp f) == lfp f`
(using antisymmetry `f x ⊆ x` and `x ⊆ f x` as discussed in §3, `main.tex:505-508`). -/
theorem knasterTarskiLfp_isFixedPt {f : T → T} (hf : SetsMonotone f) :
    Sets.equiv (f (knasterTarskiLfp f)) (knasterTarskiLfp f) := by
  have hpre : Sets.included (f (knasterTarskiLfp f)) (knasterTarskiLfp f) := by
    refine IsSetsLawful.included_generalIntersect (fun y ↦ Sets.included (f y) y) _ ?_
    intro y hy
    exact IsSetsLawful.included_trans (hf (knasterTarskiLfp_le hy)) hy
  have hpost : Sets.included (knasterTarskiLfp f) (f (knasterTarskiLfp f)) :=
    knasterTarskiLfp_le (hf hpre)
  exact sets_included_antisymm hpre hpost

/-- `knasterTarskiGfp f` is above every post-fixed point `x ⊆ f x`. -/
theorem knasterTarskiGfp_ge {f : T → T} {x : T} (hx : Sets.included x (f x)) :
    Sets.included x (knasterTarskiGfp f) :=
  IsSetsLawful.included_generalUnion (fun y ↦ Sets.included y (f y)) x hx

/-- Knaster–Tarski greatest fixed point theorem: for any monotone `f`, `f (gfp f) == gfp f`. -/
theorem knasterTarskiGfp_isFixedPt {f : T → T} (hf : SetsMonotone f) :
    Sets.equiv (f (knasterTarskiGfp f)) (knasterTarskiGfp f) := by
  have hpost : Sets.included (knasterTarskiGfp f) (f (knasterTarskiGfp f)) := by
    refine IsSetsLawful.generalUnion_included (fun y ↦ Sets.included y (f y)) _ ?_
    intro y hy
    exact IsSetsLawful.included_trans hy (hf (knasterTarskiGfp_ge hy))
  have hpre : Sets.included (f (knasterTarskiGfp f)) (knasterTarskiGfp f) :=
    knasterTarskiGfp_ge (hf hpost)
  exact sets_included_antisymm hpre hpost

/-- Iterates `f^[n] ∅` form an ascending chain under `Sets.included` by induction on `n`. -/
theorem iter_empty_ascending {f : T → T} (hf : SetsMonotone f) (n : ℕ) :
    Sets.included (f^[n] Sets.empty) (f^[n + 1] Sets.empty) := by
  induction n with
  | zero => exact IsSetsLawful.empty_included _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hf ih

/-- Every iterate `f^[n] ∅` is contained in any pre-fixed point `f x ⊆ x` by induction on `n`. -/
theorem iter_empty_le_of_preFixed {f : T → T} (hf : SetsMonotone f)
    {x : T} (hx : Sets.included (f x) x) (n : ℕ) :
    Sets.included (f^[n] Sets.empty) x := by
  induction n with
  | zero => exact IsSetsLawful.empty_included x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact IsSetsLawful.included_trans (hf ih) hx

variable [SetsIndexed ℕ T] [IsSetsIndexedLawful ℕ T]

/-- `kleeneLfp f` is contained in every pre-fixed point `f x ⊆ x` (§3, `main.tex:541`). -/
theorem kleeneLfp_le {f : T → T} (hf : SetsMonotone f) {x : T} (hx : Sets.included (f x) x) :
    Sets.included (kleeneLfp f) x :=
  IsSetsIndexedLawful.indexedUnion_included _ x (iter_empty_le_of_preFixed hf hx)

/-- Kleene fixed point theorem: for any monotone ω-continuous `f`, `f (kleeneLfp f) == kleeneLfp f`
(§3, `main.tex:541`). -/
theorem kleeneLfp_isFixedPt {f : T → T} (hf : SetsMonotone f) (hc : SetsOmegaContinuous f) :
    Sets.equiv (f (kleeneLfp f)) (kleeneLfp f) := by
  have hcont := hc (fun n ↦ f^[n] Sets.empty) (iter_empty_ascending hf)
  refine sets_equiv_trans hcont (sets_included_antisymm ?_ ?_)
  · refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun n ↦ ?_)
    have hstep : f (f^[n] Sets.empty) = f^[n + 1] Sets.empty :=
      (Function.iterate_succ_apply' f n Sets.empty).symm
    rw [hstep]
    exact IsSetsIndexedLawful.included_indexedUnion (fun k ↦ f^[k] Sets.empty) (n + 1)
  · refine IsSetsIndexedLawful.indexedUnion_included _ _ (fun n ↦ ?_)
    cases n with
    | zero => exact IsSetsLawful.empty_included _
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact IsSetsIndexedLawful.included_indexedUnion (fun m ↦ f (f^[m] Sets.empty)) k

/-- For any monotone ω-continuous `f`, the Kleene and Knaster–Tarski least fixed points agree
up to `Sets.equiv`. -/
theorem kleeneLfp_equiv_knasterTarskiLfp {f : T → T}
    (hf : SetsMonotone f) (hc : SetsOmegaContinuous f) :
    Sets.equiv (kleeneLfp f) (knasterTarskiLfp f) :=
  sets_included_antisymm
    (kleeneLfp_le hf (sets_equiv_included_l (knasterTarskiLfp_isFixedPt hf)))
    (knasterTarskiLfp_le (sets_equiv_included_l (kleeneLfp_isFixedPt hf hc)))

end AbstractFixedPoints

section MathlibCompleteLatticeBridge

/-- On binary relations `A → B → Prop`, `Sets.included` coincides with Mathlib's `≤`. -/
theorem sets_included_binary_iff_le {A : Type u} {B : Type v} (R S : A → B → Prop) :
    Sets.included R S ↔ R ≤ S :=
  Iff.rfl

/-- On binary relations `A → B → Prop`, `Sets.equiv` coincides with propositional equality `=`. -/
theorem sets_equiv_binary_iff_eq {A : Type u} {B : Type v} (R S : A → B → Prop) :
    Sets.equiv R S ↔ R = S := by
  constructor
  · intro h
    funext a b
    exact propext (h a b)
  · intro h a b
    rw [h]
    exact Iff.rfl

/-- On binary relations `A → B → Prop`, `Sets.generalUnion P` equals Mathlib's `sSup {R | P R}`. -/
theorem sets_generalUnion_binary_eq_sSup {A : Type u} {B : Type v}
    (P : (A → B → Prop) → Prop) :
    Sets.generalUnion P = sSup {R | P R} :=
  le_antisymm
    ((sets_included_binary_iff_le _ _).1
      (IsSetsLawful.generalUnion_included P _ (fun _ hR ↦ le_sSup hR)))
    (sSup_le fun R hR ↦
      (sets_included_binary_iff_le _ _).1 (IsSetsLawful.included_generalUnion P R hR))

/-- On binary relations `A → B → Prop`, `Sets.generalIntersect P` equals Mathlib's
`sInf {R | P R}`. -/
theorem sets_generalIntersect_binary_eq_sInf {A : Type u} {B : Type v}
    (P : (A → B → Prop) → Prop) :
    Sets.generalIntersect P = sInf {R | P R} :=
  le_antisymm
    (le_sInf fun R hR ↦
      (sets_included_binary_iff_le _ _).1 (IsSetsLawful.generalIntersect_included P R hR))
    ((sets_included_binary_iff_le _ _).1
      (IsSetsLawful.included_generalIntersect P _ (fun _ hR ↦ sInf_le hR)))

/-- On binary relations `A → B → Prop`, `SetsIndexed.indexedUnion f` equals Mathlib's
`⨆ i, f i`. -/
theorem sets_indexedUnion_binary_eq_iSup {I : Type v} {A : Type u} {B : Type w}
    (f : I → A → B → Prop) :
    SetsIndexed.indexedUnion f = ⨆ i, f i :=
  le_antisymm
    ((sets_included_binary_iff_le _ _).1
      (IsSetsIndexedLawful.indexedUnion_included f _ (fun i ↦ le_iSup f i)))
    (iSup_le fun i ↦
      (sets_included_binary_iff_le _ _).1 (IsSetsIndexedLawful.included_indexedUnion f i))

/-- For any Mathlib `OrderHom` on `State → State → Prop`, `knasterTarskiLfp f` equals
Mathlib's `OrderHom.lfp f`. -/
theorem knasterTarskiLfp_binary_eq_orderHom_lfp {State : Type u}
    (f : (State → State → Prop) →o (State → State → Prop)) :
    knasterTarskiLfp f = f.lfp := by
  apply le_antisymm
  · exact (sets_included_binary_iff_le _ _).1 (knasterTarskiLfp_le (le_of_eq f.map_lfp))
  · exact OrderHom.lfp_le f
      ((sets_included_binary_iff_le _ _).1
        (sets_equiv_included_l (knasterTarskiLfp_isFixedPt (fun _ _ h ↦ f.monotone h))))

/-- For any Mathlib ω-Scott-continuous `OrderHom` on `State → State → Prop`, `kleeneLfp f`
equals Mathlib's `OrderHom.lfp f` via `fixedPoints.lfp_eq_sSup_iterate`. -/
theorem kleeneLfp_binary_eq_orderHom_lfp {State : Type u}
    (f : (State → State → Prop) →o (State → State → Prop))
    (hc : OmegaCompletePartialOrder.ωScottContinuous f) :
    kleeneLfp f = f.lfp := by
  rw [fixedPoints.lfp_eq_sSup_iterate f hc]
  exact sets_indexedUnion_binary_eq_iSup (fun n : ℕ ↦ f^[n] (⊥ : State → State → Prop))

end MathlibCompleteLatticeBridge

end Papers.arxiv_2404_05459

end
