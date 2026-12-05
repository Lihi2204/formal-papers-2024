module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, "On a Rice theorem
   for dynamical properties of SFTs on groups", arXiv:2401.10347,
   https://arxiv.org/abs/2401.10347, DOI: https://doi.org/10.1007/s00013-025-02125-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2401_10347.Presentations

import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Presented Subshifts, SFTs, the Domino Problem, and Dynamical Properties

Connects finite SFT presentations `SFTPresentation ι` to canonical `MulSubshift` objects on
`Alphabet P.alphabet`, defines the class `IsSFT`, proves conjugacy invariance (`IsSFT.congr`) and
generating-set independence of the domino problem `dominoProblem` and `DecidableOnPresentations`,
and proves that undecidability of `dominoProblem` forces `G` to be infinite (hence nontrivial).

## Main declarations

* `Papers.arxiv_2401_10347.SFTPresentation.toNatSet` and
  `Papers.arxiv_2401_10347.SFTPresentation.toSubshift`: configuration set in `G → ℕ` and
  canonical `MulSubshift (Alphabet P.alphabet) G` determined by `P`.
* `Papers.arxiv_2401_10347.IsSFT`: SFT predicate on `MulSubshift A G` covering empty alphabets,
  with closure under `⊥`, `⊤`, `prod`, `sum`, and `MulSubshiftEquiv` (`IsSFT.congr`).
* `Papers.arxiv_2401_10347.exists_sftPresentation_equiv`: every `G`-SFT over a finite discrete
  alphabet is conjugate to `P.toSubshift gen` for some `P : SFTPresentation ι`.
* `Papers.arxiv_2401_10347.dominoProblem`,
  `Papers.arxiv_2401_10347.dominoProblem_manyOneReducible`,
  `Papers.arxiv_2401_10347.HasUndecidableDominoProblem`,
  `Papers.arxiv_2401_10347.not_finite_of_not_computablePred_dominoProblem`: the domino problem,
  its generating-set invariance, and infinitude of groups with undecidable domino problem.
* `Papers.arxiv_2401_10347.IsDynamicalProperty`, `Papers.arxiv_2401_10347.IsNontrivialOnSFTs`,
  `Papers.arxiv_2401_10347.DecidableOnPresentations`: conjugacy-invariant properties and
  presentation-level decidability.

## Source correspondence

* `main.tex` (`arXiv:2401.10347`, lines 126–151): subshifts,
  morphisms, conjugacies, dynamical properties, $X_{(A, \mathcal{F})}$, and $\mathrm{DP}(G)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10347

open Set Function SymbolicDynamics.FullShift
open scoped Pointwise
open scoped Papers.arxiv_2401_10347

/-! ### 1. Presented subshifts `toNatSet` and `toSubshift` -/

namespace SFTPresentation

section PresentedSubshift

variable {G : Type*} {ι : Type} [Group G] [DecidableEq ι]

/-- Set of configurations `x : G → ℕ` with values in `P.alphabet` in which no forbidden pattern
presentation from `P.forbidden` occurs along `gen`. -/
def toNatSet (gen : ι → G) (P : SFTPresentation ι) : Set (G → ℕ) :=
  {x : G → ℕ | (∀ g : G, x g ∈ P.alphabet) ∧
    ∀ p ∈ P.forbidden, ∀ g : G, ¬ p.occursIn gen x g}

theorem toNatSet_def (gen : ι → G) (P : SFTPresentation ι) :
    P.toNatSet gen = {x : G → ℕ | (∀ g : G, x g ∈ P.alphabet) ∧
      ∀ p ∈ P.forbidden, ∀ g : G, ¬ p.occursIn gen x g} := by rfl

@[simp]
theorem mem_toNatSet_iff {gen : ι → G} {P : SFTPresentation ι} {x : G → ℕ} :
    x ∈ P.toNatSet gen ↔
      (∀ g : G, x g ∈ P.alphabet) ∧ ∀ p ∈ P.forbidden, ∀ g : G, ¬ p.occursIn gen x g := Iff.rfl

private lemma isClosed_toSubshift (gen : ι → G) (P : SFTPresentation ι) :
    IsClosed {x : G → Alphabet P.alphabet |
      ∀ p ∈ P.forbidden, ∀ g : G, ¬ p.occursIn gen (fun h ↦ (x h).val) g} := by
  have heq : {x : G → Alphabet P.alphabet |
        ∀ p ∈ P.forbidden, ∀ g : G, ¬ p.occursIn gen (fun h ↦ (x h).val) g} =
      ⋂ p ∈ P.forbidden, ⋂ g : G,
        ({x : G → Alphabet P.alphabet | p.occursIn gen (fun h ↦ (x h).val) g})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
  rw [heq]
  refine isClosed_biInter fun p _ ↦ isClosed_iInter fun g ↦ IsOpen.isClosed_compl ?_
  have hpat : {x : G → Alphabet P.alphabet | p.occursIn gen (fun h ↦ (x h).val) g} =
      ⋂ w ∈ p.support,
        (fun x : G → Alphabet P.alphabet ↦ x (g * evalWord gen w)) ⁻¹'
          {a : Alphabet P.alphabet | a.val = p.config w} := by
    ext x
    simp only [PatternPresentation.occursIn_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_preimage]
  rw [hpat]
  exact p.support.finite_toSet.isOpen_biInter fun w _ ↦
    (isOpen_discrete _).preimage (continuous_apply _)

/-- Canonical `MulSubshift (Alphabet P.alphabet) G` determined by an SFT presentation `P` and
generator map `gen : ι → G`. -/
def toSubshift (gen : ι → G) (P : SFTPresentation ι) : MulSubshift (Alphabet P.alphabet) G where
  carrier := {x : G → Alphabet P.alphabet |
    ∀ p ∈ P.forbidden, ∀ g : G, ¬ p.occursIn gen (fun h ↦ (x h).val) g}
  isClosed := isClosed_toSubshift gen P
  mapsTo g x hx p hp h hoc := by
    refine hx p hp (g * h) (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
    have hw' := PatternPresentation.occursIn_iff.mp hoc w hw
    simpa [mulShift_apply, mul_assoc] using hw'

theorem toSubshift_def (gen : ι → G) (P : SFTPresentation ι) :
    (P.toSubshift gen : Set (G → Alphabet P.alphabet)) =
      {x : G → Alphabet P.alphabet |
        ∀ p ∈ P.forbidden, ∀ g : G, ¬ p.occursIn gen (fun h ↦ (x h).val) g} := by rfl

@[simp]
theorem mem_toSubshift_iff {gen : ι → G} {P : SFTPresentation ι}
    {x : G → Alphabet P.alphabet} :
    x ∈ P.toSubshift gen ↔
      ∀ p ∈ P.forbidden, ∀ g : G, ¬ p.occursIn gen (fun h ↦ (x h).val) g := Iff.rfl

theorem toSubshift_nonempty_iff_toNatSet_nonempty (gen : ι → G) (P : SFTPresentation ι) :
    ((P.toSubshift gen : MulSubshift (Alphabet P.alphabet) G) :
      Set (G → Alphabet P.alphabet)).Nonempty ↔ (P.toNatSet gen).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun g ↦ (x g).val, fun g ↦ (x g).mem, hx⟩
  · rintro ⟨x, hxA, hxf⟩
    exact ⟨fun g ↦ ⟨x g, hxA g⟩, hxf⟩

theorem toSubshift_eq_bot_iff_toNatSet_empty (gen : ι → G) (P : SFTPresentation ι) :
    P.toSubshift gen = ⊥ ↔ P.toNatSet gen = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← toSubshift_nonempty_iff_toNatSet_nonempty,
    MulSubshift.coe_nonempty, not_ne_iff]

private noncomputable def patternToMulPattern [DecidableEq G] (gen : ι → G) (P : SFTPresentation ι)
    [Inhabited (Alphabet P.alphabet)] (p : PatternPresentation ι) (hp : p ∈ P.forbidden)
    (_hcons : ∀ w₁ ∈ p.support, ∀ w₂ ∈ p.support,
      evalWord gen w₁ = evalWord gen w₂ → p.config w₁ = p.config w₂) :
    Pattern (Alphabet P.alphabet) G where
  config g := by
    classical
    exact if h : ∃ w ∈ p.support, evalWord gen w = g then
      ⟨p.config h.choose, P.pattern_mem_alphabet p hp h.choose h.choose_spec.1⟩
    else default
  support := p.support.image (evalWord gen)
  condition g hg := by
    classical
    have hnot : ¬ ∃ w ∈ p.support, evalWord gen w = g := by
      rintro ⟨w, hw, hwg⟩
      exact hg (Finset.mem_image.mpr ⟨w, hw, hwg⟩)
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot

private lemma patternToMulPattern_config_of_mem [DecidableEq G] (gen : ι → G)
    (P : SFTPresentation ι) [Inhabited (Alphabet P.alphabet)] (p : PatternPresentation ι)
    (hp : p ∈ P.forbidden)
    (hcons : ∀ w₁ ∈ p.support, ∀ w₂ ∈ p.support,
      evalWord gen w₁ = evalWord gen w₂ → p.config w₁ = p.config w₂)
    {w : FreeMonoid ι} (hw : w ∈ p.support) :
    ((patternToMulPattern gen P p hp hcons).config (evalWord gen w)).val = p.config w := by
  dsimp only [patternToMulPattern]
  split_ifs with h'
  · exact hcons _ h'.choose_spec.1 w hw h'.choose_spec.2
  · exact False.elim (h' ⟨w, hw, rfl⟩)

private lemma mulOccursInAt_patternToMulPattern_iff [DecidableEq G] (gen : ι → G)
    (P : SFTPresentation ι) [Inhabited (Alphabet P.alphabet)] (p : PatternPresentation ι)
    (hp : p ∈ P.forbidden)
    (hcons : ∀ w₁ ∈ p.support, ∀ w₂ ∈ p.support,
      evalWord gen w₁ = evalWord gen w₂ → p.config w₁ = p.config w₂)
    (x : G → Alphabet P.alphabet) (g : G) :
    (patternToMulPattern gen P p hp hcons).mulOccursInAt x g ↔
      p.occursIn gen (fun h ↦ (x h).val) g := by
  simp only [Pattern.mulOccursInAt_iff, PatternPresentation.occursIn_iff]
  constructor
  · intro h w hw
    have hw_img : evalWord gen w ∈ (patternToMulPattern gen P p hp hcons).support :=
      Finset.mem_image.mpr ⟨w, hw, rfl⟩
    have hx := congrArg Alphabet.val (h (evalWord gen w) hw_img)
    rwa [patternToMulPattern_config_of_mem gen P p hp hcons hw] at hx
  · intro h u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    exact Alphabet.ext ((h w hw).trans (patternToMulPattern_config_of_mem gen P p hp hcons hw).symm)

/-- When `P.alphabet` is nonempty, `P.toSubshift gen` equals `MulSubshift.ofForbidden F` for an
explicit finite pattern set `F`. -/
theorem toSubshift_eq_ofForbidden (gen : ι → G) (P : SFTPresentation ι)
    [Inhabited (Alphabet P.alphabet)] :
    ∃ F : Finset (Pattern (Alphabet P.alphabet) G),
      P.toSubshift gen = MulSubshift.ofForbidden (↑F : Set (Pattern (Alphabet P.alphabet) G)) := by
  classical
  let F : Finset (Pattern (Alphabet P.alphabet) G) :=
    P.forbidden.attach.biUnion fun ph ↦
      if h : ∀ w₁ ∈ ph.1.support, ∀ w₂ ∈ ph.1.support,
          evalWord gen w₁ = evalWord gen w₂ → ph.1.config w₁ = ph.1.config w₂ then
        {patternToMulPattern gen P ph.1 ph.2 h}
      else ∅
  refine ⟨F, MulSubshift.ext fun x ↦ ?_⟩
  rw [mem_toSubshift_iff, MulSubshift.mem_ofForbidden_iff]
  constructor
  · intro hx q hq g hoc
    rw [Finset.mem_coe, Finset.mem_biUnion] at hq
    rcases hq with ⟨⟨p, hp⟩, _, hqp⟩
    dsimp only at hqp
    split_ifs at hqp with hcons
    · rw [Finset.mem_singleton] at hqp; subst hqp
      rw [mulOccursInAt_patternToMulPattern_iff] at hoc
      exact hx p hp g hoc
    · simp at hqp
  · intro hx p hp g hoc
    by_cases hcons : ∀ w₁ ∈ p.support, ∀ w₂ ∈ p.support,
        evalWord gen w₁ = evalWord gen w₂ → p.config w₁ = p.config w₂
    · have hmem : patternToMulPattern gen P p hp hcons ∈ F := by
        refine Finset.mem_biUnion.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, ?_⟩
        dsimp only
        split_ifs
        exact Finset.mem_singleton_self _
      exact hx _ (Finset.mem_coe.mpr hmem) g
        ((mulOccursInAt_patternToMulPattern_iff gen P p hp hcons x g).mpr hoc)
    · push Not at hcons
      rcases hcons with ⟨w₁, hw₁, w₂, hw₂, heq, hne⟩
      rw [PatternPresentation.occursIn_iff] at hoc
      exact hne ((hoc w₁ hw₁).symm.trans (by rw [heq]; exact hoc w₂ hw₂))

end PresentedSubshift

end SFTPresentation

/-! ### 2. `IsSFT`, conjugacy invariance, and presentation correspondence -/

/-- A subshift `X : MulSubshift A G` over a discrete alphabet is a **subshift of finite type**
if it is empty or admits a finite forbidden-pattern presentation. -/
def IsSFT {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Monoid G] [IsLeftCancelMul G]
    (X : MulSubshift A G) : Prop :=
  (X : Set (G → A)) = ∅ ∨ ∃ _ : Inhabited A, X.IsOfFiniteType

theorem isSFT_def {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Monoid G]
    [IsLeftCancelMul G] (X : MulSubshift A G) :
    IsSFT X = ((X : Set (G → A)) = ∅ ∨ ∃ _ : Inhabited A, X.IsOfFiniteType) := by rfl

private lemma isOfFiniteType_of_inhabited {A G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Monoid G] [IsLeftCancelMul G]
    (instA h₁ : Inhabited A) {X : MulSubshift A G} (F : Finset (@Pattern A G h₁))
    (hX : ∀ x : G → A, x ∈ X ↔ ∀ p ∈ F, ∀ g : G, ¬ @Pattern.mulOccursInAt A G h₁ _ p x g) :
    @MulSubshift.IsOfFiniteType A G _ _ instA _ _ X := by
  classical
  let _ := instA
  let F' : Finset (Pattern A G) :=
    F.image fun p ↦ Pattern.fromConfig (fun g ↦ @Pattern.config A G h₁ p g)
      (@Pattern.support A G h₁ p)
  refine ⟨F', MulSubshift.ext fun x ↦ ?_⟩
  rw [MulSubshift.mem_ofForbidden_iff, hX x]
  constructor
  · intro hx q hq g hoc
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨p, hp, rfl⟩
    exact hx p hp g (by
      rw [@Pattern.mulOccursInAt_iff A G h₁]
      intro h hh
      have h1 := Pattern.mulOccursInAt_iff.mp hoc h (by rw [Pattern.fromConfig_support]; exact hh)
      rwa [Pattern.fromConfig_config_of_mem _ _ hh] at h1)
  · intro hx p hp g hoc
    refine hx (Pattern.fromConfig (fun g ↦ @Pattern.config A G h₁ p g)
        (@Pattern.support A G h₁ p))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp)) g (by
        rw [Pattern.mulOccursInAt_iff]
        intro h hh
        rw [Pattern.fromConfig_support] at hh
        rw [Pattern.fromConfig_config_of_mem _ _ hh]
        exact (@Pattern.mulOccursInAt_iff A G h₁).mp hoc h hh)

theorem isSFT_iff_isOfFiniteType {A G : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [instA : Inhabited A] [Monoid G] [IsLeftCancelMul G] {X : MulSubshift A G} :
    IsSFT X ↔ X.IsOfFiniteType := by
  constructor
  · rintro (hbot | ⟨hinst, ⟨F, hXF⟩⟩)
    · rw [MulSubshift.coe_eq_empty.mp hbot]
      exact MulSubshift.isOfFiniteType_bot
    · have hX : ∀ x : G → A, x ∈ X ↔
          ∀ p ∈ F, ∀ g : G, ¬ @Pattern.mulOccursInAt A G hinst _ p x g := fun x ↦ by
        rw [hXF]
        exact @MulSubshift.mem_ofForbidden_iff A G _ _ hinst _ _ ↑F x
      exact isOfFiniteType_of_inhabited instA hinst F hX
  · intro hft
    exact .inr ⟨inferInstance, hft⟩

theorem isSFT_bot {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Monoid G]
    [IsLeftCancelMul G] :
    IsSFT (⊥ : MulSubshift A G) :=
  .inl MulSubshift.coe_bot

theorem isSFT_top {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Monoid G]
    [IsLeftCancelMul G] :
    IsSFT (⊤ : MulSubshift A G) := by
  by_cases hA : Nonempty A
  · obtain ⟨a⟩ := hA
    let _ : Inhabited A := ⟨a⟩
    exact .inr ⟨⟨a⟩, MulSubshift.isOfFiniteType_top⟩
  · have _ : IsEmpty A := not_nonempty_iff.mp hA
    exact .inl (Set.eq_empty_of_forall_notMem fun x _ ↦ isEmptyElim (x 1))

theorem IsSFT.prod {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Monoid G] [IsLeftCancelMul G]
    {X : MulSubshift A G} {Y : MulSubshift B G} (hX : IsSFT X) (hY : IsSFT Y) :
    IsSFT (X.prod Y) := by
  rcases (X : Set (G → A)).eq_empty_or_nonempty with hXe | ⟨x, _⟩
  · refine .inl (Set.eq_empty_of_forall_notMem fun z hz ↦ ?_)
    have hz1 : (fun g ↦ (z g).1) ∈ (X : Set (G → A)) := (MulSubshift.mem_prod_iff.mp hz).1
    rw [hXe] at hz1
    exact hz1
  · rcases (Y : Set (G → B)).eq_empty_or_nonempty with hYe | ⟨y, _⟩
    · refine .inl (Set.eq_empty_of_forall_notMem fun z hz ↦ ?_)
      have hz2 : (fun g ↦ (z g).2) ∈ (Y : Set (G → B)) := (MulSubshift.mem_prod_iff.mp hz).2
      rw [hYe] at hz2
      exact hz2
    · let _ : Inhabited A := ⟨x 1⟩
      let _ : Inhabited B := ⟨y 1⟩
      exact .inr ⟨inferInstance,
        MulSubshift.IsOfFiniteType.prod
          ((isSFT_iff_isOfFiniteType).mp hX)
          ((isSFT_iff_isOfFiniteType).mp hY)⟩

private lemma isSFT_sum_empty_left {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [TopologicalSpace B] [DiscreteTopology B] [Monoid G] [IsLeftCancelMul G]
    {X : MulSubshift A G} {Y : MulSubshift B G}
    (hX : (X : Set (G → A)) = ∅) (hY : IsSFT Y) :
    IsSFT (X.sum Y) := by
  classical
  rcases (Y : Set (G → B)).eq_empty_or_nonempty with hYe | ⟨y₀, _⟩
  · refine .inl (Set.eq_empty_of_forall_notMem fun z hz ↦ ?_)
    rcases MulSubshift.mem_sum_iff.mp hz with ⟨x, hx, _⟩ | ⟨y, hy, _⟩
    · have hmem : x ∈ (X : Set (G → A)) := hx; rw [hX] at hmem; exact hmem
    · have hmem : y ∈ (Y : Set (G → B)) := hy; rw [hYe] at hmem; exact hmem
  · let _ : Inhabited B := ⟨y₀ 1⟩
    let _ : Inhabited (A ⊕ B) := ⟨.inr default⟩
    let _ : Fintype A := Fintype.ofFinite A
    rcases (isSFT_iff_isOfFiniteType).mp hY with ⟨F, rfl⟩
    let patL : Finset (Pattern (A ⊕ B) G) :=
      (Finset.univ : Finset A).image fun a ↦
        { config := fun g ↦ if g = 1 then .inl a else default
          support := {1}
          condition := fun _ hg ↦ by simp [Finset.notMem_singleton.mp hg] }
    let liftR (p : Pattern B G) : Pattern (A ⊕ B) G :=
      { config := fun g ↦ if g ∈ p.support then .inr (p.config g) else default
        support := p.support
        condition := fun _ hg ↦ by simp [hg] }
    let patR : Finset (Pattern (A ⊕ B) G) :=
      F.biUnion fun p ↦ if p.support.Nonempty then {liftR p}
        else {Pattern.emptyPattern}
    refine .inr ⟨inferInstance, ⟨patL ∪ patR, MulSubshift.ext fun z ↦ ?_⟩⟩
    rw [MulSubshift.mem_sum_iff, MulSubshift.mem_ofForbidden_iff]
    constructor
    · rintro (⟨x, hx, _⟩ | ⟨y, hy, rfl⟩)
      · have hmem : x ∈ (X : Set (G → A)) := hx; rw [hX] at hmem; exact False.elim hmem
      · intro q hq g hoc
        rw [MulSubshift.mem_ofForbidden_iff] at hy
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hq) with hl | hr
        · rcases Finset.mem_image.mp hl with ⟨a, _, rfl⟩
          have h1 := hoc 1 (by simp)
          simp at h1
        · rcases Finset.mem_biUnion.mp hr with ⟨p, hpF, hqp⟩
          split_ifs at hqp with hpne
          · rw [Finset.mem_singleton] at hqp; subst hqp
            refine hy p hpF g fun u hu ↦ ?_
            have hu' := hoc u hu
            simpa [liftR, hu] using hu'
          · rw [Finset.mem_singleton] at hqp; subst hqp
            exact hy p hpF g fun u hu ↦ False.elim (hpne ⟨u, hu⟩)
    · intro hz
      have hzR : ∀ g : G, ∃ b : B, z g = .inr b := fun g ↦ by
        cases hzg : z g with
        | inl a =>
          exfalso
          refine hz _ (Finset.mem_coe.mpr (Finset.mem_union_left patR
            (Finset.mem_image_of_mem _ (Finset.mem_univ a)))) g fun u hu ↦ ?_
          rw [Finset.mem_singleton] at hu; subst hu
          simp [hzg]
        | inr b => exact ⟨b, rfl⟩
      let y : G → B := fun g ↦ Sum.elim (fun _ ↦ default) id (z g)
      have hzy : z = Sum.inr ∘ y := funext fun g ↦ by
        obtain ⟨b, hb⟩ := hzR g
        simp [y, hb]
      refine .inr ⟨y, MulSubshift.mem_ofForbidden_iff.mpr fun p hpF g hoc ↦ ?_, hzy⟩
      by_cases hpne : p.support.Nonempty
      · refine hz (liftR p) (Finset.mem_coe.mpr (Finset.mem_union_right patL
          (Finset.mem_biUnion.mpr ⟨p, hpF, by simp [hpne]⟩))) g fun u hu ↦ ?_
        have hu' : u ∈ p.support := hu
        rw [hzy, Function.comp_apply, hoc u hu']
        simp [liftR, hu']
      · refine hz Pattern.emptyPattern (Finset.mem_coe.mpr (Finset.mem_union_right patL
          (Finset.mem_biUnion.mpr ⟨p, hpF, by simp [hpne]⟩))) g
          (Pattern.mulOccursInAt_emptyPattern z g)

theorem IsSFT.sum {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Group G]
    {S : Finset G} (hS : Group.IsSymmetricGeneratingSet (S : Set G))
    {X : MulSubshift A G} {Y : MulSubshift B G} (hX : IsSFT X) (hY : IsSFT Y) :
    IsSFT (X.sum Y) := by
  rcases (X : Set (G → A)).eq_empty_or_nonempty with hXe | ⟨x₀, _⟩
  · exact isSFT_sum_empty_left hXe hY
  · rcases (Y : Set (G → B)).eq_empty_or_nonempty with hYe | ⟨y₀, _⟩
    · have hcomm : MulSubshiftEquiv (Y.sum X) (X.sum Y) := MulSubshift.sumCommEquiv Y X
      have hsumYX : IsSFT (Y.sum X) := isSFT_sum_empty_left hYe hX
      classical
      let _ : Inhabited A := ⟨x₀ 1⟩
      rcases hsumYX with hbot | ⟨_, ⟨F, hF⟩⟩
      · refine .inl (Set.eq_empty_of_forall_notMem fun z hz ↦ ?_)
        have hz' : (hcomm.symm ⟨z, hz⟩).1 ∈ (Y.sum X : Set (G → B ⊕ A)) :=
          (hcomm.symm ⟨z, hz⟩).2
        rw [hbot] at hz'
        exact hz'
      · let _ : Inhabited (A ⊕ B) := ⟨.inl default⟩
        let swapP (p : Pattern (B ⊕ A) G) : Pattern (A ⊕ B) G :=
          Pattern.fromConfig (fun g ↦ Sum.swap (p.config g)) p.support
        refine .inr ⟨inferInstance, ⟨F.image swapP, MulSubshift.ext fun z ↦ ?_⟩⟩
        have hz_iff : z ∈ X.sum Y ↔ (Sum.swap ∘ z) ∈ Y.sum X := by
          simp only [MulSubshift.mem_sum_iff]
          constructor
          · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
            · exact .inr ⟨x, hx, funext fun g ↦ rfl⟩
            · exact .inl ⟨y, hy, funext fun g ↦ rfl⟩
          · rintro (⟨y, hy, hyz⟩ | ⟨x, hx, hxz⟩)
            · exact .inr ⟨y, hy, funext fun g ↦ by
                have := congrArg Sum.swap (congrFun hyz g); simpa using this⟩
            · exact .inl ⟨x, hx, funext fun g ↦ by
                have := congrArg Sum.swap (congrFun hxz g); simpa using this⟩
        rw [hz_iff, hF, MulSubshift.mem_ofForbidden_iff, MulSubshift.mem_ofForbidden_iff]
        simp only [Finset.coe_image, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, Pattern.mulOccursInAt_iff, swapP, Pattern.fromConfig_support]
        refine forall₂_congr fun p _ ↦ forall_congr' fun g ↦ not_congr ?_
        refine forall₂_congr fun h hh ↦ ?_
        rw [Pattern.fromConfig_config_of_mem _ _ hh, Function.comp_apply]
        exact ⟨fun heq ↦ by simpa using congrArg Sum.swap heq,
          fun heq ↦ by simpa using congrArg Sum.swap heq⟩
    · let _ : Inhabited A := ⟨x₀ 1⟩
      let _ : Inhabited B := ⟨y₀ 1⟩
      exact .inr ⟨inferInstance,
        MulSubshift.IsOfFiniteType.sum hS
          ((isSFT_iff_isOfFiniteType).mp hX)
          ((isSFT_iff_isOfFiniteType).mp hY)⟩

theorem IsSFT.congr {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Monoid G] [IsLeftCancelMul G]
    {X : MulSubshift A G} {Y : MulSubshift B G} (e : MulSubshiftEquiv X Y) (hX : IsSFT X) :
    IsSFT Y := by
  classical
  rcases (X : Set (G → A)).eq_empty_or_nonempty with hXe | ⟨x₀, hx₀⟩
  · refine .inl (Set.eq_empty_of_forall_notMem fun y hy ↦ ?_)
    have hx : (e.symm ⟨y, hy⟩).1 ∈ (X : Set (G → A)) := (e.symm ⟨y, hy⟩).2
    rw [hXe] at hx
    exact hx
  · have hy₀ : (e ⟨x₀, hx₀⟩).1 ∈ Y := (e ⟨x₀, hx₀⟩).2
    let _ : Inhabited A := ⟨x₀ 1⟩
    let _ : Inhabited B := ⟨(e ⟨x₀, hx₀⟩).1 1⟩
    rcases (isSFT_iff_isOfFiniteType).mp hX with ⟨F, hXF⟩
    obtain ⟨U₁, f₁, hf₁⟩ :=
      (MulSubshift.isMorphism_iff_exists_mulSlidingBlockCode X Y e).mp e.isMorphism
    obtain ⟨U₂, f₂, hf₂⟩ :=
      (MulSubshift.isMorphism_iff_exists_mulSlidingBlockCode Y X e.symm).mp e.symm.isMorphism
    let W : Finset G := ({1} : Finset G) ∪ (U₁ * U₂) ∪ F.biUnion fun p ↦ p.support * U₂
    have h1W : (1 : G) ∈ W :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 1))
    have hU12W : ∀ {u₁ u₂ : G}, u₁ ∈ U₁ → u₂ ∈ U₂ → u₁ * u₂ ∈ W := fun {u₁ u₂} hu₁ hu₂ ↦
      Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_mul.mpr ⟨u₁, hu₁, u₂, hu₂, rfl⟩))
    have hFU2W : ∀ {p : Pattern A G}, p ∈ F → ∀ {h u₂ : G}, h ∈ p.support → u₂ ∈ U₂ →
        h * u₂ ∈ W := fun {p} hp {h u₂} hh hu₂ ↦
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_mul.mpr ⟨h, hh, u₂, hu₂, rfl⟩⟩)
    let badPat (q : Pattern B G) : Prop :=
      q.support = W ∧
        ¬ ((∀ p ∈ F, ¬ p.mulOccursInAt (mulSlidingBlockCode U₂ f₂ q.config) 1) ∧
          mulSlidingBlockCode U₁ f₁ (mulSlidingBlockCode U₂ f₂ q.config) 1 = q.config 1)
    let F_Y : Set (Pattern B G) := {q : Pattern B G | badPat q}
    have hWin : Y.HasWindow W := by
      refine ⟨F_Y, fun q hq ↦ hq.1.subset, MulSubshift.ext fun y ↦ ?_⟩
      rw [MulSubshift.mem_ofForbidden_iff]
      constructor
      · intro hy q hq g hoc
        have hx_mem : (e.symm ⟨y, hy⟩).1 ∈ X := (e.symm ⟨y, hy⟩).2
        have hx_eq : (e.symm ⟨y, hy⟩).1 = mulSlidingBlockCode U₂ f₂ y := hf₂ ⟨y, hy⟩
        have hy_eq : y = mulSlidingBlockCode U₁ f₁ (e.symm ⟨y, hy⟩).1 := by
          have := hf₁ (e.symm ⟨y, hy⟩)
          simpa using this
        have hqW : ∀ w ∈ W, y (g * w) = q.config w := fun w hw ↦
          hoc w (hq.1.symm ▸ hw)
        have hp_ok : ∀ p ∈ F, ¬ p.mulOccursInAt (mulSlidingBlockCode U₂ f₂ q.config) 1 := by
          intro p hp hpoc
          have hpx : p.mulOccursInAt (e.symm ⟨y, hy⟩).1 g := by
            rw [Pattern.mulOccursInAt_iff]
            intro h hh
            have h1 := (Pattern.mulOccursInAt_iff.mp hpoc) h hh
            rw [one_mul, mulSlidingBlockCode_apply] at h1
            rw [hx_eq, mulSlidingBlockCode_apply, ← h1]
            congr 1; funext u₂
            rw [mul_assoc]
            exact hqW (h * u₂.1) (hFU2W hp hh u₂.2)
          have hx_mem' : (e.symm ⟨y, hy⟩).1 ∈
              (MulSubshift.ofForbidden (↑F : Set (Pattern A G)) : Set (G → A)) :=
            hXF ▸ hx_mem
          rw [SetLike.mem_coe, MulSubshift.mem_ofForbidden_iff] at hx_mem'
          exact hx_mem' p hp g hpx
        have hinv_ok :
            mulSlidingBlockCode U₁ f₁ (mulSlidingBlockCode U₂ f₂ q.config) 1 = q.config 1 := by
          have hinner : (fun u₁ : U₁ ↦ mulSlidingBlockCode U₂ f₂ q.config (1 * u₁.1)) =
              fun u₁ : U₁ ↦ mulSlidingBlockCode U₂ f₂ y (g * u₁.1) := by
            funext u₁
            simp only [mulSlidingBlockCode_apply, one_mul, mul_assoc]
            congr 1; funext u₂
            exact (hqW (u₁.1 * u₂.1) (hU12W u₁.2 u₂.2)).symm
          calc mulSlidingBlockCode U₁ f₁ (mulSlidingBlockCode U₂ f₂ q.config) 1
              = f₁ fun u₁ ↦ mulSlidingBlockCode U₂ f₂ q.config (1 * u₁.1) :=
                  mulSlidingBlockCode_apply U₁ f₁ _ 1
            _ = f₁ fun u₁ ↦ mulSlidingBlockCode U₂ f₂ y (g * u₁.1) := congrArg f₁ hinner
            _ = mulSlidingBlockCode U₁ f₁ (mulSlidingBlockCode U₂ f₂ y) g :=
                  (mulSlidingBlockCode_apply U₁ f₁ _ g).symm
            _ = y g := by rw [← hx_eq, ← hy_eq]
            _ = q.config 1 := by simpa using hqW 1 h1W
        exact hq.2 ⟨hp_ok, hinv_ok⟩
      · intro hy
        let x : G → A := mulSlidingBlockCode U₂ f₂ y
        have hx : x ∈ X := by
          rw [hXF, MulSubshift.mem_ofForbidden_iff]
          intro p hp g hoc
          let q : Pattern B G := Pattern.fromConfig (mulShift g y) W
          have hqoc : q.mulOccursInAt y g :=
            Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt.mp rfl
          have hqbad : q ∈ F_Y := by
            refine ⟨Pattern.fromConfig_support _ _, fun ⟨hp_ok, _⟩ ↦ ?_⟩
            refine hp_ok p hp fun h hh ↦ ?_
            have hxgh := (Pattern.mulOccursInAt_iff.mp hoc) h hh
            rw [one_mul, mulSlidingBlockCode_apply, ← hxgh]
            dsimp only [x]
            rw [mulSlidingBlockCode_apply]
            congr 1; funext u₂
            rw [Pattern.fromConfig_config_of_mem _ W (hFU2W hp hh u₂.2), mulShift_apply, mul_assoc]
          exact hy q hqbad g hqoc
        have hy_fix : ∀ g : G, mulSlidingBlockCode U₁ f₁ x g = y g := fun g ↦ by
          let q : Pattern B G := Pattern.fromConfig (mulShift g y) W
          have hqoc : q.mulOccursInAt y g :=
            Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt.mp rfl
          by_contra hne
          have hqbad : q ∈ F_Y := by
            refine ⟨Pattern.fromConfig_support _ _, fun ⟨_, hinv⟩ ↦ hne ?_⟩
            have hinner : (fun u₁ : U₁ ↦ x (g * u₁.1)) =
                fun u₁ : U₁ ↦ mulSlidingBlockCode U₂ f₂ q.config (1 * u₁.1) := by
              funext u₁
              dsimp only [x]
              simp only [mulSlidingBlockCode_apply, one_mul, mul_assoc]
              congr 1; funext u₂
              rw [Pattern.fromConfig_config_of_mem _ W (hU12W u₁.2 u₂.2), mulShift_apply]
            calc mulSlidingBlockCode U₁ f₁ x g
                = f₁ fun u₁ ↦ x (g * u₁.1) := mulSlidingBlockCode_apply U₁ f₁ x g
              _ = f₁ fun u₁ ↦ mulSlidingBlockCode U₂ f₂ q.config (1 * u₁.1) :=
                    congrArg f₁ hinner
              _ = mulSlidingBlockCode U₁ f₁ (mulSlidingBlockCode U₂ f₂ q.config) 1 :=
                    (mulSlidingBlockCode_apply U₁ f₁ _ 1).symm
              _ = q.config 1 := hinv
              _ = y g := by rw [Pattern.fromConfig_config_of_mem _ W h1W, mulShift_apply, mul_one]
          exact hy q hqbad g hqoc
        have hy_mem : mulSlidingBlockCode U₁ f₁ x ∈ Y := by
          have := hf₁ ⟨x, hx⟩
          rw [← this]
          exact (e ⟨x, hx⟩).2
        rwa [show y = mulSlidingBlockCode U₁ f₁ x from funext fun g ↦ (hy_fix g).symm]
    exact .inr ⟨inferInstance, hWin.isOfFiniteType⟩

theorem SFTPresentation.toSubshift_isSFT {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    (gen : ι → G) (P : SFTPresentation ι) :
    IsSFT (P.toSubshift gen) := by
  by_cases hA : P.alphabet.Nonempty
  · obtain ⟨a, ha⟩ := hA
    let _ : Inhabited (Alphabet P.alphabet) := ⟨⟨a, ha⟩⟩
    obtain ⟨F, hF⟩ := P.toSubshift_eq_ofForbidden gen
    exact .inr ⟨⟨⟨a, ha⟩⟩, ⟨F, hF⟩⟩
  · have hAe : P.alphabet = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    refine .inl (Set.eq_empty_of_forall_notMem fun x _ ↦ ?_)
    have hm : (x 1).val ∈ P.alphabet := (x 1).mem
    simp [hAe] at hm

/-- Every `G`-SFT over a finite discrete alphabet is topologically conjugate to `P.toSubshift gen`
for some `P : SFTPresentation ι` whenever `Set.range gen` is a symmetric generating set. -/
theorem exists_sftPresentation_equiv {G A : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] {gen : ι → G}
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen)) {X : MulSubshift A G} (hX : IsSFT X) :
    ∃ P : SFTPresentation ι, Nonempty (MulSubshiftEquiv X (P.toSubshift gen)) := by
  classical
  rcases (X : Set (G → A)).eq_empty_or_nonempty with hXe | ⟨x₀, _⟩
  · let P : SFTPresentation ι :=
      { alphabet := ∅
        forbidden := ∅
        pattern_mem_alphabet := fun _ hp ↦ False.elim (Finset.notMem_empty _ hp) }
    have hPe : (P.toSubshift gen : Set (G → Alphabet P.alphabet)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x _ ↦ Finset.notMem_empty _ (x 1).mem
    refine ⟨P, ⟨MulSubshiftEquiv.ofEquiv
      { toFun := fun x ↦ False.elim (hXe.subset x.2)
        invFun := fun y ↦ False.elim (hPe.subset y.2)
        left_inv := fun x ↦ False.elim (hXe.subset x.2)
        right_inv := fun y ↦ False.elim (hPe.subset y.2) }
      (continuous_iff_continuousAt.mpr fun x ↦ False.elim (hXe.subset x.2))
      (continuous_iff_continuousAt.mpr fun y ↦ False.elim (hPe.subset y.2))
      fun _ x ↦ False.elim (hXe.subset x.2)⟩⟩
  · let _ : Inhabited A := ⟨x₀ 1⟩
    rcases (isSFT_iff_isOfFiniteType).mp hX with ⟨F, rfl⟩
    obtain ⟨n, ⟨eA⟩⟩ := Finite.exists_equiv_fin A
    let α : Finset ℕ := (Finset.univ : Finset (Fin n)).image Fin.val
    let toAlph (a : A) : Alphabet α := ⟨(eA a).val, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let ofAlph (b : Alphabet α) : A := eA.symm ⟨b.val, by
      have h := b.mem
      rw [Finset.mem_image] at h
      rcases h with ⟨k, _, hk⟩
      exact hk ▸ k.isLt⟩
    have hleft : ∀ a, ofAlph (toAlph a) = a := fun a ↦ by simp [ofAlph, toAlph]
    have hright : ∀ b, toAlph (ofAlph b) = b := fun b ↦ Alphabet.ext (by simp [ofAlph, toAlph])
    let eAlph : A ≃ Alphabet α := ⟨toAlph, ofAlph, hleft, hright⟩
    have hword : ∀ g : G, ∃ w : FreeMonoid ι, evalWord gen w = g := evalWord_surjective hgen
    choose wordOf hwordOf using hword
    let liftPat (p : Pattern A G) : PatternPresentation ι :=
      PatternPresentation.ofList
        (p.support.toList.map fun g ↦ (wordOf g, (eAlph (p.config g)).val))
    let P : SFTPresentation ι :=
      { alphabet := α
        forbidden := F.image liftPat
        pattern_mem_alphabet := fun q hq w hw ↦ by
          rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
          simp only [liftPat, PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map]
            at hw
          rcases hw with ⟨_, ⟨g, hg, rfl⟩, rfl⟩
          have hl : ((p.support.toList.map fun g ↦ (wordOf g, (eAlph (p.config g)).val)).map
              Prod.fst).Nodup := by
            rw [List.map_map]
            refine p.support.nodup_toList.map_on fun g₁ _ g₂ _ heq ↦ ?_
            dsimp only [Function.comp_apply] at heq
            exact (hwordOf g₁).symm.trans (heq ▸ hwordOf g₂)
          rw [PatternPresentation.ofList_config_of_nodupKeys hl
            (List.mem_map.mpr ⟨g, hg, rfl⟩)]
          exact (eAlph (p.config g)).mem }
    have hmem_iff : ∀ x : G → A,
        x ∈ MulSubshift.ofForbidden (↑F : Set (Pattern A G)) ↔
          (eAlph ∘ x) ∈ P.toSubshift gen := fun x ↦ by
      rw [MulSubshift.mem_ofForbidden_iff, SFTPresentation.mem_toSubshift_iff]
      constructor
      · intro hx q hq g hoc
        rcases Finset.mem_image.mp hq with ⟨p, hpF, rfl⟩
        refine hx p hpF g fun h hh ↦ ?_
        have hl : ((p.support.toList.map fun u ↦ (wordOf u, (eAlph (p.config u)).val)).map
            Prod.fst).Nodup := by
          rw [List.map_map]
          refine p.support.nodup_toList.map_on fun g₁ _ g₂ _ heq ↦ ?_
          dsimp only [Function.comp_apply] at heq
          exact (hwordOf g₁).symm.trans (heq ▸ hwordOf g₂)
        have hmem_supp : wordOf h ∈ (liftPat p).support := by
          rw [PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map]
          exact ⟨(wordOf h, (eAlph (p.config h)).val),
            List.mem_map.mpr ⟨h, Finset.mem_toList.mpr hh, rfl⟩, rfl⟩
        have hcfg := PatternPresentation.occursIn_iff.mp hoc (wordOf h) hmem_supp
        rw [hwordOf h, PatternPresentation.ofList_config_of_nodupKeys hl
          (List.mem_map.mpr ⟨h, Finset.mem_toList.mpr hh, rfl⟩)] at hcfg
        exact eAlph.injective (Alphabet.ext hcfg)
      · intro hx p hpF g hoc
        refine hx (liftPat p) (Finset.mem_image_of_mem _ hpF) g
          (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
        simp only [liftPat, PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map]
          at hw
        rcases hw with ⟨_, ⟨h, hh, rfl⟩, rfl⟩
        have hl : ((p.support.toList.map fun u ↦ (wordOf u, (eAlph (p.config u)).val)).map
            Prod.fst).Nodup := by
          rw [List.map_map]
          refine p.support.nodup_toList.map_on fun g₁ _ g₂ _ heq ↦ ?_
          dsimp only [Function.comp_apply] at heq
          exact (hwordOf g₁).symm.trans (heq ▸ hwordOf g₂)
        rw [PatternPresentation.ofList_config_of_nodupKeys hl (List.mem_map.mpr ⟨h, hh, rfl⟩),
          Function.comp_apply, hwordOf h, hoc h (Finset.mem_toList.mp hh)]
    let eqv : MulSubshift.ofForbidden (↑F : Set (Pattern A G)) ≃ P.toSubshift gen :=
      { toFun := fun x ↦ ⟨eAlph ∘ x.1, (hmem_iff x.1).mp x.2⟩
        invFun := fun y ↦ ⟨eAlph.symm ∘ y.1, (hmem_iff (eAlph.symm ∘ y.1)).mpr (by
          have hy : eAlph ∘ (eAlph.symm ∘ y.1) = y.1 :=
            funext fun g ↦ eAlph.apply_symm_apply (y.1 g)
          rw [hy]
          exact y.2)⟩
        left_inv := fun x ↦ Subtype.ext (funext fun g ↦ eAlph.symm_apply_apply (x.1 g))
        right_inv := fun y ↦ Subtype.ext (funext fun g ↦ eAlph.apply_symm_apply (y.1 g)) }
    have hcont1 : Continuous eqv :=
      ((continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g)).comp
        continuous_subtype_val).subtype_mk _
    have hcont2 : Continuous eqv.symm :=
      ((continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g)).comp
        continuous_subtype_val).subtype_mk _
    exact ⟨P, ⟨MulSubshiftEquiv.ofEquiv eqv hcont1 hcont2 fun _ _ ↦ rfl⟩⟩

/-! ### 3. The domino problem, generating-set independence, and finite groups -/

/-- The **domino problem** `dominoProblem gen` consists of all SFT presentations `P` whose
associated `G`-SFT is empty. -/
def dominoProblem {G : Type*} {ι : Type} [Group G] [DecidableEq ι] (gen : ι → G)
    (P : SFTPresentation ι) : Prop :=
  (P.toSubshift gen : Set (G → Alphabet P.alphabet)) = ∅

theorem dominoProblem_def {G : Type*} {ι : Type} [Group G] [DecidableEq ι] (gen : ι → G)
    (P : SFTPresentation ι) :
    dominoProblem gen P = ((P.toSubshift gen : Set (G → Alphabet P.alphabet)) = ∅) := by rfl

theorem dominoProblem_iff {G : Type*} {ι : Type} [Group G] [DecidableEq ι] {gen : ι → G}
    {P : SFTPresentation ι} :
    dominoProblem gen P ↔ P.toSubshift gen = ⊥ :=
  MulSubshift.coe_eq_empty

theorem dominoProblem_iff_toNatSet_empty {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    {gen : ι → G} {P : SFTPresentation ι} :
    dominoProblem gen P ↔ P.toNatSet gen = ∅ := by
  rw [dominoProblem_iff, SFTPresentation.toSubshift_eq_bot_iff_toNatSet_empty]

section GeneratingSetInvariance

variable {G : Type*} [Group G]
variable {ι₁ ι₂ : Type}

private lemma listLookup_eq_some_of_keyConsistent {α β : Type} [DecidableEq α]
    {l : List (α × β)} (hcons : ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x.2 = y.2)
    {k : α} {v : β} (hmem : (k, v) ∈ l) :
    l.lookup k = some v := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.lookup]
    · by_cases hk : k = hd.1
      · have heq : v = hd.2 := hcons (k, v) (List.mem_cons_of_mem _ htl) hd
          List.mem_cons_self hk
        simp [List.lookup, hk, heq]
      · have hbeq : (k == hd.1) = false := beq_false_of_ne hk
        rw [List.lookup, hbeq]
        exact ih (fun x hx y hy hxy ↦
          hcons x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy) htl

private lemma ofList_config_of_keyConsistent {ι : Type} [DecidableEq ι]
    {l : List (FreeMonoid ι × ℕ)} (hcons : ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x.2 = y.2)
    {w : FreeMonoid ι} {a : ℕ} (hmem : (w, a) ∈ l) :
    (PatternPresentation.ofList l).config w = a := by
  rw [PatternPresentation.ofList_config, listLookup_eq_some_of_keyConsistent hcons hmem,
    Option.getD_some]

private noncomputable def liftWordOf (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) :
    FreeMonoid ι₁ →* FreeMonoid ι₂ :=
  let wordOf (i : ι₁) : FreeMonoid ι₂ := (evalWord_surjective hgen₂ (gen₁ i)).choose
  FreeMonoid.lift wordOf

private lemma evalWord_liftWordOf (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) (w : FreeMonoid ι₁) :
    evalWord gen₂ (liftWordOf gen₁ gen₂ hgen₂ w) = evalWord gen₁ w := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of i =>
    dsimp only [liftWordOf]
    rw [FreeMonoid.lift_eval_of, evalWord_of]
    exact (evalWord_surjective hgen₂ (gen₁ i)).choose_spec
  | mul u v ih₁ ih₂ => simp [map_mul, ih₁, ih₂]

private lemma primrec_of_finite {α β : Type} [Finite α] [Primcodable α]
    [Primcodable β] [Inhabited β] (f : α → β) : Primrec f := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let tbl : List (α × β) := (Finset.univ : Finset α).toList.map fun a ↦ (a, f a)
  have hcomp : Primrec fun a : α ↦ (tbl.lookup a).getD default :=
    Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.id (Primrec.const tbl))
      (Primrec.const default)
  refine hcomp.of_eq fun a ↦ ?_
  have hcons : ∀ x ∈ tbl, ∀ y ∈ tbl, x.1 = y.1 → x.2 = y.2 := by
    rintro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨a₁, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨a₂, _, rfl⟩
    dsimp only at hxy ⊢
    exact congrArg f hxy
  have hmem : (a, f a) ∈ tbl :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
  rw [listLookup_eq_some_of_keyConsistent hcons hmem, Option.getD_some]

private lemma primrec_liftWordOf [Finite ι₁] [Primcodable ι₁] [Primcodable ι₂]
    (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) :
    Primrec (liftWordOf gen₁ gen₂ hgen₂) := by
  let wordOf (i : ι₁) : FreeMonoid ι₂ := (evalWord_surjective hgen₂ (gen₁ i)).choose
  have hwo : Primrec wordOf := primrec_of_finite wordOf
  have hflat : Primrec fun w : FreeMonoid ι₁ ↦
      FreeMonoid.ofList (w.toList.flatMap fun i ↦ (wordOf i).toList) :=
    FreeMonoid.primrec_ofList.comp
      (Primrec.list_flatMap FreeMonoid.primrec_toList
        ((FreeMonoid.primrec_toList.comp hwo).comp Primrec.snd).to₂)
  refine hflat.of_eq fun w ↦ ?_
  rcases w with ⟨l⟩
  induction l with
  | nil => rfl
  | cons i tl ih =>
    have hsplit : (⟨i :: tl⟩ : FreeMonoid ι₁) = FreeMonoid.of i * ⟨tl⟩ := rfl
    conv_rhs => rw [hsplit, map_mul]
    dsimp only [liftWordOf] at ih ⊢
    rw [FreeMonoid.lift_eval_of, ← ih]
    rfl

private def translatePattern [DecidableEq ι₁] [Primcodable ι₁] [DecidableEq ι₂]
    (f : FreeMonoid ι₁ → FreeMonoid ι₂) (p : PatternPresentation ι₁) :
    Option (PatternPresentation ι₂) :=
  if p.toList.all fun x ↦ p.toList.all fun y ↦ decide (f x.1 = f y.1 → x.2 = y.2) then
    some (PatternPresentation.ofList (p.toList.map fun x ↦ (f x.1, x.2)))
  else none

private noncomputable def translatePresentation [DecidableEq ι₁] [Primcodable ι₁]
    [DecidableEq ι₂] [Primcodable ι₂] (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) (P : SFTPresentation ι₁) :
    SFTPresentation ι₂ :=
  SFTPresentation.ofLists P.alphabetList
    (P.forbiddenList.filterMap (translatePattern (liftWordOf gen₁ gen₂ hgen₂)))

private lemma primrec_translatePresentation [Finite ι₁] [DecidableEq ι₁] [Primcodable ι₁]
    [DecidableEq ι₂] [Primcodable ι₂] (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) :
    Primrec (translatePresentation gen₁ gen₂ hgen₂) := by
  let f := liftWordOf gen₁ gen₂ hgen₂
  have hf : Primrec f := primrec_liftWordOf gen₁ gen₂ hgen₂
  have heq : PrimrecRel (fun (y : FreeMonoid ι₁ × ℕ)
      (p : PatternPresentation ι₁ × (FreeMonoid ι₁ × ℕ)) ↦ f p.2.1 = f y.1 → p.2.2 = y.2) := by
    have h1 : PrimrecPred (fun q : (FreeMonoid ι₁ × ℕ) ×
        (PatternPresentation ι₁ × (FreeMonoid ι₁ × ℕ)) ↦ f q.2.2.1 = f q.1.1) :=
      Primrec.eq.comp (hf.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (hf.comp (Primrec.fst.comp Primrec.fst))
    have h2 : PrimrecPred (fun q : (FreeMonoid ι₁ × ℕ) ×
        (PatternPresentation ι₁ × (FreeMonoid ι₁ × ℕ)) ↦ q.2.2.2 = q.1.2) :=
      Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)
    exact (h1.not.or h2).of_eq fun _ ↦ imp_iff_not_or.symm
  have hall1 : PrimrecRel (fun (x : FreeMonoid ι₁ × ℕ) (p : PatternPresentation ι₁) ↦
      ∀ y ∈ p.toList, f x.1 = f y.1 → x.2 = y.2) :=
    (PrimrecRel.forall_mem_list heq).comp (PatternPresentation.primrec_toList.comp Primrec.snd)
      (Primrec.pair Primrec.snd Primrec.fst)
  have hcons : PrimrecPred fun p : PatternPresentation ι₁ ↦
      ∀ x ∈ p.toList, ∀ y ∈ p.toList, f x.1 = f y.1 → x.2 = y.2 :=
    (PrimrecRel.forall_mem_list hall1).comp PatternPresentation.primrec_toList Primrec.id
  have hmap : Primrec fun p : PatternPresentation ι₁ ↦
      PatternPresentation.ofList (p.toList.map fun x ↦ (f x.1, x.2)) :=
    PatternPresentation.primrec_ofList.comp
      (Primrec.list_map PatternPresentation.primrec_toList
        (Primrec.pair (hf.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)).to₂)
  have hpat : Primrec (translatePattern f) := by
    refine (Primrec.ite hcons (Primrec.option_some.comp hmap) (Primrec.const none)).of_eq
      fun p ↦ ?_
    dsimp only [translatePattern]
    simp only [List.all_eq_true, decide_eq_true_eq]
  have hfilt : Primrec fun P : SFTPresentation ι₁ ↦
      P.forbiddenList.filterMap (translatePattern f) :=
    Primrec.listFilterMap SFTPresentation.primrec_forbiddenList (hpat.comp Primrec.snd).to₂
  exact SFTPresentation.primrec_ofLists.comp SFTPresentation.primrec_alphabetList hfilt

private lemma translatePresentation_toNatSet_eq [DecidableEq ι₁] [Primcodable ι₁]
    [DecidableEq ι₂] [Primcodable ι₂] (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) (P : SFTPresentation ι₁) :
    (translatePresentation gen₁ gen₂ hgen₂ P).toNatSet gen₂ = P.toNatSet gen₁ := by
  let f := liftWordOf gen₁ gen₂ hgen₂
  have halph : (translatePresentation gen₁ gen₂ hgen₂ P).alphabet = P.alphabet := by
    ext a
    simp [translatePresentation, SFTPresentation.mem_alphabetList_iff]
  have hmap_cons : ∀ p : PatternPresentation ι₁,
      (∀ x ∈ p.toList, ∀ y ∈ p.toList, f x.1 = f y.1 → x.2 = y.2) →
      ∀ x ∈ p.toList.map fun u ↦ (f u.1, u.2),
      ∀ y ∈ p.toList.map fun u ↦ (f u.1, u.2), x.1 = y.1 → x.2 = y.2 := by
    rintro p hc _ hx _ hy hxy
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hc a ha b hb hxy
  ext x
  simp only [SFTPresentation.mem_toNatSet_iff, halph]
  refine and_congr Iff.rfl ⟨fun h p hp g hoc ↦ ?_, fun h q hq g hoc ↦ ?_⟩
  · by_cases hcons : ∀ a ∈ p.toList, ∀ b ∈ p.toList, f a.1 = f b.1 → a.2 = b.2
    · let q : PatternPresentation ι₂ :=
        PatternPresentation.ofList (p.toList.map fun xy ↦ (f xy.1, xy.2))
      have htrans : translatePattern f p = some q := by
        dsimp only [translatePattern]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd (List.all_eq_true.mpr fun a ha ↦
          List.all_eq_true.mpr fun b hb ↦ decide_eq_true (hcons a ha b hb)) hn]
      have hqcons := hmap_cons p hcons
      have hqmem : q ∈ (translatePresentation gen₁ gen₂ hgen₂ P).forbidden := by
        rw [translatePresentation, SFTPresentation.mem_ofLists_forbidden_iff]
        refine ⟨List.mem_filterMap.mpr ⟨p, SFTPresentation.mem_forbiddenList_iff.mpr hp, htrans⟩,
          fun xy hxy ↦ ?_⟩
        rw [PatternPresentation.mem_toList_iff] at hxy
        simp only [q, PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map] at hxy
        rcases hxy.1 with ⟨_, ⟨⟨w, a⟩, hwa, rfl⟩, hxy1⟩
        dsimp only at hxy1
        rw [← hxy1] at hxy
        rw [ofList_config_of_keyConsistent hqcons
          (List.mem_map.mpr ⟨(w, a), hwa, rfl⟩)] at hxy
        rw [PatternPresentation.mem_toList_iff] at hwa
        rw [hxy.2, hwa.2]
        exact SFTPresentation.mem_alphabetList_iff.mpr
          (P.pattern_mem_alphabet p hp w hwa.1)
      refine h q hqmem g (PatternPresentation.occursIn_iff.mpr fun w₂ hw₂ ↦ ?_)
      simp only [q, PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map] at hw₂
      rcases hw₂ with ⟨_, ⟨⟨w₁, a⟩, hwa, rfl⟩, rfl⟩
      rw [ofList_config_of_keyConsistent hqcons (List.mem_map.mpr ⟨(w₁, a), hwa, rfl⟩)]
      rw [PatternPresentation.mem_toList_iff] at hwa
      dsimp only at hwa ⊢
      rw [hwa.2, evalWord_liftWordOf gen₁ gen₂ hgen₂ w₁]
      exact PatternPresentation.occursIn_iff.mp hoc w₁ hwa.1
    · push Not at hcons
      rcases hcons with ⟨u₁, hu₁, u₂, hu₂, hfeq, hne⟩
      rw [PatternPresentation.mem_toList_iff] at hu₁ hu₂
      have he1 := evalWord_liftWordOf gen₁ gen₂ hgen₂ u₁.1
      have he2 := evalWord_liftWordOf gen₁ gen₂ hgen₂ u₂.1
      have hev : evalWord gen₁ u₁.1 = evalWord gen₁ u₂.1 := by rw [← he1, ← he2, hfeq]
      rw [PatternPresentation.occursIn_iff] at hoc
      exact hne (hu₁.2.trans ((hoc u₁.1 hu₁.1).symm.trans (by
        rw [hev, hoc u₂.1 hu₂.1, ← hu₂.2])))
  · rw [translatePresentation, SFTPresentation.mem_ofLists_forbidden_iff, List.mem_filterMap] at hq
    rcases hq with ⟨⟨p, hp, htrans⟩, _⟩
    rw [SFTPresentation.mem_forbiddenList_iff] at hp
    dsimp only [translatePattern] at htrans
    simp only [List.all_eq_true, decide_eq_true_eq] at htrans
    split_ifs at htrans with hcons
    have hqeq : q = PatternPresentation.ofList (p.toList.map fun xy ↦ (f xy.1, xy.2)) :=
      (Option.some.inj htrans).symm
    subst hqeq
    have hqcons := hmap_cons p hcons
    refine h p hp g (PatternPresentation.occursIn_iff.mpr fun w₁ hw₁ ↦ ?_)
    have hwa : (w₁, p.config w₁) ∈ p.toList := PatternPresentation.mem_toList_iff.mpr ⟨hw₁, rfl⟩
    have hw₂ : f w₁ ∈
        (PatternPresentation.ofList (p.toList.map fun xy ↦ (f xy.1, xy.2))).support := by
      rw [PatternPresentation.ofList_support, List.mem_toFinset, List.mem_map]
      exact ⟨(f w₁, p.config w₁), List.mem_map.mpr ⟨(w₁, p.config w₁), hwa, rfl⟩, rfl⟩
    have hoc2 := PatternPresentation.occursIn_iff.mp hoc (f w₁) hw₂
    rw [ofList_config_of_keyConsistent hqcons
      (List.mem_map.mpr ⟨(w₁, p.config w₁), hwa, rfl⟩)] at hoc2
    rwa [evalWord_liftWordOf gen₁ gen₂ hgen₂ w₁] at hoc2

private noncomputable def translatePresentation_toSubshift_equiv [DecidableEq ι₁] [Primcodable ι₁]
    [DecidableEq ι₂] [Primcodable ι₂] (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) (P : SFTPresentation ι₁) :
    MulSubshiftEquiv (P.toSubshift gen₁)
      ((translatePresentation gen₁ gen₂ hgen₂ P).toSubshift gen₂) := by
  have halph : (translatePresentation gen₁ gen₂ hgen₂ P).alphabet = P.alphabet := by
    ext a
    simp [translatePresentation, SFTPresentation.mem_alphabetList_iff]
  have hnat := translatePresentation_toNatSet_eq gen₁ gen₂ hgen₂ P
  let mapA : Alphabet P.alphabet → Alphabet (translatePresentation gen₁ gen₂ hgen₂ P).alphabet :=
    fun a ↦ ⟨a.val, by rw [halph]; exact a.mem⟩
  let invA : Alphabet (translatePresentation gen₁ gen₂ hgen₂ P).alphabet → Alphabet P.alphabet :=
    fun a ↦ ⟨a.val, by rw [← halph]; exact a.mem⟩
  have hmem : ∀ x : G → Alphabet P.alphabet,
      x ∈ P.toSubshift gen₁ ↔
        (fun g ↦ mapA (x g)) ∈ (translatePresentation gen₁ gen₂ hgen₂ P).toSubshift gen₂ := by
    intro x
    constructor
    · intro hx
      have hxnat : (fun g ↦ (x g).val) ∈ P.toNatSet gen₁ := ⟨fun g ↦ (x g).mem, hx⟩
      rw [← hnat] at hxnat
      exact hxnat.2
    · intro hx
      have hxnat : (fun g ↦ (mapA (x g)).val) ∈
          (translatePresentation gen₁ gen₂ hgen₂ P).toNatSet gen₂ :=
        ⟨fun g ↦ (mapA (x g)).mem, hx⟩
      rw [hnat] at hxnat
      exact hxnat.2
  let eqv : P.toSubshift gen₁ ≃ (translatePresentation gen₁ gen₂ hgen₂ P).toSubshift gen₂ :=
    { toFun := fun x ↦ ⟨fun g ↦ mapA (x.1 g), (hmem x.1).mp x.2⟩
      invFun := fun y ↦ ⟨fun g ↦ invA (y.1 g), (hmem (fun g ↦ invA (y.1 g))).mpr (by
        have hcomp : (fun g ↦ mapA (invA (y.1 g))) = y.1 := funext fun g ↦ Alphabet.ext rfl
        rw [hcomp]
        exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (funext fun g ↦ Alphabet.ext rfl)
      right_inv := fun y ↦ Subtype.ext (funext fun g ↦ Alphabet.ext rfl) }
  have hcont1 : Continuous eqv :=
    ((continuous_pi fun g ↦ (continuous_of_discreteTopology (f := mapA)).comp
      ((continuous_apply g).comp continuous_subtype_val)).subtype_mk _)
  have hcont2 : Continuous eqv.symm :=
    ((continuous_pi fun g ↦ (continuous_of_discreteTopology (f := invA)).comp
      ((continuous_apply g).comp continuous_subtype_val)).subtype_mk _)
  exact MulSubshiftEquiv.ofEquiv eqv hcont1 hcont2 fun _ _ ↦ rfl

/-- The domino problem for `G` is independent of the choice of finite symmetric generating set
up to many-one equivalence. -/
theorem dominoProblem_manyOneReducible [Finite ι₁] [DecidableEq ι₁] [Primcodable ι₁]
    [DecidableEq ι₂] [Primcodable ι₂] (gen₁ : ι₁ → G) (gen₂ : ι₂ → G)
    (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) :
    dominoProblem gen₁ ≤₀ dominoProblem gen₂ := by
  refine ⟨translatePresentation gen₁ gen₂ hgen₂,
    (primrec_translatePresentation gen₁ gen₂ hgen₂).to_comp, fun P ↦ ?_⟩
  rw [dominoProblem_iff_toNatSet_empty, dominoProblem_iff_toNatSet_empty,
    translatePresentation_toNatSet_eq]

theorem computablePred_dominoProblem_iff [Finite ι₁] [DecidableEq ι₁] [Primcodable ι₁]
    [Finite ι₂] [DecidableEq ι₂] [Primcodable ι₂] (gen₁ : ι₁ → G)
    (hgen₁ : Group.IsSymmetricGeneratingSet (Set.range gen₁))
    (gen₂ : ι₂ → G) (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂)) :
    ComputablePred (dominoProblem gen₁) ↔ ComputablePred (dominoProblem gen₂) :=
  ⟨fun h ↦ h.computable_of_manyOneReducible (dominoProblem_manyOneReducible gen₂ gen₁ hgen₁),
    fun h ↦ h.computable_of_manyOneReducible (dominoProblem_manyOneReducible gen₁ gen₂ hgen₂)⟩

end GeneratingSetInvariance

/-- A finitely generated group `G` has **undecidable domino problem** if `dominoProblem gen`
is undecidable for some (equivalently, every) finite symmetric generating map `gen`. -/
def HasUndecidableDominoProblem (G : Type*) [Group G] : Prop :=
  ∃ (k : ℕ) (gen : Fin k → G),
    Group.IsSymmetricGeneratingSet (Set.range gen) ∧ ¬ ComputablePred (dominoProblem gen)

theorem HasUndecidableDominoProblem.fg {G : Type*} [Group G]
    (hG : HasUndecidableDominoProblem G) : Group.FG G := by
  rcases hG with ⟨_, gen, hgen, _⟩
  exact Group.fg_iff.mpr ⟨Set.range gen, hgen.closure_eq_top, Set.finite_range gen⟩

theorem hasUndecidableDominoProblem_iff {G : Type*} [Group G] [Group.FG G] :
    HasUndecidableDominoProblem G ↔
      ∀ {ι : Type} [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G),
        Group.IsSymmetricGeneratingSet (Set.range gen) → ¬ ComputablePred (dominoProblem gen) := by
  constructor
  · rintro ⟨k, gen₁, hgen₁, hdp₁⟩ ι _ _ _ gen₂ hgen₂ hdp₂
    exact hdp₁ ((computablePred_dominoProblem_iff gen₁ hgen₁ gen₂ hgen₂).mpr hdp₂)
  · intro h
    obtain ⟨k, gen, hgen⟩ := exists_symmetric_fin_generating_map G
    exact ⟨k, gen, hgen, h gen hgen⟩

section FiniteGroupDomino

private def allTuples : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, A => (allTuples n A).flatMap fun l ↦ A.map fun a ↦ a :: l

private lemma primrec_allTuples (m : ℕ) : Primrec (allTuples m) := by
  induction m with
  | zero => exact Primrec.const [[]]
  | succ n ih =>
    have hstep : Primrec₂ (fun (A : List ℕ) (l : List ℕ) ↦ A.map fun a ↦ a :: l) :=
      (Primrec.list_map Primrec.fst (Primrec.list_cons.comp Primrec.snd
        (Primrec.snd.comp Primrec.fst)).to₂).to₂
    exact (Primrec.list_flatMap ih hstep).of_eq fun _ ↦ rfl

private lemma mem_allTuples_iff {m : ℕ} {A : List ℕ} {l : List ℕ} :
    l ∈ allTuples m A ↔ l.length = m ∧ ∀ a ∈ l, a ∈ A := by
  induction m generalizing l with
  | zero =>
    simp only [allTuples, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, _⟩; exact h0
  | succ n ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨tl, htl, a, ha, rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.mp htl
      exact ⟨by simp [hlen], fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hbtl
        · exact ha
        · exact hmem b hbtl⟩
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons hd tl =>
        refine ⟨tl, ih.mpr ⟨by simpa using hlen, fun b hb ↦ hmem b (List.mem_cons_of_mem _ hb)⟩,
          hd, hmem hd List.mem_cons_self, rfl⟩

/-- On any finite group `G`, the domino problem is decidable. -/
theorem computablePred_dominoProblem_of_finite {G : Type*} {ι : Type} [Group G] [Finite G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G) :
    ComputablePred (dominoProblem gen) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let m : ℕ := Fintype.card G
  let e : G ≃ Fin m := Fintype.equivFin G
  let mulTbl : List ((ℕ × ℕ) × ℕ) :=
    ((List.range m).flatMap fun a ↦ (List.range m).map fun b ↦ (a, b)).map fun ab ↦
      (ab, if ha : ab.1 < m then if hb : ab.2 < m then
        (e (e.symm ⟨ab.1, ha⟩ * e.symm ⟨ab.2, hb⟩)).1 else 0 else 0)
  let mulIdx (ab : ℕ × ℕ) : ℕ := (mulTbl.lookup ab).getD 0
  have hmulIdx : Primrec mulIdx :=
    Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.id (Primrec.const mulTbl))
      (Primrec.const 0)
  have hmulIdx_eval : ∀ a b : G, mulIdx ((e a).1, (e b).1) = (e (a * b)).1 := fun a b ↦ by
    have hcons : ∀ x ∈ mulTbl, ∀ y ∈ mulTbl, x.1 = y.1 → x.2 = y.2 := by
      rintro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨ab₁, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨ab₂, _, rfl⟩
      dsimp only at hxy ⊢
      rw [hxy]
    have hmem_pair : ((e a).1, (e b).1) ∈
        (List.range m).flatMap fun i ↦ (List.range m).map fun j ↦ (i, j) :=
      List.mem_flatMap.mpr ⟨(e a).1, List.mem_range.mpr (e a).isLt,
        List.mem_map.mpr ⟨(e b).1, List.mem_range.mpr (e b).isLt, rfl⟩⟩
    have hmem : (((e a).1, (e b).1), (e (a * b)).1) ∈ mulTbl := by
      refine List.mem_map.mpr ⟨((e a).1, (e b).1), hmem_pair, ?_⟩
      simp [(e a).isLt, (e b).isLt]
    dsimp only [mulIdx]
    rw [listLookup_eq_some_of_keyConsistent hcons hmem, Option.getD_some]
  let genIdx (i : ι) : ℕ := (e (gen i)).1
  have hgenIdx : Primrec genIdx := primrec_of_finite genIdx
  let wordIdx (w : FreeMonoid ι) : ℕ :=
    w.toList.foldl (fun acc i ↦ mulIdx (acc, genIdx i)) (e 1).1
  have hwordIdx : Primrec wordIdx :=
    Primrec.list_foldl FreeMonoid.primrec_toList (Primrec.const (e 1).1)
      (hmulIdx.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (hgenIdx.comp (Primrec.snd.comp Primrec.snd)))).to₂
  have hwordIdx_eval : ∀ w : FreeMonoid ι, wordIdx w = (e (evalWord gen w)).1 := fun w ↦ by
    have hgen_fold : ∀ (l : List ι) (g : G),
        l.foldl (fun acc i ↦ mulIdx (acc, genIdx i)) (e g).1 =
          (e (g * evalWord gen (FreeMonoid.ofList l))).1 := fun l ↦ by
      induction l with
      | nil => intro g; simp [FreeMonoid.ofList_nil]
      | cons i tl ih =>
        intro g
        rw [List.foldl_cons, hmulIdx_eval g (gen i), ih (g * gen i)]
        have hsplit : FreeMonoid.ofList (i :: tl) = FreeMonoid.of i * FreeMonoid.ofList tl := rfl
        rw [hsplit, evalWord_mul, evalWord_of, mul_assoc]
    simpa [wordIdx, FreeMonoid.ofList_toList] using hgen_fold w.toList 1
  have hxy_ok : PrimrecRel (fun (xy : FreeMonoid ι × ℕ) (lg : List ℕ × ℕ) ↦
      lg.1.getD (mulIdx (lg.2, wordIdx xy.1)) 0 = xy.2) :=
    Primrec.eq.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd)
        (hmulIdx.comp (Primrec.pair (Primrec.snd.comp Primrec.snd)
          (hwordIdx.comp (Primrec.fst.comp Primrec.fst)))))
      (Primrec.snd.comp Primrec.fst)
  have hocc : PrimrecRel (fun (p : PatternPresentation ι) (lg : List ℕ × ℕ) ↦
      ∀ xy ∈ p.toList, lg.1.getD (mulIdx (lg.2, wordIdx xy.1)) 0 = xy.2) :=
    (PrimrecRel.forall_mem_list hxy_ok).comp
      (PatternPresentation.primrec_toList.comp Primrec.fst) Primrec.snd
  have hnot : PrimrecRel (fun (gIdx : ℕ)
      (pPl : PatternPresentation ι × (SFTPresentation ι × List ℕ)) ↦
      ¬ ∀ xy ∈ pPl.1.toList, pPl.2.2.getD (mulIdx (gIdx, wordIdx xy.1)) 0 = xy.2) :=
    (hocc.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)).not
  have hallg : PrimrecRel (fun (p : PatternPresentation ι) (Pl : SFTPresentation ι × List ℕ) ↦
      ∀ gIdx ∈ List.range m, ¬ ∀ xy ∈ p.toList,
        Pl.2.getD (mulIdx (gIdx, wordIdx xy.1)) 0 = xy.2) :=
    (PrimrecRel.forall_mem_list hnot).comp (Primrec.const (List.range m)) Primrec.id
  have hallp : PrimrecRel (fun (l : List ℕ) (P : SFTPresentation ι) ↦
      ∀ p ∈ P.forbiddenList, ∀ gIdx ∈ List.range m,
        ¬ ∀ xy ∈ p.toList, l.getD (mulIdx (gIdx, wordIdx xy.1)) 0 = xy.2) :=
    (PrimrecRel.forall_mem_list hallg).comp
      (SFTPresentation.primrec_forbiddenList.comp Primrec.snd)
      (Primrec.pair Primrec.snd Primrec.fst)
  have hex : PrimrecPred fun P : SFTPresentation ι ↦
      ∃ l ∈ allTuples m P.alphabetList, ∀ p ∈ P.forbiddenList, ∀ gIdx ∈ List.range m,
        ¬ ∀ xy ∈ p.toList, l.getD (mulIdx (gIdx, wordIdx xy.1)) 0 = xy.2 :=
    (PrimrecRel.exists_mem_list hallp).comp
      ((primrec_allTuples m).comp SFTPresentation.primrec_alphabetList) Primrec.id
  refine (PrimrecPred.not hex).computablePred.of_eq fun P ↦ ?_
  rw [dominoProblem_iff_toNatSet_empty, ← Set.not_nonempty_iff_eq_empty]
  refine not_congr ⟨fun ⟨l, hl, hok⟩ ↦ ?_, fun ⟨x, hxA, hxf⟩ ↦ ?_⟩
  · obtain ⟨hlen, hmem⟩ := mem_allTuples_iff.mp hl
    let x : G → ℕ := fun g ↦ l.getD (e g).1 0
    refine ⟨x, fun g ↦ SFTPresentation.mem_alphabetList_iff.mp ?_, fun p hp g hoc ↦ ?_⟩
    · have hlt : (e g).1 < l.length := by rw [hlen]; exact (e g).isLt
      rw [show x g = l[(e g).1] from by
        dsimp only [x]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]]
      exact hmem _ (List.getElem_mem hlt)
    · refine hok p (SFTPresentation.mem_forbiddenList_iff.mpr hp) (e g).1
        (List.mem_range.mpr (e g).isLt) fun xy hxy ↦ ?_
      rw [PatternPresentation.mem_toList_iff] at hxy
      rw [hwordIdx_eval xy.1, hmulIdx_eval g (evalWord gen xy.1)]
      rw [PatternPresentation.occursIn_iff] at hoc
      simpa [x, hxy.2] using hoc xy.1 hxy.1
  · let l : List ℕ := List.ofFn fun k : Fin m ↦ x (e.symm k)
    have hlmem : l ∈ allTuples m P.alphabetList := by
      refine mem_allTuples_iff.mpr ⟨by simp [l], fun a ha ↦ ?_⟩
      rcases List.mem_ofFn.mp ha with ⟨k, rfl⟩
      exact SFTPresentation.mem_alphabetList_iff.mpr (hxA _)
    refine ⟨l, hlmem, fun p hp gIdx hgIdx hoc ↦ ?_⟩
    have hg : gIdx < m := List.mem_range.mp hgIdx
    refine hxf p (SFTPresentation.mem_forbiddenList_iff.mp hp) (e.symm ⟨gIdx, hg⟩)
      (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
    have hmem_to : (w, p.config w) ∈ p.toList :=
      PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩
    have hstep := hoc (w, p.config w) hmem_to
    have hge : (e (e.symm ⟨gIdx, hg⟩)).1 = gIdx := by simp
    rw [hwordIdx_eval w, ← hge, hmulIdx_eval (e.symm ⟨gIdx, hg⟩) (evalWord gen w)] at hstep
    have hlt : (e (e.symm ⟨gIdx, hg⟩ * evalWord gen w)).1 < l.length := by simp [l]
    have hget : l.getD (e (e.symm ⟨gIdx, hg⟩ * evalWord gen w)).1 0 =
        x (e.symm ⟨gIdx, hg⟩ * evalWord gen w) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp [l]
    exact hget ▸ hstep

end FiniteGroupDomino

theorem not_finite_of_not_computablePred_dominoProblem {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] {gen : ι → G}
    (hdp : ¬ ComputablePred (dominoProblem gen)) :
    Infinite G :=
  not_finite_iff_infinite.mp fun _ ↦ hdp (computablePred_dominoProblem_of_finite gen)

theorem nontrivial_of_not_computablePred_dominoProblem {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] {gen : ι → G}
    (hdp : ¬ ComputablePred (dominoProblem gen)) :
    Nontrivial G := by
  have _ : Infinite G := not_finite_of_not_computablePred_dominoProblem hdp
  infer_instance

/-! ### 4. Dynamical properties and decidability from presentations -/

/-- A **dynamical property** of `G`-subshifts over finite discrete alphabets is a property invariant
under topological conjugacy (`MulSubshiftEquiv`). -/
def IsDynamicalProperty (G : Type*) [Monoid G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  ∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G},
    MulSubshiftEquiv X Y → (P X → P Y)

theorem isDynamicalProperty_def (G : Type*) [Monoid G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    IsDynamicalProperty G P =
      (∀ {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
        [TopologicalSpace B] [DiscreteTopology B] [Finite B]
        {X : MulSubshift A G} {Y : MulSubshift B G},
        MulSubshiftEquiv X Y → (P X → P Y)) := by rfl

theorem IsDynamicalProperty.iff_of_equiv {G : Type*} [Monoid G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : IsDynamicalProperty G P)
    {A B : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B G} (e : MulSubshiftEquiv X Y) :
    P X ↔ P Y :=
  ⟨hP e, hP e.symm⟩

theorem IsDynamicalProperty.not {G : Type*} [Monoid G]
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : IsDynamicalProperty G P) :
    IsDynamicalProperty G (fun {_} _ X ↦ ¬ P X) :=
  fun e hnx hx ↦ hnx (hP e.symm hx)

/-- A property `P` of `G`-subshifts is **nontrivial on SFTs** if both it and its negation are
inhabited by some `G`-SFT over a finite discrete alphabet. -/
def IsNontrivialOnSFTs (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  (∃ (A : Type) (_ : TopologicalSpace A) (_ : DiscreteTopology A) (_ : Finite A)
    (X : MulSubshift A G), IsSFT X ∧ P X) ∧
  (∃ (B : Type) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Finite B)
    (Y : MulSubshift B G), IsSFT Y ∧ ¬ P Y)

theorem isNontrivialOnSFTs_def (G : Type*) [Monoid G] [IsLeftCancelMul G]
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    IsNontrivialOnSFTs G P =
      ((∃ (A : Type) (_ : TopologicalSpace A) (_ : DiscreteTopology A) (_ : Finite A)
        (X : MulSubshift A G), IsSFT X ∧ P X) ∧
      (∃ (B : Type) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Finite B)
        (Y : MulSubshift B G), IsSFT Y ∧ ¬ P Y)) := by rfl

/-- Decidability of a subshift property `P` from SFT presentations along `gen : ι → G`. -/
def DecidableOnPresentations {G : Type*} {ι : Type} [Group G] [DecidableEq ι] [Primcodable ι]
    (gen : ι → G) (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) : Prop :=
  ComputablePred fun pres : SFTPresentation ι ↦ P (pres.toSubshift gen)

theorem decidableOnPresentations_def {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G)
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    DecidableOnPresentations gen P =
      ComputablePred fun pres : SFTPresentation ι ↦ P (pres.toSubshift gen) := by rfl

theorem decidableOnPresentations_not {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G)
    (P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop) :
    DecidableOnPresentations gen (fun {_} _ X ↦ ¬ P X) ↔ DecidableOnPresentations gen P :=
  ⟨fun h ↦ h.not.of_eq fun _ ↦ not_not, fun h ↦ h.not⟩

theorem decidableOnPresentations_iff_of_isDynamicalProperty {G : Type*} [Group G]
    {ι₁ ι₂ : Type} [Finite ι₁] [DecidableEq ι₁] [Primcodable ι₁]
    [Finite ι₂] [DecidableEq ι₂] [Primcodable ι₂]
    (gen₁ : ι₁ → G) (hgen₁ : Group.IsSymmetricGeneratingSet (Set.range gen₁))
    (gen₂ : ι₂ → G) (hgen₂ : Group.IsSymmetricGeneratingSet (Set.range gen₂))
    {P : ∀ {A : Type} [TopologicalSpace A], MulSubshift A G → Prop}
    (hP : IsDynamicalProperty G P) :
    DecidableOnPresentations gen₁ P ↔ DecidableOnPresentations gen₂ P := by
  have hred : ∀ {ιa ιb : Type} [Finite ιa] [DecidableEq ιa] [Primcodable ιa]
      [DecidableEq ιb] [Primcodable ιb] (ga : ιa → G) (gb : ιb → G),
      Group.IsSymmetricGeneratingSet (Set.range gb) →
      (fun pres : SFTPresentation ιa ↦ P (pres.toSubshift ga)) ≤₀
        (fun pres : SFTPresentation ιb ↦ P (pres.toSubshift gb)) := by
    intro ιa ιb _ _ _ _ _ ga gb hgb
    refine ⟨translatePresentation ga gb hgb, (primrec_translatePresentation ga gb hgb).to_comp,
      fun pres ↦ ?_⟩
    exact hP.iff_of_equiv (translatePresentation_toSubshift_equiv ga gb hgb pres)
  exact ⟨fun h ↦ h.computable_of_manyOneReducible (hred gen₂ gen₁ hgen₁),
    fun h ↦ h.computable_of_manyOneReducible (hred gen₁ gen₂ hgen₂)⟩

end Papers.arxiv_2401_10347
