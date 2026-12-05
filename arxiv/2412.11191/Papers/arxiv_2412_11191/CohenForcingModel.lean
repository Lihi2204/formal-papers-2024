module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.IteratedProperForcing.ForcingPreservation
public import PaperLib.SetTheory.IteratedProperForcing.ForcingProps
public import Papers.arxiv_2412_11191.CohenPoset
public import Papers.arxiv_2412_11191.ForcingAutomorphisms

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Support

/-!
# Cohen Forcing in Transitive ZFC Models: Name Lifts, Permutation Lemmas, and Small-Domain Decision

This module embeds `CohenCond` into a transitive $\mathrm{ZFC}$-model `M : ZFClass.{u}` and
formalizes the forcing semantics of Section 2.5 ("The Cohen model") from Damian Głodkowski and
Piotr Koszmider, *Products of C*-algebras that do not embed into the Calkin algebra*
(`arXiv:2412.11191`), under standard Lean axioms:

1. **Internal Cohen poset `(cohenPSet M, cohenLeSet M, ∅)`**: encoding finite Cohen conditions
   on `OmegaTwoIdx M` as `ZFSet.{u}` graphs inside `M`, proving `ZFSet.IsZFForcingPoset`.
2. **Name automorphism $\sigma^{\dot{\mathbb{P}}}$ and Permutation Lemma**:
   recursive lift `permLiftName` of a permutation `σ` of $(\omega_2)^M$ to $\mathbb{P}$-names,
   invariance of check names $\sigma^{\dot{\mathbb{P}}}(\check{x}) = \check{x}$, and
   `forces_iff_permLiftName` (`[Jech, Lemma 14.37]`).
3. **Symmetric Permutation Lemma and Small-Domain Decision
   (`{\label{small-domain}}`, `{\label{remarkkkkkkk}}`)**: invariance of forcing under
   $(\sigma, S_1, S_2)$-symmetric conditions on names supported in $S_1$, and small-domain
   extensions deciding ground-model values and generic functions $\mathbb{N} \to \mathbb{N}$.
-/

public section

open FirstOrder FirstOrder.Language Set ZFClass
open scoped Cardinal Ordinal

namespace Papers.arxiv_2412_11191

/-! ### 1. Encoding `CohenCond (OmegaTwoIdx M)` inside a Transitive Model `M` -/

section CohenEmbedding

universe u

/-- Index type of ordinals below $(\omega_2)^M$ inside a transitive class `M : ZFClass.{u}`. -/
abbrev OmegaTwoIdx (M : ZFClass.{u}) : Type (u + 1) :=
  {x : ZFSet.{u} // x ∈ M.modelOmegaTwo.toZFSet}

/-- Canonical set-theoretic encoding of `Bool` as `0 = ∅` and `1 = {∅}` in `ZFSet.{u}`. -/
@[expose]
def boolToZF (b : Bool) : ZFSet.{u} :=
  cond b ({∅} : ZFSet.{u}) ∅

theorem boolToZF_injective : Function.Injective (boolToZF.{u}) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exfalso
    have hmem : (∅ : ZFSet.{u}) ∈ boolToZF true := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hmem
    exact ZFSet.notMem_empty ∅ hmem
  · exfalso
    have hmem : (∅ : ZFSet.{u}) ∈ boolToZF true := ZFSet.mem_singleton.mpr rfl
    rw [h] at hmem
    exact ZFSet.notMem_empty ∅ hmem
  · rfl

theorem boolToZF_mem_twoSet (b : Bool) :
    boolToZF.{u} b ∈ ({∅, {∅}} : ZFSet.{u}) := by
  cases b <;> simp [boolToZF]

@[simp]
theorem boolToZF_false : boolToZF.{u} false = ∅ := rfl

@[simp]
theorem boolToZF_true : boolToZF.{u} true = ({∅} : ZFSet.{u}) := rfl

/-- Set-theoretic graph encoding of a finite Cohen condition `p : CohenCond (OmegaTwoIdx M)`. -/
noncomputable def CohenCond.toZFSet {M : ZFClass.{u}} (p : CohenCond (OmegaTwoIdx M)) : ZFSet.{u} :=
  ZFSet.iUnion fun x : p.graph ↦ {ZFSet.pair x.1.1.1 (boolToZF x.1.2)}

theorem CohenCond.mem_toZFSet_iff {M : ZFClass.{u}} {p : CohenCond (OmegaTwoIdx M)}
    {z : ZFSet.{u}} :
    z ∈ p.toZFSet ↔ ∃ x ∈ p.graph, z = ZFSet.pair x.1.1 (boolToZF x.2) := by
  unfold CohenCond.toZFSet
  simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton, Subtype.exists]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h⟩⟩

@[simp]
theorem CohenCond.toZFSet_empty {M : ZFClass.{u}} :
    (CohenCond.empty : CohenCond (OmegaTwoIdx M)).toZFSet = ∅ := by
  ext z
  rw [CohenCond.mem_toZFSet_iff]
  simp [CohenCond.empty_graph]

theorem CohenCond.toZFSet_injective {M : ZFClass.{u}} :
    Function.Injective (CohenCond.toZFSet (M := M)) := by
  intro p q h
  ext ⟨α, b⟩
  have hiff : ZFSet.pair α.1 (boolToZF b) ∈ p.toZFSet ↔
      ZFSet.pair α.1 (boolToZF b) ∈ q.toZFSet := by rw [h]
  simp only [CohenCond.mem_toZFSet_iff] at hiff
  constructor
  · intro hmem
    obtain ⟨⟨α', b'⟩, hq, hpair⟩ := hiff.mp ⟨(α, b), hmem, rfl⟩
    obtain ⟨hαEq, hbEq⟩ := ZFSet.pair_injective hpair
    have hα : α' = α := Subtype.ext hαEq.symm
    have hb : b' = b := boolToZF_injective hbEq.symm
    rwa [hα, hb] at hq
  · intro hmem
    obtain ⟨⟨α', b'⟩, hp, hpair⟩ := hiff.mpr ⟨(α, b), hmem, rfl⟩
    obtain ⟨hαEq, hbEq⟩ := ZFSet.pair_injective hpair
    have hα : α' = α := Subtype.ext hαEq.symm
    have hb : b' = b := boolToZF_injective hbEq.symm
    rwa [hα, hb] at hp

theorem CohenCond.toZFSet_le_iff {M : ZFClass.{u}} {p q : CohenCond (OmegaTwoIdx M)} :
    q ≤ p ↔ p.toZFSet ⊆ q.toZFSet := by
  simp only [CohenCond.le_def, Finset.subset_iff, ZFSet.subset_def]
  constructor
  · intro h z hz
    obtain ⟨x, hx, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hz
    exact CohenCond.mem_toZFSet_iff.mpr ⟨x, h hx, rfl⟩
  · intro h x hx
    have h1 : ZFSet.pair x.1.1 (boolToZF x.2) ∈ p.toZFSet :=
      CohenCond.mem_toZFSet_iff.mpr ⟨x, hx, rfl⟩
    obtain ⟨x', hq, hpair⟩ := CohenCond.mem_toZFSet_iff.mp (h h1)
    obtain ⟨hαEq, hbEq⟩ := ZFSet.pair_injective hpair
    have hxEq : x' = x := Prod.ext (Subtype.ext hαEq.symm) (boolToZF_injective hbEq.symm)
    rwa [hxEq] at hq

theorem CohenCond.toZFSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (p : CohenCond (OmegaTwoIdx M)) :
    p.toZFSet ∈ M := by
  classical
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  suffices h : ∀ s : Finset (OmegaTwoIdx M × Bool),
      (ZFSet.iUnion fun x : s ↦ {ZFSet.pair x.1.1.1 (boolToZF x.1.2)}) ∈ M from h p.graph
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have heq : (ZFSet.iUnion fun x : (∅ : Finset (OmegaTwoIdx M × Bool)) ↦
        {ZFSet.pair x.1.1.1 (boolToZF x.1.2)}) = ∅ := by
      ext z; simp
    rwa [heq]
  | @insert a t ha ih =>
    have heq : (ZFSet.iUnion fun x : (insert a t : Finset (OmegaTwoIdx M × Bool)) ↦
        {ZFSet.pair x.1.1.1 (boolToZF x.1.2)}) =
        {ZFSet.pair a.1.1 (boolToZF a.2)} ∪
          (ZFSet.iUnion fun x : t ↦ {ZFSet.pair x.1.1.1 (boolToZF x.1.2)}) := by
      ext z
      simp only [ZFSet.mem_iUnion, ZFSet.mem_union, ZFSet.mem_singleton, Subtype.exists,
        Finset.mem_insert]
      constructor
      · rintro ⟨x, rfl | hx, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨x, hx, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨a, .inl rfl, rfl⟩
        · exact ⟨x, .inr hx, rfl⟩
    rw [heq]
    have haM : a.1.1 ∈ M := htr.mem_of_mem hΩ₂ a.1.2
    have hbM : boolToZF a.2 ∈ M := by cases a.2 <;> simp [boolToZF, h0M, h1M]
    exact hrud.union_mem (hrud.singleton_mem (hrud.pair_mem haM hbM)) ih

theorem CohenCond.toZFSet_isZFPartialFunc {M : ZFClass.{u}} (p : CohenCond (OmegaTwoIdx M)) :
    ZFSet.IsZFPartialFunc p.toZFSet := by
  refine ⟨fun z hz ↦ ?_, fun a b₁ b₂ h1 h2 ↦ ?_⟩
  · obtain ⟨x, _, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hz
    exact ⟨x.1.1, boolToZF x.2, rfl⟩
  · obtain ⟨x₁, hx₁, hp₁⟩ := CohenCond.mem_toZFSet_iff.mp h1
    obtain ⟨x₂, hx₂, hp₂⟩ := CohenCond.mem_toZFSet_iff.mp h2
    obtain ⟨ha₁, hb₁⟩ := ZFSet.pair_injective hp₁
    obtain ⟨ha₂, hb₂⟩ := ZFSet.pair_injective hp₂
    have hαEq : x₁.1 = x₂.1 := Subtype.ext (ha₁.symm.trans ha₂)
    have hbEq : x₁.2 = x₂.2 := p.singleVal x₁ hx₁ x₂ hx₂ hαEq
    rw [hb₁, hb₂, hbEq]

/-- The set of Cohen forcing conditions inside `M`, defined as finite partial functions from
$(\omega_2)^M$ into $\{0, 1\}$. -/
noncomputable def cohenPSet (M : ZFClass.{u}) : ZFSet.{u} :=
  ((M.modelOmegaTwo.toZFSet.prod ({∅, {∅}} : ZFSet.{u})).powerset.sep (· ∈ M)).sep
    (fun z ↦ ∃ p : CohenCond (OmegaTwoIdx M), z = p.toZFSet)

/-- The forcing preorder relation on `cohenPSet M` (`q ≤ p ↔ p ⊆ q`). -/
noncomputable def cohenLeSet (M : ZFClass.{u}) : ZFSet.{u} :=
  ((cohenPSet M).prod (cohenPSet M)).sep
    (fun z ↦ ∃ q p : CohenCond (OmegaTwoIdx M),
      z = ZFSet.pair q.toZFSet p.toZFSet ∧ q ≤ p)

theorem mem_cohenPSet_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) {z : ZFSet.{u}} :
    z ∈ cohenPSet M ↔ ∃ p : CohenCond (OmegaTwoIdx M), z = p.toZFSet := by
  rw [cohenPSet, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, ?_⟩
  rintro ⟨p, rfl⟩
  refine ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun w hw ↦ ?_,
    p.toZFSet_mem hM hΩ₂⟩, p, rfl⟩
  obtain ⟨x, _, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hw
  exact ZFSet.pair_mem_prod.mpr ⟨x.1.2, boolToZF_mem_twoSet x.2⟩

theorem pair_mem_cohenLeSet_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) {q' p' : ZFSet.{u}} :
    ZFSet.pair q' p' ∈ cohenLeSet M ↔
      ∃ q p : CohenCond (OmegaTwoIdx M), q' = q.toZFSet ∧ p' = p.toZFSet ∧ q ≤ p := by
  rw [cohenLeSet, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, q, p, hpair, hqp⟩
    obtain ⟨hq', hp'⟩ := ZFSet.pair_injective hpair
    exact ⟨q, p, hq', hp', hqp⟩
  · rintro ⟨q, p, rfl, rfl, hqp⟩
    exact ⟨ZFSet.pair_mem_prod.mpr
      ⟨(mem_cohenPSet_iff hM hΩ₂).mpr ⟨q, rfl⟩, (mem_cohenPSet_iff hM hΩ₂).mpr ⟨p, rfl⟩⟩,
      q, p, rfl, hqp⟩

theorem mem_cohenLeSet_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) {z : ZFSet.{u}} :
    z ∈ cohenLeSet M ↔
      ∃ q p : CohenCond (OmegaTwoIdx M), z = ZFSet.pair q.toZFSet p.toZFSet ∧ q ≤ p := by
  rw [cohenLeSet, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, ?_⟩
  rintro ⟨q, p, rfl, hqp⟩
  exact ⟨ZFSet.pair_mem_prod.mpr
    ⟨(mem_cohenPSet_iff hM hΩ₂).mpr ⟨q, rfl⟩, (mem_cohenPSet_iff hM hΩ₂).mpr ⟨p, rfl⟩⟩,
    q, p, rfl, hqp⟩

theorem isZFForcingPoset_cohen {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) :
    ZFSet.IsZFForcingPoset (cohenPSet M) (cohenLeSet M) ∅ := by
  refine ⟨(mem_cohenPSet_iff hM hΩ₂).mpr ⟨CohenCond.empty, CohenCond.toZFSet_empty.symm⟩,
    ZFSet.sep_subset, fun p hp ↦ ?_, fun r hr q hq p hp hrq hqp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨p₀, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hp
    exact (pair_mem_cohenLeSet_iff hM hΩ₂).mpr ⟨p₀, p₀, rfl, rfl, le_rfl⟩
  · obtain ⟨r₀, q₀, hreq, hqeq, hrq₀⟩ := (pair_mem_cohenLeSet_iff hM hΩ₂).mp hrq
    obtain ⟨q₁, p₀, hqeq', hpeq, hqp₀⟩ := (pair_mem_cohenLeSet_iff hM hΩ₂).mp hqp
    have hq01 : q₀ = q₁ := CohenCond.toZFSet_injective (hqeq.symm.trans hqeq')
    subst hq01
    exact (pair_mem_cohenLeSet_iff hM hΩ₂).mpr ⟨r₀, p₀, hreq, hpeq, hrq₀.trans hqp₀⟩
  · obtain ⟨p₀, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hp
    exact (pair_mem_cohenLeSet_iff hM hΩ₂).mpr
      ⟨p₀, CohenCond.empty, rfl, CohenCond.toZFSet_empty.symm, le_top⟩

/-! ### 2. Name Automorphism $\sigma^{\dot{\mathbb{P}}}$ and Permutation Lemma -/

/-- Set-theoretic action of `σ : Equiv.Perm (OmegaTwoIdx M)` on `cohenPSet M`, extending
`p.toZFSet ↦ (permLiftCond σ p).toZFSet` identically outside `cohenPSet M`. -/
noncomputable def permZF {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M)) (z : ZFSet.{u}) :
    ZFSet.{u} := by
  classical
  exact if h : ∃ p : CohenCond (OmegaTwoIdx M), z = p.toZFSet then
    (CohenCond.permLiftCond σ (Classical.choose h)).toZFSet
  else z

theorem permZF_toZFSet {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    (p : CohenCond (OmegaTwoIdx M)) :
    permZF σ p.toZFSet = (CohenCond.permLiftCond σ p).toZFSet := by
  classical
  have h : ∃ q : CohenCond (OmegaTwoIdx M), p.toZFSet = q.toZFSet := ⟨p, rfl⟩
  simp only [permZF, h, ↓reduceDIte]
  have hq : Classical.choose h = p :=
    CohenCond.toZFSet_injective (Classical.choose_spec h).symm
  rw [hq]

@[simp]
theorem permZF_empty {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M)) :
    permZF σ ∅ = ∅ := by
  rw [← CohenCond.toZFSet_empty (M := M), permZF_toZFSet, CohenCond.permLiftCond_empty,
    CohenCond.toZFSet_empty]

theorem permZF_symm_left {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M)) (z : ZFSet.{u}) :
    permZF σ.symm (permZF σ z) = z := by
  classical
  by_cases h : ∃ p : CohenCond (OmegaTwoIdx M), z = p.toZFSet
  · obtain ⟨p, rfl⟩ := h
    have hmul : σ.symm * σ = 1 := Equiv.ext fun α ↦ by simp
    rw [permZF_toZFSet, permZF_toZFSet, ← CohenCond.permLiftCond_mul, hmul,
      CohenCond.permLiftCond_one]
  · simp [permZF, h]

theorem permZF_symm_right {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M)) (z : ZFSet.{u}) :
    permZF σ (permZF σ.symm z) = z := by
  simpa using permZF_symm_left σ.symm z

theorem permZF_mem_cohenPSet_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : Equiv.Perm (OmegaTwoIdx M)) {z : ZFSet.{u}} :
    permZF σ z ∈ cohenPSet M ↔ z ∈ cohenPSet M := by
  constructor
  · intro hz
    rw [← permZF_symm_left σ z]
    obtain ⟨q, hq⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hz
    rw [hq, permZF_toZFSet]
    exact (mem_cohenPSet_iff hM hΩ₂).mpr ⟨_, rfl⟩
  · intro hz
    obtain ⟨p, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hz
    rw [permZF_toZFSet]
    exact (mem_cohenPSet_iff hM hΩ₂).mpr ⟨_, rfl⟩

theorem permZF_pair_mem_cohenLeSet_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : Equiv.Perm (OmegaTwoIdx M)) {q' p' : ZFSet.{u}} :
    ZFSet.pair (permZF σ q') (permZF σ p') ∈ cohenLeSet M ↔
      ZFSet.pair q' p' ∈ cohenLeSet M := by
  constructor
  · intro h
    obtain ⟨q₁, p₁, hq₁, hp₁, hle⟩ := (pair_mem_cohenLeSet_iff hM hΩ₂).mp h
    have hq' : q' = (CohenCond.permLiftCond σ.symm q₁).toZFSet := by
      rw [← permZF_symm_left σ q', hq₁, permZF_toZFSet]
    have hp' : p' = (CohenCond.permLiftCond σ.symm p₁).toZFSet := by
      rw [← permZF_symm_left σ p', hp₁, permZF_toZFSet]
    exact (pair_mem_cohenLeSet_iff hM hΩ₂).mpr
      ⟨_, _, hq', hp', CohenCond.permLiftCond_le_iff.mpr hle⟩
  · intro h
    obtain ⟨q, p, rfl, rfl, hle⟩ := (pair_mem_cohenLeSet_iff hM hΩ₂).mp h
    rw [permZF_toZFSet, permZF_toZFSet]
    exact (pair_mem_cohenLeSet_iff hM hΩ₂).mpr
      ⟨_, _, rfl, rfl, CohenCond.permLiftCond_le_iff.mpr hle⟩

private noncomputable def permLiftNameElem {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u}) (z : x) : ZFSet.{u} := by
  classical
  exact if h : ∃ y p, z.1 = ZFSet.pair y p then
    let y := Classical.choose h
    let p := Classical.choose (Classical.choose_spec h)
    have hEq : z.1 = ZFSet.pair y p := Classical.choose_spec (Classical.choose_spec h)
    {ZFSet.pair (ih y (ZFSet.rank_lt_of_pair_mem (hEq ▸ z.2))) (permZF σ p)}
  else {z.1}

private theorem permLiftNameElem_of_pair {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u})
    {y p : ZFSet.{u}} (hmem : ZFSet.pair y p ∈ x) :
    permLiftNameElem σ x ih ⟨ZFSet.pair y p, hmem⟩ =
      {ZFSet.pair (ih y (ZFSet.rank_lt_of_pair_mem hmem)) (permZF σ p)} := by
  classical
  have h : ∃ y' p', (⟨ZFSet.pair y p, hmem⟩ : x).1 = ZFSet.pair y' p' := ⟨y, p, rfl⟩
  simp only [permLiftNameElem, h, ↓reduceDIte]
  have hEq : ZFSet.pair y p =
      ZFSet.pair (Classical.choose h) (Classical.choose (Classical.choose_spec h)) :=
    Classical.choose_spec (Classical.choose_spec h)
  have hy' := (ZFSet.pair_injective hEq).1
  have hp' := (ZFSet.pair_injective hEq).2
  have h1 : ih (Classical.choose h) (ZFSet.rank_lt_of_pair_mem (hEq ▸ hmem)) =
      ih y (ZFSet.rank_lt_of_pair_mem hmem) := by
    congr 1; exact hy'.symm
  rw [h1, ← hp']

private theorem permLiftNameElem_of_not_pair {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u})
    (z : x) (h : ¬ ∃ y p, z.1 = ZFSet.pair y p) :
    permLiftNameElem σ x ih z = {z.1} := by
  classical
  simp [permLiftNameElem, h]

private noncomputable def permLiftNameStep {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion (permLiftNameElem σ x ih)

/-- Recursive name automorphism $\sigma^{\dot{\mathbb{P}}}(\dot{x}) =
\{(\sigma^{\dot{\mathbb{P}}}(\dot{y}), \sigma^{\mathbb{P}}(p)) : (\dot{y}, p) \in \dot{x}\}$
(`\[Jech, p. 221\]`). -/
noncomputable def permLiftName {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M)) :
    ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank wellFounded_lt) (permLiftNameStep σ)

theorem pair_mem_permLiftName_iff {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    (x y' p' : ZFSet.{u}) :
    ZFSet.pair y' p' ∈ permLiftName σ x ↔
      ∃ y p, ZFSet.pair y p ∈ x ∧ y' = permLiftName σ y ∧ p' = permZF σ p := by
  classical
  have hfix : permLiftName σ x = permLiftNameStep σ x (fun y _ ↦ permLiftName σ y) :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt) (permLiftNameStep σ) x
  rw [hfix, permLiftNameStep, ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨z, hzx⟩, hz⟩
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp
      rw [permLiftNameElem_of_pair, ZFSet.mem_singleton] at hz
      obtain ⟨hyEq, hpEq⟩ := ZFSet.pair_injective hz
      exact ⟨y, p, hzx, hyEq, hpEq⟩
    · rw [permLiftNameElem_of_not_pair _ _ _ _ hp, ZFSet.mem_singleton] at hz
      exact (hp ⟨y', p', hz.symm⟩).elim
  · rintro ⟨y, p, hmem, rfl, rfl⟩
    refine ⟨⟨ZFSet.pair y p, hmem⟩, ?_⟩
    rw [permLiftNameElem_of_pair, ZFSet.mem_singleton]

theorem nonpair_mem_permLiftName_iff {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    {x z : ZFSet.{u}} (hnp : ¬ ∃ y p, z = ZFSet.pair y p) :
    z ∈ permLiftName σ x ↔ z ∈ x := by
  classical
  have hfix : permLiftName σ x = permLiftNameStep σ x (fun y _ ↦ permLiftName σ y) :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt) (permLiftNameStep σ) x
  rw [hfix, permLiftNameStep, ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨w, hwx⟩, hw⟩
    by_cases hp : ∃ y p, w = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp
      rw [permLiftNameElem_of_pair, ZFSet.mem_singleton] at hw
      exact (hnp ⟨_, _, hw⟩).elim
    · rw [permLiftNameElem_of_not_pair _ _ _ _ hp, ZFSet.mem_singleton] at hw
      rwa [hw]
  · intro hzx
    refine ⟨⟨z, hzx⟩, ?_⟩
    rw [permLiftNameElem_of_not_pair _ _ _ _ hnp, ZFSet.mem_singleton]

theorem permLiftName_symm_left {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    (x : ZFSet.{u}) :
    permLiftName σ.symm (permLiftName σ x) = x := by
  classical
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    ext z
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp
      rw [pair_mem_permLiftName_iff]
      constructor
      · rintro ⟨y', p', hmem', hyEq, hpEq⟩
        obtain ⟨y₀, p₀, hmem₀, rfl, rfl⟩ := (pair_mem_permLiftName_iff σ x y' p').mp hmem'
        have hy0 := ih y₀ (ZFSet.rank_lt_of_pair_mem hmem₀)
        rw [hy0] at hyEq
        rw [permZF_symm_left] at hpEq
        rwa [hyEq, hpEq]
      · intro hzx
        refine ⟨permLiftName σ y, permZF σ p,
          (pair_mem_permLiftName_iff σ x _ _).mpr ⟨y, p, hzx, rfl, rfl⟩, ?_, ?_⟩
        · exact (ih y (ZFSet.rank_lt_of_pair_mem hzx)).symm
        · exact (permZF_symm_left σ p).symm
    · rw [nonpair_mem_permLiftName_iff σ.symm hp, nonpair_mem_permLiftName_iff σ hp]

theorem permLiftName_symm_right {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    (x : ZFSet.{u}) :
    permLiftName σ (permLiftName σ.symm x) = x :=
  permLiftName_symm_left σ.symm x

theorem permLiftName_checkName {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M))
    (z : ZFSet.{u}) :
    permLiftName σ (ZFSet.checkName ∅ z) = ZFSet.checkName ∅ z := by
  induction z using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h z ih =>
    ext w
    rw [ZFSet.pfa_mem_check_iff]
    constructor
    · intro hw
      have hfix : permLiftName σ (ZFSet.checkName ∅ z) =
          permLiftNameStep σ (ZFSet.checkName ∅ z) (fun y _ ↦ permLiftName σ y) :=
        WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt)
          (permLiftNameStep σ) (ZFSet.checkName ∅ z)
      rw [hfix, permLiftNameStep, ZFSet.mem_iUnion] at hw
      obtain ⟨⟨u, hu⟩, hsing⟩ := hw
      obtain ⟨y, hyz, rfl⟩ := ZFSet.pfa_mem_check_iff.mp hu
      rw [permLiftNameElem_of_pair, ZFSet.mem_singleton, permZF_empty,
        ih y (ZFSet.rank_lt_of_mem hyz)] at hsing
      exact ⟨y, hyz, hsing⟩
    · rintro ⟨y, hyz, rfl⟩
      have hu : ZFSet.pair (ZFSet.checkName ∅ y) ∅ ∈ ZFSet.checkName ∅ z :=
        ZFSet.pfa_mem_check_iff.mpr ⟨y, hyz, rfl⟩
      have h1 := (pair_mem_permLiftName_iff σ (ZFSet.checkName ∅ z)
        (permLiftName σ (ZFSet.checkName ∅ y)) (permZF σ ∅)).mpr
        ⟨ZFSet.checkName ∅ y, ∅, hu, rfl, rfl⟩
      simpa [permZF_empty, ih y (ZFSet.rank_lt_of_mem hyz)] using h1

/-- A permutation of $(\omega_2)^M$ whose graph is an internal bijection inside `M`. -/
structure ModelOmegaTwoPerm (M : ZFClass.{u}) where
  /-- Underlying ambient permutation of `OmegaTwoIdx M`. -/
  perm : Equiv.Perm (OmegaTwoIdx M)
  /-- Set-theoretic graph of `perm` inside `M`. -/
  graph : ZFSet.{u}
  /-- Membership of the graph in `M`. -/
  graph_mem : graph ∈ M
  /-- Internal bijection certificate in `M`. -/
  isZFBijection : ZFSet.IsZFBijection M.modelOmegaTwo.toZFSet M.modelOmegaTwo.toZFSet graph
  /-- Pointwise correspondence between `graph` and `perm`. -/
  mem_graph_iff : ∀ α β : OmegaTwoIdx M, ZFSet.pair α.1 β.1 ∈ graph ↔ perm α = β

/-- Inverse of a permutation of $(\omega_2)^M$ represented inside `M`. -/
@[expose] noncomputable def ModelOmegaTwoPerm.symm {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : ModelOmegaTwoPerm M) : ModelOmegaTwoPerm M where
  perm := σ.perm.symm
  graph := (M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet).sep fun z ↦
    ∃ a b : M, z = ZFSet.pair b.1 a.1 ∧ ZFSet.pair a.1 b.1 ∈ σ.graph
  graph_mem :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      ModelDef.ex (ModelDef.ex <|
        ((uDef_isPair.toModelDef hM.isTransitiveClass).relabel ![0, 1, 2]).and
          (mDef_pairMem_const hM.isTransitiveClass
            ⟨σ.graph, σ.graph_mem⟩ 1 0))).sep_mem
      hM.isTransitiveClass hM.satisfiesComprehension
        (hM.isRudimentaryClosed.prod_mem hΩ₂ hΩ₂)
  isZFBijection := by
    have hiff : ∀ a b, ZFSet.pair b a ∈ (M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet).sep
        (fun z ↦ ∃ a' b' : M, z = ZFSet.pair b'.1 a'.1 ∧ ZFSet.pair a'.1 b'.1 ∈ σ.graph) ↔
        ZFSet.pair a b ∈ σ.graph := by
      intro a b
      rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
      constructor
      · rintro ⟨_, a', b', hEq, hmem⟩
        obtain ⟨hb, ha⟩ := ZFSet.pair_injective hEq
        rwa [hb, ha]
      · intro hmem
        have hab := ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 hmem)
        exact ⟨⟨hab.2, hab.1⟩,
          ⟨a, hM.isTransitiveClass.mem_of_mem hΩ₂ hab.1⟩,
          ⟨b, hM.isTransitiveClass.mem_of_mem hΩ₂ hab.2⟩, rfl, hmem⟩
    refine ⟨⟨ZFSet.sep_subset, fun b hb ↦ ?_⟩,
      fun b₁ _ b₂ _ a h1 h2 ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, ha, hab⟩ := σ.isZFBijection.2.2 b hb
      refine ⟨a, (hiff a b).mpr hab, fun a' ha' ↦ ?_⟩
      exact σ.isZFBijection.2.1 a'
        (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 ((hiff a' b).mp ha'))).1
        a (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 hab)).1 b ((hiff a' b).mp ha') hab
    · exact (σ.isZFBijection.1.2 a
        (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 ((hiff a b₁).mp h1))).1).unique
        ((hiff a b₁).mp h1) ((hiff a b₂).mp h2)
    · obtain ⟨b, hab, _⟩ := σ.isZFBijection.1.2 a ha
      exact ⟨b, (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 hab)).2, (hiff a b).mpr hab⟩
  mem_graph_iff α β := by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨_, a', b', hEq, hmem⟩
      obtain ⟨hβ, hα⟩ := ZFSet.pair_injective hEq
      rw [← hα, ← hβ] at hmem
      exact σ.perm.symm_apply_eq.mpr ((σ.mem_graph_iff β α).mp hmem).symm
    · intro h
      refine ⟨⟨α.2, β.2⟩,
        ⟨β.1, hM.isTransitiveClass.mem_of_mem hΩ₂ β.2⟩,
        ⟨α.1, hM.isTransitiveClass.mem_of_mem hΩ₂ α.2⟩, rfl, ?_⟩
      rw [σ.mem_graph_iff]
      exact (σ.perm.symm_apply_eq.mp h).symm

theorem cohenPSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) :
    cohenPSet M ∈ M := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have h1M : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem h0M
  have htwo_eq : ({∅} : ZFSet.{u}) ∪ {{∅}} = {∅, {∅}} := by
    ext z; simp
  have htwo : ({∅, {∅}} : ZFSet.{u}) ∈ M :=
    htwo_eq ▸ hrud.union_mem (hrud.singleton_mem h0M) (hrud.singleton_mem h1M)
  have hpow : (M.modelOmegaTwo.toZFSet.prod ({∅, {∅}} : ZFSet.{u})).powerset.sep (· ∈ M) ∈ M :=
    hM.satisfiesPowerset _ (hrud.prod_mem hΩ₂ htwo)
  refine (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hpf : ZFSet.IsZFPartialFunc (xs 0).1 := hp ▸ p.toZFSet_isZFPartialFunc
      have hfin : ∃ n : M, n.1 ∈ Ordinal.omega0.toZFSet ∧
          ∃ e : M, ZFSet.IsZFBijection n.1 (xs 0).1 e.1 := by
        let n : ℕ := p.graph.card
        let e : p.graph ≃ Fin n := Finset.equivFin p.graph
        let nOrd : Ordinal.{u} := (n : Ordinal.{u})
        have hnω : nOrd.toZFSet ∈ Ordinal.omega0.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
        have hnM : nOrd.toZFSet ∈ M := htr.mem_of_mem hM.omega0_toZFSet_mem hnω
        let pairOf : Fin n → ZFSet.{u} := fun k ↦
          ZFSet.pair (k.1 : Ordinal.{u}).toZFSet
            (ZFSet.pair (e.symm k).1.1.1 (boolToZF (e.symm k).1.2))
        let eSet : ZFSet.{u} := ZFSet.iUnion fun k : Fin n ↦ {pairOf k}
        have heMem : eSet ∈ M := by
          suffices hs : ∀ s : Finset (Fin n), (ZFSet.iUnion fun k : s ↦ {pairOf k.1}) ∈ M by
            have hEq : eSet =
                ZFSet.iUnion fun k : (Finset.univ : Finset (Fin n)) ↦ {pairOf k.1} := by
              ext z; simp [eSet]
            rw [hEq]; exact hs Finset.univ
          intro s
          induction s using Finset.induction_on with
          | empty =>
            have h0 : (ZFSet.iUnion fun k : (∅ : Finset (Fin n)) ↦ {pairOf k.1}) = ∅ := by
              ext z; simp
            rwa [h0]
          | @insert a t _ ih =>
            have hu : (ZFSet.iUnion fun k : (insert a t : Finset (Fin n)) ↦ {pairOf k.1}) =
                {pairOf a} ∪ (ZFSet.iUnion fun k : t ↦ {pairOf k.1}) := by
              ext z
              simp only [ZFSet.mem_iUnion, ZFSet.mem_union, ZFSet.mem_singleton, Subtype.exists,
                Finset.mem_insert]
              constructor
              · rintro ⟨k, rfl | hk, rfl⟩
                · exact .inl rfl
                · exact .inr ⟨k, hk, rfl⟩
              · rintro (rfl | ⟨k, hk, rfl⟩)
                · exact ⟨a, .inl rfl, rfl⟩
                · exact ⟨k, .inr hk, rfl⟩
            rw [hu]
            have hkM : ((a.1 : Ordinal.{u}).toZFSet) ∈ M :=
              htr.mem_of_mem hM.omega0_toZFSet_mem
                (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 a.1))
            have hxs0 : (xs 0).1 ∈ M := (xs 0).2
            have hvM : ZFSet.pair (e.symm a).1.1.1 (boolToZF (e.symm a).1.2) ∈ M := by
              rw [hp] at hxs0
              exact htr.mem_of_mem hxs0
                (CohenCond.mem_toZFSet_iff.mpr ⟨(e.symm a).1, (e.symm a).2, rfl⟩)
            exact hrud.union_mem (hrud.singleton_mem (hrud.pair_mem hkM hvM)) ih
        refine ⟨⟨nOrd.toZFSet, hnM⟩, hnω, ⟨eSet, heMem⟩,
          ⟨fun z hz ↦ ?_, fun k hk ↦ ?_⟩, fun k₁ hk₁ k₂ hk₂ v h1 h2 ↦ ?_, fun v hv ↦ ?_⟩
        · obtain ⟨k, hk⟩ := ZFSet.mem_iUnion.mp hz
          rw [ZFSet.mem_singleton.mp hk]
          refine ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr
            (Nat.cast_lt.mpr k.2), ?_⟩
          rw [hp]; exact CohenCond.mem_toZFSet_iff.mpr ⟨(e.symm k).1, (e.symm k).2, rfl⟩
        · obtain ⟨m, hmlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
          obtain ⟨m', rfl⟩ := Ordinal.lt_omega0.mp (hmlt.trans (Ordinal.natCast_lt_omega0 n))
          have hm'lt : m' < n := Nat.cast_lt.mp hmlt
          let kf : Fin n := ⟨m', hm'lt⟩
          refine ⟨ZFSet.pair (e.symm kf).1.1.1 (boolToZF (e.symm kf).1.2),
            ZFSet.mem_iUnion.mpr ⟨kf, ZFSet.mem_singleton.mpr rfl⟩, fun v' hv' ↦ ?_⟩
          obtain ⟨k', hk'⟩ := ZFSet.mem_iUnion.mp hv'
          obtain ⟨hkEq, hvEq⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hk')
          have hidx : k' = kf := Fin.ext (Nat.cast_injective (Ordinal.toZFSet_injective hkEq)).symm
          subst hidx; exact hvEq
        · obtain ⟨k₁', hk₁'⟩ := ZFSet.mem_iUnion.mp h1
          obtain ⟨k₂', hk₂'⟩ := ZFSet.mem_iUnion.mp h2
          obtain ⟨he1, hv1⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hk₁')
          obtain ⟨he2, hv2⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hk₂')
          have hvEq : (e.symm k₁').1 = (e.symm k₂').1 := by
            obtain ⟨ha, hb⟩ := ZFSet.pair_injective (hv1.symm.trans hv2)
            exact Prod.ext (Subtype.ext ha) (boolToZF_injective hb)
          have hkEq : k₁' = k₂' := e.symm.injective (Subtype.ext hvEq)
          subst hkEq; exact he1.trans he2.symm
        · rw [hp] at hv
          obtain ⟨x, hx, rfl⟩ := CohenCond.mem_toZFSet_iff.mp hv
          let kf : Fin n := e ⟨x, hx⟩
          refine ⟨(kf.1 : Ordinal.{u}).toZFSet,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr kf.2), ?_⟩
          have hsymm : e.symm kf = ⟨x, hx⟩ := e.symm_apply_apply _
          have h1 : pairOf kf ∈ eSet := ZFSet.mem_iUnion.mpr ⟨kf, ZFSet.mem_singleton.mpr rfl⟩
          dsimp only [pairOf] at h1
          rwa [hsymm] at h1
      have hdom : ∀ a : M, a.1 ∈ (xs 0).1 →
          ∃ u b : M, u.1 ∈ M.modelOmegaTwo.toZFSet ∧ b.1 ∈ ({∅, {∅}} : ZFSet.{u}) ∧
            a.1 = ZFSet.pair u.1 b.1 := by
        intro a ha
        rw [hp] at ha
        obtain ⟨x, _, haEq⟩ := CohenCond.mem_toZFSet_iff.mp ha
        have hbMem : boolToZF x.2 ∈ ({∅, {∅}} : ZFSet.{u}) := by
          cases x.2 <;> simp [boolToZF]
        exact ⟨⟨x.1.1, htr.mem_of_mem hΩ₂ x.1.2⟩,
          ⟨boolToZF x.2, htr.mem_of_mem htwo hbMem⟩, x.1.2, hbMem, haEq⟩
      exact ⟨hdom, hpf, hfin⟩
    · obtain ⟨hdomSub, hpf, n, hnω, e, heBij⟩ := h
      obtain ⟨m, hmlt, hmEq⟩ := Ordinal.mem_toZFSet_iff.mp hnω
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hmlt
      have hdomSub' : ∀ z ∈ (xs 0).1,
          z ∈ M.modelOmegaTwo.toZFSet.prod ({∅, {∅}} : ZFSet.{u}) := fun z hz ↦ by
        obtain ⟨u, b, hu, hb, hEq⟩ := hdomSub ⟨z, htr.mem_of_mem (xs 0).2 hz⟩ hz
        have hEq' : z = ZFSet.pair u.1 b.1 := hEq
        exact hEq' ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hb⟩
      have hiDom : ∀ i : Fin k, (i.1 : Ordinal.{u}).toZFSet ∈ ZFSet.pfaDm e.1 := fun i ↦ by
        obtain ⟨w, hw, _⟩ := heBij.1.2 (i.1 : Ordinal.{u}).toZFSet
          (hmEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr i.2))
        exact ZFSet.pfa_mem_dom_i.mpr ⟨w, hw⟩
      have hex_pair : ∀ i : Fin k,
          ∃ p : OmegaTwoIdx M × Bool,
            ZFSet.pair p.1.1 (boolToZF p.2) = ZFSet.zfApp e (i.1 : Ordinal.{u}).toZFSet := by
        intro i
        have hzi_mem : ZFSet.zfApp e (i.1 : Ordinal.{u}).toZFSet ∈ (xs 0).1 :=
          (ZFSet.pair_mem_prod.mp (heBij.1.1 (ZFSet.pair_zfApp_mem (hiDom i)))).2
        obtain ⟨u, hu, bSet, hbSet, hziEq⟩ := ZFSet.mem_prod.mp (hdomSub' _ hzi_mem)
        rcases ZFSet.mem_insert_iff.mp hbSet with rfl | hb1
        · exact ⟨(⟨u, hu⟩, false), hziEq.symm⟩
        · rw [ZFSet.mem_singleton.mp hb1] at hziEq
          exact ⟨(⟨u, hu⟩, true), hziEq.symm⟩
      let f : Fin k → OmegaTwoIdx M × Bool := fun i ↦ Classical.choose (hex_pair i)
      have hf_spec : ∀ i : Fin k,
          ZFSet.pair (f i).1.1 (boolToZF (f i).2) =
            ZFSet.zfApp e (i.1 : Ordinal.{u}).toZFSet := fun i ↦
        Classical.choose_spec (hex_pair i)
      classical
      let g : Finset (OmegaTwoIdx M × Bool) := Finset.univ.image f
      have hg_mem_iff : ∀ x, x ∈ g ↔ ZFSet.pair x.1.1 (boolToZF x.2) ∈ (xs 0).1 := fun x ↦ by
        simp only [g, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          rw [hf_spec i]
          exact (ZFSet.pair_mem_prod.mp (heBij.1.1 (ZFSet.pair_zfApp_mem (hiDom i)))).2
        · intro hmem
          obtain ⟨iZ, hiZ, hiZe⟩ := heBij.2.2 _ hmem
          have hiZm : iZ ∈ (k : Ordinal.{u}).toZFSet := hmEq ▸ hiZ
          obtain ⟨iOrd, hilt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hiZm
          obtain ⟨iNat, rfl⟩ := Ordinal.lt_omega0.mp (hilt.trans (Ordinal.natCast_lt_omega0 k))
          have hilt' : iNat < k := Nat.cast_lt.mp hilt
          let i : Fin k := ⟨iNat, hilt'⟩
          have happ : ZFSet.zfApp e (i.1 : Ordinal.{u}).toZFSet =
              ZFSet.pair x.1.1 (boolToZF x.2) :=
            (heBij.1.2 (i.1 : Ordinal.{u}).toZFSet hiZ).unique
              (ZFSet.pair_zfApp_mem (hiDom i)) hiZe
          have hfi := (hf_spec i).trans happ
          obtain ⟨ha, hb⟩ := ZFSet.pair_injective hfi
          exact ⟨i, Prod.ext (Subtype.ext ha) (boolToZF_injective hb)⟩
      let p : CohenCond (OmegaTwoIdx M) :=
        ⟨g, fun a ha b hb hab ↦ boolToZF_injective (hpf.2 a.1.1 (boolToZF a.2) (boolToZF b.2)
          ((hg_mem_iff a).mp ha) (hab ▸ (hg_mem_iff b).mp hb))⟩
      refine ⟨p, ?_⟩
      ext z
      rw [CohenCond.mem_toZFSet_iff]
      constructor
      · intro hz
        classical
        obtain ⟨u, hu, bSet, hbSet, rfl⟩ := ZFSet.mem_prod.mp (hdomSub' z hz)
        let b : Bool := if bSet = ∅ then false else true
        have hbEq : boolToZF b = bSet := by
          by_cases hb0 : bSet = ∅
          · simp [b, hb0, boolToZF]
          · have hb1 := ZFSet.mem_singleton.mp ((ZFSet.mem_insert_iff.mp hbSet).resolve_left hb0)
            rw [hb1] at hb0
            simp [b, hb0, hb1, boolToZF]
        refine ⟨(⟨u, hu⟩, b), (hg_mem_iff (⟨u, hu⟩, b)).mpr (hbEq ▸ hz), by rw [hbEq]⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hg_mem_iff x).mp hx) <|
    (ModelDef.all ((ModelDef.of_mem 0 1).imp <|
      ModelDef.ex <| ModelDef.ex <|
        (ModelDef.of_mem_const 1 ⟨M.modelOmegaTwo.toZFSet, hΩ₂⟩).and <|
        (ModelDef.of_mem_const 0 ⟨{∅, {∅}}, htwo⟩).and <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]))).and <|
    (uDef_isPartialFunc.toModelDef htr).and <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨_, hM.omega0_toZFSet_mem⟩).and <|
    ModelDef.ex <| (uDef_isBij.toModelDef htr).relabel ![1, 2, 0]).sep_mem
    htr hM.satisfiesComprehension hpow

private theorem permZF_graph_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : ModelOmegaTwoPerm M) :
    ((cohenPSet M).prod (cohenPSet M)).sep (fun w ↦
      ∃ p : CohenCond (OmegaTwoIdx M), w = ZFSet.pair p.toZFSet (permZF σ.perm p.toZFSet)) ∈ M := by
  let htr := hM.isTransitiveClass
  have hPM : cohenPSet M ∈ M := cohenPSet_mem hM hΩ₂
  refine (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨p, hw⟩
      refine ⟨⟨p.toZFSet, p.toZFSet_mem hM hΩ₂⟩,
        ⟨permZF σ.perm p.toZFSet,
          permZF_toZFSet σ.perm p ▸ (CohenCond.permLiftCond σ.perm p).toZFSet_mem hM hΩ₂⟩,
        (mem_cohenPSet_iff hM hΩ₂).mpr ⟨p, rfl⟩,
        (permZF_mem_cohenPSet_iff hM hΩ₂ σ.perm).mpr ((mem_cohenPSet_iff hM hΩ₂).mpr ⟨p, rfl⟩),
        hw, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · obtain ⟨x, hx, huEq⟩ := CohenCond.mem_toZFSet_iff.mp hu
        refine ⟨⟨x.1.1, htr.mem_of_mem hΩ₂ x.1.2⟩,
          ⟨(σ.perm x.1).1, htr.mem_of_mem hΩ₂ (σ.perm x.1).2⟩,
          ⟨boolToZF x.2, pfa_pairR_mem htr (huEq ▸ u.2)⟩,
          huEq, (σ.mem_graph_iff x.1 (σ.perm x.1)).mpr rfl, ?_⟩
        change ZFSet.pair (σ.perm x.1).1 (boolToZF x.2) ∈ permZF σ.perm p.toZFSet
        rw [permZF_toZFSet]
        have hx' : (σ.perm x.1, x.2) ∈ (CohenCond.permLiftCond σ.perm p).graph :=
          CohenCond.mem_permLiftCond_graph.mpr (by simpa using hx)
        exact CohenCond.mem_toZFSet_iff.mpr ⟨(σ.perm x.1, x.2), hx', rfl⟩
      · change v.1 ∈ permZF σ.perm p.toZFSet at hv
        rw [permZF_toZFSet] at hv
        obtain ⟨y, hy, hvEq⟩ := CohenCond.mem_toZFSet_iff.mp hv
        obtain ⟨α, b⟩ := y
        have hx : (σ.perm.symm α, b) ∈ p.graph := CohenCond.mem_permLiftCond_graph.mp hy
        have hvEq' : v.1 = ZFSet.pair (σ.perm (σ.perm.symm α)).1 (boolToZF b) := by
          simpa using hvEq
        refine ⟨⟨(σ.perm.symm α).1, htr.mem_of_mem hΩ₂ (σ.perm.symm α).2⟩,
          ⟨(σ.perm (σ.perm.symm α)).1, htr.mem_of_mem hΩ₂ (σ.perm (σ.perm.symm α)).2⟩,
          ⟨boolToZF b, pfa_pairR_mem htr (hvEq' ▸ v.2)⟩,
          hvEq', (σ.mem_graph_iff (σ.perm.symm α) (σ.perm (σ.perm.symm α))).mpr rfl,
          CohenCond.mem_toZFSet_iff.mpr ⟨(σ.perm.symm α, b), hx, rfl⟩⟩
    · rintro ⟨p, q, hpP, hqP, hw, hfwd, hbwd⟩
      obtain ⟨p₀, hp₀⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hpP
      obtain ⟨q₀, hq₀⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hqP
      have hq₀_eq : q₀ = CohenCond.permLiftCond σ.perm p₀ := by
        ext ⟨β, b⟩
        constructor
        · intro hmem
          have hpair : ZFSet.pair β.1 (boolToZF b) ∈ q.1 :=
            hq₀ ▸ CohenCond.mem_toZFSet_iff.mpr ⟨(β, b), hmem, rfl⟩
          obtain ⟨α, β', b', hpairEq, hgraph, hpmem⟩ :=
            hbwd ⟨_, htr.mem_of_mem q.2 hpair⟩ (by exact hpair)
          obtain ⟨hβEq, hbEq⟩ := ZFSet.pair_injective hpairEq
          rw [hp₀] at hpmem
          obtain ⟨x, hx, hxpair⟩ := CohenCond.mem_toZFSet_iff.mp hpmem
          obtain ⟨hαEq, hxbEq⟩ := ZFSet.pair_injective hxpair
          have hαΩ : α.1 ∈ M.modelOmegaTwo.toZFSet := hαEq ▸ x.1.2
          have hβΩ : β'.1 ∈ M.modelOmegaTwo.toZFSet := hβEq ▸ β.2
          have hperm : σ.perm ⟨α.1, hαΩ⟩ = ⟨β'.1, hβΩ⟩ :=
            (σ.mem_graph_iff ⟨α.1, hαΩ⟩ ⟨β'.1, hβΩ⟩).mp hgraph
          have hβ_eq : β = σ.perm ⟨α.1, hαΩ⟩ :=
            Subtype.ext (hβEq.trans (congrArg Subtype.val hperm).symm)
          have hbEq' : boolToZF x.2 = boolToZF b := hxbEq.symm.trans hbEq.symm
          have hx_eq : x = (⟨α.1, hαΩ⟩, b) :=
            Prod.ext (Subtype.ext hαEq.symm) (boolToZF_injective hbEq')
          rw [CohenCond.mem_permLiftCond_graph, hβ_eq, Equiv.symm_apply_apply]
          exact hx_eq ▸ hx
        · intro hmem
          rw [CohenCond.mem_permLiftCond_graph] at hmem
          have hpair : ZFSet.pair (σ.perm.symm β).1 (boolToZF b) ∈ p.1 :=
            hp₀ ▸ CohenCond.mem_toZFSet_iff.mpr ⟨(σ.perm.symm β, b), hmem, rfl⟩
          obtain ⟨α, β', b', hpairEq, hgraph, hpmem⟩ :=
            hfwd ⟨_, htr.mem_of_mem p.2 hpair⟩ (by exact hpair)
          obtain ⟨hαEq, hbEq⟩ := ZFSet.pair_injective hpairEq
          have hαΩ : α.1 ∈ M.modelOmegaTwo.toZFSet := hαEq.symm ▸ (σ.perm.symm β).2
          have hβΩ : β'.1 ∈ M.modelOmegaTwo.toZFSet :=
            (ZFSet.pair_mem_prod.mp (σ.isZFBijection.1.1 hgraph)).2
          have hperm : σ.perm ⟨α.1, hαΩ⟩ = ⟨β'.1, hβΩ⟩ :=
            (σ.mem_graph_iff ⟨α.1, hαΩ⟩ ⟨β'.1, hβΩ⟩).mp hgraph
          have hα_eq : (⟨α.1, hαΩ⟩ : OmegaTwoIdx M) = σ.perm.symm β := Subtype.ext hαEq.symm
          have hβ_eq : β' = β.1 := by
            have := congrArg Subtype.val (hperm.symm.trans (by rw [hα_eq, Equiv.apply_symm_apply]))
            exact this
          have hqpair : ZFSet.pair β.1 (boolToZF b) ∈ q.1 := by
            rw [← hβ_eq, hbEq]; exact hpmem
          rw [hq₀] at hqpair
          obtain ⟨x, hx, hxpair⟩ := CohenCond.mem_toZFSet_iff.mp hqpair
          obtain ⟨hx1, hx2⟩ := ZFSet.pair_injective hxpair
          have hx_eq : x = (β, b) := Prod.ext (Subtype.ext hx1.symm) (boolToZF_injective hx2.symm)
          exact hx_eq ▸ hx
      refine ⟨p₀, ?_⟩
      rw [hw, hp₀, hq₀, hq₀_eq, permZF_toZFSet]) <|
    ModelDef.ex <| ModelDef.ex <|
      (ModelDef.of_mem_const 1 ⟨cohenPSet M, hPM⟩).and <|
      (ModelDef.of_mem_const 0 ⟨cohenPSet M, hPM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      (ModelDef.all ((ModelDef.of_mem 0 2).imp <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![2, 0, 3]).and <|
          (mDef_pairMem_const htr ⟨σ.graph, σ.graph_mem⟩ 2 1).and <|
          ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 4]))).and <|
      (ModelDef.all ((ModelDef.of_mem 0 1).imp <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 3]).and <|
          (mDef_pairMem_const htr ⟨σ.graph, σ.graph_mem⟩ 2 1).and <|
          ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 5])))).sep_mem
    htr hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hPM hPM)

private noncomputable def permZFGraph {M : ZFClass.{u}} (σ : Equiv.Perm (OmegaTwoIdx M)) :
    ZFSet.{u} :=
  ((cohenPSet M).prod (cohenPSet M)).sep (fun w ↦
    ∃ p : CohenCond (OmegaTwoIdx M), w = ZFSet.pair p.toZFSet (permZF σ p.toZFSet))

private theorem permZFGraph_isForcingAut {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : Equiv.Perm (OmegaTwoIdx M)) :
    IsForcingAut (cohenPSet M) (cohenLeSet M) (permZFGraph σ) := by
  have hFunc : ZFSet.IsFunc (cohenPSet M) (cohenPSet M) (permZFGraph σ) := by
    refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
    obtain ⟨p, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp ha
    refine ⟨permZF σ p.toZFSet, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
      ⟨ha, (permZF_mem_cohenPSet_iff hM hΩ₂ σ).mpr ha⟩, p, rfl⟩, fun b hb ↦ ?_⟩
    obtain ⟨_, q, hEq⟩ := ZFSet.mem_sep.mp hb
    obtain ⟨hpq, hbq⟩ := ZFSet.pair_injective hEq
    exact hbq.trans (congrArg (permZF σ) hpq.symm)
  have hBij : ZFSet.IsZFBijection (cohenPSet M) (cohenPSet M) (permZFGraph σ) := by
    refine ⟨hFunc, fun a₁ _ a₂ _ b h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨_, p₁, hEq1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, p₂, hEq2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨ha₁, hb₁⟩ := ZFSet.pair_injective hEq1
      obtain ⟨ha₂, hb₂⟩ := ZFSet.pair_injective hEq2
      have hpEq := congrArg (permZF σ.symm) (hb₁.symm.trans hb₂)
      simp only [permZF_symm_left] at hpEq
      exact ha₁.trans (hpEq.trans ha₂.symm)
    · refine ⟨permZF σ.symm b, (permZF_mem_cohenPSet_iff hM hΩ₂ σ.symm).mpr hb, ?_⟩
      obtain ⟨q, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hb
      rw [permZF_toZFSet]
      refine ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨(mem_cohenPSet_iff hM hΩ₂).mpr ⟨CohenCond.permLiftCond σ.symm q, rfl⟩, hb⟩,
        CohenCond.permLiftCond σ.symm q, ?_⟩
      rw [permZF_toZFSet, ← CohenCond.permLiftCond_mul,
        show σ * σ.symm = 1 from Equiv.ext fun α ↦ by simp, CohenCond.permLiftCond_one]
  refine ⟨hBij, fun q hq p hp ↦ ?_⟩
  have hqApp : ZFSet.zfApp (permZFGraph σ) q = permZF σ q := by
    obtain ⟨q₀, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hq
    exact ZFSet.zfApp_eq_of_pair_mem hFunc.isZFPartialFunc
      (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hq, (permZF_mem_cohenPSet_iff hM hΩ₂ σ).mpr hq⟩, q₀, rfl⟩)
  have hpApp : ZFSet.zfApp (permZFGraph σ) p = permZF σ p := by
    obtain ⟨p₀, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hp
    exact ZFSet.zfApp_eq_of_pair_mem hFunc.isZFPartialFunc
      (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hp, (permZF_mem_cohenPSet_iff hM hΩ₂ σ).mpr hp⟩, p₀, rfl⟩)
  rw [hqApp, hpApp]
  exact (permZF_pair_mem_cohenLeSet_iff hM hΩ₂ σ).symm

private theorem forcingAutAction_permZFGraph {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : Equiv.Perm (OmegaTwoIdx M)) (z : ZFSet.{u}) :
    forcingAutAction (cohenPSet M) (permZFGraph σ) z = permZF σ z := by
  classical
  by_cases hz : z ∈ cohenPSet M
  · rw [forcingAutAction_of_mem hz]
    obtain ⟨p, rfl⟩ := (mem_cohenPSet_iff hM hΩ₂).mp hz
    exact ZFSet.zfApp_eq_of_pair_mem (permZFGraph_isForcingAut hM hΩ₂ σ).1.1.isZFPartialFunc
      (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hz, (permZF_mem_cohenPSet_iff hM hΩ₂ σ).mpr hz⟩, p, rfl⟩)
  · rw [forcingAutAction_of_notMem hz]
    have hno : ¬ ∃ p : CohenCond (OmegaTwoIdx M), z = p.toZFSet := fun hp ↦
      hz ((mem_cohenPSet_iff hM hΩ₂).mpr hp)
    simp [permZF, hno]

private theorem forcingAutLiftName_permZFGraph {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : Equiv.Perm (OmegaTwoIdx M)) (x : ZFSet.{u}) :
    forcingAutLiftName (cohenPSet M) (permZFGraph σ) x = permLiftName σ x := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    ext z
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y', p', rfl⟩ := hp
      rw [pair_mem_forcingAutLiftName_iff, pair_mem_permLiftName_iff]
      constructor
      · rintro ⟨y, p, hmem, rfl, rfl⟩
        exact ⟨y, p, hmem, ih y (ZFSet.rank_lt_of_pair_mem hmem),
          forcingAutAction_permZFGraph hM hΩ₂ σ p⟩
      · rintro ⟨y, p, hmem, rfl, rfl⟩
        exact ⟨y, p, hmem, (ih y (ZFSet.rank_lt_of_pair_mem hmem)).symm,
          (forcingAutAction_permZFGraph hM hΩ₂ σ p).symm⟩
    · rw [nonpair_mem_forcingAutLiftName_iff _ _ hp, nonpair_mem_permLiftName_iff _ hp]

/-- Every internal permutation `σ : ModelOmegaTwoPerm M` preserves membership in `M` under the
recursive name lift `permLiftName σ.perm`. -/
theorem permLiftName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : ModelOmegaTwoPerm M)
    {x : ZFSet.{u}} (hxM : x ∈ M) :
    permLiftName σ.perm x ∈ M := by
  rw [← forcingAutLiftName_permZFGraph hM hΩ₂ σ.perm x]
  exact forcingAutLiftName_mem hM (cohenPSet_mem hM hΩ₂) (permZF_graph_mem hM hΩ₂ σ)
    (permZFGraph_isForcingAut hM hΩ₂ σ.perm).1 hxM

theorem forcesSub_permLiftName_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : Equiv.Perm (OmegaTwoIdx M))
    (p : CohenCond (OmegaTwoIdx M)) (τ₁ τ₂ : ZFSet.{u}) :
    ForcesSub (cohenPSet M) (cohenLeSet M) (CohenCond.permLiftCond σ p).toZFSet
      (permLiftName σ τ₁) (permLiftName σ τ₂) ↔
    ForcesSub (cohenPSet M) (cohenLeSet M) p.toZFSet τ₁ τ₂ := by
  rw [← permZF_toZFSet, ← forcingAutAction_permZFGraph hM hΩ₂ σ p.toZFSet,
    ← forcingAutLiftName_permZFGraph hM hΩ₂ σ τ₁,
    ← forcingAutLiftName_permZFGraph hM hΩ₂ σ τ₂]
  exact forcesSub_forcingAutAction_iff (permZFGraph_isForcingAut hM hΩ₂ σ) p.toZFSet τ₁ τ₂

theorem forcesEq_permLiftName_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : Equiv.Perm (OmegaTwoIdx M))
    (p : CohenCond (OmegaTwoIdx M)) (τ₁ τ₂ : ZFSet.{u}) :
    ForcesEq (cohenPSet M) (cohenLeSet M) (CohenCond.permLiftCond σ p).toZFSet
      (permLiftName σ τ₁) (permLiftName σ τ₂) ↔
    ForcesEq (cohenPSet M) (cohenLeSet M) p.toZFSet τ₁ τ₂ := by
  rw [← permZF_toZFSet, ← forcingAutAction_permZFGraph hM hΩ₂ σ p.toZFSet,
    ← forcingAutLiftName_permZFGraph hM hΩ₂ σ τ₁,
    ← forcingAutLiftName_permZFGraph hM hΩ₂ σ τ₂]
  exact forcesEq_forcingAutAction_iff (permZFGraph_isForcingAut hM hΩ₂ σ) p.toZFSet τ₁ τ₂

theorem forcesMem_permLiftName_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : Equiv.Perm (OmegaTwoIdx M))
    (p : CohenCond (OmegaTwoIdx M)) (τ₁ τ₂ : ZFSet.{u}) :
    ForcesMem (cohenPSet M) (cohenLeSet M) (CohenCond.permLiftCond σ p).toZFSet
      (permLiftName σ τ₁) (permLiftName σ τ₂) ↔
    ForcesMem (cohenPSet M) (cohenLeSet M) p.toZFSet τ₁ τ₂ := by
  rw [← permZF_toZFSet, ← forcingAutAction_permZFGraph hM hΩ₂ σ p.toZFSet,
    ← forcingAutLiftName_permZFGraph hM hΩ₂ σ τ₁,
    ← forcingAutLiftName_permZFGraph hM hΩ₂ σ τ₂]
  exact forcesMem_forcingAutAction_iff (permZFGraph_isForcingAut hM hΩ₂ σ) p.toZFSet τ₁ τ₂

/-- **Coordinate Permutation Lemma** (specialization of `pfaForces_forcingAutLiftName_iff`): for any
internal automorphism `σ : ModelOmegaTwoPerm M` of $(\omega_2)^M$,
any condition `p`, and any first-order `Language.set` formula $\varphi$,
$p \Vdash^* \varphi(\dot{x}_1, \dots, \dot{x}_n)$ iff
$\sigma^{\mathbb{P}}(p) \Vdash^* \varphi(\sigma^{\dot{\mathbb{P}}}(\dot{x}_1), \dots,
\sigma^{\dot{\mathbb{P}}}(\dot{x}_n))$. -/
theorem pfaForces_permLiftName_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) (σ : ModelOmegaTwoPerm M)
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n) :
    ∀ (p : CohenCond (OmegaTwoIdx M)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}),
      PfaForces M (cohenPSet M) (cohenLeSet M) (CohenCond.permLiftCond σ.perm p).toZFSet
        φ (fun a ↦ permLiftName σ.perm (v a)) (fun i ↦ permLiftName σ.perm (xs i)) ↔
      PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ v xs := by
  intro p v xs
  rw [← permZF_toZFSet, ← forcingAutAction_permZFGraph hM hΩ₂ σ.perm p.toZFSet]
  simp_rw [← forcingAutLiftName_permZFGraph hM hΩ₂ σ.perm]
  exact pfaForces_forcingAutAction_iff hM (cohenPSet_mem hM hΩ₂) (permZF_graph_mem hM hΩ₂ σ)
    (permZFGraph_isForcingAut hM hΩ₂ σ.perm) φ p.toZFSet v xs

end CohenEmbedding

end Papers.arxiv_2412_11191

end
