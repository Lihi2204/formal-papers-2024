module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Chenavier, Thomas Cluzeau, Adya
   Musson-Leymarie, "Topological closure of formal power series ideals and application to
   topological rewriting theory", arXiv:2402.05511, https://arxiv.org/abs/2402.05511, DOI:
   https://doi.org/10.1016/j.jsc.2024.102416. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# Topological Rewriting Systems, Confluence, and Counterexamples

Formalization of topological and infinitary confluence for topological rewriting systems, the
normal-form uniqueness criterion in $T_1$ spaces under infinitary confluence, and the two
separating counterexamples showing that $\tau$-confluence does not imply infinitary confluence even
in metric or acyclic $T_1$ spaces.

## Main declarations

- `t1Space_iff_iInter_nhds_eq`: neighborhood-intersection characterization of $T_1$ spaces.
- `Relation.TopClosure`, `Relation.topClosure_def`, `Relation.topClosure_iff_mem_closure`,
  `Relation.topClosure_iff_nhds`, `Relation.topClosure_iff_mem_closure_setOf`,
  `Relation.ReflTransGen.topClosure`, `Relation.TopClosure.refl`,
  `Relation.TopClosure.of_tendsto`, `Relation.topClosure_iff_exists_tendsto_nat`: topological
  closure of the reflexive-transitive rewriting relation in `(⊥ : TopologicalSpace A) × τ`.
- `Relation.IsTauConfluent`, `Relation.isTauConfluent_def`, `Relation.isTauConfluent_iff`,
  `Relation.IsInfinitaryConfluent`, `Relation.isInfinitaryConfluent_def`,
  `Relation.isInfinitaryConfluent_iff`, `Relation.IsConfluent.isTauConfluent`,
  `Relation.IsInfinitaryConfluent.isTauConfluent`: $\tau$-confluence, infinitary confluence, and
  implications from confluence and infinitary confluence.
- `Relation.topClosure_isNormalForm_iff_eq`,
  `Relation.eq_of_isNormalForm_of_topClosure_of_t1Space`: normal forms have trivial topological
  closure and are unique as topological limits under infinitary confluence in $T_1$ spaces.
- `TopologicalRewritingExamples.cyclicRel`, `TopologicalRewritingExamples.cyclicRel_symm`,
  `TopologicalRewritingExamples.isConfluent_cyclicRel`,
  `TopologicalRewritingExamples.isTauConfluent_cyclicRel`,
  `TopologicalRewritingExamples.isNormalForm_zero_cyclicRel`,
  `TopologicalRewritingExamples.isNormalForm_two_cyclicRel`,
  `TopologicalRewritingExamples.topClosure_one_zero_cyclicRel`,
  `TopologicalRewritingExamples.topClosure_one_two_cyclicRel`,
  `TopologicalRewritingExamples.not_isInfinitaryConfluent_cyclicRel`: cyclic counterexample on
  `Set.Icc (0 : ℝ) 2`.
- `TopologicalRewritingExamples.enatProdRel`,
  `TopologicalRewritingExamples.no_cycle_enatProdRel`,
  `TopologicalRewritingExamples.reflTransGen_enatProdRel_nat_iff`,
  `TopologicalRewritingExamples.isConfluent_enatProdRel`,
  `TopologicalRewritingExamples.isTauConfluent_enatProdRel`,
  `TopologicalRewritingExamples.isNormalForm_top_zero_enatProdRel`,
  `TopologicalRewritingExamples.isNormalForm_zero_top_enatProdRel`,
  `TopologicalRewritingExamples.topClosure_zero_top_zero_enatProdRel`,
  `TopologicalRewritingExamples.topClosure_zero_zero_top_enatProdRel`,
  `TopologicalRewritingExamples.not_isInfinitaryConfluent_enatProdRel`: acyclic counterexample on
  `ℕ∞ × ℕ∞`.

## Source correspondence

- `source.tex` (Section 4.1, lines 801–845, 863–864):
  `Relation.TopClosure`, `Relation.topClosure_iff_nhds`, `Relation.IsTauConfluent`,
  `Relation.IsInfinitaryConfluent`, `Relation.IsConfluent.isTauConfluent`,
  `Relation.IsInfinitaryConfluent.isTauConfluent`.
- `source.tex` (`\label{rmk:NF}`, lines 846–861):
  `t1Space_iff_iInter_nhds_eq`, `Relation.topClosure_isNormalForm_iff_eq`,
  `Relation.eq_of_isNormalForm_of_topClosure_of_t1Space`.
- `source.tex` (`\label{ex:cyclic}`, lines 872–900):
  `TopologicalRewritingExamples.cyclicRel` and accompanying confluence, normal-form, topological
  limit, and non-infinitary-confluence results.
- `source.tex` (`\label{ex:Nbar}`, lines 902–944):
  `TopologicalRewritingExamples.enatProdRel` and accompanying acyclicity, path characterization,
  confluence, normal-form, topological limit, and non-infinitary-confluence results.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology

/-- A topological space is $T_1$ if and only if for every point `a`, the intersection of all
neighborhoods of `a` equals `{a}`. -/
theorem t1Space_iff_iInter_nhds_eq {A : Type*} [TopologicalSpace A] :
    T1Space A ↔ ∀ a : A, ⋂₀ {U : Set A | U ∈ nhds a} = {a} := by
  refine ⟨fun h a ↦ Set.ext fun b ↦ ?_, fun h ↦ ⟨fun b ↦ ?_⟩⟩
  · simp only [Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hb ↦ by_contra fun hne ↦ ?_, fun hba U hU ↦ hba ▸ mem_of_mem_nhds hU⟩
    have hopen : IsOpen ({b}ᶜ : Set A) := (h.t1 b).isOpen_compl
    exact hb ({b}ᶜ) (hopen.mem_nhds (Ne.symm hne)) rfl
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro a ha
    have hb : b ∉ ⋂₀ {U : Set A | U ∈ nhds a} := by
      rw [h a, Set.mem_singleton_iff]
      exact Ne.symm ha
    simp only [Set.mem_sInter, Set.mem_ofPred_eq, not_forall] at hb
    rcases hb with ⟨U, hUa, hbU⟩
    exact mem_of_superset hUa fun x hx hxb ↦ hbU (hxb ▸ hx)

namespace Relation

section TopologicalRewriting

/-- Topological closure `a ⇝ b` of `Relation.ReflTransGen r` in the product topology on `A × A`
where the first factor carries the discrete topology `⊥` and the second factor carries the given
topology on `A`. -/
def TopClosure {A : Type*} [TopologicalSpace A] (r : A → A → Prop) (a b : A) : Prop :=
  (a, b) ∈ @closure (A × A) (@instTopologicalSpaceProd A A ⊥ inferInstance)
    {p : A × A | ReflTransGen r p.1 p.2}

/-- Definitional expansion of `Relation.TopClosure`. -/
theorem topClosure_def {A : Type*} [TopologicalSpace A] (r : A → A → Prop) (a b : A) :
    TopClosure r a b =
      ((a, b) ∈ @closure (A × A) (@instTopologicalSpaceProd A A ⊥ inferInstance)
        {p : A × A | ReflTransGen r p.1 p.2}) := rfl

/-- Characterization of `Relation.TopClosure` as membership in the product closure on
`(⊥ : TopologicalSpace A) × τ`. -/
theorem topClosure_iff_mem_closure {A : Type*} [TopologicalSpace A] {r : A → A → Prop}
    {a b : A} :
    TopClosure r a b ↔
      (a, b) ∈ @closure (A × A) (@instTopologicalSpaceProd A A ⊥ inferInstance)
        {p : A × A | ReflTransGen r p.1 p.2} :=
  Iff.rfl

/-- Neighborhood characterization of `Relation.TopClosure`: `TopClosure r a b` holds if and only
if every neighborhood of `b` contains an element reachable from `a` via `Relation.ReflTransGen r`.
-/
@[simp, grind =]
theorem topClosure_iff_nhds {A : Type*} [TopologicalSpace A] {r : A → A → Prop} {a b : A} :
    TopClosure r a b ↔ ∀ V ∈ nhds b, ∃ b' ∈ V, ReflTransGen r a b' := by
  rw [topClosure_iff_mem_closure, @mem_closure_iff_nhds (A × A)
    (@instTopologicalSpaceProd A A ⊥ inferInstance)]
  have hdisc : @DiscreteTopology A ⊥ := @DiscreteTopology.mk A ⊥ rfl
  constructor
  · intro h V hV
    have hopen_a : @IsOpen A ⊥ ({a} : Set A) := @isOpen_discrete A ⊥ hdisc {a}
    have ha_nhds : ({a} : Set A) ∈ @nhds A ⊥ a := @IsOpen.mem_nhds A ⊥ a {a} hopen_a rfl
    have hmem :
        {a} ×ˢ V ∈ @nhds (A × A) (@instTopologicalSpaceProd A A ⊥ inferInstance) (a, b) := by
      rw [@nhds_prod_eq A A ⊥ inferInstance a b]
      exact prod_mem_prod ha_nhds hV
    rcases h ({a} ×ˢ V) hmem with ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
    have hxa : x = a := by simpa using hx
    exact ⟨y, hy, hxa ▸ hxy⟩
  · intro h t ht
    rw [@nhds_prod_eq A A ⊥ inferInstance a b] at ht
    rcases mem_prod_iff.mp ht with ⟨U, hU, V, hV, hUV⟩
    have haU : a ∈ U := @mem_of_mem_nhds A ⊥ a U hU
    rcases h V hV with ⟨b', hb'V, hab'⟩
    exact ⟨(a, b'), hUV ⟨haU, hb'V⟩, hab'⟩

/-- Fiber characterization of `Relation.TopClosure`: `TopClosure r a b` holds if and only if `b`
lies in the closure of the set of multi-step reducts of `a`. -/
theorem topClosure_iff_mem_closure_setOf {A : Type*} [TopologicalSpace A] {r : A → A → Prop}
    {a b : A} :
    TopClosure r a b ↔ b ∈ closure {b' | ReflTransGen r a b'} := by
  rw [topClosure_iff_nhds, mem_closure_iff_nhds]
  simp only [Set.inter_nonempty_iff_exists_left, Set.mem_ofPred_eq]

/-- Every multi-step reduction `Relation.ReflTransGen r a b` lies in `Relation.TopClosure r`. -/
theorem ReflTransGen.topClosure {A : Type*} [TopologicalSpace A] {r : A → A → Prop}
    {a b : A} (h : ReflTransGen r a b) : TopClosure r a b :=
  topClosure_iff_nhds.mpr fun _ hV ↦ ⟨b, mem_of_mem_nhds hV, h⟩

/-- Topological closure of a rewriting relation is reflexive. -/
theorem TopClosure.refl {A : Type*} [TopologicalSpace A] {r : A → A → Prop} {a : A} :
    TopClosure r a a :=
  ReflTransGen.refl.topClosure

/-- `Std.Refl` instance for `Relation.TopClosure r`. -/
instance instReflTopClosure {A : Type*} [TopologicalSpace A] (r : A → A → Prop) :
    Std.Refl (TopClosure r) :=
  ⟨fun _ ↦ TopClosure.refl⟩

/-- If a map `f : ι → A` converges to `b` along a nontrivial filter `l` and eventually satisfies
`Relation.ReflTransGen r a (f i)`, then `TopClosure r a b`. -/
theorem TopClosure.of_tendsto {A ι : Type*} [TopologicalSpace A] {r : A → A → Prop}
    {a b : A} {l : Filter ι} [l.NeBot] {f : ι → A}
    (hf : Tendsto f l (nhds b)) (hr : ∀ᶠ i in l, ReflTransGen r a (f i)) :
    TopClosure r a b :=
  topClosure_iff_mem_closure_setOf.mpr (mem_closure_of_tendsto hf hr)

/-- In a first-countable space, `TopClosure r a b` holds if and only if `b` is the limit of a
sequence of `Relation.ReflTransGen r`-reducts of `a`. -/
theorem topClosure_iff_exists_tendsto_nat {A : Type*} [TopologicalSpace A]
    [FirstCountableTopology A] {r : A → A → Prop} {a b : A} :
    TopClosure r a b ↔
      ∃ u : ℕ → A, (∀ n : ℕ, ReflTransGen r a (u n)) ∧ Tendsto u atTop (nhds b) :=
  topClosure_iff_mem_closure_setOf.trans mem_closure_iff_seq_limit

/-- A rewriting relation `r` on a topological space is `τ`-confluent if any two finite reducts
`b, c` of `a` admit a common `Relation.TopClosure r`-reduct `d`. -/
def IsTauConfluent {A : Type*} [TopologicalSpace A] (r : A → A → Prop) : Prop :=
  ∀ a b c, ReflTransGen r a b → ReflTransGen r a c →
    ∃ d, TopClosure r b d ∧ TopClosure r c d

/-- Definitional expansion of `Relation.IsTauConfluent`. -/
theorem isTauConfluent_def {A : Type*} [TopologicalSpace A] (r : A → A → Prop) :
    IsTauConfluent r =
      (∀ a b c, ReflTransGen r a b → ReflTransGen r a c →
        ∃ d, TopClosure r b d ∧ TopClosure r c d) := rfl

/-- Characterization of `Relation.IsTauConfluent`. -/
@[simp, grind =]
theorem isTauConfluent_iff {A : Type*} [TopologicalSpace A] {r : A → A → Prop} :
    IsTauConfluent r ↔
      ∀ a b c, ReflTransGen r a b → ReflTransGen r a c →
        ∃ d, TopClosure r b d ∧ TopClosure r c d := Iff.rfl

/-- A rewriting relation `r` on a topological space is infinitary confluent if any two
`Relation.TopClosure r`-reducts `b, c` of `a` admit a common `Relation.TopClosure r`-reduct `d`.
-/
def IsInfinitaryConfluent {A : Type*} [TopologicalSpace A] (r : A → A → Prop) : Prop :=
  ∀ a b c, TopClosure r a b → TopClosure r a c →
    ∃ d, TopClosure r b d ∧ TopClosure r c d

/-- Definitional expansion of `Relation.IsInfinitaryConfluent`. -/
theorem isInfinitaryConfluent_def {A : Type*} [TopologicalSpace A] (r : A → A → Prop) :
    IsInfinitaryConfluent r =
      (∀ a b c, TopClosure r a b → TopClosure r a c →
        ∃ d, TopClosure r b d ∧ TopClosure r c d) := rfl

/-- Characterization of `Relation.IsInfinitaryConfluent`. -/
@[simp, grind =]
theorem isInfinitaryConfluent_iff {A : Type*} [TopologicalSpace A] {r : A → A → Prop} :
    IsInfinitaryConfluent r ↔
      ∀ a b c, TopClosure r a b → TopClosure r a c →
        ∃ d, TopClosure r b d ∧ TopClosure r c d := Iff.rfl

/-- Every confluent rewriting relation on a topological space is `τ`-confluent. -/
theorem IsConfluent.isTauConfluent {A : Type*} [TopologicalSpace A] {r : A → A → Prop}
    (hr : IsConfluent r) : IsTauConfluent r := by
  intro a b c hab hac
  rcases hr a b c hab hac with ⟨d, hbd, hcd⟩
  exact ⟨d, hbd.topClosure, hcd.topClosure⟩

/-- Every infinitary confluent rewriting relation on a topological space is `τ`-confluent. -/
theorem IsInfinitaryConfluent.isTauConfluent {A : Type*} [TopologicalSpace A] {r : A → A → Prop}
    (hr : IsInfinitaryConfluent r) : IsTauConfluent r :=
  fun a b c hab hac ↦ hr a b c hab.topClosure hac.topClosure

/-- In a $T_1$ space, a normal form `a` has trivial topological closure: `TopClosure r a b` holds
if and only if `a = b`. -/
theorem topClosure_isNormalForm_iff_eq {A : Type*} [TopologicalSpace A] [T1Space A]
    {r : A → A → Prop} {a b : A} (ha : IsNormalForm r a) :
    TopClosure r a b ↔ a = b := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h ▸ TopClosure.refl⟩
  have hmem : a ∈ ⋂₀ {U : Set A | U ∈ nhds b} := by
    rw [Set.mem_sInter]
    intro U hU
    rcases topClosure_iff_nhds.mp hab U hU with ⟨b', hb'U, hab'⟩
    exact eq_of_isNormalForm_of_reflTransGen ha hab' ▸ hb'U
  rw [(t1Space_iff_iInter_nhds_eq.mp inferInstance) b, Set.mem_singleton_iff] at hmem
  exact hmem

/-- In a $T_1$ space, infinitary confluence implies uniqueness of normal forms reached under
`Relation.TopClosure r` from a common ancestor. -/
theorem eq_of_isNormalForm_of_topClosure_of_t1Space {A : Type*} [TopologicalSpace A] [T1Space A]
    {r : A → A → Prop} (hr : IsInfinitaryConfluent r) {a b c : A}
    (hb_nf : IsNormalForm r b) (hc_nf : IsNormalForm r c)
    (hab : TopClosure r a b) (hac : TopClosure r a c) : b = c := by
  rcases hr a b c hab hac with ⟨d, hbd, hcd⟩
  have hbd_eq : b = d := (topClosure_isNormalForm_iff_eq hb_nf).mp hbd
  have hcd_eq : c = d := (topClosure_isNormalForm_iff_eq hc_nf).mp hcd
  exact hbd_eq.trans hcd_eq.symm

end TopologicalRewriting

end Relation

namespace TopologicalRewritingExamples

open Relation

section CyclicExample

/-- Bidirectional dyadic rewriting relation on `Set.Icc (0 : ℝ) 2`: for every `n : ℕ`,
`1 / 2^(n+1) ↔ 1 / 2^n` and `2 - 1 / 2^n ↔ 2 - 1 / 2^(n+1)`. -/
def cyclicRel (x y : Set.Icc (0 : ℝ) 2) : Prop :=
  ∃ n : ℕ,
    ((x.1 = 1 / 2 ^ (n + 1) ∧ y.1 = 1 / 2 ^ n) ∨
     (x.1 = 1 / 2 ^ n ∧ y.1 = 1 / 2 ^ (n + 1))) ∨
    ((x.1 = 2 - 1 / 2 ^ n ∧ y.1 = 2 - 1 / 2 ^ (n + 1)) ∨
     (x.1 = 2 - 1 / 2 ^ (n + 1) ∧ y.1 = 2 - 1 / 2 ^ n))

/-- Definitional expansion of `TopologicalRewritingExamples.cyclicRel`. -/
theorem cyclicRel_def (x y : Set.Icc (0 : ℝ) 2) :
    cyclicRel x y =
      (∃ n : ℕ,
        ((x.1 = 1 / 2 ^ (n + 1) ∧ y.1 = 1 / 2 ^ n) ∨
         (x.1 = 1 / 2 ^ n ∧ y.1 = 1 / 2 ^ (n + 1))) ∨
        ((x.1 = 2 - 1 / 2 ^ n ∧ y.1 = 2 - 1 / 2 ^ (n + 1)) ∨
         (x.1 = 2 - 1 / 2 ^ (n + 1) ∧ y.1 = 2 - 1 / 2 ^ n))) := rfl

/-- Characterization of `TopologicalRewritingExamples.cyclicRel`. -/
@[grind =]
theorem cyclicRel_iff {x y : Set.Icc (0 : ℝ) 2} :
    cyclicRel x y ↔
      ∃ n : ℕ,
        ((x.1 = 1 / 2 ^ (n + 1) ∧ y.1 = 1 / 2 ^ n) ∨
         (x.1 = 1 / 2 ^ n ∧ y.1 = 1 / 2 ^ (n + 1))) ∨
        ((x.1 = 2 - 1 / 2 ^ n ∧ y.1 = 2 - 1 / 2 ^ (n + 1)) ∨
         (x.1 = 2 - 1 / 2 ^ (n + 1) ∧ y.1 = 2 - 1 / 2 ^ n)) := Iff.rfl

/-- `TopologicalRewritingExamples.cyclicRel` is symmetric (`Std.Symm`). -/
theorem cyclicRel_symm : Std.Symm cyclicRel := ⟨by
  intro x y h
  rcases h with ⟨n, (⟨hx, hy⟩ | ⟨hx, hy⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩
  · exact ⟨n, Or.inl (Or.inr ⟨hy, hx⟩)⟩
  · exact ⟨n, Or.inl (Or.inl ⟨hy, hx⟩)⟩
  · exact ⟨n, Or.inr (Or.inr ⟨hy, hx⟩)⟩
  · exact ⟨n, Or.inr (Or.inl ⟨hy, hx⟩)⟩⟩

/-- `Std.Symm` instance for `TopologicalRewritingExamples.cyclicRel`. -/
instance instSymmCyclicRel : Std.Symm cyclicRel := cyclicRel_symm

/-- `TopologicalRewritingExamples.cyclicRel` is confluent, since every finite reduction path can
be reversed. -/
theorem isConfluent_cyclicRel : IsConfluent cyclicRel := by
  intro a b c hab hac
  exact ⟨a, Std.Symm.symm _ _ hab, Std.Symm.symm _ _ hac⟩

/-- `TopologicalRewritingExamples.cyclicRel` is `τ`-confluent. -/
theorem isTauConfluent_cyclicRel : IsTauConfluent cyclicRel :=
  isConfluent_cyclicRel.isTauConfluent

private lemma inv_two_pow_pos (n : ℕ) : (0 : ℝ) < 1 / 2 ^ n := by positivity

private lemma inv_two_pow_le_one (n : ℕ) : (1 : ℝ) / 2 ^ n ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

/-- `0` is a normal form for `TopologicalRewritingExamples.cyclicRel`. -/
theorem isNormalForm_zero_cyclicRel :
    IsNormalForm cyclicRel (⟨0, le_rfl, zero_le_two⟩ : Set.Icc (0 : ℝ) 2) := by
  intro y hy
  rcases hy with ⟨n, (⟨hx, _⟩ | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨hx, _⟩)⟩
  · linarith [inv_two_pow_pos (n + 1)]
  · linarith [inv_two_pow_pos n]
  · linarith [inv_two_pow_le_one n]
  · linarith [inv_two_pow_le_one (n + 1)]

/-- `2` is a normal form for `TopologicalRewritingExamples.cyclicRel`. -/
theorem isNormalForm_two_cyclicRel :
    IsNormalForm cyclicRel (⟨2, zero_le_two, le_rfl⟩ : Set.Icc (0 : ℝ) 2) := by
  intro y hy
  rcases hy with ⟨n, (⟨hx, _⟩ | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨hx, _⟩)⟩
  · linarith [inv_two_pow_le_one (n + 1)]
  · linarith [inv_two_pow_le_one n]
  · linarith [inv_two_pow_pos n]
  · linarith [inv_two_pow_pos (n + 1)]

/-- `0` lies in the topological closure of the `cyclicRel`-reducts of `1`. -/
theorem topClosure_one_zero_cyclicRel :
    TopClosure cyclicRel
      (⟨1, zero_le_one, one_le_two⟩ : Set.Icc (0 : ℝ) 2)
      (⟨0, le_rfl, zero_le_two⟩ : Set.Icc (0 : ℝ) 2) := by
  let u : ℕ → Set.Icc (0 : ℝ) 2 := fun n ↦
    ⟨1 / 2 ^ n, (inv_two_pow_pos n).le, (inv_two_pow_le_one n).trans one_le_two⟩
  have hpath : ∀ n : ℕ, ReflTransGen cyclicRel ⟨1, zero_le_one, one_le_two⟩ (u n) := by
    intro n
    induction n with
    | zero =>
      have hu0 : u 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by simp [u])
      rw [hu0]
    | succ k ih =>
      exact ih.tail ⟨k, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have htend : Tendsto u atTop (nhds (⟨0, le_rfl, zero_le_two⟩ : Set.Icc (0 : ℝ) 2)) := by
    rw [tendsto_subtype_rng]
    have hlim : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [u, one_div_pow] using hlim
  exact TopClosure.of_tendsto htend (.of_forall hpath)

/-- `2` lies in the topological closure of the `cyclicRel`-reducts of `1`. -/
theorem topClosure_one_two_cyclicRel :
    TopClosure cyclicRel
      (⟨1, zero_le_one, one_le_two⟩ : Set.Icc (0 : ℝ) 2)
      (⟨2, zero_le_two, le_rfl⟩ : Set.Icc (0 : ℝ) 2) := by
  let v : ℕ → Set.Icc (0 : ℝ) 2 := fun n ↦
    ⟨2 - 1 / 2 ^ n, by linarith [inv_two_pow_le_one n], by linarith [inv_two_pow_pos n]⟩
  have hpath : ∀ n : ℕ, ReflTransGen cyclicRel ⟨1, zero_le_one, one_le_two⟩ (v n) := by
    intro n
    induction n with
    | zero =>
      have hv0 : v 0 = ⟨1, zero_le_one, one_le_two⟩ := Subtype.ext (by norm_num [v])
      rw [hv0]
    | succ k ih =>
      exact ih.tail ⟨k, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have htend : Tendsto v atTop (nhds (⟨2, zero_le_two, le_rfl⟩ : Set.Icc (0 : ℝ) 2)) := by
    rw [tendsto_subtype_rng]
    have hlim : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsub : Tendsto (fun n : ℕ ↦ (2 : ℝ) - (1 / 2 : ℝ) ^ n) atTop (nhds (2 - 0)) :=
      tendsto_const_nhds.sub hlim
    simpa [v, one_div_pow, sub_zero] using hsub
  exact TopClosure.of_tendsto htend (.of_forall hpath)

/-- `TopologicalRewritingExamples.cyclicRel` is not infinitary confluent, since `0 ≠ 2` are
distinct normal forms reachable from `1` under `Relation.TopClosure cyclicRel` in the $T_1$
space `Set.Icc (0 : ℝ) 2`. -/
theorem not_isInfinitaryConfluent_cyclicRel : ¬ IsInfinitaryConfluent cyclicRel := by
  intro hinf
  have heq := eq_of_isNormalForm_of_topClosure_of_t1Space hinf
    isNormalForm_zero_cyclicRel isNormalForm_two_cyclicRel
    topClosure_one_zero_cyclicRel topClosure_one_two_cyclicRel
  have hval : (0 : ℝ) = 2 := congrArg Subtype.val heq
  norm_num at hval

end CyclicExample

section ENatProdExample

/-- Acyclic grid rewriting relation on `ℕ∞ × ℕ∞`: `(n, m) → (n + 1, m)` and
`(n, m) → (n, m + 1)` for all finite `n, m : ℕ`. -/
def enatProdRel (p q : ℕ∞ × ℕ∞) : Prop :=
  ∃ n m : ℕ, p.1 = n ∧ p.2 = m ∧
    ((q.1 = ↑n + 1 ∧ q.2 = m) ∨ (q.1 = n ∧ q.2 = ↑m + 1))

/-- Definitional expansion of `TopologicalRewritingExamples.enatProdRel`. -/
theorem enatProdRel_def (p q : ℕ∞ × ℕ∞) :
    enatProdRel p q =
      (∃ n m : ℕ, p.1 = n ∧ p.2 = m ∧
        ((q.1 = ↑n + 1 ∧ q.2 = m) ∨ (q.1 = n ∧ q.2 = ↑m + 1))) := rfl

/-- Characterization of `TopologicalRewritingExamples.enatProdRel`. -/
@[simp, grind =]
theorem enatProdRel_iff {p q : ℕ∞ × ℕ∞} :
    enatProdRel p q ↔
      ∃ n m : ℕ, p.1 = n ∧ p.2 = m ∧
        ((q.1 = ↑n + 1 ∧ q.2 = m) ∨ (q.1 = n ∧ q.2 = ↑m + 1)) := Iff.rfl

private lemma transGen_enatProdRel_sum_lt {p q : ℕ∞ × ℕ∞} (h : TransGen enatProdRel p q) :
    ∃ n m n' m' : ℕ, p = (↑n, ↑m) ∧ q = (↑n', ↑m') ∧ n + m < n' + m' := by
  induction h with
  | single hstep =>
    rcases hstep with ⟨n, m, hp1, hp2, ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩⟩
    · refine ⟨n, m, n + 1, m, Prod.ext hp1 hp2, Prod.ext ?_ hq2, by omega⟩
      simpa [Nat.cast_add] using hq1
    · refine ⟨n, m, n, m + 1, Prod.ext hp1 hp2, Prod.ext hq1 ?_, by omega⟩
      simpa [Nat.cast_add] using hq2
  | @tail b c _ hbc ih =>
    rcases ih with ⟨n, m, nb, mb, rfl, rfl, hlt⟩
    rcases hbc with ⟨nb', mb', hb1, hb2, ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩⟩
    · have hnb : nb = nb' := Nat.cast_injective hb1
      have hmb : mb = mb' := Nat.cast_injective hb2
      refine ⟨n, m, nb' + 1, mb', rfl, Prod.ext ?_ hc2, by omega⟩
      simpa [Nat.cast_add] using hc1
    · have hnb : nb = nb' := Nat.cast_injective hb1
      have hmb : mb = mb' := Nat.cast_injective hb2
      refine ⟨n, m, nb', mb' + 1, rfl, Prod.ext hc1 ?_, by omega⟩
      simpa [Nat.cast_add] using hc2

/-- `TopologicalRewritingExamples.enatProdRel` has no nontrivial cycles (`TransGen` loops). -/
theorem no_cycle_enatProdRel : ∀ p : ℕ∞ × ℕ∞, ¬ TransGen enatProdRel p p := by
  intro p hloop
  rcases transGen_enatProdRel_sum_lt hloop with ⟨n, m, n', m', hp1, hp2, hlt⟩
  have hp_eq : ((↑n : ℕ∞), (↑m : ℕ∞)) = (↑n', ↑m') := hp1.symm.trans hp2
  have hn : n = n' := Nat.cast_injective (congrArg Prod.fst hp_eq)
  have hm : m = m' := Nat.cast_injective (congrArg Prod.snd hp_eq)
  omega

private lemma reflTransGen_enatProdRel_add_fst (n m k : ℕ) :
    ReflTransGen enatProdRel (↑n, ↑m) (↑(n + k), ↑m) := by
  induction k with
  | zero => exact ReflTransGen.refl
  | succ k ih =>
    refine ih.tail ⟨n + k, m, rfl, rfl, Or.inl ⟨?_, rfl⟩⟩
    norm_cast

private lemma reflTransGen_enatProdRel_add_snd (n m l : ℕ) :
    ReflTransGen enatProdRel (↑n, ↑m) (↑n, ↑(m + l)) := by
  induction l with
  | zero => exact ReflTransGen.refl
  | succ l ih =>
    refine ih.tail ⟨n, m + l, rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩
    norm_cast

/-- Reachability from finite coordinates `(n, m)` under `ReflTransGen enatProdRel` holds if and
only if the target has finite coordinates `(n', m')` with `n ≤ n'` and `m ≤ m'`. -/
theorem reflTransGen_enatProdRel_nat_iff {n m : ℕ} {q : ℕ∞ × ℕ∞} :
    ReflTransGen enatProdRel (↑n, ↑m) q ↔
      ∃ n' m' : ℕ, q = (↑n', ↑m') ∧ n ≤ n' ∧ m ≤ m' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨n, m, rfl, le_rfl, le_rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨nb, mb, rfl, hnb, hmb⟩
      rcases hbc with ⟨nb', mb', hb1, hb2, ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩⟩
      · have heqn : nb = nb' := Nat.cast_injective hb1
        have heqm : mb = mb' := Nat.cast_injective hb2
        refine ⟨nb' + 1, mb', Prod.ext ?_ hc2, by omega, by omega⟩
        simpa [Nat.cast_add] using hc1
      · have heqn : nb = nb' := Nat.cast_injective hb1
        have heqm : mb = mb' := Nat.cast_injective hb2
        refine ⟨nb', mb' + 1, Prod.ext hc1 ?_, by omega, by omega⟩
        simpa [Nat.cast_add] using hc2
  · rintro ⟨n', m', rfl, hn, hm⟩
    have h1 : ReflTransGen enatProdRel (↑n, ↑m) (↑n', ↑m) := by
      have hfst := reflTransGen_enatProdRel_add_fst n m (n' - n)
      rwa [Nat.add_sub_of_le hn] at hfst
    have h2 : ReflTransGen enatProdRel (↑n', ↑m) (↑n', ↑m') := by
      have hsnd := reflTransGen_enatProdRel_add_snd n' m (m' - m)
      rwa [Nat.add_sub_of_le hm] at hsnd
    exact h1.trans h2

private lemma isNormalForm_enatProdRel_of_fst_eq_top {p : ℕ∞ × ℕ∞} (hp : p.1 = ⊤) :
    IsNormalForm enatProdRel p := by
  intro q hq
  rcases hq with ⟨n, _, hn, _⟩
  exact absurd (hp.symm.trans hn) WithTop.top_ne_coe

private lemma isNormalForm_enatProdRel_of_snd_eq_top {p : ℕ∞ × ℕ∞} (hp : p.2 = ⊤) :
    IsNormalForm enatProdRel p := by
  intro q hq
  rcases hq with ⟨_, m, _, hm, _⟩
  exact absurd (hp.symm.trans hm) WithTop.top_ne_coe

/-- `TopologicalRewritingExamples.enatProdRel` is confluent. -/
theorem isConfluent_enatProdRel : IsConfluent enatProdRel := by
  intro a b c hab hac
  rcases a with ⟨a1, a2⟩
  cases a1 with
  | top =>
    have hnf : IsNormalForm enatProdRel (⊤, a2) :=
      isNormalForm_enatProdRel_of_fst_eq_top rfl
    rw [← eq_of_isNormalForm_of_reflTransGen hnf hab,
      ← eq_of_isNormalForm_of_reflTransGen hnf hac]
    exact ⟨(⊤, a2), .refl, .refl⟩
  | coe n =>
    cases a2 with
    | top =>
      have hnf : IsNormalForm enatProdRel (↑n, ⊤) :=
        isNormalForm_enatProdRel_of_snd_eq_top rfl
      rw [← eq_of_isNormalForm_of_reflTransGen hnf hab,
        ← eq_of_isNormalForm_of_reflTransGen hnf hac]
      exact ⟨(↑n, ⊤), .refl, .refl⟩
    | coe m =>
      rcases reflTransGen_enatProdRel_nat_iff.mp hab with ⟨n₁, m₁, rfl, _, _⟩
      rcases reflTransGen_enatProdRel_nat_iff.mp hac with ⟨n₂, m₂, rfl, _, _⟩
      refine ⟨(↑(max n₁ n₂), ↑(max m₁ m₂)), ?_, ?_⟩
      · exact reflTransGen_enatProdRel_nat_iff.mpr
          ⟨max n₁ n₂, max m₁ m₂, rfl, le_max_left n₁ n₂, le_max_left m₁ m₂⟩
      · exact reflTransGen_enatProdRel_nat_iff.mpr
          ⟨max n₁ n₂, max m₁ m₂, rfl, le_max_right n₁ n₂, le_max_right m₁ m₂⟩

/-- `TopologicalRewritingExamples.enatProdRel` is `τ`-confluent. -/
theorem isTauConfluent_enatProdRel : IsTauConfluent enatProdRel :=
  isConfluent_enatProdRel.isTauConfluent

/-- `(⊤, 0)` is a normal form for `TopologicalRewritingExamples.enatProdRel`. -/
theorem isNormalForm_top_zero_enatProdRel : IsNormalForm enatProdRel ((⊤ : ℕ∞), (0 : ℕ∞)) :=
  isNormalForm_enatProdRel_of_fst_eq_top rfl

/-- `(0, ⊤)` is a normal form for `TopologicalRewritingExamples.enatProdRel`. -/
theorem isNormalForm_zero_top_enatProdRel : IsNormalForm enatProdRel ((0 : ℕ∞), (⊤ : ℕ∞)) :=
  isNormalForm_enatProdRel_of_snd_eq_top rfl

/-- `(⊤, 0)` lies in the topological closure of the `enatProdRel`-reducts of `(0, 0)`. -/
theorem topClosure_zero_top_zero_enatProdRel :
    TopClosure enatProdRel ((0 : ℕ∞), (0 : ℕ∞)) ((⊤ : ℕ∞), (0 : ℕ∞)) := by
  let f : ℕ → ℕ∞ × ℕ∞ := fun n ↦ (↑n, 0)
  have hpath : ∀ n : ℕ, ReflTransGen enatProdRel ((0 : ℕ∞), (0 : ℕ∞)) (f n) := by
    intro n
    exact reflTransGen_enatProdRel_nat_iff.mpr ⟨n, 0, rfl, Nat.zero_le n, le_rfl⟩
  have htend : Tendsto f atTop (nhds ((⊤ : ℕ∞), (0 : ℕ∞))) := by
    rw [nhds_prod_eq]
    exact ENat.tendsto_natCast_nhds_top.prodMk tendsto_const_nhds
  exact TopClosure.of_tendsto htend (.of_forall hpath)

/-- `(0, ⊤)` lies in the topological closure of the `enatProdRel`-reducts of `(0, 0)`. -/
theorem topClosure_zero_zero_top_enatProdRel :
    TopClosure enatProdRel ((0 : ℕ∞), (0 : ℕ∞)) ((0 : ℕ∞), (⊤ : ℕ∞)) := by
  let f : ℕ → ℕ∞ × ℕ∞ := fun m ↦ (0, ↑m)
  have hpath : ∀ m : ℕ, ReflTransGen enatProdRel ((0 : ℕ∞), (0 : ℕ∞)) (f m) := by
    intro m
    exact reflTransGen_enatProdRel_nat_iff.mpr ⟨0, m, rfl, le_rfl, Nat.zero_le m⟩
  have htend : Tendsto f atTop (nhds ((0 : ℕ∞), (⊤ : ℕ∞))) := by
    rw [nhds_prod_eq]
    exact tendsto_const_nhds.prodMk ENat.tendsto_natCast_nhds_top
  exact TopClosure.of_tendsto htend (.of_forall hpath)

/-- `TopologicalRewritingExamples.enatProdRel` is not infinitary confluent, since `(⊤, 0)` and
`(0, ⊤)` are distinct normal forms reachable from `(0, 0)` under `Relation.TopClosure enatProdRel`
in the $T_1$ space `ℕ∞ × ℕ∞`. -/
theorem not_isInfinitaryConfluent_enatProdRel : ¬ IsInfinitaryConfluent enatProdRel := by
  intro hinf
  have heq := eq_of_isNormalForm_of_topClosure_of_t1Space hinf
    isNormalForm_top_zero_enatProdRel isNormalForm_zero_top_enatProdRel
    topClosure_zero_top_zero_enatProdRel topClosure_zero_zero_top_enatProdRel
  have hfst : (⊤ : ℕ∞) = 0 := congrArg Prod.fst heq
  exact absurd hfst ENat.top_ne_zero

end ENatProdExample

end TopologicalRewritingExamples
