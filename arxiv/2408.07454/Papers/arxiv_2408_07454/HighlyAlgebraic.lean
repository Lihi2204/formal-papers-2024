module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Conley, Colin Jahel, Aristotelis
   Panagiotopoulos, "QUASI-INVARIANT MEASURES CONCENTRATING ON COUNTABLE STRUCTURES",
   arXiv:2408.07454, https://arxiv.org/abs/2408.07454, DOI:
   https://doi.org/10.1017/jsl.2025.10133. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07454.Defs

import Mathlib.Tactic.TFAE

/-!
# Combinatorial Characterizations and Dichotomy for Highly Algebraic Structures

This module formalizes Subsection 3.1 of Clinton Conley, Colin Jahel, and Aristotelis
Panagiotopoulos, *Quasi-invariant measures concentrating on countable structures*,
`arXiv:2408.07454` (published in *Journal of Symbolic Logic*, DOI `10.1017/jsl.2025.10133`), under
standard Lean axioms:

1. **Neumann's separation lemma (`neumann_disjoint_smul`)**: any group acting with infinite orbits
   separates pairs of finite subsets.
2. **Stabilizer separation outside $\mathrm{acl}(\emptyset)$
   (`exists_aut_fixing_acl_empty_disjoint`)**: when $\mathrm{acl}(\emptyset, M)$ is finite,
   automorphisms fixing it pointwise move finite configurations disjointly from any finite
   avoidance set together with $\mathrm{acl}(\emptyset, M)$.
3. **Equivalent formulations of high algebraicity (`isHighlyAlgebraic_tfae`)**: equivalence of
   `IsHighlyAlgebraic L M` with disjoint-tuple witnesses in `autAcl L (Set.range a ∪ Set.range c)`
   and in `tupleAutAcl L a`.
4. **Algebraic-closure dichotomy (`isHighlyAlgebraic_dichotomy`)**: either two disjoint elements
   outside `Set.range c` are mutually algebraic, or some tuple `a` with `b ∈ tupleAutAcl L a`
   admits an infinite sequence of pairwise disjoint copies `aSeq i` realizing
   `SameQFType L (Fin.snoc (aSeq i) b) (Fin.snoc a b)`.

## Main declarations

- `Papers.arxiv_2408_07454.neumann_disjoint_smul`,
  `Papers.arxiv_2408_07454.neumann_disjoint_smul_finset`
- `Papers.arxiv_2408_07454.exists_aut_fixing_acl_empty_disjoint`
- `Papers.arxiv_2408_07454.isHighlyAlgebraic_tfae`,
  `Papers.arxiv_2408_07454.isHighlyAlgebraic_iff_exists_autAcl_union`,
  `Papers.arxiv_2408_07454.isHighlyAlgebraic_iff_exists_tupleAutAcl`,
  `Papers.arxiv_2408_07454.isHighlyAlgebraic_iff_exists_tupleAutAcl_append`
- `Papers.arxiv_2408_07454.isHighlyAlgebraic_dichotomy`,
  `Papers.arxiv_2408_07454.isHighlyAlgebraic_dichotomy_singleton`

## Source correspondence

- `main.tex` (`arXiv:2408.07454`):
  - Lemma 5', `\label{Thm:Neu}` (`main.tex:203-204`): `neumann_disjoint_smul`,
    `neumann_disjoint_smul_finset`
  - Claim inside Lemma 6 (`main.tex:219-226`): `exists_aut_fixing_acl_empty_disjoint`
  - Lemma 6, `\label{L:aris1.3}` (`main.tex:207-234`): `isHighlyAlgebraic_tfae`,
    `isHighlyAlgebraic_iff_exists_autAcl_union`, `isHighlyAlgebraic_iff_exists_tupleAutAcl`,
    `isHighlyAlgebraic_iff_exists_tupleAutAcl_append`
  - Lemma 7, `\label{L:aris1.5}` (`main.tex:238-251`): `isHighlyAlgebraic_dichotomy`,
    `isHighlyAlgebraic_dichotomy_singleton`

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2408_07454

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language Set
open scoped Pointwise PaperLib.FirstOrder.Language.AutGroup

/-! ### Neumann's Separation Lemma -/

section NeumannSeparation

/-- **Neumann's lemma**: if a group `H` acts on a set `Ω` with every orbit
infinite, then any two finite subsets `Γ, Δ ⊆ Ω` can be separated by an element `h : H`.
(Holds without requiring countability of `Ω`.) -/
theorem neumann_disjoint_smul {H Ω : Type*} [Group H] [MulAction H Ω]
    (hinf : ∀ x : Ω, (MulAction.orbit H x).Infinite) {Γ Δ : Set Ω}
    (hΓ : Γ.Finite) (hΔ : Δ.Finite) : ∃ h : H, Disjoint (h • Γ) Δ :=
  PaperLib.MulAction.exists_disjoint_smul_of_forall_infinite_orbit hinf hΓ hΔ

/-- `Finset` form of Neumann's separation lemma. -/
theorem neumann_disjoint_smul_finset {H Ω : Type*} [Group H] [MulAction H Ω] [DecidableEq Ω]
    (hinf : ∀ x : Ω, (MulAction.orbit H x).Infinite) (Γ Δ : Finset Ω) :
    ∃ h : H, Disjoint (h • Γ) Δ :=
  PaperLib.MulAction.exists_disjoint_smul_finset_of_forall_infinite_orbit hinf Γ Δ

end NeumannSeparation

/-! ### Tuple Helpers and Stabilizer Separation -/

section Helpers

private lemma exists_tuple_of_finite {M : Type w} {s : Set M} (hs : s.Finite) :
    ∃ (k : ℕ) (e : Fin k → M), Set.range e = s := by
  classical
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun i ↦ (e i : M), ?_⟩
  ext x
  simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

private lemma range_fin_append {M : Type w} {m n : ℕ} (a : Fin m → M) (b : Fin n → M) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext x
  simp only [Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j ↦ Or.inl ⟨j, by simp⟩) (fun k ↦ Or.inr ⟨k, by simp⟩) i
  · rintro (⟨j, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨Fin.castAdd n j, by simp⟩
    · exact ⟨Fin.natAdd m k, by simp⟩

private lemma range_singleton_fin {M : Type w} (x : M) :
    Set.range (![x] : Fin 1 → M) = {x} := by
  ext y
  simp

private lemma image_eq_self_of_mem_autFixingSubgroup {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {A : Set M} {g : M ≃[L] M} (hg : g ∈ autFixingSubgroup L A) :
    g '' A = A := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, hx, mem_autFixingSubgroup_iff.mp hg x hx⟩⟩
  rintro ⟨a, ha, rfl⟩
  have hfix : g a = a := mem_autFixingSubgroup_iff.mp hg a ha
  rwa [hfix]

end Helpers

section CharacterizationHelpers

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- **Claim inside Lemma 6**: when `e : Fin k → M` enumerates `autAcl L (∅ : Set M)`, any finite
configuration `a`, `b`, `c` disjoint from `Set.range e` can be moved by an automorphism fixing
`Set.range e` pointwise so that its image is disjoint from `Set.range c ∪ Set.range e`. -/
theorem exists_aut_fixing_acl_empty_disjoint
    {k n m : ℕ} {e : Fin k → M} (he : Set.range e = autAcl L (∅ : Set M))
    {a : Fin n → M} {b : M} {c : Fin m → M}
    (ha : Disjoint (Set.range a) (Set.range e))
    (hb : b ∉ Set.range e)
    (hc : Disjoint (Set.range c) (Set.range e)) :
    ∃ g ∈ autFixingSubgroup L (Set.range e),
      Disjoint (g '' (Set.range a ∪ {b} ∪ Set.range c)) (Set.range c ∪ Set.range e) := by
  have hemp : (autAcl L (∅ : Set M)).Finite := he ▸ Set.finite_range e
  let Γ : Set M := Set.range a ∪ {b} ∪ Set.range c
  let Δ : Set M := Set.range c ∪ Set.range e
  have hΓ : Γ.Finite :=
    ((Set.finite_range a).union (Set.finite_singleton b)).union (Set.finite_range c)
  have hΔ : Δ.Finite := (Set.finite_range c).union (Set.finite_range e)
  have hΓE : Disjoint Γ (autAcl L (∅ : Set M)) := by
    rw [← he]
    exact (ha.union_left (Set.disjoint_singleton_left.mpr hb)).union_left hc
  obtain ⟨g, hgfix, hdisj⟩ := exists_disjoint_image_of_disjoint_autAcl_empty hemp hΓ hΔ hΓE
  exact ⟨g, he.symm ▸ hgfix, hdisj⟩

private lemma isHighlyAlgebraic_imp_autAcl_union (h : IsHighlyAlgebraic L M) :
    ∀ {m : ℕ} (c : Fin m → M),
      ∃ (n : ℕ) (a : Fin n → M) (b : M),
        Disjoint (Set.range a) ({b} : Set M) ∧
        Disjoint (Set.range a) (Set.range c) ∧
        Disjoint ({b} : Set M) (Set.range c) ∧
        b ∈ autAcl L (Set.range a ∪ Set.range c) := by
  intro m c
  obtain ⟨n₀, a₀, hnot⟩ := (isHighlyAlgebraic_iff.mp h) (Set.range c) (Set.finite_range c)
  obtain ⟨b, hb_acl, hb_not⟩ := Set.not_subset.mp hnot
  rw [Set.mem_union] at hb_not
  push Not at hb_not
  obtain ⟨n, a, ha⟩ := exists_tuple_of_finite ((Set.finite_range a₀).sdiff :
    (Set.range a₀ \ Set.range c).Finite)
  refine ⟨n, a, b, ?_, ?_, ?_, ?_⟩
  · rw [ha]
    exact Set.disjoint_singleton_right.mpr fun hmem ↦ hb_not.2 hmem.1
  · rw [ha]
    exact disjoint_sdiff_self_left
  · exact Set.disjoint_singleton_left.mpr hb_not.1
  · have hsub : Set.range a₀ ⊆ Set.range a ∪ Set.range c := by
      rw [ha, Set.sdiff_union_self]
      exact Set.subset_union_left
    exact autAcl_mono hsub hb_acl

private lemma autAcl_union_imp_isHighlyAlgebraic
    (h : ∀ {m : ℕ} (c : Fin m → M),
      ∃ (n : ℕ) (a : Fin n → M) (b : M),
        Disjoint (Set.range a) ({b} : Set M) ∧
        Disjoint (Set.range a) (Set.range c) ∧
        Disjoint ({b} : Set M) (Set.range c) ∧
        b ∈ autAcl L (Set.range a ∪ Set.range c)) :
    IsHighlyAlgebraic L M := by
  rw [isHighlyAlgebraic_iff]
  intro F hF
  obtain ⟨m, c, rfl⟩ := exists_tuple_of_finite hF
  obtain ⟨n, a, b, hab, -, hbc, hb_acl⟩ := h c
  refine ⟨n + m, Fin.append a c, fun hsub ↦ ?_⟩
  have hbt : b ∈ tupleAutAcl L (Fin.append a c) := by
    rw [tupleAutAcl_def, range_fin_append]
    exact hb_acl
  rcases hsub hbt with hbF | hba
  · exact Set.disjoint_singleton_left.mp hbc hbF
  · rw [range_fin_append, Set.mem_union] at hba
    rcases hba with hba | hbc'
    · exact Set.disjoint_singleton_right.mp hab hba
    · exact Set.disjoint_singleton_left.mp hbc hbc'

private lemma autAcl_union_imp_tupleAutAcl
    (h : ∀ {m : ℕ} (c : Fin m → M),
      ∃ (n : ℕ) (a : Fin n → M) (b : M),
        Disjoint (Set.range a) ({b} : Set M) ∧
        Disjoint (Set.range a) (Set.range c) ∧
        Disjoint ({b} : Set M) (Set.range c) ∧
        b ∈ autAcl L (Set.range a ∪ Set.range c)) :
    ∀ {m : ℕ} (c : Fin m → M),
      ∃ (n : ℕ) (a : Fin n → M) (b : M),
        Disjoint (Set.range a) ({b} : Set M) ∧
        Disjoint (Set.range a) (Set.range c) ∧
        Disjoint ({b} : Set M) (Set.range c) ∧
        b ∈ tupleAutAcl L a := by
  intro m c
  by_cases hemp : (autAcl L (∅ : Set M)).Finite
  · obtain ⟨k, e, he⟩ := exists_tuple_of_finite hemp
    obtain ⟨m', c', hc'⟩ := exists_tuple_of_finite ((Set.finite_range c).sdiff :
      (Set.range c \ Set.range e).Finite)
    obtain ⟨n, a, b, hab, hac'e, hbc'e, hb_acl⟩ := h (Fin.append c' e)
    rw [range_fin_append] at hac'e hbc'e hb_acl
    have hae : Disjoint (Set.range a) (Set.range e) :=
      hac'e.mono_right Set.subset_union_right
    have hbe : b ∉ Set.range e :=
      (Set.disjoint_singleton_left.mp (hbc'e.mono_right Set.subset_union_right))
    have hc'e : Disjoint (Set.range c') (Set.range e) := hc' ▸ disjoint_sdiff_self_left
    obtain ⟨g, hgfix, hdisj⟩ := exists_aut_fixing_acl_empty_disjoint he hae hbe hc'e
    have hc_sub : Set.range c ⊆ Set.range c' ∪ Set.range e := by
      rw [hc', Set.sdiff_union_self]
      exact Set.subset_union_left
    refine ⟨n + m', g ∘ Fin.append a c', g b, ?_, ?_, ?_, ?_⟩
    · rw [Set.range_comp, range_fin_append]
      refine Set.disjoint_singleton_right.mpr ?_
      rintro ⟨x, hx, hgx⟩
      have hxb := g.injective hgx
      rcases hx with hxa | hxc'
      · exact Set.disjoint_singleton_right.mp hab (hxb ▸ hxa)
      · exact (Set.disjoint_singleton_left.mp
          (hbc'e.mono_right Set.subset_union_left)) (hxb ▸ hxc')
    · rw [Set.range_comp, range_fin_append]
      refine hdisj.mono ?_ hc_sub
      exact Set.image_mono (Set.union_subset
        (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right)
    · refine hdisj.mono ?_ hc_sub
      rintro y rfl
      exact ⟨b, Or.inl (Or.inr rfl), rfl⟩
    · rw [tupleAutAcl_def, Set.range_comp, range_fin_append]
      have h1 : g b ∈ autAcl L (g '' (Set.range a ∪ (Set.range c' ∪ Set.range e))) :=
        (PaperLib.FirstOrder.Language.Equiv.mem_autAcl_iff g).mpr hb_acl
      have h2 : g '' (Set.range a ∪ (Set.range c' ∪ Set.range e)) =
          g '' (Set.range a ∪ Set.range c') ∪ Set.range e := by
        rw [← Set.union_assoc, Set.image_union,
          image_eq_self_of_mem_autFixingSubgroup hgfix]
      rw [h2, he, autAcl_union_autAcl_empty hemp] at h1
      exact h1
  · have hinf : (autAcl L (∅ : Set M)).Infinite := hemp
    obtain ⟨b, hb_acl, hb_not⟩ := (hinf.sdiff (Set.finite_range c)).nonempty
    refine ⟨0, Fin.elim0, b, by simp, by simp, Set.disjoint_singleton_left.mpr hb_not, ?_⟩
    simpa [tupleAutAcl_def] using hb_acl

private lemma tupleAutAcl_imp_autAcl_union
    (h : ∀ {m : ℕ} (c : Fin m → M),
      ∃ (n : ℕ) (a : Fin n → M) (b : M),
        Disjoint (Set.range a) ({b} : Set M) ∧
        Disjoint (Set.range a) (Set.range c) ∧
        Disjoint ({b} : Set M) (Set.range c) ∧
        b ∈ tupleAutAcl L a) :
    ∀ {m : ℕ} (c : Fin m → M),
      ∃ (n : ℕ) (a : Fin n → M) (b : M),
        Disjoint (Set.range a) ({b} : Set M) ∧
        Disjoint (Set.range a) (Set.range c) ∧
        Disjoint ({b} : Set M) (Set.range c) ∧
        b ∈ autAcl L (Set.range a ∪ Set.range c) := by
  intro m c
  obtain ⟨n, a, b, hab, hac, hbc, hba⟩ := h c
  exact ⟨n, a, b, hab, hac, hbc, autAcl_mono Set.subset_union_left hba⟩

end CharacterizationHelpers

/-- **Equivalent characterizations of high algebraicity**:
for any `L`-structure `M`, the following are equivalent:
1. `IsHighlyAlgebraic L M`;
2. for every finite tuple `c`, there exist `a` and `b` with pairwise disjoint ranges such that
   `b ∈ autAcl L (Set.range a ∪ Set.range c)`;
3. for every finite tuple `c`, there exist `a` and `b` with pairwise disjoint ranges such that
   `b ∈ tupleAutAcl L a`. -/
theorem isHighlyAlgebraic_tfae (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    List.TFAE
      [IsHighlyAlgebraic L M,
        ∀ {m : ℕ} (c : Fin m → M),
          ∃ (n : ℕ) (a : Fin n → M) (b : M),
            Disjoint (Set.range a) ({b} : Set M) ∧
            Disjoint (Set.range a) (Set.range c) ∧
            Disjoint ({b} : Set M) (Set.range c) ∧
            b ∈ autAcl L (Set.range a ∪ Set.range c),
        ∀ {m : ℕ} (c : Fin m → M),
          ∃ (n : ℕ) (a : Fin n → M) (b : M),
            Disjoint (Set.range a) ({b} : Set M) ∧
            Disjoint (Set.range a) (Set.range c) ∧
            Disjoint ({b} : Set M) (Set.range c) ∧
            b ∈ tupleAutAcl L a] := by
  tfae_have 1 → 2 := isHighlyAlgebraic_imp_autAcl_union
  tfae_have 2 → 1 := autAcl_union_imp_isHighlyAlgebraic
  tfae_have 2 → 3 := autAcl_union_imp_tupleAutAcl
  tfae_have 3 → 2 := tupleAutAcl_imp_autAcl_union
  tfae_finish

section Characterization

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Pairwise equivalence between (1) and (2) of Lemma 6. -/
theorem isHighlyAlgebraic_iff_exists_autAcl_union :
    IsHighlyAlgebraic L M ↔
      ∀ {m : ℕ} (c : Fin m → M),
        ∃ (n : ℕ) (a : Fin n → M) (b : M),
          Disjoint (Set.range a) ({b} : Set M) ∧
          Disjoint (Set.range a) (Set.range c) ∧
          Disjoint ({b} : Set M) (Set.range c) ∧
          b ∈ autAcl L (Set.range a ∪ Set.range c) :=
  (isHighlyAlgebraic_tfae L M).out 1 2

/-- Pairwise equivalence between (1) and (3) of Lemma 6. -/
theorem isHighlyAlgebraic_iff_exists_tupleAutAcl :
    IsHighlyAlgebraic L M ↔
      ∀ {m : ℕ} (c : Fin m → M),
        ∃ (n : ℕ) (a : Fin n → M) (b : M),
          Disjoint (Set.range a) ({b} : Set M) ∧
          Disjoint (Set.range a) (Set.range c) ∧
          Disjoint ({b} : Set M) (Set.range c) ∧
          b ∈ tupleAutAcl L a :=
  (isHighlyAlgebraic_tfae L M).out 1 3

/-- Tuple-concatenation variant of Lemma 6(2) using `Fin.append a c`. -/
theorem isHighlyAlgebraic_iff_exists_tupleAutAcl_append :
    IsHighlyAlgebraic L M ↔
      ∀ {m : ℕ} (c : Fin m → M),
        ∃ (n : ℕ) (a : Fin n → M) (b : M),
          Disjoint (Set.range a) ({b} : Set M) ∧
          Disjoint (Set.range a) (Set.range c) ∧
          Disjoint ({b} : Set M) (Set.range c) ∧
          b ∈ tupleAutAcl L (Fin.append a c) := by
  simp only [tupleAutAcl_def, range_fin_append]
  exact isHighlyAlgebraic_iff_exists_autAcl_union

end Characterization

/-! ### Dichotomy for Highly Algebraic Structures -/

section Dichotomy

private lemma exists_sameQFType_snoc_disjoint {L : Language.{u, v}} {N : Type w}
    [L.Structure N] {n : ℕ} (a : Fin n → N) (b : N)
    (hnot : ∀ i : Fin n, a i ∉ autAcl L ({b} : Set N))
    {Δ : Set N} (hΔ : Δ.Finite) :
    ∃ a' : Fin n → N,
      Disjoint (Set.range a') Δ ∧ SameQFType L (Fin.snoc a' b) (Fin.snoc a b) := by
  let E : Set N := autAcl L ({b} : Set N)
  let H := autFixingSubgroup L ({b} : Set N)
  let Ω := {x : N // x ∉ E}
  let _ : SMul H Ω :=
    { smul := fun g x ↦
        ⟨g.1 x.1, fun hgx ↦ x.2 ((mem_autAcl_of_mem_autFixingSubgroup g.2).mp hgx)⟩ }
  let act : MulAction H Ω :=
    { one_smul := fun _ ↦ Subtype.ext rfl
      mul_smul := fun _ _ _ ↦ Subtype.ext rfl }
  have hinf : ∀ x : Ω, (MulAction.orbit H x).Infinite := by
    intro x hfin
    have himg : Subtype.val '' MulAction.orbit H x = autOrbit L ({b} : Set N) x.1 := by
      ext y
      exact ⟨by rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g.1, g.2, rfl⟩,
        by rintro ⟨g, hg, rfl⟩; exact ⟨(⟨g, hg⟩ : H) • x, ⟨(⟨g, hg⟩ : H), rfl⟩, rfl⟩⟩
    have hE : x.1 ∈ E := by
      rw [mem_autAcl_iff, ← himg]
      exact hfin.image Subtype.val
    exact x.2 hE
  let ΓΩ : Set Ω := (Subtype.val : Ω → N) ⁻¹' Set.range a
  let ΔΩ : Set Ω := (Subtype.val : Ω → N) ⁻¹' Δ
  have hΓΩ : ΓΩ.Finite := (Set.finite_range a).preimage Subtype.val_injective.injOn
  have hΔΩ : ΔΩ.Finite := hΔ.preimage Subtype.val_injective.injOn
  obtain ⟨h, hdisj⟩ := neumann_disjoint_smul hinf hΓΩ hΔΩ
  refine ⟨(h.1 : N → N) ∘ a, Set.disjoint_left.mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ hyΔ
    let xi : Ω := ⟨a i, hnot i⟩
    have h1 : h • xi ∈ h • ΓΩ := Set.mem_smul_set.mpr ⟨xi, ⟨i, rfl⟩, rfl⟩
    have h2 : h • xi ∈ ΔΩ := hyΔ
    exact Set.disjoint_left.mp hdisj h1 h2
  · have hfixb : h.1 b = b :=
      mem_autFixingSubgroup_iff.mp h.2 b (Set.mem_singleton b)
    have hcomp : (h.1 : N → N) ∘ Fin.snoc a b = Fin.snoc ((h.1 : N → N) ∘ a) b := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hfixb]
      · simp
    rw [← hcomp]
    exact PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self h.1 (Fin.snoc a b)

private lemma exists_pairwise_disjoint_sameQFType_seq {L : Language.{u, v}} {N : Type w}
    [L.Structure N] {n : ℕ} (a : Fin n → N) (b : N)
    (hnot : ∀ i : Fin n, a i ∉ autAcl L ({b} : Set N)) :
    ∃ aSeq : ℕ → (Fin n → N),
      Pairwise (fun i j ↦ Disjoint (Set.range (aSeq i)) (Set.range (aSeq j))) ∧
      ∀ i : ℕ, SameQFType L (Fin.snoc (aSeq i) b) (Fin.snoc a b) := by
  classical
  let next (k : ℕ) (prev : (i : ℕ) → i < k → Fin n → N) :
      {a' : Fin n → N //
        Disjoint (Set.range a') (⋃ (i : Fin k), Set.range (prev i.1 i.2)) ∧
        SameQFType L (Fin.snoc a' b) (Fin.snoc a b)} :=
    Classical.indefiniteDescription _
      (exists_sameQFType_snoc_disjoint a b hnot (Set.finite_iUnion fun _ ↦ Set.finite_range _))
  let aSeq : ℕ → Fin n → N := Nat.lt_wfRel.wf.fix fun k prev ↦ (next k prev).1
  have haSeq_spec (k : ℕ) :
      Disjoint (Set.range (aSeq k)) (⋃ (i : Fin k), Set.range (aSeq i.1)) ∧
      SameQFType L (Fin.snoc (aSeq k) b) (Fin.snoc a b) := by
    have hfix : aSeq k = (next k fun i _ ↦ aSeq i).1 :=
      WellFounded.fix_eq Nat.lt_wfRel.wf (fun k prev ↦ (next k prev).1) k
    rw [hfix]
    exact (next k fun i _ ↦ aSeq i).2
  refine ⟨aSeq, fun i j hij ↦ ?_, fun k ↦ (haSeq_spec k).2⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ((haSeq_spec j).1.mono_right
      (Set.subset_iUnion (fun p : Fin j ↦ Set.range (aSeq p.1)) ⟨i, hlt⟩)).symm
  · exact (haSeq_spec i).1.mono_right
      (Set.subset_iUnion (fun p : Fin i ↦ Set.range (aSeq p.1)) ⟨j, hgt⟩)

/-- **Dichotomy for highly algebraic structures**: if `N` is highly
algebraic, then for every finite tuple `c : Fin m → N`, either:
1. there exist distinct `a, b ∉ Set.range c` with `b ∈ autAcl L {a}` and `a ∈ autAcl L {b}`; or
2. there exist `a : Fin n → N` and `b : N` with `Set.range a`, `{b}`, `Set.range c` pairwise
   disjoint and `b ∈ tupleAutAcl L a`, together with a pairwise disjoint sequence
   `aSeq : ℕ → Fin n → N` satisfying `SameQFType L (Fin.snoc (aSeq i) b) (Fin.snoc a b)` for all
   `i : ℕ`. -/
theorem isHighlyAlgebraic_dichotomy {L : Language.{u, v}} {N : Type w} [L.Structure N]
    (hN : IsHighlyAlgebraic L N) {m : ℕ} (c : Fin m → N) :
    (∃ a b : N, a ≠ b ∧ a ∉ Set.range c ∧ b ∉ Set.range c ∧
      b ∈ autAcl L ({a} : Set N) ∧ a ∈ autAcl L ({b} : Set N)) ∨
    (∃ (n : ℕ) (a : Fin n → N) (b : N),
      Disjoint (Set.range a) ({b} : Set N) ∧
      Disjoint (Set.range a) (Set.range c) ∧
      b ∉ Set.range c ∧
      b ∈ tupleAutAcl L a ∧
      ∃ aSeq : ℕ → (Fin n → N),
        Pairwise (fun i j ↦ Disjoint (Set.range (aSeq i)) (Set.range (aSeq j))) ∧
        ∀ i : ℕ, SameQFType L (Fin.snoc (aSeq i) b) (Fin.snoc a b)) := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (a : Fin k → N) (b : N),
      Disjoint (Set.range a) ({b} : Set N) ∧
      Disjoint (Set.range a) (Set.range c) ∧
      Disjoint ({b} : Set N) (Set.range c) ∧
      b ∈ tupleAutAcl L a
  have hex : ∃ k, P k := isHighlyAlgebraic_iff_exists_tupleAutAcl.mp hN c
  let n : ℕ := Nat.find hex
  obtain ⟨a, b, hab, hac, hbc, hba⟩ := Nat.find_spec hex
  have hmin : ∀ k < n, ¬ P k := fun k hk ↦ Nat.find_min hex hk
  have hb_not : b ∉ Set.range c := Set.disjoint_singleton_left.mp hbc
  by_cases hn0 : n = 0
  · refine Or.inr ⟨n, a, b, hab, hac, hb_not, hba, fun _ ↦ a, fun _ _ _ ↦ ?_,
      fun _ ↦ SameQFType.refl _⟩
    have hrange : Set.range a = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ ↦ absurd i.2 (by omega)
    simp [hrange]
  · by_cases hex_acl : ∃ i : Fin n, a i ∈ autAcl L ({b} : Set N)
    · obtain ⟨i, hi_acl⟩ := hex_acl
      have hP1 : P 1 := by
        refine ⟨![b], a i, ?_, ?_, ?_, ?_⟩
        · rw [range_singleton_fin]
          exact Set.disjoint_singleton.mpr fun hEq ↦
            Set.disjoint_singleton_right.mp hab (hEq ▸ ⟨i, rfl⟩)
        · rwa [range_singleton_fin]
        · exact Set.disjoint_singleton_left.mpr fun hmem ↦
            Set.disjoint_left.mp hac ⟨i, rfl⟩ hmem
        · rwa [tupleAutAcl_def, range_singleton_fin]
      have hnle1 : n ≤ 1 := not_lt.mp fun h1lt ↦ hmin 1 h1lt hP1
      have hn1 : n = 1 := le_antisymm hnle1 (Nat.pos_of_ne_zero hn0)
      let i0 : Fin n := ⟨0, by omega⟩
      have hii0 : i = i0 := Fin.ext (by omega)
      have hi_acl0 : a i0 ∈ autAcl L ({b} : Set N) := hii0 ▸ hi_acl
      refine Or.inl ⟨a i0, b, ?_, ?_, hb_not, ?_, hi_acl0⟩
      · exact fun hEq ↦ Set.disjoint_singleton_right.mp hab (hEq ▸ ⟨i0, rfl⟩)
      · exact fun hmem ↦ Set.disjoint_left.mp hac ⟨i0, rfl⟩ hmem
      · have hrange : Set.range a = {a i0} := by
          ext x
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ congrArg a (Fin.ext (by omega)),
            fun hx ↦ ⟨i0, hx.symm⟩⟩
        rwa [tupleAutAcl_def, hrange] at hba
    · push Not at hex_acl
      obtain ⟨aSeq, hpair, hqft⟩ := exists_pairwise_disjoint_sameQFType_seq a b hex_acl
      exact Or.inr ⟨n, a, b, hab, hac, hb_not, hba, aSeq, hpair, hqft⟩

/-- Singleton-tuple reformulation of Branch (1) of `isHighlyAlgebraic_dichotomy`. -/
theorem isHighlyAlgebraic_dichotomy_singleton {L : Language.{u, v}} {N : Type w} [L.Structure N]
    (hN : IsHighlyAlgebraic L N) {m : ℕ} (c : Fin m → N) :
    (∃ a b : N, a ≠ b ∧ a ∉ Set.range c ∧ b ∉ Set.range c ∧
      b ∈ tupleAutAcl L (![a] : Fin 1 → N) ∧ a ∈ tupleAutAcl L (![b] : Fin 1 → N)) ∨
    (∃ (n : ℕ) (a : Fin n → N) (b : N),
      Disjoint (Set.range a) ({b} : Set N) ∧
      Disjoint (Set.range a) (Set.range c) ∧
      b ∉ Set.range c ∧
      b ∈ tupleAutAcl L a ∧
      ∃ aSeq : ℕ → (Fin n → N),
        Pairwise (fun i j ↦ Disjoint (Set.range (aSeq i)) (Set.range (aSeq j))) ∧
        ∀ i : ℕ, SameQFType L (Fin.snoc (aSeq i) b) (Fin.snoc a b)) := by
  simpa only [tupleAutAcl_def, range_singleton_fin] using isHighlyAlgebraic_dichotomy hN c

end Dichotomy

end Papers.arxiv_2408_07454
