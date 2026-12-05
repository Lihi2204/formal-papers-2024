module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Behzadipour, Henk Koppelaar, Peyman
   Nasehpour, "Algebraic properties of Indigenous semirings", arXiv:2412.02118,
   https://arxiv.org/abs/2412.02118, DOI: https://doi.org/10.1142/S2811007225500051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.Tropical.Basic
public import Papers.arxiv_2412_02118.AdjoinZero
public import Papers.arxiv_2412_02118.EntireSemirings

/-!
# Monoid Semirings over Information Algebras and Indigenous Semirings

Formalization of the monoid semiring results from Section 3 of Behzadipour, Koppelaar, and
Nasehpour, *Algebraic properties of Indigenous semirings* (`arXiv:2412.02118`). All proofs use
only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_02118.isInformationAlgebra_monoidAlgebra` and
  `Papers.arxiv_2412_02118.isInformationAlgebra_addMonoidAlgebra`: if $S$ is a commutative
  information algebra and $M$ is a commutative (multiplicative or additive) monoid, then the
  monoid semiring $S[M]$ is an information algebra.
* `Papers.arxiv_2412_02118.indigenousSemiring_monoidAlgebra_isInformationAlgebra` and
  `Papers.arxiv_2412_02118.indigenousSemiring_addMonoidAlgebra_isInformationAlgebra`:
  specialization to the Indigenous semiring $S_k$.
* `Papers.arxiv_2412_02118.addMonoidAlgebraDegreeHom`,
  `Papers.arxiv_2412_02118.addMonoidAlgebraDegreeHom_apply`,
  `Papers.arxiv_2412_02118.indigenousSemiringDegreeHom`, and
  `Papers.arxiv_2412_02118.indigenousSemiringDegreeHom_apply`: when $M$ is a linearly ordered
  additive commutative monoid, the degree map $\deg : S[M] \to \mathrm{MaxTropical}(M \cup
  \{-\infty\})$ is a semiring homomorphism.

## Source correspondence

* Section 3 (Monoid semiring theorem, Part 1): `isInformationAlgebra_monoidAlgebra`,
  `isInformationAlgebra_addMonoidAlgebra`,
  `indigenousSemiring_monoidAlgebra_isInformationAlgebra`,
  `indigenousSemiring_addMonoidAlgebra_isInformationAlgebra`.
* Section 3 (Monoid semiring theorem, Part 2): `addMonoidAlgebraDegreeHom`,
  `addMonoidAlgebraDegreeHom_apply`, `indigenousSemiringDegreeHom`,
  `indigenousSemiringDegreeHom_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02118

open scoped Pointwise

/-! ### Monoid semirings over information algebras -/

private lemma monoidAlgebra_coeff_mul_ne_zero {S M : Type*} [CommSemiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] [CommMonoid M] {f g : MonoidAlgebra S M} {a b : M}
    (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support) :
    (f * g).coeff (a * b) ≠ 0 := by
  classical
  intro hzero
  rw [MonoidAlgebra.coeff_mul] at hzero
  simp only [Finsupp.sum] at hzero
  have houter := (Finset.sum_eq_zero_iff_of_isZeroSumFree _ _).mp hzero a ha
  have hinner := (Finset.sum_eq_zero_iff_of_isZeroSumFree _ _).mp houter b hb
  simp only [↓reduceIte] at hinner
  rcases mul_eq_zero.mp hinner with hfa | hgb
  · exact (Finsupp.mem_support_iff.mp ha) hfa
  · exact (Finsupp.mem_support_iff.mp hb) hgb

private lemma addMonoidAlgebra_coeff_mul_ne_zero {S M : Type*} [CommSemiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] [AddCommMonoid M] {f g : AddMonoidAlgebra S M} {a b : M}
    (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support) :
    (f * g).coeff (a + b) ≠ 0 := by
  classical
  intro hzero
  rw [AddMonoidAlgebra.coeff_mul] at hzero
  simp only [Finsupp.sum] at hzero
  have houter := (Finset.sum_eq_zero_iff_of_isZeroSumFree _ _).mp hzero a ha
  have hinner := (Finset.sum_eq_zero_iff_of_isZeroSumFree _ _).mp houter b hb
  simp only [↓reduceIte] at hinner
  rcases mul_eq_zero.mp hinner with hfa | hgb
  · exact (Finsupp.mem_support_iff.mp ha) hfa
  · exact (Finsupp.mem_support_iff.mp hb) hgb

/-- If $S$ is a commutative information algebra and $M$ is a commutative monoid, then the monoid
semiring $S[M]$ is an information algebra. -/
theorem isInformationAlgebra_monoidAlgebra {S M : Type*} [CommSemiring S]
    (hS : IsInformationAlgebra S) [CommMonoid M] :
    IsInformationAlgebra (MonoidAlgebra S M) := by
  have _ : NoZeroDivisors S := hS.noZeroDivisors
  have _ : IsZeroSumFree S := hS.isZeroSumFree
  refine isInformationAlgebra_iff.mpr
    ⟨⟨fun {f g} hfg ↦ ?_⟩, MonoidAlgebra.coeffAddEquiv.symm.isZeroSumFree⟩
  by_contra h
  push Not at h
  obtain ⟨hf, hg⟩ := h
  have hf_ne : f.coeff ≠ 0 := by simpa only [ne_eq, MonoidAlgebra.coeff_eq_zero] using hf
  have hg_ne : g.coeff ≠ 0 := by simpa only [ne_eq, MonoidAlgebra.coeff_eq_zero] using hg
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hf_ne
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hg_ne
  have h0 : (f * g).coeff (a * b) = 0 := by
    rw [hfg, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact monoidAlgebra_coeff_mul_ne_zero ha hb h0

/-- If $S$ is a commutative information algebra and $M$ is an additive commutative monoid, then the
additive monoid semiring $S[M]$ is an information algebra. -/
theorem isInformationAlgebra_addMonoidAlgebra {S M : Type*} [CommSemiring S]
    (hS : IsInformationAlgebra S) [AddCommMonoid M] :
    IsInformationAlgebra (AddMonoidAlgebra S M) := by
  have _ : NoZeroDivisors S := hS.noZeroDivisors
  have _ : IsZeroSumFree S := hS.isZeroSumFree
  refine isInformationAlgebra_iff.mpr
    ⟨⟨fun {f g} hfg ↦ ?_⟩, AddMonoidAlgebra.coeffAddEquiv.symm.isZeroSumFree⟩
  by_contra h
  push Not at h
  obtain ⟨hf, hg⟩ := h
  have hf_ne : f.coeff ≠ 0 := by simpa only [ne_eq, AddMonoidAlgebra.coeff_eq_zero] using hf
  have hg_ne : g.coeff ≠ 0 := by simpa only [ne_eq, AddMonoidAlgebra.coeff_eq_zero] using hg
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hf_ne
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hg_ne
  have h0 : (f * g).coeff (a + b) = 0 := by
    rw [hfg, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact addMonoidAlgebra_coeff_mul_ne_zero ha hb h0

/-- For every $k \in \mathbb{N}_+$ and commutative monoid $M$, the monoid semiring $S_k[M]$ is an
information algebra. -/
theorem indigenousSemiring_monoidAlgebra_isInformationAlgebra (k : ℕ+) (M : Type*)
    [CommMonoid M] : IsInformationAlgebra (MonoidAlgebra (IndigenousSemiring k) M) :=
  isInformationAlgebra_monoidAlgebra (isInformationAlgebra_iff.mpr ⟨inferInstance, inferInstance⟩)

/-- For every $k \in \mathbb{N}_+$ and additive commutative monoid $M$, the additive monoid semiring
$S_k[M]$ is an information algebra. -/
theorem indigenousSemiring_addMonoidAlgebra_isInformationAlgebra (k : ℕ+) (M : Type*)
    [AddCommMonoid M] : IsInformationAlgebra (AddMonoidAlgebra (IndigenousSemiring k) M) :=
  isInformationAlgebra_addMonoidAlgebra
    (isInformationAlgebra_iff.mpr ⟨inferInstance, inferInstance⟩)

/-! ### Degree semiring homomorphism into the max-plus semiring -/

private lemma support_coeff_add_eq_union {S M : Type*} [CommSemiring S] [IsZeroSumFree S]
    [DecidableEq M] (f g : AddMonoidAlgebra S M) :
    (f + g).coeff.support = f.coeff.support ∪ g.coeff.support := by
  ext m
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finset.mem_union, ne_eq, IsZeroSumFree.add_eq_zero_iff, not_and_or]

private lemma finset_sup_withBot_eq_coe_max' {M : Type*} [LinearOrder M] {s : Finset M}
    (hs : s.Nonempty) : s.sup WithBot.some = WithBot.some (s.max' hs) := by
  apply le_antisymm
  · exact Finset.sup_le fun x hx ↦ WithBot.coe_le_coe.mpr (Finset.le_max' s x hx)
  · exact Finset.le_sup (f := WithBot.some) (Finset.max'_mem s hs)

/-- For a nontrivial commutative information algebra $S$ and a linearly ordered additive commutative
monoid $M$, the degree function $\deg : S[M] \to \mathrm{MaxTropical}(M \cup \{-\infty\})$ sending
$0$ to $-\infty$ and each nonzero element to the maximum exponent in its support is a semiring
homomorphism. -/
noncomputable def addMonoidAlgebraDegreeHom {S M : Type*} [CommSemiring S] [Nontrivial S]
    (hS : IsInformationAlgebra S) [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M] :
    AddMonoidAlgebra S M →+* MaxTropical (WithBot M) where
  toFun f := MaxTropical.trop (f.coeff.support.sup WithBot.some)
  map_zero' := by
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.sup_empty,
      MaxTropical.trop_bot]
  map_one' := by
    have hsupp : (1 : AddMonoidAlgebra S M).coeff.support = {0} := by
      ext m
      simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
        Finset.mem_singleton]
      by_cases hm : m = 0
      · subst hm
        simp [one_ne_zero]
      · simp [hm]
    rw [hsupp, Finset.sup_singleton]
    rfl
  map_add' f g := by
    have _ : IsZeroSumFree S := hS.isZeroSumFree
    rw [support_coeff_add_eq_union, Finset.sup_union, MaxTropical.trop_sup]
  map_mul' f g := by
    have _ : NoZeroDivisors S := hS.noZeroDivisors
    have _ : IsZeroSumFree S := hS.isZeroSumFree
    rw [← MaxTropical.trop_add]
    congr 1
    by_cases hf : f = 0
    · subst hf
      simp [WithBot.bot_add]
    · by_cases hg : g = 0
      · subst hg
        simp [WithBot.add_bot]
      · have hf_ne : f.coeff ≠ 0 := by
          simpa only [ne_eq, AddMonoidAlgebra.coeff_eq_zero] using hf
        have hg_ne : g.coeff ≠ 0 := by
          simpa only [ne_eq, AddMonoidAlgebra.coeff_eq_zero] using hg
        have hf_supp : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_ne
        have hg_supp : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg_ne
        let a : M := f.coeff.support.max' hf_supp
        let b : M := g.coeff.support.max' hg_supp
        rw [finset_sup_withBot_eq_coe_max' hf_supp, finset_sup_withBot_eq_coe_max' hg_supp,
          ← WithBot.coe_add]
        apply le_antisymm
        · refine Finset.sup_le fun c hc ↦ ?_
          have hc' : c ∈ f.coeff.support + g.coeff.support :=
            AddMonoidAlgebra.support_coeff_mul_subset f g hc
          obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hc'
          exact WithBot.coe_le_coe.mpr
            (add_le_add (Finset.le_max' _ x hx) (Finset.le_max' _ y hy))
        · have hab_mem : a + b ∈ (f * g).coeff.support :=
            Finsupp.mem_support_iff.mpr
              (addMonoidAlgebra_coeff_mul_ne_zero (Finset.max'_mem _ hf_supp)
                (Finset.max'_mem _ hg_supp))
          exact Finset.le_sup (f := WithBot.some) hab_mem

/-- Evaluation formula for the degree semiring homomorphism on `AddMonoidAlgebra S M`. -/
@[simp]
theorem addMonoidAlgebraDegreeHom_apply {S M : Type*} [CommSemiring S] [Nontrivial S]
    (hS : IsInformationAlgebra S) [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]
    (f : AddMonoidAlgebra S M) :
    addMonoidAlgebraDegreeHom hS f = MaxTropical.trop (f.coeff.support.sup WithBot.some) :=
  (rfl)

/-- For every $k \in \mathbb{N}_+$ and linearly ordered additive commutative monoid $M$, the
degree map $\deg : S_k[M] \to \mathrm{MaxTropical}(M \cup \{-\infty\})$ is a semiring
homomorphism. -/
noncomputable def indigenousSemiringDegreeHom (k : ℕ+) (M : Type*) [AddCommMonoid M]
    [LinearOrder M] [IsOrderedAddMonoid M] :
    AddMonoidAlgebra (IndigenousSemiring k) M →+* MaxTropical (WithBot M) :=
  addMonoidAlgebraDegreeHom (isInformationAlgebra_iff.mpr ⟨inferInstance, inferInstance⟩)

/-- Evaluation formula for the degree semiring homomorphism on $S_k[M]$. -/
@[simp]
theorem indigenousSemiringDegreeHom_apply (k : ℕ+) (M : Type*) [AddCommMonoid M]
    [LinearOrder M] [IsOrderedAddMonoid M] (f : AddMonoidAlgebra (IndigenousSemiring k) M) :
    indigenousSemiringDegreeHom k M f = MaxTropical.trop (f.coeff.support.sup WithBot.some) :=
  (rfl)

end Papers.arxiv_2412_02118
