module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, Reyes Ortiz, "A note on the
   Macías topology", arXiv:2411.06670, https://arxiv.org/abs/2411.06670. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06670.Preliminaries
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Topology.GDelta.Basic

/-!
# Topological Proofs of Infinitude of Maximal Ideals and Irreducibles

This module formalizes Section 4 of Jhixon Macías and Reyes Ortiz,
*A note on the Macías topology* (`arXiv:2411.06670`):

1. **Density of $R^\#$ and openness of $R^\times$**:
   - In $M(R)$, if $R^\times$ is not open, then $R^\#$ is dense
     (`dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet`).
   - For an integral domain $R$ that is not a field with $\# R^\times < \# R$, $R^\times$ is not
     open in $M(R)$ and $R^\#$ is dense in $M(R)$
     (`not_isOpen_nonzeroUnitSet_of_card_units_lt`, `dense_nonzeroNonunitsSub_of_card_units_lt`).
2. **Nowhere dense sets and infinitude of maximal ideals**:
   - A finite union of nowhere dense subsets of a topological space is nowhere dense.
   - Every proper ideal $I$ is nowhere dense in $\widetilde{M(R)}$, and $I^0$ is nowhere dense in
     $M(R)$.
   - Consequently, if $R^\times$ is not open in $M(R)$ (in particular, if $R$ is an integral
     domain not a field with $\# R^\times < \# R$), then $R$ has infinitely many maximal ideals.
3. **Furstenberg domains and infinitude of irreducibles**:
   - In a Furstenberg domain $R$, $R^\# = \bigcup_{p \in \mathcal{I}} (R^0 \setminus \sigma_p^0)$,
     where $\mathcal{I}$ ranges over non-associated irreducible elements.
   - Consequently, if $R^\times$ is not open in $M(R)$ (in particular, if $\# R^\times < \# R$),
     then $R$ has infinitely many non-associated irreducible elements.
   - Sharpness witness: $\mathbb{Z}_{(2)}$ is a Furstenberg domain with
     $\# \mathbb{Z}_{(2)}^\times = \# \mathbb{Z}_{(2)}$ and only one irreducible element up to
     associates.

## Main declarations

- `Papers.arxiv_2411_06670.dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet`,
  `Papers.arxiv_2411_06670.erratum_th6_disproof`,
  `Papers.arxiv_2411_06670.not_isOpen_nonzeroUnitSet_of_card_units_lt`,
  `Papers.arxiv_2411_06670.erratum_th7_ambient_disproof`,
  `Papers.arxiv_2411_06670.dense_nonzeroNonunitsSub_of_card_units_lt`,
  `Papers.arxiv_2411_06670.isNowhereDense_biUnion_finset`,
  `Papers.arxiv_2411_06670.isNowhereDense_ideal`,
  `Papers.arxiv_2411_06670.isNowhereDense_nonzeroIdeal`,
  `Papers.arxiv_2411_06670.infinite_maximalIdeals_of_not_isOpen_nonzeroUnitSet`,
  `Papers.arxiv_2411_06670.infinite_maximalIdeals_of_card_units_lt`,
  `Papers.arxiv_2411_06670.IsFurstenbergDomain`,
  `Papers.arxiv_2411_06670.nonzeroNonunitsSub_eq_iUnion_compl_nonzeroComaximalSet`,
  `Papers.arxiv_2411_06670.infinite_irreducibles_of_not_isOpen_nonzeroUnitSet`,
  `Papers.arxiv_2411_06670.infinite_irreducibles_of_card_units_lt`,
  `Papers.arxiv_2411_06670.localizationAtTwo_furstenberg_unique_irreducible`.

## Source correspondence

- Specification file: `mtii.tex`:
  - `\label{th6}`: `dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet`,
    `dense_nonzeroNonunits_of_not_isOpen_unitSet`, `erratum_th6_disproof`.
  - `\label{th7}`: `not_isOpen_nonzeroUnitSet_of_card_units_lt`, `erratum_th7_ambient_disproof`.
  - `\label{lem 1}`: `dense_nonzeroNonunitsSub_of_card_units_lt`.
  - `\label{lm4}`: `isNowhereDense_biUnion_finset`.
  - `\label{lem2}`: `isNowhereDense_ideal`, `isNowhereDense_nonzeroIdeal`.
  - `\label{pro1}`: `infinite_maximalIdeals_of_card_units_lt`.
  - Unnumbered theorem (`\label{subsection4.1}`, line 390):
    `infinite_maximalIdeals_of_not_isOpen_nonzeroUnitSet`.
  - Definition (`\label{subsection4.2}`, line 400): `IsFurstenbergDomain`.
  - `\label{lemadenso}`: `nonzeroNonunitsSub_eq_iUnion_compl_nonzeroComaximalSet`.
  - `\label{pro2}`: `infinite_irreducibles_of_card_units_lt`.
  - Unnumbered theorem (`\label{subsection4.2}`, line 421):
    `infinite_irreducibles_of_not_isOpen_nonzeroUnitSet`.
  - Sharpness example (`\label{subsection4.2}`, line 424):
    `localizationAtTwo_furstenberg_unique_irreducible`.

## Formalization Notes

1. Theorem `\ref{th6}` (`mtii.tex`, line 322) contains a stray negation ("Similarly, $R^\#$ is not
   dense in $M(R)$"), which fails for $R = \mathbb{Z}$ (`erratum_th6_disproof`); the intended
   statement is that $R^\#$ is dense in $M(R)$ when $R^\times$ is not open in $M(R)$
   (`dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet`).
2. Theorem `\ref{th7}` (`mtii.tex`, line 329) and Lemma `\ref{lem 1}` (`mtii.tex`, line 338) state
   that when $\# R^\times < \# R$, $R^\times$ is not open in $\widetilde{M(R)}$ and $R^\#$ is dense
   in $\widetilde{M(R)}$. In fact $\sigma_0 = R^\times$ is always open in $\widetilde{M(R)}$ and
   disjoint from $R^\#$ (`erratum_th7_ambient_disproof`); both conclusions hold on $M(R)$ under the
   paper's standing assumption that $R$ is an integral domain that is not a field
   (`not_isOpen_nonzeroUnitSet_of_card_units_lt`, `dense_nonzeroNonunitsSub_of_card_units_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2411_06670

open Set Topology

section DensityAndOpenness

variable {R : Type*} [CommRing R]

/-- Theorem `\ref{th6}`, first part (vacuously true since $R^\times = \sigma_0$ is open in
$\widetilde{M(R)}$): if $R^\times$ is not open in $\widetilde{M(R)}$, then $R^\#$ is dense in
$\widetilde{M(R)}$. -/
theorem dense_nonzeroNonunits_of_not_isOpen_unitSet (h : ¬ IsOpen (unitSet R)) :
    Dense (nonzeroNonunits R) :=
  absurd isOpen_unitSet h

/-- Theorem `\ref{th6}`, repaired second part: if $R^\times$ is not open in $M(R)$, then $R^\#$
is dense in $M(R)$. -/
theorem dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet [Nontrivial R] [NoZeroDivisors R]
    (h : ¬ IsOpen (nonzeroUnitSet R)) :
    Dense (nonzeroNonunitsSub R) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hsub : U ⊆ nonzeroUnitSet R := by
    intro x hxU
    by_contra hnu
    have hx_in : x ∈ U ∩ nonzeroNonunitsSub R := ⟨hxU, hnu⟩
    rw [hdisj] at hx_in
    exact hx_in
  obtain ⟨y, hyU⟩ := hUne
  have hU_eq : U = nonzeroUnitSet R := by
    refine Subset.antisymm hsub ?_
    intro u hu
    obtain ⟨k, _, hkU⟩ := isOpen_nonzeroMaciasSpace_iff.mp hU y hyU
    refine hkU ?_
    rw [mem_nonzeroComaximalSet_iff]
    exact mem_comaximalSet_of_isUnit hu k.val
  rw [← hU_eq] at h
  exact h hU

/-- Theorem `\ref{th6}` erratum counterexample: for $R = \mathbb{Z}$, $\mathbb{Z}^\#$ is dense in
$M(\mathbb{Z})$, refuting the stray negation "Similarly, $R^\#$ is not dense in $M(R)$". -/
theorem erratum_th6_disproof : Dense (nonzeroNonunitsSub ℤ) := by
  refine dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet ?_
  intro hopen
  obtain ⟨k, _, hk_sub⟩ :=
    isOpen_nonzeroMaciasSpace_iff.mp hopen ⟨1, one_ne_zero⟩ (isUnit_one (M := ℤ))
  have hpos_ne : 1 + 2 * k.val ≠ 0 := by
    intro h
    have hmod : (1 + 2 * k.val) % 2 = 0 := by rw [h]; decide
    omega
  have hneg_ne : 1 - 2 * k.val ≠ 0 := by
    intro h
    have hmod : (1 - 2 * k.val) % 2 = 0 := by rw [h]; decide
    omega
  have hpos_mem : (⟨1 + 2 * k.val, hpos_ne⟩ : NonzeroMaciasSpace ℤ) ∈
      nonzeroComaximalSet k.val := by
    rw [mem_nonzeroComaximalSet_iff, mem_comaximalSet_iff]
    exact ⟨-2, 1, by ring⟩
  have hneg_mem : (⟨1 - 2 * k.val, hneg_ne⟩ : NonzeroMaciasSpace ℤ) ∈
      nonzeroComaximalSet k.val := by
    rw [mem_nonzeroComaximalSet_iff, mem_comaximalSet_iff]
    exact ⟨2, 1, by ring⟩
  have hunit_pos : IsUnit (1 + 2 * k.val) := hk_sub hpos_mem
  have hunit_neg : IsUnit (1 - 2 * k.val) := hk_sub hneg_mem
  rcases Int.isUnit_iff.mp hunit_pos with h1 | hm1 <;>
    rcases Int.isUnit_iff.mp hunit_neg with h2 | hm2 <;>
    exact k.ne_zero (by omega)

/-- Theorem `\ref{th7}` and Lemma `\ref{lem 1}` erratum counterexample: for $R = \mathbb{Z}$,
$\# \mathbb{Z}^\times < \# \mathbb{Z}$, yet $\mathbb{Z}^\times$ is open in
$\widetilde{M(\mathbb{Z})}$ and $\mathbb{Z}^\#$ is not dense in $\widetilde{M(\mathbb{Z})}$. -/
theorem erratum_th7_ambient_disproof :
    Cardinal.mk ℤˣ < Cardinal.mk ℤ ∧ IsOpen (unitSet ℤ) ∧ ¬ Dense (nonzeroNonunits ℤ) := by
  refine ⟨?_, isOpen_unitSet, ?_⟩
  · have hfin : Cardinal.mk ℤˣ < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite ℤˣ
    exact hfin.trans_le (Cardinal.aleph0_le_mk ℤ)
  · intro hdense
    obtain ⟨x, hxU, hxN⟩ :=
      dense_iff_inter_open.mp hdense (unitSet ℤ) isOpen_unitSet ⟨⟨1⟩, isUnit_one⟩
    exact hxN.2 hxU

/-- Theorem `\ref{th7}` for $M(R)$: if $R$ is an integral domain that is not a field and
$\# R^\times < \# R$, then $R^\times$ is not open in $M(R)$. -/
theorem not_isOpen_nonzeroUnitSet_of_card_units_lt [IsDomain R] (hnotField : ¬ IsField R)
    (hcard : Cardinal.mk Rˣ < Cardinal.mk R) :
    ¬ IsOpen (nonzeroUnitSet R) := by
  have hinf : Infinite R := by
    by_contra hfin
    have : Finite R := not_infinite_iff_finite.mp hfin
    exact hnotField (Finite.isField_of_domain R)
  intro hopen
  obtain ⟨k, _, hk_sub⟩ :=
    isOpen_nonzeroMaciasSpace_iff.mp hopen ⟨1, one_ne_zero⟩ (isUnit_one (M := R))
  let hcop_proof : ∀ r : {r : R // 1 + r * k.val ≠ 0},
      IsUnit ((⟨1 + r.1 * k.val, r.2⟩ : NonzeroMaciasSpace R).val) := fun r ↦
    hk_sub (show (⟨1 + r.1 * k.val, r.2⟩ : NonzeroMaciasSpace R) ∈
      nonzeroComaximalSet k.val by
      rw [mem_nonzeroComaximalSet_iff, mem_comaximalSet_iff]
      exact ⟨-r.1, 1, by ring⟩)
  let f : {r : R // 1 + r * k.val ≠ 0} → Rˣ := fun r ↦ (hcop_proof r).unit
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    have heq : 1 + r₁.1 * k.val = 1 + r₂.1 * k.val := by
      have hval : ((hcop_proof r₁).unit : R) = ((hcop_proof r₂).unit : R) := congrArg Units.val h
      rwa [IsUnit.unit_spec, IsUnit.unit_spec] at hval
    have hmul : (r₁.1 - r₂.1) * k.val = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hmul with hdiff | hk0
    · exact Subtype.ext (sub_eq_zero.mp hdiff)
    · exact False.elim (k.ne_zero hk0)
  have hle_units : Cardinal.mk {r : R // 1 + r * k.val ≠ 0} ≤ Cardinal.mk Rˣ :=
    Cardinal.mk_le_of_injective hf_inj
  have hcompl_sub : ({r : R | 1 + r * k.val = 0}).Subsingleton := by
    intro r₁ hr₁ r₂ hr₂
    have hmul : (r₁ - r₂) * k.val = 0 := by
      calc (r₁ - r₂) * k.val = (1 + r₁ * k.val) - (1 + r₂ * k.val) := by ring
        _ = 0 - 0 := by rw [hr₁, hr₂]
        _ = 0 := sub_self 0
    rcases mul_eq_zero.mp hmul with hdiff | hk0
    · exact sub_eq_zero.mp hdiff
    · exact False.elim (k.ne_zero hk0)
  have hmk_eq : Cardinal.mk {r : R // 1 + r * k.val ≠ 0} = Cardinal.mk R := by
    have hsum := Cardinal.mk_sum_compl {r : R | 1 + r * k.val = 0}
    have hfin_bad : Cardinal.mk {r : R | 1 + r * k.val = 0} < Cardinal.aleph0 :=
      Cardinal.lt_aleph0_iff_finite.mpr hcompl_sub.finite
    have hcompl_eq : Cardinal.mk {r : R // 1 + r * k.val ≠ 0} =
        Cardinal.mk (↑({r : R | 1 + r * k.val = 0}ᶜ) : Type _) := rfl
    have hinf_good :
        Cardinal.aleph0 ≤ Cardinal.mk (↑({r : R | 1 + r * k.val = 0}ᶜ) : Type _) := by
      by_contra hlt
      push Not at hlt
      have htot : Cardinal.mk R < Cardinal.aleph0 := by
        rw [← hsum]
        exact Cardinal.add_lt_aleph0 hfin_bad hlt
      exact not_lt_of_ge (Cardinal.aleph0_le_mk R) htot
    rw [hcompl_eq, ← hsum, add_comm, Cardinal.add_eq_left hinf_good (hfin_bad.le.trans hinf_good)]
  rw [hmk_eq] at hle_units
  exact not_lt_of_ge hle_units hcard

/-- Lemma `\ref{lem 1}` for $M(R)$: if $R$ is an integral domain that is not a field and
$\# R^\times < \# R$, then $R^\#$ is dense in $M(R)$. -/
theorem dense_nonzeroNonunitsSub_of_card_units_lt [IsDomain R] (hnotField : ¬ IsField R)
    (hcard : Cardinal.mk Rˣ < Cardinal.mk R) :
    Dense (nonzeroNonunitsSub R) :=
  dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet
    (not_isOpen_nonzeroUnitSet_of_card_units_lt hnotField hcard)

end DensityAndOpenness

section NowhereDenseAndMaximalIdeals

/-- Lemma `\ref{lm4}`: a finite union of nowhere dense subsets of a topological space is nowhere
dense. -/
theorem isNowhereDense_biUnion_finset {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    (s : Finset ι) {N : ι → Set Y} (hN : ∀ i ∈ s, IsNowhereDense (N i)) :
    IsNowhereDense (⋃ i ∈ s, N i) :=
  IsNowhereDense.biUnion hN

private lemma dense_of_irreducible_of_interior_closure_ne_empty {Y : Type*} [TopologicalSpace Y]
    [IrreducibleSpace Y] {S : Set Y} (hne : interior (closure S) ≠ ∅) :
    Dense S := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, _, hx_int, hxU⟩ :=
    PreirreducibleSpace.isPreirreducible_univ _ _ isOpen_interior hU
      (by simpa using nonempty_iff_ne_empty.mpr hne) (by simpa using hUne)
  exact mem_closure_iff.mp (interior_subset hx_int) U hU hxU

section RingIdeals

variable {R : Type*} [CommRing R]

/-- Lemma `\ref{lem2}` for $\widetilde{M(R)}$: every proper ideal $I$ of $R$ is nowhere dense in
$\widetilde{M(R)}$. -/
theorem isNowhereDense_ideal {I : Ideal R} (hI : I ≠ ⊤) :
    IsNowhereDense (MaciasSpace.val ⁻¹' (I : Set R)) := by
  have : IrreducibleSpace (MaciasSpace R) := irreducibleSpace_maciasSpace
  rw [IsNowhereDense]
  by_contra hne
  have hdense := dense_of_irreducible_of_interior_closure_ne_empty hne
  obtain ⟨y, hyU, hyI⟩ := dense_iff_inter_open.mp hdense
    (MaciasSpace.val ⁻¹' comaximalSet (0 : R)) (isOpen_comaximalSet (0 : R))
    ⟨⟨1⟩, by rw [mem_preimage, mem_comaximalSet_iff, isCoprime_zero_left]; exact isUnit_one⟩
  have hyu : IsUnit y.val := isCoprime_zero_left.mp (mem_comaximalSet_iff.mp hyU)
  exact hI (Ideal.eq_top_of_isUnit_mem I hyI hyu)

/-- Lemma `\ref{lem2}` for $M(R)$: for every proper ideal $I$ of an integral domain $R$, $I^0$ is
nowhere dense in $M(R)$. -/
theorem isNowhereDense_nonzeroIdeal [IsDomain R] {I : Ideal R} (hI : I ≠ ⊤) :
    IsNowhereDense (nonzeroTrace (I : Set R)) := by
  by_cases hI0 : I = ⊥
  · subst hI0
    have hemp : nonzeroTrace ((⊥ : Ideal R) : Set R) = ∅ := by
      ext x
      simp [x.ne_zero]
    rw [hemp]
    exact isNowhereDense_empty
  · have : IrreducibleSpace (NonzeroMaciasSpace R) := irreducibleSpace_nonzeroMaciasSpace
    rw [IsNowhereDense]
    by_contra hne
    have hdense := dense_of_irreducible_of_interior_closure_ne_empty hne
    obtain ⟨w, hwI, hw0⟩ := (Submodule.ne_bot_iff I).mp hI0
    obtain ⟨y, hyU, hyI⟩ := dense_iff_inter_open.mp hdense
      (nonzeroComaximalSet w) (isOpen_nonzeroComaximalSet ⟨w, hw0⟩)
      ⟨⟨1, one_ne_zero⟩, by rw [mem_nonzeroComaximalSet_iff]; exact one_mem_comaximalSet w⟩
    obtain ⟨a, b, hab⟩ := mem_comaximalSet_iff.mp (mem_nonzeroComaximalSet_iff.mp hyU)
    have h1I : (1 : R) ∈ I := by
      have hsum : a * w + b * y.val ∈ I :=
        I.add_mem (I.mul_mem_left a hwI) (I.mul_mem_left b hyI)
      rwa [hab] at hsum
    exact hI ((Ideal.eq_top_iff_one I).mpr h1I)

/-- Unnumbered theorem (`\label{subsection4.1}`, line 390): if $R^\times$ is not open in $M(R)$,
then the set of maximal ideals of $R$ is infinite. -/
theorem infinite_maximalIdeals_of_not_isOpen_nonzeroUnitSet [IsDomain R]
    (hnotOpen : ¬ IsOpen (nonzeroUnitSet R)) :
    Set.Infinite {m : Ideal R | m.IsMaximal} := by
  intro hfin
  have hdense : Dense (nonzeroNonunitsSub R) :=
    dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet hnotOpen
  have hunion : nonzeroNonunitsSub R = ⋃ m ∈ hfin.toFinset, nonzeroTrace (m : Set R) := by
    ext x
    simp only [mem_nonzeroNonunitsSub_iff, mem_iUnion, hfin.mem_toFinset, mem_ofPred_eq,
      mem_nonzeroTrace_iff, SetLike.mem_coe]
    constructor
    · intro hnu
      have hproper : Ideal.span ({x.val} : Set R) ≠ ⊤ := by
        rw [ne_eq, Ideal.span_singleton_eq_top]
        exact hnu
      obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal _ hproper
      exact ⟨m, hm, hxm (Ideal.subset_span (mem_singleton x.val))⟩
    · rintro ⟨m, hm, hxm⟩ hxu
      exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hxm hxu)
  have hnd : IsNowhereDense (nonzeroNonunitsSub R) := by
    rw [hunion]
    refine isNowhereDense_biUnion_finset hfin.toFinset fun m hm ↦ ?_
    have hm_max : m.IsMaximal := hfin.mem_toFinset.mp hm
    exact isNowhereDense_nonzeroIdeal hm_max.ne_top
  rw [IsNowhereDense, hdense.closure_eq, interior_univ] at hnd
  exact Set.univ_nonempty.ne_empty hnd

/-- Proposition `\ref{pro1}`: if $R$ is an integral domain that is not a field and
$\# R^\times < \# R$, then the set of maximal ideals of $R$ is infinite. -/
theorem infinite_maximalIdeals_of_card_units_lt [IsDomain R] (hnotField : ¬ IsField R)
    (hcard : Cardinal.mk Rˣ < Cardinal.mk R) :
    Set.Infinite {m : Ideal R | m.IsMaximal} :=
  infinite_maximalIdeals_of_not_isOpen_nonzeroUnitSet
    (not_isOpen_nonzeroUnitSet_of_card_units_lt hnotField hcard)

end RingIdeals

end NowhereDenseAndMaximalIdeals

section FurstenbergAndIrreducibles

variable {R : Type*} [CommRing R]

variable (R) in
/-- Definition (`\label{subsection4.2}`, line 400): a Furstenberg domain is an integral domain
in which every nonzero nonunit is divisible by at least one irreducible element. -/
def IsFurstenbergDomain : Prop :=
  IsDomain R ∧ ∀ x : R, x ≠ 0 → ¬ IsUnit x → ∃ p : R, Irreducible p ∧ p ∣ x

/-- Lemma `\ref{lemadenso}`: in a Furstenberg domain $R$, $R^\#$ equals the union
$\bigcup_{p \in \mathcal{I}} (R^0 \setminus \sigma_p^0)$ over any complete set $\mathcal{I}$ of
non-associated irreducible elements of $R$. -/
theorem nonzeroNonunitsSub_eq_iUnion_compl_nonzeroComaximalSet
    (hf : IsFurstenbergDomain R) {I : Set R}
    (hI_irred : ∀ p ∈ I, Irreducible p)
    (hI_rep : ∀ q : R, Irreducible q → ∃ p ∈ I, Associated p q) :
    nonzeroNonunitsSub R = ⋃ p ∈ I, (nonzeroComaximalSet p)ᶜ := by
  ext x
  simp only [mem_nonzeroNonunitsSub_iff, mem_iUnion, mem_compl_iff, mem_nonzeroComaximalSet_iff]
  constructor
  · intro hxu
    obtain ⟨q, hq_irred, hq_dvd⟩ := hf.2 x.val x.ne_zero hxu
    obtain ⟨p, hpI, ⟨u, rfl⟩⟩ := hI_rep q hq_irred
    refine ⟨p, hpI, fun hcop ↦ ?_⟩
    have hp_dvd : p ∣ x.val := dvd_trans ⟨u.val, rfl⟩ hq_dvd
    have hp_unit : IsUnit p :=
      isCoprime_self.mp (IsCoprime.of_isCoprime_of_dvd_right hcop hp_dvd)
    exact (hI_irred p hpI).not_isUnit hp_unit
  · rintro ⟨p, _, hncop⟩ hxu
    exact hncop (mem_comaximalSet_of_isUnit hxu p)

/-- Unnumbered theorem (`\label{subsection4.2}`, line 421): if $R$ is a Furstenberg domain and
$R^\times$ is not open in $M(R)$, then $R$ has infinitely many non-associated irreducible
elements. -/
theorem infinite_irreducibles_of_not_isOpen_nonzeroUnitSet [IsDomain R]
    (hf : IsFurstenbergDomain R) (hnotOpen : ¬ IsOpen (nonzeroUnitSet R)) :
    Set.Infinite {a : Associates R | Irreducible a} := by
  intro hfin
  have hdense : Dense (nonzeroNonunitsSub R) :=
    dense_nonzeroNonunitsSub_of_not_isOpen_nonzeroUnitSet hnotOpen
  let rep : Associates R → R := fun a ↦ Quotient.out a
  let I : Set R := rep '' {a : Associates R | Irreducible a}
  have hI_fin : I.Finite := hfin.image rep
  have hI_irred : ∀ p ∈ I, Irreducible p := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' : Irreducible (Associates.mk (Quotient.out a)) := by
      have hout : Associates.mk (Quotient.out a) = a := Quotient.out_eq a
      rwa [hout]
    exact Associates.irreducible_mk.mp ha'
  have hI_rep : ∀ q : R, Irreducible q → ∃ p ∈ I, Associated p q := by
    intro q hq
    refine ⟨rep (Associates.mk q), ⟨Associates.mk q, Associates.irreducible_mk.mpr hq, rfl⟩, ?_⟩
    exact Associates.mk_eq_mk_iff_associated.mp (Quotient.out_eq (Associates.mk q))
  have hunion : nonzeroNonunitsSub R = ⋃ p ∈ hI_fin.toFinset, (nonzeroComaximalSet p)ᶜ := by
    rw [nonzeroNonunitsSub_eq_iUnion_compl_nonzeroComaximalSet hf hI_irred hI_rep]
    ext x
    simp
  have hnd : IsNowhereDense (nonzeroNonunitsSub R) := by
    rw [hunion]
    refine isNowhereDense_biUnion_finset hI_fin.toFinset fun p hp ↦ ?_
    have hp_mem : p ∈ I := hI_fin.mem_toFinset.mp hp
    have hp_irred : Irreducible p := hI_irred p hp_mem
    have hp_nz : p ≠ 0 := hp_irred.ne_zero
    have hclosed : IsClosed (nonzeroComaximalSet p)ᶜ :=
      (isOpen_nonzeroComaximalSet ⟨p, hp_nz⟩).isClosed_compl
    have hne_compl : nonzeroComaximalSet p ≠ Set.univ := by
      intro huniv
      have hp_in : (⟨p, hp_nz⟩ : NonzeroMaciasSpace R) ∈ nonzeroComaximalSet p := by
        rw [huniv]
        trivial
      exact hp_irred.not_isUnit (isCoprime_self.mp (mem_nonzeroComaximalSet_iff.mp hp_in))
    have : IrreducibleSpace (NonzeroMaciasSpace R) := irreducibleSpace_nonzeroMaciasSpace
    rw [IsNowhereDense, hclosed.closure_eq]
    by_contra hint_ne
    have hdense_compl := dense_of_irreducible_of_interior_closure_ne_empty
      (by rwa [hclosed.closure_eq])
    have heq_univ : (nonzeroComaximalSet p)ᶜ = Set.univ := by
      rw [← hclosed.closure_eq, hdense_compl.closure_eq]
    have hemp : nonzeroComaximalSet p = ∅ :=
      calc nonzeroComaximalSet p = (nonzeroComaximalSet p)ᶜᶜ := (compl_compl _).symm
        _ = Set.univᶜ := congrArg compl heq_univ
        _ = ∅ := compl_univ
    have h1 : (⟨1, one_ne_zero⟩ : NonzeroMaciasSpace R) ∈ (∅ : Set (NonzeroMaciasSpace R)) :=
      hemp ▸ one_mem_comaximalSet p
    exact h1
  rw [IsNowhereDense, hdense.closure_eq, interior_univ] at hnd
  exact Set.univ_nonempty.ne_empty hnd

/-- Proposition `\ref{pro2}`: if $R$ is a Furstenberg domain that is not a field and
$\# R^\times < \# R$, then $R$ has infinitely many non-associated irreducible elements. -/
theorem infinite_irreducibles_of_card_units_lt [IsDomain R] (hf : IsFurstenbergDomain R)
    (hnotField : ¬ IsField R) (hcard : Cardinal.mk Rˣ < Cardinal.mk R) :
    Set.Infinite {a : Associates R | Irreducible a} :=
  infinite_irreducibles_of_not_isOpen_nonzeroUnitSet hf
    (not_isOpen_nonzeroUnitSet_of_card_units_lt hnotField hcard)

/-- The ideal $\langle 2 \rangle \subset \mathbb{Z}$ is prime. -/
theorem isPrime_span_two_int : (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)

/-- Sharpness example (`\label{subsection4.2}`, line 424): the localization $\mathbb{Z}_{(2)}$ is
a Furstenberg domain whose irreducible elements form a single associate class (generated by $2$),
showing that the cardinality hypothesis $\# R^\times < \# R$ in Proposition `\ref{pro2}` cannot be
omitted. -/
theorem localizationAtTwo_furstenberg_unique_irreducible
    (P : Ideal ℤ) [P.IsPrime] (hP : P = Ideal.span ({(2 : ℤ)} : Set ℤ)) :
    IsFurstenbergDomain (Localization.AtPrime P) ∧
      {a : Associates (Localization.AtPrime P) | Irreducible a}.Nonempty ∧
      {a : Associates (Localization.AtPrime P) | Irreducible a}.Subsingleton := by
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    rw [hP] at hbot
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span (mem_singleton (2 : ℤ))
    exact absurd (Ideal.mem_bot.mp h2) (by decide)
  let dvr : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hP_ne_bot
      (Localization.AtPrime P)
  refine ⟨⟨inferInstance, fun x hx0 hxu ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨p, hp, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor hxu hx0
    exact ⟨p, hp, hpdvd⟩
  · obtain ⟨ϖ, hϖ⟩ := @IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P) _ _ dvr
    exact ⟨Associates.mk ϖ, Associates.irreducible_mk.mpr hϖ⟩
  · intro a ha b hb
    have ha' : Irreducible (Associates.mk (Quotient.out a)) := by
      have hout : Associates.mk (Quotient.out a) = a := Quotient.out_eq a
      rwa [hout]
    have hb' : Irreducible (Associates.mk (Quotient.out b)) := by
      have hout : Associates.mk (Quotient.out b) = b := Quotient.out_eq b
      rwa [hout]
    have ha_irr : Irreducible (Quotient.out a) := Associates.irreducible_mk.mp ha'
    have hb_irr : Irreducible (Quotient.out b) := Associates.irreducible_mk.mp hb'
    have hassoc : Associated (Quotient.out a) (Quotient.out b) :=
      @IsDiscreteValuationRing.associated_of_irreducible (Localization.AtPrime P) _ _ dvr _ _
        ha_irr hb_irr
    calc a = Associates.mk (Quotient.out a) := (Quotient.out_eq a).symm
      _ = Associates.mk (Quotient.out b) := Associates.mk_eq_mk_iff_associated.mpr hassoc
      _ = b := Quotient.out_eq b

end FurstenbergAndIrreducibles

end Papers.arxiv_2411_06670
