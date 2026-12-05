module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Nasehpour, "Covering conditions for
   ideals in semirings", arXiv:2411.10725, https://arxiv.org/abs/2411.10725, DOI:
   https://doi.org/10.1142/s0219498826502555. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2411_10725.Defs
public import Papers.arxiv_2411_10725.PrimeAvoidance
public import Papers.arxiv_2411_10725.SemiringIdeals
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Function

/-!
# Zero-Divisors of Semimodules, Total Quotient Semirings, and Kasch Semirings

This module formalizes the first part of Section 6 (`\label{sec:zerodivisors}`, lines 694–805) of
Peyman Nasehpour's paper *"Covering conditions for ideals in semirings"* (`arXiv:2411.10725`),
covering semimodule annihilator ideals, radical-ideal decompositions of zero-divisors, semimodules
and commutative semirings with very few and few zero-divisors under chain conditions on annihilator
ideals, Kaplansky's associated-prime containment theorem and Property (A), Davis' semi-locality
theorem for the total quotient semiring, localization of principal annihilator ideals, and Faith's
theorem that the total quotient semiring of a commutative semiring with a.c.c. on annihilator
ideals is a semi-local Kasch semiring with very few zero-divisors. All results are proved under
standard Lean axioms.

## Main declarations

* `colon_bot_isModuleAnnihilatorIdeal`, `colon_bot_isSubtractive_of_commSemiring`,
  `iInf_colon_bot_eq_colon_bot_iUnion`, `iInf_isModuleAnnihilatorIdeal`: subtractivity and
  intersection properties of `M`-annihilator ideals.
* `zeroDivisors_eq_biUnion_annihilator`, `zeroDivisors_eq_iUnion_radical_annihilator`:
  representations of `zeroDivisors S M` via point annihilators and their radicals.
* `maximal_elem_annihilator_mem_classicalAss`, `exists_maximal_elem_annihilator_ge`,
  `hasVeryFewZeroDivisors_of_acc_dcc`: maximal point annihilators lie in `classicalAss S M`,
  existence under `AccOnMAnnihilators`, and finiteness (`HasVeryFewZeroDivisors`) under both
  `AccOnMAnnihilators` and `DccOnMAnnihilators`.
* `dccOnAnnihilators_of_accOnAnnihilators`, `hasVeryFewZeroDivisors_self_of_acc`: Galois duality
  of annihilator ideals in a commutative semiring and `HasVeryFewZeroDivisors S S` from
  `AccOnMAnnihilators S S`.
* `exists_mem_classicalAss_le_of_subset_zeroDivisors`, `hasPropertyA_of_acc_dcc`,
  `hasFewZeroDivisors_of_hasVeryFewZeroDivisors`, `hasFewZeroDivisors_of_acc`: Kaplansky's
  containment theorem in `Ass(M)`, Property (A), and `HasFewZeroDivisors S`.
* `mem_nonZeroDivisors_iff_notMem_zeroDivisors`, `coe_nonZeroDivisors_eq_compl_zeroDivisors`:
  bridge identifying `Localization (nonZeroDivisors S)` as the canonical total quotient semiring
  `Q(S)`.
* `exists_mem_finset_map_eq_of_isMaximal_isFractionRing`, `isSemilocal_of_hasFewZeroDivisors`,
  `isSemilocal_localization_of_hasFewZeroDivisors`: Davis' semi-locality theorem for total quotient
  semirings of commutative semirings with few zero-divisors.
* `map_colon_bot_singleton_eq_colon_bot_algebraMap`,
  `localization_map_colon_bot_singleton_eq`: localization of principal annihilators `Ann(x)` at a
  multiplicative set `U ≤ nonZeroDivisors S`.
* `isSemilocal_and_isKaschSemiring_and_hasVeryFewZeroDivisors_of_acc`,
  `localization_isSemilocal_and_isKaschSemiring_and_hasVeryFewZeroDivisors_of_acc`: Faith's theorem
  for total quotient semirings under `AccOnMAnnihilators S S`.
* `accOnMAnnihilators_of_isNoetherianRing`,
  `zeroDivisors_eq_biUnion_classicalAss_of_isNoetherianRing`: associated-prime decomposition of
  `zeroDivisors S M` over a Noetherian commutative semiring.

## Source correspondence

* `main.tex` (`arXiv:2411.10725`), Section 6 (lines 694–805):
  * Proposition `\label{Mannideals}` (lines 696–708): `colon_bot_isSubtractive_of_commSemiring`,
    `colon_bot_isModuleAnnihilatorIdeal`, `iInf_colon_bot_eq_colon_bot_iUnion`,
    `iInf_isModuleAnnihilatorIdeal`.
  * Proposition `\label{zerodivisorssemimoduleunionradicalideals}` (lines 710–716):
    `zeroDivisors_eq_iUnion_radical_annihilator`.
  * Theorem `\label{accdccannidealsvfzd}` (lines 724–730): `hasVeryFewZeroDivisors_of_acc_dcc`.
  * Corollary `\label{accannidealsvfzd}` (lines 734–740): `dccOnAnnihilators_of_accOnAnnihilators`,
    `hasVeryFewZeroDivisors_self_of_acc`.
  * Theorem `\label{amongmostusefulkaplansky}` (lines 744–750) and Remark (lines 752–754):
    `exists_mem_classicalAss_le_of_subset_zeroDivisors`, `hasPropertyA_of_acc_dcc`.
  * Definition `\label{semiringfewzerodivisors}` and Remark (lines 758–764):
    `hasFewZeroDivisors_of_hasVeryFewZeroDivisors`, `hasFewZeroDivisors_of_acc`.
  * Theorem `\label{fzdtquotientsemiringsemilocal}` (lines 770–776):
    `exists_mem_finset_map_eq_of_isMaximal_isFractionRing`, `isSemilocal_of_hasFewZeroDivisors`,
    `isSemilocal_localization_of_hasFewZeroDivisors`.
  * Theorem `\label{extensionannihilatorideals}` (lines 778–786):
    `map_colon_bot_singleton_eq_colon_bot_algebraMap`, `localization_map_colon_bot_singleton_eq`.
  * Definition `\label{Kaschsemiringdef}` and Corollary `\label{acctqsemilocalKasch}`
    (lines 790–800): `isSemilocal_and_isKaschSemiring_and_hasVeryFewZeroDivisors_of_acc`,
    `localization_isSemilocal_and_isKaschSemiring_and_hasVeryFewZeroDivisors_of_acc`.
  * Line 823 prerequisite: `zeroDivisors_eq_biUnion_classicalAss_of_isNoetherianRing`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2411_10725

/-! ### Annihilator ideals of semimodules over commutative semirings -/

section ModuleAnnihilatorIdeals

variable {S M : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M]

/-- For any subset `X` of an `S`-semimodule `M` over a commutative semiring `S`, the annihilator
`Ann(X) = Submodule.colon ⊥ X` is a subtractive ideal of `S`. -/
theorem colon_bot_isSubtractive_of_commSemiring (X : Set M) :
    (Submodule.colon (⊥ : Submodule S M) X).IsSubtractive :=
  colon_bot_isSubtractive X

/-- For any nonempty subset `X` of an `S`-semimodule `M` over a commutative semiring `S`,
`Ann(X) = Submodule.colon ⊥ X` is an `M`-annihilator ideal of `S`. -/
theorem colon_bot_isModuleAnnihilatorIdeal {X : Set M} (hX : X.Nonempty) :
    IsModuleAnnihilatorIdeal S M (Submodule.colon (⊥ : Submodule S M) X) :=
  isModuleAnnihilatorIdeal_iff.mpr ⟨inferInstance, X, hX, rfl⟩

/-- The intersection of the annihilators `Ann(X i)` of any family of subsets `X : ι → Set M` equals
the annihilator `Ann(⋃ i, X i)` of their union. -/
theorem iInf_colon_bot_eq_colon_bot_iUnion {ι : Sort*} (X : ι → Set M) :
    (⨅ i, Submodule.colon (⊥ : Submodule S M) (X i)) =
      Submodule.colon (⊥ : Submodule S M) (⋃ i, X i) := by
  ext s
  simp only [Ideal.mem_iInf, Submodule.mem_colon, Set.mem_iUnion, Submodule.mem_bot]
  exact ⟨fun h m ⟨i, hm⟩ ↦ h i m hm, fun h i m hm ↦ h m ⟨i, hm⟩⟩

/-- An arbitrary nonempty-indexed intersection of `M`-annihilator ideals of a commutative semiring
`S` is an `M`-annihilator ideal of `S`. -/
theorem iInf_isModuleAnnihilatorIdeal {ι : Sort*} [Nonempty ι] {I : ι → Ideal S}
    (hI : ∀ i, IsModuleAnnihilatorIdeal S M (I i)) :
    IsModuleAnnihilatorIdeal S M (⨅ i, I i) := by
  classical
  have hex : ∀ i, ∃ X : Set M, X.Nonempty ∧ I i = Submodule.colon (⊥ : Submodule S M) X :=
    fun i ↦ (isModuleAnnihilatorIdeal_iff.mp (hI i)).2
  choose X hXne hXeq using hex
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨x₀, hx₀⟩ := hXne i₀
  refine isModuleAnnihilatorIdeal_iff.mpr
    ⟨inferInstance, ⋃ i, X i, ⟨x₀, Set.mem_iUnion.mpr ⟨i₀, hx₀⟩⟩, ?_⟩
  calc
    (⨅ i, I i) = ⨅ i, Submodule.colon (⊥ : Submodule S M) (X i) := iInf_congr hXeq
    _ = Submodule.colon (⊥ : Submodule S M) (⋃ i, X i) := iInf_colon_bot_eq_colon_bot_iUnion X

/-- A nonempty finite intersection `⨅ i ∈ s, I i` of `M`-annihilator ideals of `S` is an
`M`-annihilator ideal of `S`. -/
theorem biInf_isModuleAnnihilatorIdeal {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {I : ι → Ideal S} (hI : ∀ i ∈ s, IsModuleAnnihilatorIdeal S M (I i)) :
    IsModuleAnnihilatorIdeal S M (⨅ i ∈ s, I i) := by
  have hne : Nonempty {i : ι // i ∈ s} :=
    let ⟨i, hi⟩ := hs
    ⟨⟨i, hi⟩⟩
  have heq : (⨅ i ∈ s, I i) = ⨅ j : {i : ι // i ∈ s}, I j.1 :=
    le_antisymm (le_iInf fun j ↦ iInf₂_le j.1 j.2)
      (le_iInf₂ fun i hi ↦ iInf_le (fun j : {i : ι // i ∈ s} ↦ I j.1) ⟨i, hi⟩)
  rw [heq]
  exact iInf_isModuleAnnihilatorIdeal fun j ↦ hI j.1 j.2

end ModuleAnnihilatorIdeals

/-! ### Radical-ideal decomposition of zero-divisors -/

section ZeroDivisorsUnionRadicals

variable {S M : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M]

private theorem mem_colon_bot_singleton_iff {x : M} {s : S} :
    s ∈ Submodule.colon (⊥ : Submodule S M) {x} ↔ s • x = 0 := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]

/-- The set `Z(M)` of zero-divisors of `S` on `M` is the union of the point annihilators `Ann(x)`
over all nonzero elements `x ∈ M`. -/
theorem zeroDivisors_eq_biUnion_annihilator :
    zeroDivisors S M =
      ⋃ (x : M) (_ : x ≠ 0), (Submodule.colon (⊥ : Submodule S M) {x} : Set S) := by
  ext s
  simp only [mem_zeroDivisors_iff, Set.mem_iUnion, SetLike.mem_coe, mem_colon_bot_singleton_iff,
    exists_prop]

private theorem mem_zeroDivisors_of_pow_smul_eq_zero {s : S} :
    ∀ {n : ℕ} {x : M}, x ≠ 0 → (s ^ n) • x = 0 → s ∈ zeroDivisors S M
  | 0, x, hx, h => by
    rw [pow_zero, one_smul] at h
    exact absurd h hx
  | n + 1, x, hx, h => by
    by_cases hpow : (s ^ n) • x = 0
    · exact mem_zeroDivisors_of_pow_smul_eq_zero hx hpow
    · refine mem_zeroDivisors_iff.mpr ⟨(s ^ n) • x, hpow, ?_⟩
      rw [← mul_smul, ← pow_succ']
      exact h

/-- The set `Z(M)` of zero-divisors of an `S`-semimodule `M` equals the union of the radicals
`√Ann(x)` over all nonzero elements `x ∈ M`. -/
theorem zeroDivisors_eq_iUnion_radical_annihilator :
    zeroDivisors S M =
      ⋃ (x : M) (_ : x ≠ 0), ((Submodule.colon (⊥ : Submodule S M) {x}).radical : Set S) := by
  apply Set.Subset.antisymm
  · rw [zeroDivisors_eq_biUnion_annihilator]
    refine Set.iUnion₂_mono fun x _ ↦ ?_
    exact Ideal.le_radical
  · rintro s hs
    simp only [Set.mem_iUnion, SetLike.mem_coe, Ideal.mem_radical_iff,
      mem_colon_bot_singleton_iff, exists_prop] at hs
    obtain ⟨x, hx, n, hsn⟩ := hs
    exact mem_zeroDivisors_of_pow_smul_eq_zero hx hsn

end ZeroDivisorsUnionRadicals

/-! ### Associated primes and semimodules with very few zero-divisors -/

section VeryFewZeroDivisors

variable {S M : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M]

/-- Every associated prime `P ∈ Ass(M)` is the annihilator of a nonzero element of `M`. -/
theorem exists_ne_zero_colon_eq_of_mem_classicalAss {P : Ideal S} (hP : P ∈ classicalAss S M) :
    ∃ x : M, x ≠ 0 ∧ P = Submodule.colon (⊥ : Submodule S M) {x} := by
  obtain ⟨hPprime, x, rfl⟩ := mem_classicalAss_iff.mp hP
  refine ⟨x, ?_, rfl⟩
  rintro rfl
  refine hPprime.ne_top ?_
  rw [eq_top_iff]
  intro s _
  rw [mem_colon_bot_singleton_iff, smul_zero]

/-- Every associated prime `P ∈ Ass(M)` is a subtractive `M`-annihilator ideal of `S`, and its
elements are zero-divisors on `M`. -/
theorem subset_zeroDivisors_of_mem_classicalAss {P : Ideal S} (hP : P ∈ classicalAss S M) :
    (P : Set S) ⊆ zeroDivisors S M := by
  obtain ⟨x, hx, rfl⟩ := exists_ne_zero_colon_eq_of_mem_classicalAss hP
  intro s hs
  exact mem_zeroDivisors_iff.mpr ⟨x, hx, mem_colon_bot_singleton_iff.mp hs⟩

/-- Every maximal element of `{Ann(x) | x ∈ M, x ≠ 0}` belongs to `Ass(M)` (in particular, is a
prime ideal of `S`). -/
theorem maximal_elem_annihilator_mem_classicalAss {P : Ideal S}
    (hP : Maximal
      (fun I : Ideal S ↦ ∃ x : M, x ≠ 0 ∧ I = Submodule.colon (⊥ : Submodule S M) {x}) P) :
    P ∈ classicalAss S M := by
  obtain ⟨x, hx, rfl⟩ := hP.prop
  refine mem_classicalAss_iff.mpr ⟨Ideal.isPrime_iff.mpr ⟨?_, ?_⟩, x, rfl⟩
  · intro htop
    have h1 : (1 : S) ∈ Submodule.colon (⊥ : Submodule S M) {x} := htop ▸ Submodule.mem_top
    rw [mem_colon_bot_singleton_iff, one_smul] at h1
    exact hx h1
  · intro a b hab
    rw [mem_colon_bot_singleton_iff] at hab
    by_cases hb : b ∈ Submodule.colon (⊥ : Submodule S M) {x}
    · exact Or.inr hb
    · left
      have hbx : b • x ≠ 0 := mt mem_colon_bot_singleton_iff.mpr hb
      have hmono :
          Submodule.colon (⊥ : Submodule S M) {x} ≤
            Submodule.colon (⊥ : Submodule S M) {b • x} := by
        intro s hs
        rw [mem_colon_bot_singleton_iff] at hs ⊢
        rw [← mul_smul, mul_comm, mul_smul, hs, smul_zero]
      have hmax :
          Submodule.colon (⊥ : Submodule S M) {b • x} ≤
            Submodule.colon (⊥ : Submodule S M) {x} :=
        hP.le_of_ge ⟨b • x, hbx, rfl⟩ hmono
      apply hmax
      rw [mem_colon_bot_singleton_iff, ← mul_smul]
      exact hab

/-- Under `AccOnMAnnihilators S M`, every point annihilator `Ann(x)` (`x ≠ 0`) is contained in a
maximal element of `{Ann(y) | y ∈ M, y ≠ 0}`. -/
theorem exists_maximal_elem_annihilator_ge (hacc : AccOnMAnnihilators S M) {x : M} (hx : x ≠ 0) :
    ∃ P : Ideal S, Submodule.colon (⊥ : Submodule S M) {x} ≤ P ∧
      Maximal
        (fun I : Ideal S ↦ ∃ y : M, y ≠ 0 ∧ I = Submodule.colon (⊥ : Submodule S M) {y}) P := by
  by_contra! hno
  let Q : Ideal S → Prop := fun J ↦
    (∃ y : M, y ≠ 0 ∧ J = Submodule.colon (⊥ : Submodule S M) {y}) ∧
      Submodule.colon (⊥ : Submodule S M) {x} ≤ J
  have hstep : ∀ J : {K : Ideal S // Q K}, ∃ K : {K : Ideal S // Q K}, J.1 < K.1 := fun J ↦ by
    have hex :
        ∃ K : Ideal S, (∃ y : M, y ≠ 0 ∧ K = Submodule.colon (⊥ : Submodule S M) {y}) ∧
          J.1 ≤ K ∧ ¬ K ≤ J.1 := by
      by_contra! hall
      exact hno J.1 J.2.2 ⟨J.2.1, fun K hK hJK ↦ hall K hK hJK⟩
    obtain ⟨K, hKprop, hJK, hnotKJ⟩ := hex
    exact ⟨⟨K, hKprop, J.2.2.trans hJK⟩, lt_of_le_not_ge hJK hnotKJ⟩
  classical
  choose next hnext using hstep
  let seq : ℕ → {K : Ideal S // Q K} :=
    Nat.rec ⟨Submodule.colon (⊥ : Submodule S M) {x}, ⟨x, hx, rfl⟩, le_rfl⟩ fun _ cur ↦ next cur
  let f : ℕ → Ideal S := fun k ↦ (seq k).1
  have hstrict : ∀ k : ℕ, f k < f (k + 1) := fun k ↦ hnext (seq k)
  have hann : ∀ k : ℕ, IsModuleAnnihilatorIdeal S M (f k) := fun k ↦ by
    obtain ⟨y, _, heq⟩ := (seq k).2.1
    change IsModuleAnnihilatorIdeal S M (seq k).1
    rw [heq]
    exact colon_bot_isModuleAnnihilatorIdeal (Set.singleton_nonempty y)
  obtain ⟨N, hN⟩ := accOnMAnnihilators_iff.mp hacc f hann
    (monotone_nat_of_le_succ fun k ↦ (hstrict k).le)
  exact (hstrict N).ne (hN (N + 1) (Nat.le_succ N)).symm

private theorem exists_le_of_finset_inf_le_prime {ι : Type*} {s : Finset ι} {f : ι → Ideal S}
    {P : Ideal S} (hP : P.IsPrime) (hle : (⨅ i ∈ s, f i) ≤ P) :
    ∃ i ∈ s, f i ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top] at hle
    exact absurd (top_le_iff.mp hle) hP.ne_top
  | @insert a s' ha ih =>
    simp only [Finset.iInf_insert] at hle
    have hmul : f a * (⨅ i ∈ s', f i) ≤ P := Ideal.mul_le_inf.trans hle
    rcases hP.mul_le.mp hmul with hfa | hs'
    · exact ⟨a, Finset.mem_insert_self a s', hfa⟩
    · obtain ⟨i, his', hfi⟩ := ih hs'
      exact ⟨i, Finset.mem_insert_of_mem his', hfi⟩

/-- If `S` satisfies both a.c.c. and d.c.c. on its `M`-annihilator ideals, then the set of maximal
point annihilators of `M` is finite, and consequently `M` has very few zero-divisors. -/
theorem hasVeryFewZeroDivisors_of_acc_dcc (hacc : AccOnMAnnihilators S M)
    (hdcc : DccOnMAnnihilators S M) : HasVeryFewZeroDivisors S M := by
  let A : Ideal S → Prop :=
    fun I ↦ ∃ x : M, x ≠ 0 ∧ I = Submodule.colon (⊥ : Submodule S M) {x}
  let MaxA : Set (Ideal S) := {P : Ideal S | Maximal A P}
  have hMaxA_ass : ∀ P ∈ MaxA, P ∈ classicalAss S M :=
    fun _ hP ↦ maximal_elem_annihilator_mem_classicalAss hP
  have hMaxA_ann : ∀ P ∈ MaxA, IsModuleAnnihilatorIdeal S M P := fun P hP ↦ by
    obtain ⟨x, _, rfl⟩ := hP.prop
    exact colon_bot_isModuleAnnihilatorIdeal (Set.singleton_nonempty x)
  have hfin : MaxA.Finite := by
    by_contra hinf
    have hinf_coe : Infinite MaxA := Set.infinite_coe_iff.mpr hinf
    let g : ℕ ↪ MaxA := Infinite.natEmbedding MaxA
    let P : ℕ → Ideal S := fun n ↦ (g n).1
    have hPmax : ∀ n, P n ∈ MaxA := fun n ↦ (g n).2
    have hPinj : Function.Injective P := Subtype.val_injective.comp g.injective
    let d : ℕ → Ideal S := fun n ↦ ⨅ i ∈ Finset.range (n + 1), P i
    have hd_ann : ∀ n, IsModuleAnnihilatorIdeal S M (d n) := fun n ↦
      biInf_isModuleAnnihilatorIdeal ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
        fun i _ ↦ hMaxA_ann (P i) (hPmax i)
    have hd_anti : Antitone d := fun m n hmn ↦
      biInf_mono (Finset.range_mono (Nat.add_le_add_right hmn 1))
    obtain ⟨r, hr⟩ := dccOnMAnnihilators_iff.mp hdcc d hd_ann hd_anti
    have hdr : d r = d (r + 1) := (hr (r + 1) (Nat.le_succ r)).symm
    have hle : (⨅ i ∈ Finset.range (r + 1), P i) ≤ P (r + 1) := by
      change d r ≤ P (r + 1)
      rw [hdr]
      exact iInf₂_le (r + 1) (Finset.mem_range.mpr (Nat.lt_succ_self (r + 1)))
    have hPrime : (P (r + 1)).IsPrime :=
      (mem_classicalAss_iff.mp (hMaxA_ass (P (r + 1)) (hPmax (r + 1)))).1
    obtain ⟨i, hi, hPi_le⟩ := exists_le_of_finset_inf_le_prime hPrime hle
    have hi_lt : i < r + 1 := Finset.mem_range.mp hi
    have heq : P i = P (r + 1) :=
      le_antisymm hPi_le ((hPmax i).le_of_ge (hPmax (r + 1)).prop hPi_le)
    exact (ne_of_lt hi_lt) (hPinj heq)
  refine hasVeryFewZeroDivisors_iff.mpr ⟨hfin.toFinset, ?_, ?_⟩
  · intro P hP
    exact hMaxA_ass P (hfin.mem_toFinset.mp hP)
  · apply Set.Subset.antisymm
    · intro s hs
      obtain ⟨x, hx, hsx⟩ := mem_zeroDivisors_iff.mp hs
      obtain ⟨P, hle, hPmax⟩ := exists_maximal_elem_annihilator_ge hacc hx
      exact Set.mem_iUnion₂.mpr
        ⟨P, hfin.mem_toFinset.mpr hPmax, hle (mem_colon_bot_singleton_iff.mpr hsx)⟩
    · refine Set.iUnion₂_subset fun P hP ↦ ?_
      exact subset_zeroDivisors_of_mem_classicalAss (hMaxA_ass P (hfin.mem_toFinset.mp hP))

end VeryFewZeroDivisors

/-! ### Galois duality of annihilator ideals in a commutative semiring -/

section SelfAnnihilatorDuality

variable {S : Type*} [CommSemiring S]

private def idealDualAnnihilator (I : Ideal S) : Ideal S :=
  Submodule.colon (⊥ : Submodule S S) (I : Set S)

private theorem mem_idealDualAnnihilator_iff {I : Ideal S} {s : S} :
    s ∈ idealDualAnnihilator I ↔ ∀ a ∈ I, s * a = 0 := by
  simp only [idealDualAnnihilator, Submodule.mem_colon, SetLike.mem_coe, Submodule.mem_bot,
    smul_eq_mul]

private theorem idealDualAnnihilator_antitone : Antitone (idealDualAnnihilator (S := S)) := by
  intro I J hIJ s hs
  rw [mem_idealDualAnnihilator_iff] at hs ⊢
  exact fun a ha ↦ hs a (hIJ ha)

private theorem idealDualAnnihilator_isModuleAnnihilatorIdeal (I : Ideal S) :
    IsModuleAnnihilatorIdeal S S (idealDualAnnihilator I) :=
  colon_bot_isModuleAnnihilatorIdeal ⟨0, I.zero_mem⟩

private theorem idealDualAnnihilator_involutive {I : Ideal S}
    (hI : IsModuleAnnihilatorIdeal S S I) :
    idealDualAnnihilator (idealDualAnnihilator I) = I := by
  obtain ⟨_, X, _, rfl⟩ := isModuleAnnihilatorIdeal_iff.mp hI
  refine le_antisymm ?_ ?_
  · intro s hs
    rw [Submodule.mem_colon]
    intro x hx
    rw [Submodule.mem_bot, smul_eq_mul]
    have hx_dual : x ∈ idealDualAnnihilator (Submodule.colon (⊥ : Submodule S S) X) := by
      rw [mem_idealDualAnnihilator_iff]
      intro a ha
      have hax : a * x = 0 := (Submodule.mem_bot S).mp (Submodule.mem_colon.mp ha x hx)
      rwa [mul_comm]
    exact mem_idealDualAnnihilator_iff.mp hs x hx_dual
  · intro s hs
    rw [mem_idealDualAnnihilator_iff]
    intro a ha
    rw [mul_comm]
    exact mem_idealDualAnnihilator_iff.mp ha s hs

/-- In a commutative semiring `S`, the ascending chain condition on annihilator ideals implies the
descending chain condition on annihilator ideals via the Galois involution `I ↦ Ann(I)`. -/
theorem dccOnAnnihilators_of_accOnAnnihilators (hacc : AccOnMAnnihilators S S) :
    DccOnMAnnihilators S S := by
  rw [dccOnMAnnihilators_iff]
  intro f hf hanti
  let g : ℕ → Ideal S := fun n ↦ idealDualAnnihilator (f n)
  have hg_ann : ∀ n, IsModuleAnnihilatorIdeal S S (g n) :=
    fun n ↦ idealDualAnnihilator_isModuleAnnihilatorIdeal (f n)
  have hg_mono : Monotone g := fun m n hmn ↦ idealDualAnnihilator_antitone (hanti hmn)
  obtain ⟨N, hN⟩ := accOnMAnnihilators_iff.mp hacc g hg_ann hg_mono
  refine ⟨N, fun n hn ↦ ?_⟩
  calc
    f n = idealDualAnnihilator (g n) := (idealDualAnnihilator_involutive (hf n)).symm
    _ = idealDualAnnihilator (g N) := congrArg idealDualAnnihilator (hN n hn)
    _ = f N := idealDualAnnihilator_involutive (hf N)

/-- If a commutative semiring `S` has a.c.c. on its annihilator ideals, then `S` has very few
zero-divisors. -/
theorem hasVeryFewZeroDivisors_self_of_acc (hacc : AccOnMAnnihilators S S) :
    HasVeryFewZeroDivisors S S :=
  hasVeryFewZeroDivisors_of_acc_dcc hacc (dccOnAnnihilators_of_accOnAnnihilators hacc)

end SelfAnnihilatorDuality

/-! ### Kaplansky's associated-prime containment theorem, Property (A), and few zero-divisors -/

section KaplanskyAndFewZeroDivisors

/-- Every associated prime `P ∈ Ass(M)` of an `S`-semimodule `M` is subtractive. -/
theorem isSubtractive_of_mem_classicalAss {S M : Type*} [CommSemiring S] [AddCommMonoid M]
    [Module S M] {P : Ideal S} (hP : P ∈ classicalAss S M) :
    P.IsSubtractive := by
  obtain ⟨_, m, rfl⟩ := mem_classicalAss_iff.mp hP
  exact colon_bot_isSubtractive {m}

/-- Kaplansky's containment theorem for semimodules: if `M` has very few zero-divisors and an ideal
`I` of `S` satisfies `I ⊆ Z(M)`, then `I ≤ P` for some associated prime `P ∈ Ass(M)`. -/
theorem exists_mem_classicalAss_le_of_hasVeryFewZeroDivisors {S M : Type*} [CommSemiring S]
    [AddCommMonoid M] [Module S M] (hvf : HasVeryFewZeroDivisors S M) {I : Ideal S}
    (hI : (I : Set S) ⊆ zeroDivisors S M) :
    ∃ P ∈ classicalAss S M, I ≤ P := by
  obtain ⟨F, hFass, hZ⟩ := hasVeryFewZeroDivisors_iff.mp hvf
  rw [hZ] at hI
  obtain ⟨P, hPF, hIP⟩ := prime_avoidance_commSemiring_of_isPrime F id
    (fun Q hQ ↦ ⟨isSubtractive_of_mem_classicalAss (hFass Q hQ),
      (mem_classicalAss_iff.mp (hFass Q hQ)).1⟩) I hI
  exact ⟨P, hFass P hPF, hIP⟩

/-- If `S` has a.c.c. and d.c.c. on its `M`-annihilator ideals and `I` is an ideal of `S` with
`I ⊆ Z(M)`, then `I ≤ P` for some `P ∈ Ass(M)`. -/
theorem exists_mem_classicalAss_le_of_subset_zeroDivisors {S M : Type*} [CommSemiring S]
    [AddCommMonoid M] [Module S M] (hacc : AccOnMAnnihilators S M)
    (hdcc : DccOnMAnnihilators S M) {I : Ideal S}
    (hI : (I : Set S) ⊆ zeroDivisors S M) :
    ∃ P ∈ classicalAss S M, I ≤ P :=
  exists_mem_classicalAss_le_of_hasVeryFewZeroDivisors
    (hasVeryFewZeroDivisors_of_acc_dcc hacc hdcc) hI

/-- Every `S`-semimodule `M` with very few zero-divisors satisfies Property (A) (in fact, every
ideal contained in `Z(M)` — not just finitely generated ones — has a nonzero annihilator in `M`). -/
theorem hasPropertyA_of_hasVeryFewZeroDivisors {S M : Type*} [CommSemiring S] [AddCommMonoid M]
    [Module S M] (hvf : HasVeryFewZeroDivisors S M) :
    HasPropertyA S M := by
  rw [hasPropertyA_iff]
  intro I _ hI
  obtain ⟨P, hPass, hIP⟩ := exists_mem_classicalAss_le_of_hasVeryFewZeroDivisors hvf hI
  obtain ⟨m, hm, rfl⟩ := exists_ne_zero_colon_eq_of_mem_classicalAss hPass
  exact ⟨m, hm, fun s hs ↦ mem_colon_bot_singleton_iff.mp (hIP hs)⟩

/-- If `S` satisfies a.c.c. and d.c.c. on its `M`-annihilator ideals, then `M` has Property (A). -/
theorem hasPropertyA_of_acc_dcc {S M : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M]
    (hacc : AccOnMAnnihilators S M) (hdcc : DccOnMAnnihilators S M) :
    HasPropertyA S M :=
  hasPropertyA_of_hasVeryFewZeroDivisors (hasVeryFewZeroDivisors_of_acc_dcc hacc hdcc)

/-- Every commutative semiring `S` with very few zero-divisors has few zero-divisors, since every
associated prime in `Ass(S)` is an annihilator ideal and therefore subtractive. -/
theorem hasFewZeroDivisors_of_hasVeryFewZeroDivisors {S : Type*} [CommSemiring S]
    (hvf : HasVeryFewZeroDivisors S S) : HasFewZeroDivisors S := by
  obtain ⟨F, hFass, hZ⟩ := hasVeryFewZeroDivisors_iff.mp hvf
  exact hasFewZeroDivisors_iff.mpr ⟨F, fun P hP ↦
    ⟨(mem_classicalAss_iff.mp (hFass P hP)).1, isSubtractive_of_mem_classicalAss (hFass P hP)⟩, hZ⟩

/-- Every commutative semiring `S` with a.c.c. on its annihilator ideals has few zero-divisors. -/
theorem hasFewZeroDivisors_of_acc {S : Type*} [CommSemiring S] (hacc : AccOnMAnnihilators S S) :
    HasFewZeroDivisors S :=
  hasFewZeroDivisors_of_hasVeryFewZeroDivisors (hasVeryFewZeroDivisors_self_of_acc hacc)

end KaplanskyAndFewZeroDivisors

/-! ### Total quotient semiring, semi-locality, and Kasch semirings -/

section TotalQuotientAndKasch

/-- An element `s` of a commutative semiring `S` belongs to the canonical multiplicative submonoid
`nonZeroDivisors S` if and only if `s ∉ zeroDivisors S S`. Thus `Localization (nonZeroDivisors S)`
(and more generally any `Q` with `[IsFractionRing S Q]`) is the total quotient semiring `Q(S)`. -/
theorem mem_nonZeroDivisors_iff_notMem_zeroDivisors {S : Type*} [CommSemiring S] {s : S} :
    s ∈ nonZeroDivisors S ↔ s ∉ zeroDivisors S S := by
  rw [mem_nonZeroDivisors_iff, mem_zeroDivisors_iff]
  push Not
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨hl, _⟩ m hm hsm
    exact hm (hl m hsm)
  · intro h
    refine ⟨fun x hsx ↦ ?_, fun x hxs ↦ ?_⟩
    · by_contra hx
      exact h x hx hsx
    · by_contra hx
      rw [mul_comm] at hxs
      exact h x hx hxs

/-- The carrier of `nonZeroDivisors S` equals `(zeroDivisors S S)ᶜ`. -/
theorem coe_nonZeroDivisors_eq_compl_zeroDivisors (S : Type*) [CommSemiring S] :
    (nonZeroDivisors S : Set S) = (zeroDivisors S S)ᶜ := by
  ext s
  exact mem_nonZeroDivisors_iff_notMem_zeroDivisors

/-- Disjointness of a subset `A ⊆ S` from `nonZeroDivisors S` is equivalent to
`A ⊆ zeroDivisors S S`. -/
theorem disjoint_nonZeroDivisors_iff_subset_zeroDivisors {S : Type*} [CommSemiring S]
    {A : Set S} :
    Disjoint (nonZeroDivisors S : Set S) A ↔ A ⊆ zeroDivisors S S := by
  rw [coe_nonZeroDivisors_eq_compl_zeroDivisors, Set.disjoint_compl_left_iff_subset]

/-- If `Z(S) = ⋃ P ∈ F, P` where each `P ∈ F` is a subtractive prime ideal of `S`, and `Q` is a
total quotient semiring of `S` (`[IsFractionRing S Q]`), then every maximal ideal `m` of `Q` is the
extension `P.map (algebraMap S Q)` of some `P ∈ F`. -/
theorem exists_mem_finset_map_eq_of_isMaximal_isFractionRing {S Q : Type*} [CommSemiring S]
    [CommSemiring Q] [Algebra S Q] [IsFractionRing S Q]
    {F : Finset (Ideal S)} (hF : ∀ P ∈ F, P.IsPrime ∧ P.IsSubtractive)
    (hZ : zeroDivisors S S = ⋃ P ∈ F, (P : Set S))
    {m : Ideal Q} (hm : m.IsMaximal) :
    ∃ P ∈ F, m = P.map (algebraMap S Q) := by
  have hmPrime : m.IsPrime := hm.isPrime
  obtain ⟨hunderPrime, hdisj⟩ :=
    (IsLocalization.isPrime_iff_isPrime_disjoint (nonZeroDivisors S) Q m).mp hmPrime
  have hsub : ((m.under S : Ideal S) : Set S) ⊆ ⋃ P ∈ F, (P : Set S) := by
    rw [← hZ]
    exact disjoint_nonZeroDivisors_iff_subset_zeroDivisors.mp hdisj
  obtain ⟨P, hPF, hle⟩ := prime_avoidance_commSemiring_of_isPrime F id
    (fun R hR ↦ ⟨(hF R hR).2, (hF R hR).1⟩) (m.under S) hsub
  have hPdisj : Disjoint (nonZeroDivisors S : Set S) (P : Set S) := by
    rw [disjoint_nonZeroDivisors_iff_subset_zeroDivisors, hZ]
    exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨P, hPF, hx⟩
  have hmapPrime : (P.map (algebraMap S Q)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (nonZeroDivisors S) Q P (hF P hPF).1 hPdisj
  have hle_map : m ≤ P.map (algebraMap S Q) := by
    calc
      m = (m.under S).map (algebraMap S Q) :=
          (IsLocalization.map_under (nonZeroDivisors S) Q m).symm
      _ ≤ P.map (algebraMap S Q) := Ideal.map_mono hle
  exact ⟨P, hPF, hm.eq_of_le hmapPrime.ne_top hle_map⟩

/-- Davis' theorem for commutative semirings: if `S` has few zero-divisors, then any total quotient
semiring `Q` of `S` (`[IsFractionRing S Q]`) is semi-local. -/
theorem isSemilocal_of_hasFewZeroDivisors {S Q : Type*} [CommSemiring S] [CommSemiring Q]
    [Algebra S Q] [IsFractionRing S Q] (hfzd : HasFewZeroDivisors S) :
    IsSemilocal Q := by
  obtain ⟨F, hF, hZ⟩ := hasFewZeroDivisors_iff.mp hfzd
  rw [isSemilocal_iff]
  refine (F.finite_toSet.image fun P : Ideal S ↦ P.map (algebraMap S Q)).subset fun m hm ↦ ?_
  obtain ⟨P, hPF, rfl⟩ := exists_mem_finset_map_eq_of_isMaximal_isFractionRing hF hZ hm
  exact ⟨P, hPF, rfl⟩

/-- Specialization of Davis' theorem to the canonical total quotient semiring
`Localization (nonZeroDivisors S)`. -/
theorem isSemilocal_localization_of_hasFewZeroDivisors {S : Type*} [CommSemiring S]
    (hfzd : HasFewZeroDivisors S) :
    IsSemilocal (Localization (nonZeroDivisors S)) :=
  isSemilocal_of_hasFewZeroDivisors hfzd

/-- Localization of a principal annihilator ideal: if `U ≤ nonZeroDivisors S` is a multiplicative
submonoid of a commutative semiring `S` and `Q` is a localization of `S` at `U`, then for every
`x : S`, the extended ideal `Ann_S(x) · Q` equals `Ann_Q(x / 1)`. -/
theorem map_colon_bot_singleton_eq_colon_bot_algebraMap {S Q : Type*} [CommSemiring S]
    (U : Submonoid S) (hU : U ≤ nonZeroDivisors S)
    [CommSemiring Q] [Algebra S Q] [IsLocalization U Q] (x : S) :
    (Submodule.colon (⊥ : Submodule S S) {x}).map (algebraMap S Q) =
      Submodule.colon (⊥ : Submodule Q Q) {algebraMap S Q x} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, mem_colon_bot_singleton_iff, smul_eq_mul, ← map_mul]
    rw [mem_colon_bot_singleton_iff, smul_eq_mul] at hs
    rw [hs, map_zero]
  · intro q hq
    obtain ⟨s, u, rfl⟩ := IsLocalization.exists_mk'_eq U q
    rw [mem_colon_bot_singleton_iff, smul_eq_mul, ← IsLocalization.mk'_one (M := U) Q x,
      ← IsLocalization.mk'_mul, mul_one, IsLocalization.mk'_eq_zero_iff] at hq
    obtain ⟨t, ht⟩ := hq
    have ht_nzd : (t : S) ∈ nonZeroDivisors S := hU t.2
    have hsx : s * x = 0 := (mem_nonZeroDivisors_iff.mp ht_nzd).1 (s * x) ht
    have hsAnn : s ∈ Submodule.colon (⊥ : Submodule S S) {x} := by
      rw [mem_colon_bot_singleton_iff, smul_eq_mul]
      exact hsx
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap S Q) hsAnn)

/-- Specialization of principal-annihilator localization to `Localization U`. -/
theorem localization_map_colon_bot_singleton_eq {S : Type*} [CommSemiring S]
    (U : Submonoid S) (hU : U ≤ nonZeroDivisors S) (x : S) :
    (Submodule.colon (⊥ : Submodule S S) {x}).map (algebraMap S (Localization U)) =
      Submodule.colon (⊥ : Submodule (Localization U) (Localization U))
        {algebraMap S (Localization U) x} :=
  map_colon_bot_singleton_eq_colon_bot_algebraMap U hU x

/-- Characterization of `zeroDivisors Q Q` in a localization `Q` of `S` at `U ≤ nonZeroDivisors S`:
a fraction `mk' Q s u` is a zero-divisor in `Q` if and only if `s` is a zero-divisor in `S`. -/
theorem mk'_mem_zeroDivisors_iff {S Q : Type*} [CommSemiring S]
    (U : Submonoid S) (hU : U ≤ nonZeroDivisors S)
    [CommSemiring Q] [Algebra S Q] [IsLocalization U Q] (s : S) (u : U) :
    IsLocalization.mk' Q s u ∈ zeroDivisors Q Q ↔ s ∈ zeroDivisors S S := by
  constructor
  · intro hq
    obtain ⟨w, hw_ne, hmul⟩ := mem_zeroDivisors_iff.mp hq
    obtain ⟨r, v, rfl⟩ := IsLocalization.exists_mk'_eq U w
    rw [smul_eq_mul, ← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hmul
    obtain ⟨t, ht⟩ := hmul
    have hsr : s * r = 0 := (mem_nonZeroDivisors_iff.mp (hU t.2)).1 (s * r) ht
    have hr_ne : r ≠ 0 := IsLocalization.ne_zero_of_mk'_ne_zero hw_ne
    exact mem_zeroDivisors_iff.mpr ⟨r, hr_ne, by rwa [smul_eq_mul]⟩
  · intro hs
    obtain ⟨r, hr_ne, hsr⟩ := mem_zeroDivisors_iff.mp hs
    rw [smul_eq_mul] at hsr
    have hmap_r_ne : algebraMap S Q r ≠ 0 := by
      intro h0
      rw [← IsLocalization.mk'_one (M := U) Q r, IsLocalization.mk'_eq_zero_iff] at h0
      obtain ⟨t, ht⟩ := h0
      exact hr_ne ((mem_nonZeroDivisors_iff.mp (hU t.2)).1 r ht)
    refine mem_zeroDivisors_iff.mpr ⟨algebraMap S Q r, hmap_r_ne, ?_⟩
    rw [smul_eq_mul, ← IsLocalization.mk'_one (M := U) Q r, ← IsLocalization.mk'_mul, mul_one,
      hsr, IsLocalization.mk'_zero]

/-- Faith's theorem for commutative semirings: if a commutative semiring `S` has a.c.c. on its
annihilator ideals, then any total quotient semiring `Q` of `S` (`[IsFractionRing S Q]`) is a
semi-local Kasch semiring having very few zero-divisors. -/
theorem isSemilocal_and_isKaschSemiring_and_hasVeryFewZeroDivisors_of_acc
    {S Q : Type*} [CommSemiring S] [CommSemiring Q] [Algebra S Q] [IsFractionRing S Q]
    (hacc : AccOnMAnnihilators S S) :
    IsSemilocal Q ∧ IsKaschSemiring Q ∧ HasVeryFewZeroDivisors Q Q := by
  classical
  have hvfS : HasVeryFewZeroDivisors S S := hasVeryFewZeroDivisors_self_of_acc hacc
  have hfzdS : HasFewZeroDivisors S := hasFewZeroDivisors_of_hasVeryFewZeroDivisors hvfS
  obtain ⟨F, hFass, hZS⟩ := hasVeryFewZeroDivisors_iff.mp hvfS
  have hF : ∀ P ∈ F, P.IsPrime ∧ P.IsSubtractive := fun P hP ↦
    ⟨(mem_classicalAss_iff.mp (hFass P hP)).1, isSubtractive_of_mem_classicalAss (hFass P hP)⟩
  have hsemi : IsSemilocal Q := isSemilocal_of_hasFewZeroDivisors hfzdS
  have hmap_ass : ∀ P ∈ F, P.map (algebraMap S Q) ∈ classicalAss Q Q := fun P hPF ↦ by
    have hPprime : P.IsPrime := (hF P hPF).1
    have hPdisj : Disjoint (nonZeroDivisors S : Set S) (P : Set S) := by
      rw [disjoint_nonZeroDivisors_iff_subset_zeroDivisors, hZS]
      exact fun x hx ↦ Set.mem_iUnion₂.mpr ⟨P, hPF, hx⟩
    have hQprime : (P.map (algebraMap S Q)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (nonZeroDivisors S) Q P hPprime hPdisj
    obtain ⟨ _, x, rfl⟩ := mem_classicalAss_iff.mp (hFass P hPF)
    refine mem_classicalAss_iff.mpr
      ⟨hQprime, algebraMap S Q x,
        map_colon_bot_singleton_eq_colon_bot_algebraMap (nonZeroDivisors S) le_rfl x⟩
  have hkasch : IsKaschSemiring Q := by
    rw [isKaschSemiring_iff]
    intro m hm
    obtain ⟨P, hPF, rfl⟩ := exists_mem_finset_map_eq_of_isMaximal_isFractionRing hF hZS hm
    exact (mem_classicalAss_iff.mp (hmap_ass P hPF)).2
  have hvfQ : HasVeryFewZeroDivisors Q Q := by
    refine hasVeryFewZeroDivisors_iff.mpr
      ⟨F.image fun P : Ideal S ↦ P.map (algebraMap S Q), ?_, ?_⟩
    · intro J hJ
      obtain ⟨P, hPF, rfl⟩ := Finset.mem_image.mp hJ
      exact hmap_ass P hPF
    · apply Set.Subset.antisymm
      · intro q hq
        obtain ⟨s, u, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors S) q
        have hs : s ∈ zeroDivisors S S :=
          (mk'_mem_zeroDivisors_iff (nonZeroDivisors S) le_rfl s u).mp hq
        rw [hZS] at hs
        obtain ⟨P, hPF, hsP⟩ := Set.mem_iUnion₂.mp hs
        refine Set.mem_iUnion₂.mpr
          ⟨P.map (algebraMap S Q), Finset.mem_image_of_mem _ hPF, ?_⟩
        rw [IsLocalization.mk'_eq_mul_mk'_one]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap S Q) hsP)
      · refine Set.iUnion₂_subset fun J hJ ↦ ?_
        obtain ⟨P, hPF, rfl⟩ := Finset.mem_image.mp hJ
        exact subset_zeroDivisors_of_mem_classicalAss (hmap_ass P hPF)
  exact ⟨hsemi, hkasch, hvfQ⟩

/-- Specialization of Faith's theorem to the canonical total quotient semiring
`Localization (nonZeroDivisors S)`. -/
theorem localization_isSemilocal_and_isKaschSemiring_and_hasVeryFewZeroDivisors_of_acc
    {S : Type*} [CommSemiring S] (hacc : AccOnMAnnihilators S S) :
    IsSemilocal (Localization (nonZeroDivisors S)) ∧
      IsKaschSemiring (Localization (nonZeroDivisors S)) ∧
      HasVeryFewZeroDivisors (Localization (nonZeroDivisors S))
        (Localization (nonZeroDivisors S)) :=
  isSemilocal_and_isKaschSemiring_and_hasVeryFewZeroDivisors_of_acc hacc

end TotalQuotientAndKasch

/-! ### Associated-prime union over Noetherian commutative semirings -/

section NoetherianZeroDivisors

/-- Every `S`-semimodule `M` over a Noetherian semiring `S` satisfies `AccOnMAnnihilators S M`. -/
theorem accOnMAnnihilators_of_isNoetherianRing (S M : Type*) [Semiring S] [IsNoetherianRing S]
    [AddCommMonoid M] [Module S M] :
    AccOnMAnnihilators S M := by
  rw [accOnMAnnihilators_iff]
  intro f _ hmono
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian S S) ⟨f, hmono⟩
  exact ⟨N, fun n hn ↦ (hN n hn).symm⟩

/-- Over any commutative semiring `S` satisfying `AccOnMAnnihilators S M`, the set `Z(M)` of
zero-divisors on `M` equals `⋃ P ∈ Ass(M), P`. -/
theorem zeroDivisors_eq_biUnion_classicalAss_of_acc {S M : Type*} [CommSemiring S]
    [AddCommMonoid M] [Module S M] (hacc : AccOnMAnnihilators S M) :
    zeroDivisors S M = ⋃ P ∈ classicalAss S M, (P : Set S) := by
  apply Set.Subset.antisymm
  · intro s hs
    obtain ⟨x, hx, hsx⟩ := mem_zeroDivisors_iff.mp hs
    obtain ⟨P, hle, hPmax⟩ := exists_maximal_elem_annihilator_ge hacc hx
    exact Set.mem_iUnion₂.mpr
      ⟨P, maximal_elem_annihilator_mem_classicalAss hPmax,
        hle (mem_colon_bot_singleton_iff.mpr hsx)⟩
  · exact Set.iUnion₂_subset fun _ hP ↦ subset_zeroDivisors_of_mem_classicalAss hP

/-- Over a Noetherian commutative semiring `S`, for every `S`-semimodule `M`, the set `Z(M)` of
zero-divisors on `M` is the union `⋃ P ∈ Ass(M), P` of its associated prime ideals. -/
theorem zeroDivisors_eq_biUnion_classicalAss_of_isNoetherianRing {S M : Type*} [CommSemiring S]
    [IsNoetherianRing S] [AddCommMonoid M] [Module S M] :
    zeroDivisors S M = ⋃ P ∈ classicalAss S M, (P : Set S) :=
  zeroDivisors_eq_biUnion_classicalAss_of_acc (accOnMAnnihilators_of_isNoetherianRing S M)

end NoetherianZeroDivisors

end Papers.arxiv_2411_10725
