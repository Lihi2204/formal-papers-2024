module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro García-Sánchez, Salvatore Tringali,
   "Semigroups of ideals and isomorphism problems", arXiv:2410.15622,
   https://arxiv.org/abs/2410.15622, DOI: https://doi.org/10.1090/proc/17122. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15622.Prelim

import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Section 3: Ideal Semigroup Isomorphisms for Strongly Archimedean Duo Monoids

This module formalizes the first part of Section 3 (`\label{lem:els-principal-div-closed}`
through `\label{th:isom-ideals-sp}`) of García-Sánchez and Tringali, *Semigroups of ideals and
isomorphism problems* (`arXiv:2410.15622`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- Lemma 16: `semigroupDvd_idealSemigroup_subset`,
  `semigroupDvd_idealSemigroup_le`, `idealSemigroup_ppow_subset_of_mem_divisorClosedClosure`,
  `idealSemigroup_pow_subset_of_mem_divisorClosedClosure`.
- Proposition 17:
  `isStronglyArchimedean_iff_forall_nonTrivial_divClosed_contains_principal`,
  `isStronglyArchimedean_iff_forall_nonTrivial_divClosed_contains_idealSpan`.
- Theorem 18: `mulEquiv_idealSemigroup_maps_principal`,
  `principalIdealEquiv_of_idealSemigroupEquiv`, `reducedQuotientMulEquiv_of_idealSemigroupEquiv`,
  `reducedQuotient_nonempty_mulEquiv_of_idealSemigroup`.
- Non-vacuity witness: `isStronglyArchimedean_multiplicative_nat`,
  `idealSemigroup_isom_nonvacuous`.

## Source correspondence

- `main.tex` (arXiv:2410.15622), Section 3:
  - Lemma 16
  - Proposition 17
  - Theorem 18

## Formalization Notes

None in Section 3 (Lemma 16 through Theorem 18).
-/

public section

namespace Papers.arxiv_2410_15622

open scoped Pointwise

/-! ### Lemma 16: Divisibility and Divisor-Closed Closures in Ideal Semigroups -/

section Lemma16

private lemma idealSemigroup_mul_subset_left {S : Type*} [Semigroup S]
    (I J : IdealSemigroup S) : ((I * J : IdealSemigroup S) : Set S) ⊆ (I : Set S) :=
  fun _ hz ↦ let ⟨_, hx, y, _, hy⟩ := IdealSemigroup.mem_mul.mp hz; hy ▸ I.mul_mem_right hx y

private lemma idealSemigroup_mul_subset_right {S : Type*} [Semigroup S]
    (I J : IdealSemigroup S) : ((I * J : IdealSemigroup S) : Set S) ⊆ (J : Set S) :=
  fun _ hz ↦ let ⟨x, _, _, hy, hx⟩ := IdealSemigroup.mem_mul.mp hz; hx ▸ J.mul_mem_left x hy

/-- If `I` divides `J` in `IdealSemigroup S`, then `(J : Set S) ⊆ (I : Set S)`. -/
theorem semigroupDvd_idealSemigroup_subset {S : Type*} [Semigroup S]
    {I J : IdealSemigroup S} (h : SemigroupDvd I J) : (J : Set S) ⊆ (I : Set S) := by
  obtain ⟨U, V, hUV⟩ := semigroupDvd_iff_unitization.mp h
  rcases Unitization.eq_one_or_exists_coe U with rfl | ⟨H₁, rfl⟩ <;>
    rcases Unitization.eq_one_or_exists_coe V with rfl | ⟨H₂, rfl⟩
  · rw [one_mul, mul_one, Unitization.coe_inj] at hUV; rw [hUV]
  · rw [one_mul, ← Unitization.coe_mul, Unitization.coe_inj] at hUV
    rw [hUV]; exact idealSemigroup_mul_subset_left I H₂
  · rw [mul_one, ← Unitization.coe_mul, Unitization.coe_inj] at hUV
    rw [hUV]; exact idealSemigroup_mul_subset_right H₁ I
  · rw [← Unitization.coe_mul, ← Unitization.coe_mul, Unitization.coe_inj] at hUV
    rw [hUV]
    exact (idealSemigroup_mul_subset_left (H₁ * I) H₂).trans
      (idealSemigroup_mul_subset_right H₁ I)

/-- Order form of divisibility in `IdealSemigroup S`: divisibility reverses inclusion. -/
theorem semigroupDvd_idealSemigroup_le {S : Type*} [Semigroup S]
    {I J : IdealSemigroup S} (h : SemigroupDvd I J) : J ≤ I :=
  semigroupDvd_idealSemigroup_subset h

private lemma ppow_mem_subsemigroup {S : Type*} [Semigroup S] {M : Subsemigroup S}
    {x : S} (hx : x ∈ M) (n : ℕ+) : Semigroup.ppow x n ∈ M := by
  induction n using PNat.recOn with
  | one => simpa only [Semigroup.ppow_one] using hx
  | succ k ih => rw [Semigroup.ppow_succ]; exact M.mul_mem ih hx

/-- Every element `J` of the divisor-closed closure of `{I}` in `IdealSemigroup S` contains
`Semigroup.ppow I n` for some `n : ℕ+`. -/
theorem idealSemigroup_ppow_subset_of_mem_divisorClosedClosure {S : Type*} [Semigroup S]
    {I J : IdealSemigroup S} (hJ : J ∈ divisorClosedClosure (IdealSemigroup S) {I}) :
    ∃ n : ℕ+, ((Semigroup.ppow I n : IdealSemigroup S) : Set S) ⊆ (J : Set S) := by
  have hJu : J ∈ (divisorClosedClosure (IdealSemigroup S) {I} : Set (IdealSemigroup S)) := hJ
  rw [coe_divisorClosedClosure_eq_iUnion, Set.mem_iUnion] at hJu
  obtain ⟨k, hk⟩ := hJu
  suffices h : ∀ (m : ℕ) (K : IdealSemigroup S),
      K ∈ divClosedStep (IdealSemigroup S) {I} m →
      ∃ n : ℕ+, ((Semigroup.ppow I n : IdealSemigroup S) : Set S) ⊆ (K : Set S) from
    h k J hk
  intro m; induction m with
  | zero =>
    intro K hK; rw [divClosedStep_zero, Set.mem_singleton_iff] at hK; subst hK
    exact ⟨1, by rw [Semigroup.ppow_one]⟩
  | succ m ih =>
    intro K hK; rw [divClosedStep_succ, SetLike.mem_coe] at hK
    induction hK using Subsemigroup.closure_induction with
    | mem L hL =>
      obtain ⟨L', hL', hLL'⟩ := hL; obtain ⟨n, hn⟩ := ih L' hL'
      exact ⟨n, hn.trans (semigroupDvd_idealSemigroup_subset hLL')⟩
    | mul A B _ _ hA hB =>
      obtain ⟨n₁, hn₁⟩ := hA; obtain ⟨n₂, hn₂⟩ := hB; refine ⟨n₁ + n₂, ?_⟩
      rw [Semigroup.ppow_add, IdealSemigroup.coe_mul]; exact Set.mul_subset_mul hn₁ hn₂

/-- Monoid power form: in a monoid `H`, `J ∈ ⟦{I}⟧` implies
`((I ^ (n : ℕ) : IdealSemigroup H) : Set H) ⊆ (J : Set H)` for some `n : ℕ+`. -/
theorem idealSemigroup_pow_subset_of_mem_divisorClosedClosure {H : Type*} [Monoid H]
    {I J : IdealSemigroup H} (hJ : J ∈ divisorClosedClosure (IdealSemigroup H) {I}) :
    ∃ n : ℕ+, ((I ^ (n : ℕ) : IdealSemigroup H) : Set H) ⊆ (J : Set H) := by
  obtain ⟨n, hn⟩ := idealSemigroup_ppow_subset_of_mem_divisorClosedClosure hJ
  exact ⟨n, by rwa [← Semigroup.ppow_eq_pow]⟩

/-- Setwise power form in a monoid `H`: `J ∈ ⟦{I}⟧` implies
`(I : Set H) ^ (n : ℕ) ⊆ (J : Set H)` for some `n : ℕ+`. -/
theorem idealSemigroup_set_pow_subset_of_mem_divisorClosedClosure {H : Type*} [Monoid H]
    {I J : IdealSemigroup H} (hJ : J ∈ divisorClosedClosure (IdealSemigroup H) {I}) :
    ∃ n : ℕ+, (I : Set H) ^ (n : ℕ) ⊆ (J : Set H) := by
  obtain ⟨n, hn⟩ := idealSemigroup_pow_subset_of_mem_divisorClosedClosure hJ
  exact ⟨n, by rwa [← IdealSemigroup.coe_ppow]⟩

end Lemma16

/-! ### Proposition 17: Characterization of Strongly Archimedean Duo Monoids -/

section Proposition17

private lemma mem_idealSemigroup_pow_iff_exists_list {H : Type*} [Monoid H]
    {I : IdealSemigroup H} {k : ℕ+} {z : H} :
    z ∈ (I ^ (k : ℕ) : IdealSemigroup H) ↔
      ∃ l : List H, l.length = (k : ℕ) ∧ (∀ b ∈ l, b ∈ I) ∧ l.prod = z := by
  induction k using PNat.recOn generalizing z with
  | one =>
    rw [PNat.one_coe, pow_one]; constructor
    · intro hz; exact ⟨[z], rfl, fun b hb ↦ (List.mem_singleton.mp hb) ▸ hz, List.prod_singleton⟩
    · rintro ⟨l, hl, hmem, rfl⟩
      cases l with
      | nil => cases hl
      | cons b l' => cases l' with
        | nil => simpa only [List.prod_singleton] using hmem b List.mem_cons_self
        | cons _ _ => cases hl
  | succ m ih =>
    rw [PNat.add_coe, PNat.one_coe, pow_succ', IdealSemigroup.mem_mul]; constructor
    · rintro ⟨a, ha, w, hw, rfl⟩; obtain ⟨l, hl, hmem, rfl⟩ := ih.mp hw
      exact ⟨a :: l, by simp [hl], fun b hb ↦
        (List.mem_cons.mp hb).elim (fun h ↦ h ▸ ha) (hmem b), List.prod_cons⟩
    · rintro ⟨l, hl, hmem, rfl⟩; cases l with
      | nil => cases hl
      | cons a l' =>
        have hl' : l'.length = (m : ℕ) := by
          simpa only [List.length_cons, Nat.add_right_cancel_iff] using hl
        refine ⟨a, hmem a List.mem_cons_self, l'.prod,
          ih.mpr ⟨l', hl', fun b hb ↦ hmem b (List.mem_cons_of_mem a hb), rfl⟩, List.prod_cons⟩

/-- A subsemigroup `M` of `IdealSemigroup S` contains `principalIdealSubsemigroup S` iff it
contains every `idealSpan S {a} _` for `a : S`. -/
theorem principalIdealSubsemigroup_le_iff_forall_idealSpan_mem {S : Type*} [Semigroup S]
    (M : Subsemigroup (IdealSemigroup S)) :
    principalIdealSubsemigroup S ≤ M ↔
      ∀ a : S, idealSpan S {a} (Set.singleton_nonempty a) ∈ M := by
  constructor
  · intro h a
    exact h (principalIdealSubsemigroup_def S ▸
      Subsemigroup.subset_closure (isPrincipalTwoSidedIdeal_iff.mpr ⟨a, rfl⟩))
  · intro h; rw [principalIdealSubsemigroup_def, Subsemigroup.closure_le]
    rintro I hI; obtain ⟨a, rfl⟩ := isPrincipalTwoSidedIdeal_iff.mp hI; exact h a

/-- A duo monoid `H` has a trivial ideal semigroup iff every element of `H` is a unit. -/
theorem subsingleton_idealSemigroup_iff_forall_isUnit {H : Type*} [Monoid H] (hH : IsDuo H) :
    Subsingleton (IdealSemigroup H) ↔ ∀ x : H, IsUnit x := by
  refine ⟨fun _ ↦ ?_, fun hu ↦ ?_⟩
  · by_contra hne; exact nonUnitsIdeal_ne_one H hH hne (Subsingleton.elim _ 1)
  · exact subsingleton_of_forall_eq 1 fun I ↦
      let ⟨x, hx⟩ := I.coe_nonempty; idealSemigroup_eq_one_of_mem_isUnit hx (hu x)

/-- If a duo monoid `H` has a non-unit, then `principalIdealSubsemigroup H` is nontrivial. -/
theorem nontrivial_principalIdealSubsemigroup_of_not_forall_isUnit {H : Type*} [Monoid H]
    (hH : IsDuo H) (hne : ¬ ∀ x : H, IsUnit x) :
    Nontrivial (principalIdealSubsemigroup H) := by
  have : IsDedekindFiniteMonoid H := isDedekindFiniteMonoid_of_duo hH
  obtain ⟨a, ha⟩ := not_forall.mp hne
  have haP : idealSpan H {a} (Set.singleton_nonempty a) ∈ principalIdealSubsemigroup H :=
    principalIdealSubsemigroup_def H ▸
      Subsemigroup.subset_closure (isPrincipalTwoSidedIdeal_iff.mpr ⟨a, rfl⟩)
  have hne1 : idealSpan H {a} (Set.singleton_nonempty a) ≠ 1 := by
    intro h1
    have hmem : (1 : H) ∈ idealSpan H {a} (Set.singleton_nonempty a) :=
      h1 ▸ IdealSemigroup.mem_one 1
    rw [← SetLike.mem_coe, coe_idealSpan_singleton_of_duo hH a, Set.mem_range] at hmem
    obtain ⟨v, hv⟩ := hmem; exact ha (IsUnit.mul_iff.mp (hv.symm ▸ isUnit_one)).1
  exact ⟨⟨⟨idealSpan H {a} (Set.singleton_nonempty a), haP⟩,
    ⟨1, one_mem_principalIdealSubsemigroup H⟩, fun h ↦ hne1 (congrArg Subtype.val h)⟩⟩

/-- In a duo monoid `H`, `principalIdealSubsemigroup H` is nontrivial iff `IdealSemigroup H`
is nontrivial. -/
theorem nontrivial_principalIdealSubsemigroup_iff {H : Type*} [Monoid H] (hH : IsDuo H) :
    Nontrivial (principalIdealSubsemigroup H) ↔ Nontrivial (IdealSemigroup H) := by
  refine ⟨fun h ↦ @Function.Injective.nontrivial _ _ h _ Subtype.coe_injective, fun h ↦ ?_⟩
  have hne : ¬ ∀ x : H, IsUnit x := by
    rw [← subsingleton_idealSemigroup_iff_forall_isUnit hH]
    exact not_subsingleton_iff_nontrivial.mpr h
  exact nontrivial_principalIdealSubsemigroup_of_not_forall_isUnit hH hne

/-- A duo monoid `H` is strongly Archimedean iff every nontrivial divisor-closed subsemigroup of
`IdealSemigroup H` contains `principalIdealSubsemigroup H`. -/
theorem isStronglyArchimedean_iff_forall_nonTrivial_divClosed_contains_principal
    {H : Type*} [Monoid H] (hH : IsDuo H) :
    IsStronglyArchimedean H ↔
      ∀ M : Subsemigroup (IdealSemigroup H), Nontrivial M →
        IsDivisorClosed (IdealSemigroup H) M → principalIdealSubsemigroup H ≤ M := by
  constructor
  · intro hSA M _ hMdc
    rw [principalIdealSubsemigroup_le_iff_forall_idealSpan_mem]; intro a
    obtain ⟨⟨m, hm⟩⟩ := (inferInstance : Nonempty M)
    have h1M : (1 : IdealSemigroup H) ∈ M := hMdc.one_mem ⟨m, hm⟩
    obtain ⟨⟨I, hIM⟩, hIne_sub⟩ := exists_ne (⟨1, h1M⟩ : M)
    have hIne : I ≠ 1 := fun h ↦ hIne_sub (Subtype.ext h)
    have hIdisj : ∀ x ∈ I, ¬ IsUnit x := fun x hx hu ↦
      Set.disjoint_left.mp ((idealSemigroup_ne_one_iff_disjoint_units I).mp hIne) hx hu
    obtain ⟨k, hk⟩ := isStronglyArchimedean_monoid_iff.mp hSA a
    have hsub : (I ^ (k : ℕ) : IdealSemigroup H) ≤
        idealSpan H {a} (Set.singleton_nonempty a) := by
      intro z hz; obtain ⟨l, hl, hmem, rfl⟩ := mem_idealSemigroup_pow_iff_exists_list.mp hz
      obtain ⟨u, v, huv⟩ := hk l hl fun b hb ↦ hIdisj b (hmem b hb)
      exact mem_idealSpan_monoid_iff.mpr ⟨a, Set.mem_singleton a, u, v, huv⟩
    let X : Set H := {x : H | a * x ∈ (I ^ (k : ℕ) : IdealSemigroup H)}
    have hX : X.Nonempty := by
      obtain ⟨z, hz⟩ := (I ^ (k : ℕ) : IdealSemigroup H).coe_nonempty
      have hza : z ∈ idealSpan H {a} (Set.singleton_nonempty a) := hsub hz
      rw [← SetLike.mem_coe, coe_idealSpan_singleton_of_duo hH a, Set.mem_range] at hza
      obtain ⟨x, rfl⟩ := hza; exact ⟨x, hz⟩
    have hmul : idealSpan H {a} (Set.singleton_nonempty a) * idealSpan H X hX = I ^ (k : ℕ) := by
      rw [idealSpan_mul_idealSpan_of_duo hH]; apply le_antisymm
      · rw [idealSpan_le_iff]; rintro _ ⟨a', ha', x, hx, rfl⟩
        rw [Set.mem_singleton_iff] at ha'; subst ha'; exact hx
      · intro z hz; have hza : z ∈ idealSpan H {a} (Set.singleton_nonempty a) := hsub hz
        rw [← SetLike.mem_coe, coe_idealSpan_singleton_of_duo hH a, Set.mem_range] at hza
        obtain ⟨x, rfl⟩ := hza
        exact subset_idealSpan ((Set.singleton_nonempty a).mul hX) ⟨a, rfl, x, hz, rfl⟩
    have hIkM : (I ^ (k : ℕ) : IdealSemigroup H) ∈ M := by
      rw [← Semigroup.ppow_eq_pow]; exact ppow_mem_subsemigroup hIM k
    have hdvd : SemigroupDvd (idealSpan H {a} (Set.singleton_nonempty a))
        (I ^ (k : ℕ) : IdealSemigroup H) :=
      semigroupDvd_monoid_iff.mpr ⟨1, idealSpan H X hX, by rw [one_mul, hmul]⟩
    exact (isDivisorClosed_iff.mp hMdc) hdvd hIkM
  · intro hM
    by_cases hgrp : ∀ x : H, IsUnit x
    · rw [isStronglyArchimedean_monoid_iff]; intro a; refine ⟨1, fun l hl hnu ↦ ?_⟩
      cases l with
      | nil => cases hl
      | cons b _ => exact absurd (hgrp b) (hnu b List.mem_cons_self)
    · let N := nonUnitsIdeal H hH hgrp
      let M := divisorClosedClosure (IdealSemigroup H) {N}
      have hMdc : IsDivisorClosed (IdealSemigroup H) M :=
        isDivisorClosed_divisorClosedClosure {N}
      have h1M : (1 : IdealSemigroup H) ∈ M :=
        hMdc.one_mem (nonempty_divisorClosedClosure (Set.singleton_nonempty N))
      have hNM : N ∈ M := subset_divisorClosedClosure {N} rfl
      have hMnt : Nontrivial M :=
        ⟨⟨⟨N, hNM⟩, ⟨1, h1M⟩, fun h ↦ nonUnitsIdeal_ne_one H hH hgrp (congrArg Subtype.val h)⟩⟩
      have hPM : principalIdealSubsemigroup H ≤ M := hM M hMnt hMdc
      rw [isStronglyArchimedean_monoid_iff]; intro a
      have haM : idealSpan H {a} (Set.singleton_nonempty a) ∈ M :=
        (principalIdealSubsemigroup_le_iff_forall_idealSpan_mem M).mp hPM a
      obtain ⟨k, hk⟩ := idealSemigroup_pow_subset_of_mem_divisorClosedClosure haM
      refine ⟨k, fun l hl hnu ↦ ?_⟩
      have hlN : l.prod ∈ (N ^ (k : ℕ) : IdealSemigroup H) :=
        mem_idealSemigroup_pow_iff_exists_list.mpr
          ⟨l, hl, fun b hb ↦ mem_nonUnitsIdeal_iff.mpr (hnu b hb), rfl⟩
      obtain ⟨x, hx, u, v, huv⟩ := mem_idealSpan_monoid_iff.mp (hk hlN)
      rw [Set.mem_singleton_iff] at hx; subst hx; exact ⟨u, v, huv⟩

/-- Generator form: `H` is strongly Archimedean iff every nontrivial divisor-closed subsemigroup of
`IdealSemigroup H` contains `idealSpan H {a} _` for all `a : H`. -/
theorem isStronglyArchimedean_iff_forall_nonTrivial_divClosed_contains_idealSpan
    {H : Type*} [Monoid H] (hH : IsDuo H) :
    IsStronglyArchimedean H ↔
      ∀ M : Subsemigroup (IdealSemigroup H), Nontrivial M →
        IsDivisorClosed (IdealSemigroup H) M →
          ∀ a : H, idealSpan H {a} (Set.singleton_nonempty a) ∈ M := by
  rw [isStronglyArchimedean_iff_forall_nonTrivial_divClosed_contains_principal hH]
  exact forall₃_congr fun M _ _ ↦ principalIdealSubsemigroup_le_iff_forall_idealSpan_mem M

end Proposition17

/-! ### Theorem 18: Isomorphisms of Ideal Semigroups of Strongly Archimedean Duo Monoids -/

section Theorem18

private lemma nontrivial_map_mulEquiv {M N : Type*} [Semigroup M] [Semigroup N]
    (f : M ≃* N) {S : Subsemigroup M} (hS : Nontrivial S) :
    Nontrivial (S.map (f : M →ₙ* N)) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := exists_pair_ne S
  exact ⟨⟨⟨f x, Subsemigroup.mem_map_of_mem _ hx⟩,
    ⟨f y, Subsemigroup.mem_map_of_mem _ hy⟩,
    fun heq ↦ hxy (Subtype.ext (f.injective (congrArg Subtype.val heq)))⟩⟩

/-- Any semigroup isomorphism between the ideal semigroups of two strongly Archimedean,
cancellative, duo monoids preserves and reflects membership in `principalIdealSubsemigroup`. -/
theorem mulEquiv_idealSemigroup_maps_principal {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (f : IdealSemigroup H ≃* IdealSemigroup K) :
    ∀ I : IdealSemigroup H,
      f I ∈ principalIdealSubsemigroup K ↔ I ∈ principalIdealSubsemigroup H := by
  by_cases hsub : Subsingleton (IdealSemigroup H)
  · have hsubK : Subsingleton (IdealSemigroup K) := f.symm.injective.subsingleton
    intro I
    have hIH : I = 1 := Subsingleton.elim I 1
    have hfIK : f I = 1 := Subsingleton.elim (f I) 1
    rw [hfIK, hIH]
    exact ⟨fun _ ↦ one_mem_principalIdealSubsemigroup H,
      fun _ ↦ one_mem_principalIdealSubsemigroup K⟩
  · have hntH : Nontrivial (IdealSemigroup H) := not_subsingleton_iff_nontrivial.mp hsub
    have hntK : Nontrivial (IdealSemigroup K) := f.injective.nontrivial
    have hntPH := (nontrivial_principalIdealSubsemigroup_iff hHD).mpr hntH
    have hntPK := (nontrivial_principalIdealSubsemigroup_iff hKD).mpr hntK
    have hPK_le : principalIdealSubsemigroup K ≤
        (principalIdealSubsemigroup H).map (f : IdealSemigroup H →ₙ* IdealSemigroup K) :=
      (isStronglyArchimedean_iff_forall_nonTrivial_divClosed_contains_principal hKD).mp hKSA _
        (nontrivial_map_mulEquiv f hntPH)
        ((isDivisorClosed_principalIdealSubsemigroup hHD).map_mulEquiv f)
    have hPH_le : principalIdealSubsemigroup H ≤
        (principalIdealSubsemigroup K).map (f.symm : IdealSemigroup K →ₙ* IdealSemigroup H) :=
      (isStronglyArchimedean_iff_forall_nonTrivial_divClosed_contains_principal hHD).mp hHSA _
        (nontrivial_map_mulEquiv f.symm hntPK)
        ((isDivisorClosed_principalIdealSubsemigroup hKD).map_mulEquiv f.symm)
    intro I; constructor
    · intro hfI; have hmem := hPK_le hfI; rw [Subsemigroup.mem_map_equiv] at hmem
      simpa only [MulEquiv.symm_apply_apply] using hmem
    · intro hI; have hmem := hPH_le hI
      rw [Subsemigroup.mem_map_equiv, MulEquiv.symm_symm] at hmem
      exact hmem

/-- Any isomorphism `f : IdealSemigroup H ≃* IdealSemigroup K` between strongly Archimedean,
cancellative, duo monoids restricts to
`principalIdealSubsemigroup H ≃* principalIdealSubsemigroup K`. -/
def principalIdealEquiv_of_idealSemigroupEquiv {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (f : IdealSemigroup H ≃* IdealSemigroup K) :
    principalIdealSubsemigroup H ≃* principalIdealSubsemigroup K where
  toFun I := ⟨f I.1, (mulEquiv_idealSemigroup_maps_principal hHSA hHD hKSA hKD f I.1).mpr I.2⟩
  invFun J := ⟨f.symm J.1, by
    have h := (mulEquiv_idealSemigroup_maps_principal hHSA hHD hKSA hKD f (f.symm J.1)).mp
    rw [MulEquiv.apply_symm_apply] at h; exact h J.2⟩
  left_inv I := Subtype.ext (f.symm_apply_apply I.1)
  right_inv J := Subtype.ext (f.apply_symm_apply J.1)
  map_mul' I₁ I₂ := Subtype.ext (map_mul f I₁.1 I₂.1)

@[simp, grind =] theorem coe_principalIdealEquiv_of_idealSemigroupEquiv
    {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (f : IdealSemigroup H ≃* IdealSemigroup K) (I : principalIdealSubsemigroup H) :
    ((principalIdealEquiv_of_idealSemigroupEquiv hHSA hHD hKSA hKD f I : IdealSemigroup K)) =
      f (I : IdealSemigroup H) := by rfl

@[simp, grind =] theorem coe_principalIdealEquiv_of_idealSemigroupEquiv_symm
    {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (f : IdealSemigroup H ≃* IdealSemigroup K) (J : principalIdealSubsemigroup K) :
    (((principalIdealEquiv_of_idealSemigroupEquiv hHSA hHD hKSA hKD f).symm J :
      IdealSemigroup H)) = f.symm (J : IdealSemigroup K) := by rfl

/-- An isomorphism `IdealSemigroup H ≃* IdealSemigroup K` between strongly Archimedean,
cancellative, duo monoids induces a multiplicative isomorphism
`ReducedQuotient H ≃* ReducedQuotient K` (both in the group case
`Subsingleton (IdealSemigroup H)` and the non-group case). -/
noncomputable def reducedQuotientMulEquiv_of_idealSemigroupEquiv
    {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (f : IdealSemigroup H ≃* IdealSemigroup K) :
    ReducedQuotient H ≃* ReducedQuotient K :=
  (reducedQuotientMulEquivPrincipal hHD).trans
    ((principalIdealEquiv_of_idealSemigroupEquiv hHSA hHD hKSA hKD f).trans
      (reducedQuotientMulEquivPrincipal hKD).symm)

@[simp, grind =] theorem reducedQuotientMulEquivPrincipal_reducedQuotientMulEquiv
    {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K)
    (f : IdealSemigroup H ≃* IdealSemigroup K) (q : ReducedQuotient H) :
    (reducedQuotientMulEquivPrincipal hKD
      (reducedQuotientMulEquiv_of_idealSemigroupEquiv hHSA hHD hKSA hKD f q) :
        IdealSemigroup K) =
      f (reducedQuotientMulEquivPrincipal hHD q : IdealSemigroup H) := by
  change ((reducedQuotientMulEquivPrincipal hKD
    ((reducedQuotientMulEquivPrincipal hKD).symm
      (principalIdealEquiv_of_idealSemigroupEquiv hHSA hHD hKSA hKD f
        (reducedQuotientMulEquivPrincipal hHD q))) : IdealSemigroup K)) = _
  rw [MulEquiv.apply_symm_apply, coe_principalIdealEquiv_of_idealSemigroupEquiv]

/-- Existence form of the isomorphism between reduced quotients. -/
theorem reducedQuotient_nonempty_mulEquiv_of_idealSemigroup
    {H K : Type*} [Monoid H] [Monoid K]
    (hHSA : IsStronglyArchimedean H) [IsCancelMul H] (hHD : IsDuo H)
    (hKSA : IsStronglyArchimedean K) [IsCancelMul K] (hKD : IsDuo K) :
    Nonempty (IdealSemigroup H ≃* IdealSemigroup K) →
      Nonempty (ReducedQuotient H ≃* ReducedQuotient K) :=
  fun ⟨f⟩ ↦ ⟨reducedQuotientMulEquiv_of_idealSemigroupEquiv hHSA hHD hKSA hKD f⟩

/-- In the group case (`Subsingleton (IdealSemigroup H)`), `ReducedQuotient H` is trivial. -/
theorem subsingleton_reducedQuotient_of_subsingleton_idealSemigroup {H : Type*} [Monoid H]
    (hHD : IsDuo H) (hsub : Subsingleton (IdealSemigroup H)) :
    Subsingleton (ReducedQuotient H) :=
  (Subtype.val_injective.comp (reducedQuotientMulEquivPrincipal hHD).injective).subsingleton

/-- The reduced quotient of any group is trivial (`Subsingleton`). -/
theorem subsingleton_reducedQuotient_of_group (G : Type*) [Group G] :
    Subsingleton (ReducedQuotient G) :=
  subsingleton_reducedQuotient_of_subsingleton_idealSemigroup
    (isDuo_iff.mpr fun a b ↦
      ⟨⟨a * b * a⁻¹, by simp only [mul_assoc, inv_mul_cancel, mul_one]⟩,
       ⟨a⁻¹ * b * a, by simp only [mul_assoc, mul_inv_cancel_left]⟩⟩)
    (subsingleton_idealSemigroup_of_group G)

end Theorem18

/-! ### Non-Vacuity Witness on `Multiplicative ℕ` -/

section NonVacuity

/-- An element of `Multiplicative ℕ` is a unit iff it equals `1`. -/
theorem isUnit_multiplicative_nat_iff {x : Multiplicative ℕ} : IsUnit x ↔ x = 1 := by
  refine ⟨fun ⟨⟨a, b, hab, _⟩, ha⟩ ↦ ?_, fun h ↦ h ▸ isUnit_one⟩
  have hsum := congrArg Multiplicative.toAdd hab
  rw [toAdd_mul, toAdd_one] at hsum
  have ha0 : Multiplicative.toAdd a = 0 := Nat.eq_zero_of_add_eq_zero_right hsum
  exact ha ▸ Multiplicative.toAdd.injective (ha0.trans toAdd_one.symm)

private lemma ofAdd_one_ne_one : (Multiplicative.ofAdd 1 : Multiplicative ℕ) ≠ 1 := fun h ↦
  Nat.one_ne_zero (by simpa only [toAdd_ofAdd, toAdd_one] using congrArg Multiplicative.toAdd h)

private lemma length_le_toAdd_prod_of_not_isUnit (l : List (Multiplicative ℕ))
    (hnu : ∀ b ∈ l, ¬ IsUnit b) : l.length ≤ Multiplicative.toAdd l.prod := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have hb1 : b ≠ 1 := fun h ↦ hnu b List.mem_cons_self (isUnit_multiplicative_nat_iff.mpr h)
    have hbn0 : Multiplicative.toAdd b ≠ 0 := fun h ↦
      hb1 (Multiplicative.toAdd.injective (h.trans toAdd_one.symm))
    have hpos : 1 ≤ Multiplicative.toAdd b := Nat.pos_of_ne_zero hbn0
    have hih := ih fun c hc ↦ hnu c (List.mem_cons_of_mem b hc)
    rw [List.length_cons, List.prod_cons, toAdd_mul]; omega

/-- `Multiplicative ℕ` is strongly Archimedean. -/
theorem isStronglyArchimedean_multiplicative_nat :
    IsStronglyArchimedean (Multiplicative ℕ) := by
  rw [isStronglyArchimedean_monoid_iff]; intro a
  refine ⟨⟨Multiplicative.toAdd a + 1, Nat.succ_pos _⟩, fun l hl hnu ↦ ?_⟩
  have hle : Multiplicative.toAdd a ≤ Multiplicative.toAdd l.prod := by
    have hlen := length_le_toAdd_prod_of_not_isUnit l hnu
    rw [hl] at hlen; change Multiplicative.toAdd a + 1 ≤ Multiplicative.toAdd l.prod at hlen
    omega
  refine ⟨1, Multiplicative.ofAdd (Multiplicative.toAdd l.prod - Multiplicative.toAdd a), ?_⟩
  apply Multiplicative.toAdd.injective; rw [one_mul, toAdd_mul, toAdd_ofAdd]; omega

/-- `IdealSemigroup (Multiplicative ℕ)` is nontrivial. -/
theorem nontrivial_idealSemigroup_multiplicative_nat :
    Nontrivial (IdealSemigroup (Multiplicative ℕ)) := by
  rw [← not_subsingleton_iff_nontrivial,
    subsingleton_idealSemigroup_iff_forall_isUnit (IsDuo.of_comm (S := Multiplicative ℕ))]
  intro hall
  exact ofAdd_one_ne_one (isUnit_multiplicative_nat_iff.mp (hall (Multiplicative.ofAdd 1)))

/-- Joint non-vacuity witness for the ideal-semigroup characterization and isomorphism theorems
using the nontrivial non-group cancellative strongly Archimedean duo monoid `Multiplicative ℕ`. -/
theorem idealSemigroup_isom_nonvacuous :
    ∃ (H K : Type) (_ : Monoid H) (_ : Monoid K)
      (_ : IsCancelMul H) (_ : IsCancelMul K),
      Nontrivial H ∧ (¬ ∀ x : H, IsUnit x) ∧
      IsStronglyArchimedean H ∧ IsDuo H ∧
      IsStronglyArchimedean K ∧ IsDuo K ∧
      Nontrivial (IdealSemigroup H) ∧ Nontrivial (principalIdealSubsemigroup H) ∧
      Nontrivial (ReducedQuotient H) ∧
      Nonempty (IdealSemigroup H ≃* IdealSemigroup K) ∧
      Nonempty (ReducedQuotient H ≃* ReducedQuotient K) := by
  let H := Multiplicative ℕ
  have hduo : IsDuo H := IsDuo.of_comm
  have hSA : IsStronglyArchimedean H := isStronglyArchimedean_multiplicative_nat
  have hne : ¬ ∀ x : H, IsUnit x :=
    fun hall ↦ ofAdd_one_ne_one (isUnit_multiplicative_nat_iff.mp (hall (Multiplicative.ofAdd 1)))
  have hntH : Nontrivial H := ⟨⟨Multiplicative.ofAdd 1, 1, ofAdd_one_ne_one⟩⟩
  have hntI : Nontrivial (IdealSemigroup H) := nontrivial_idealSemigroup_multiplicative_nat
  have hntP : Nontrivial (principalIdealSubsemigroup H) :=
    (nontrivial_principalIdealSubsemigroup_iff hduo).mpr hntI
  have hntR : Nontrivial (ReducedQuotient H) :=
    (reducedQuotientMulEquivPrincipal hduo).symm.injective.nontrivial
  have heq : Nonempty (IdealSemigroup H ≃* IdealSemigroup H) := ⟨MulEquiv.refl _⟩
  exact ⟨H, H, inferInstance, inferInstance, inferInstance, inferInstance,
    hntH, hne, hSA, hduo, hSA, hduo, hntI, hntP, hntR, heq,
    reducedQuotient_nonempty_mulEquiv_of_idealSemigroup hSA hduo hSA hduo heq⟩

end NonVacuity

end Papers.arxiv_2410_15622
