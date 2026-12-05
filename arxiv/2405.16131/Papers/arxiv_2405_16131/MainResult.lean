module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Nakato, Roswitha Rissner,
   "Irreducible integer-valued polynomials with prescribed minimal power that factors
   non-uniquely", arXiv:2405.16131, https://arxiv.org/abs/2405.16131, DOI:
   https://doi.org/10.1007/978-3-031-75326-8_17. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16131.Preliminaries

import PaperLib.RingTheory.Polynomial.Ideal
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Main Theorem for `arXiv:2405.16131v1`

Formalization of Section 3 of Sarah Nakato and Roswitha Rissner,
*Irreducible integer-valued polynomials with prescribed minimal power that factors non-uniquely*
(`arXiv:2405.16131v1`): for every principal ideal domain `D` with infinitely many prime ideals of
finite index and every integer `N ≥ 2`, there exists an irreducible `F ∈ Polynomial.intValued D K`
whose powers `F ^ n` factor uniquely for all `n < N`, while `F ^ N` has exactly two essentially
different factorizations — one of length `2` and one of length `N`.

Also provides the concrete `(ℤ, ℚ)` witness proving `Infinite {P : Ideal ℤ // P.IsPrime ∧
Finite (ℤ ⧸ P)}` and instantiating the main theorem on `(ℤ, ℚ)` for arbitrary `N ≥ 2` as well as
`N = 2` and `N = 3`.

## Main declarations

* `Papers.arxiv_2405_16131.theorem_main`: Theorem 1 (`\label{theorem:main}`, Section 3).
* `Papers.arxiv_2405_16131.infinite_prime_finite_quotient_int`: proof that `ℤ` has infinitely
  many prime ideals of finite index.
* `Papers.arxiv_2405_16131.theorem_main_int`, `Papers.arxiv_2405_16131.theorem_main_int_two`,
  `Papers.arxiv_2405_16131.theorem_main_int_three`: concrete intended-domain `(ℤ, ℚ)`
  instantiations.

## Source correspondence

* `main.tex` (`arXiv:2405.16131v1`):
  * Section 3 (`\label{theorem:main}`, lines 365–529): `Papers.arxiv_2405_16131.theorem_main`,
    `Papers.arxiv_2405_16131.theorem_main_int`, `Papers.arxiv_2405_16131.theorem_main_int_two`,
    `Papers.arxiv_2405_16131.theorem_main_int_three`.

## Formalization Notes

None in Section 3. See `README.md#formalization-notes` for the Section 2 image-primitivity
note.
-/

public section

namespace Papers.arxiv_2405_16131

open Polynomial Factorization

section Helpers

private lemma infinite_of_infinite_prime_finite_quot {D : Type*} [CommRing D]
    (hInf : Infinite {P : Ideal D // P.IsPrime ∧ Finite (D ⧸ P)}) : Infinite D := by
  by_contra hnot
  have hfinD : Finite D := not_infinite_iff_finite.mp hnot
  have hfinI : Finite (Ideal D) := Finite.of_injective (SetLike.coe : Ideal D → Set D)
    SetLike.coe_injective
  exact absurd (Finite.of_injective (Subtype.val : {P : Ideal D // _} → Ideal D)
    Subtype.val_injective) (not_finite_iff_infinite.mpr hInf)

private lemma ne_bot_of_isPrime_finite_quot {D : Type*} [CommRing D] (hInfD : Infinite D)
    {P : Ideal D} (hfin : Finite (D ⧸ P)) : P ≠ ⊥ := by
  intro hbot
  subst hbot
  have hinj : Function.Injective (Ideal.Quotient.mk (⊥ : Ideal D)) := fun _ _ hxy ↦
    sub_eq_zero.mp <| Ideal.mem_bot.mp <| Ideal.Quotient.eq.mp hxy
  exact absurd (Finite.of_injective _ hinj) (not_finite_iff_infinite.mpr hInfD)

private lemma infinite_isMaximal_of_infinite_prime_finite_quot {D : Type*} [CommRing D]
    [IsDomain D] [IsPrincipalIdealRing D]
    (hInf : Infinite {P : Ideal D // P.IsPrime ∧ Finite (D ⧸ P)}) :
    Infinite {M : Ideal D // M.IsMaximal} := by
  have hInfD : Infinite D := infinite_of_infinite_prime_finite_quot hInf
  refine Infinite.of_injective (fun P : {P : Ideal D // P.IsPrime ∧ Finite (D ⧸ P)} ↦
      ⟨P.1, by
        have hne : P.1 ≠ ⊥ := ne_bot_of_isPrime_finite_quot hInfD P.2.2
        obtain ⟨p, hp_span⟩ := Submodule.IsPrincipal.principal P.1
        have hp_span' : P.1 = Ideal.span {p} := hp_span
        have hp0 : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (by rw [← hp_span']; exact hne)
        have hp : Prime p := (Ideal.span_singleton_prime hp0).mp (by rw [← hp_span']; exact P.2.1)
        exact hp_span' ▸ PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible⟩)
    fun _ _ h ↦ Subtype.ext (congrArg (fun M : {M : Ideal D // M.IsMaximal} ↦ M.1) h)

private lemma sum_fin_pred_add_last {q : ℕ} (hq : 1 ≤ q) (h : Fin q → ℕ) :
    (∑ i : Fin (q - 1), h ⟨i.1, by omega⟩) + h ⟨q - 1, by omega⟩ = ∑ i : Fin q, h i := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact (Fin.sum_univ_castSucc h).symm

private lemma prod_fin_pred_mul_last_local {R : Type*} [CommMonoid R] {q : ℕ} (hq : 1 ≤ q)
    (h : Fin q → R) :
    (∏ i : Fin (q - 1), h ⟨i.1, by omega⟩) * h ⟨q - 1, by omega⟩ = ∏ i : Fin q, h i := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact (Fin.prod_univ_castSucc h).symm

private lemma exists_residue_system_small_prime_zero {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {p : D} (hp : Prime p)
    (hfin : Finite (D ⧸ (IsDedekindDomain.HeightOneSpectrum.ofIrreducible
      hp.irreducible).asIdeal)) :
    let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
    let q := Nat.card (D ⧸ P.asIdeal)
    2 ≤ q ∧ ∃ (e : Fin q ≃ D ⧸ P.asIdeal) (a : Fin q → D),
      (∀ i : Fin q, Ideal.Quotient.mk P.asIdeal (a i) = e i) ∧
      (∀ Q : IsDedekindDomain.HeightOneSpectrum D, Q ≠ P →
        Finite (D ⧸ Q.asIdeal) → Nat.card (D ⧸ Q.asIdeal) ≤ q → ∀ i : Fin q, a i ∈ Q.asIdeal) := by
  classical
  let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
  let q := Nat.card (D ⧸ P.asIdeal)
  have hdom : IsDomain (D ⧸ P.asIdeal) := Ideal.Quotient.isDomain P.asIdeal
  let _ : Fintype (D ⧸ P.asIdeal) := Fintype.ofFinite (D ⧸ P.asIdeal)
  have hq2 : 2 ≤ q := Finite.one_lt_card
  let e : Fin q ≃ D ⧸ P.asIdeal :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm
  have hr₀ : ∀ i : Fin q, ∃ r : D, Ideal.Quotient.mk P.asIdeal r = e i :=
    fun i ↦ Ideal.Quotient.mk_surjective (e i)
  choose r₀ hr₀_eq using hr₀
  let S_other : Finset (IsDedekindDomain.HeightOneSpectrum D) :=
    ((finite_heightOneSpectrum_card_quotient_le D q).toFinset).erase P
  let s : Finset (IsDedekindDomain.HeightOneSpectrum D) := insert P S_other
  have ha_ex : ∀ i : Fin q, ∃ a : D, ∀ Q ∈ s,
      a - (if Q = P then r₀ i else 0) ∈ Q.asIdeal ^ 1 := fun i ↦
    IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) (fun Q ↦ Q.asIdeal) (fun _ ↦ 1)
      (fun Q _ ↦ Q.prime) (fun _ _ _ _ hne h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h))
      fun Q ↦ if Q.1 = P then r₀ i else 0
  choose a ha using ha_ex
  refine ⟨hq2, e, a, fun i ↦ ?_, fun Q hQP hQfin hQle i ↦ ?_⟩
  · have hmem : a i - (if P = P then r₀ i else 0) ∈ P.asIdeal ^ 1 :=
      ha i P (Finset.mem_insert_self P S_other)
    rw [pow_one, ite_eq_left rfl] at hmem
    rw [Ideal.Quotient.eq.mpr hmem, hr₀_eq i]
  · have hQs : Q ∈ S_other := Finset.mem_erase.mpr
      ⟨hQP, (finite_heightOneSpectrum_card_quotient_le D q).mem_toFinset.mpr ⟨hQfin, hQle⟩⟩
    have hmem : a i - (if Q = P then r₀ i else 0) ∈ Q.asIdeal ^ 1 :=
      ha i Q (Finset.mem_insert_of_mem hQs)
    rw [pow_one, ite_eq_right hQP, sub_zero] at hmem
    exact hmem

private lemma exists_eval_notMem_prime_ne {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {p : D} (hp : Prime p) {q N : ℕ}
    {a : Fin q → D} {g f : Fin q → D[X]}
    (ha_small : ∀ Q : IsDedekindDomain.HeightOneSpectrum D,
      Q ≠ IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible →
      Finite (D ⧸ Q.asIdeal) → Nat.card (D ⧸ Q.asIdeal) ≤ q → ∀ i : Fin q, a i ∈ Q.asIdeal)
    (hg_eq : ∀ i : Fin q, g i = if i.1 < q - 1 then (X - C (a i)) ^ (N - 1) else (X - C (a i)) ^ N)
    (hf_monic : ∀ i : Fin q, (f i).Monic)
    (hf_deg : ∀ i : Fin q, (f i).natDegree = (g i).natDegree)
    (hcong : ∀ (i : Fin q) (Q : IsDedekindDomain.HeightOneSpectrum D),
      Finite (D ⧸ Q.asIdeal) → Nat.card (D ⧸ Q.asIdeal) ≤ (∑ j : Fin q, (g j).natDegree) →
        f i - g i ∈ (Q.asIdeal ^ (N + 1)).map (C : D →+* D[X]))
    {Q : IsDedekindDomain.HeightOneSpectrum D}
    (hQP : Q ≠ IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible) :
    ∃ z : D, (∏ i : Fin q, f i).eval z ∉ Q.asIdeal := by
  classical
  let d : ℕ := ∑ j : Fin q, (g j).natDegree
  have hfprod_monic : (∏ i : Fin q, f i).Monic := monic_prod_of_monic Finset.univ f fun i _ ↦
    hf_monic i
  by_cases hsmall : Finite (D ⧸ Q.asIdeal) ∧ Nat.card (D ⧸ Q.asIdeal) ≤ d
  · obtain ⟨z, hz⟩ : ∃ z : D, ∀ i : Fin q, z - a i ∉ Q.asIdeal := by
      by_cases hqle : Nat.card (D ⧸ Q.asIdeal) ≤ q
      · refine ⟨1, fun i hmem ↦ ?_⟩
        exact Q.isPrime.one_notMem <| by
          simpa using Q.asIdeal.add_mem hmem (ha_small Q hQP hsmall.1 hqle i)
      · let _ : Fintype (D ⧸ Q.asIdeal) := @Fintype.ofFinite _ hsmall.1
        have hlt : Fintype.card (Fin q) < Fintype.card (D ⧸ Q.asIdeal) := by
          rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
        have hnsurj : ¬ Function.Surjective (fun i : Fin q ↦ Ideal.Quotient.mk Q.asIdeal (a i)) :=
          fun hs ↦ absurd (Fintype.card_le_of_surjective _ hs) (not_le_of_gt hlt)
        rw [Function.Surjective] at hnsurj
        push Not at hnsurj
        obtain ⟨zbar, hzbar⟩ := hnsurj
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective zbar
        refine ⟨z, fun i hmem ↦ hzbar i ?_⟩
        exact (Ideal.Quotient.eq.mpr hmem).symm
    refine ⟨z, fun hmem ↦ ?_⟩
    rw [eval_prod] at hmem
    obtain ⟨i, _, hi⟩ := Q.isPrime.prod_mem_iff.mp hmem
    have hgi_notMem : (g i).eval z ∉ Q.asIdeal := by
      rw [hg_eq i]
      split_ifs <;> simp only [eval_pow, eval_sub, eval_X, eval_C]
      · exact fun hpow ↦ hz i (Q.isPrime.mem_of_pow_mem (N - 1) hpow)
      · exact fun hpow ↦ hz i (Q.isPrime.mem_of_pow_mem N hpow)
    have hiff := mem_pow_iff_of_sub_mem_map_C (hcong i Q hsmall.1 hsmall.2) z (k := 1)
      (by omega)
    simp only [pow_one] at hiff
    exact hgi_notMem (hiff.mp hi)
  · by_contra! hall
    have hle : fixedDivisorPoly D (∏ i : Fin q, f i) ≤ Q.asIdeal :=
      fixedDivisorPoly_le_iff.mpr hall
    rcases @fixedDivisorPoly_le_prime_imp D _ Q.asIdeal Q.isPrime (∏ i : Fin q, f i) hle with
        hmap | hcard
    · rw [Ideal.mem_map_polynomial_C_iff] at hmap
      have h1 := hmap (∏ i : Fin q, f i).natDegree
      rw [hfprod_monic.coeff_natDegree] at h1
      exact Q.isPrime.one_notMem h1
    · have hprod_deg : (∏ i : Fin q, f i).natDegree = d := by
        rw [natDegree_prod_of_monic Finset.univ f fun i _ ↦ hf_monic i]
        exact Finset.sum_congr rfl fun i _ ↦ hf_deg i
      exact hsmall ⟨hcard.1, hprod_deg ▸ hcard.2⟩

private lemma eval_g_intValuation_at_c {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {p : D} (hp : Prime p) {q N : ℕ}
    (e : Fin q ≃ D ⧸ (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).asIdeal)
    {a : Fin q → D}
    (ha_eq : ∀ i : Fin q, Ideal.Quotient.mk
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).asIdeal (a i) = e i)
    {g : Fin q → D[X]}
    (hg_eq : ∀ i : Fin q, g i = if i.1 < q - 1 then (X - C (a i)) ^ (N - 1) else (X - C (a i)) ^ N)
    (i j : Fin q) :
    let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
    let c : Fin q → D := fun k ↦ a k + p
    (i = j → P.intValuation ((g i).eval (c j)) =
      WithZero.exp (-((if i.1 < q - 1 then N - 1 else N : ℕ) : ℤ))) ∧
    (i ≠ j → P.intValuation ((g i).eval (c j)) = 1) := by
  let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
  let c : Fin q → D := fun k ↦ a k + p
  have hp_mem : p ∈ P.asIdeal := by
    rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal]
    exact Ideal.subset_span rfl
  constructor
  · rintro rfl
    have hev : (g i).eval (c i) = p ^ (if i.1 < q - 1 then N - 1 else N) := by
      rw [hg_eq i]
      split_ifs <;> simp [c]
    rw [hev, IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_pow hp.irreducible]
  · intro hij
    have hnot : ¬ p ∣ (c j - a i) := by
      intro ⟨k, hk⟩
      have hmem : c j - a i ∈ P.asIdeal := by
        rw [hk]
        exact P.asIdeal.mul_mem_right k hp_mem
      have hdiff : a j - a i ∈ P.asIdeal := by
        have hsub : c j - a i - p = a j - a i := by simp only [c]; ring
        rw [← hsub]
        exact P.asIdeal.sub_mem hmem hp_mem
      have heeq : e j = e i := by
        rw [← ha_eq j, ← ha_eq i]
        exact Ideal.Quotient.eq.mpr hdiff
      exact hij (e.injective heeq.symm)
    have h1 : P.intValuation (c j - a i) = 1 :=
      (IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_eq_one_iff
        hp.irreducible _).mpr hnot
    have hev : (g i).eval (c j) = (c j - a i) ^ (if i.1 < q - 1 then N - 1 else N) := by
      rw [hg_eq i]
      split_ifs <;> simp only [eval_pow, eval_sub, eval_X, eval_C]
    rw [hev, map_pow, h1, one_pow]

private lemma fixedDivisorPoly_fprod_eq_and_vals {D : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] {p : D} (hp : Prime p) {q N : ℕ} (hq : 2 ≤ q) (hN : 2 ≤ N)
    (e : Fin q ≃ D ⧸ (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).asIdeal)
    {a : Fin q → D}
    (ha_eq : ∀ i : Fin q, Ideal.Quotient.mk
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).asIdeal (a i) = e i)
    (ha_small : ∀ Q : IsDedekindDomain.HeightOneSpectrum D,
      Q ≠ IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible →
      Finite (D ⧸ Q.asIdeal) → Nat.card (D ⧸ Q.asIdeal) ≤ q → ∀ i : Fin q, a i ∈ Q.asIdeal)
    {g f : Fin q → D[X]}
    (hg_eq : ∀ i : Fin q, g i = if i.1 < q - 1 then (X - C (a i)) ^ (N - 1) else (X - C (a i)) ^ N)
    (hg_deg : ∀ i : Fin q, (g i).natDegree = if i.1 < q - 1 then N - 1 else N)
    (hf_monic : ∀ i : Fin q, (f i).Monic)
    (hf_deg : ∀ i : Fin q, (f i).natDegree = (g i).natDegree)
    (hfinP : Finite (D ⧸ (IsDedekindDomain.HeightOneSpectrum.ofIrreducible
      hp.irreducible).asIdeal))
    (hcong : ∀ (i : Fin q) (Q : IsDedekindDomain.HeightOneSpectrum D),
      Finite (D ⧸ Q.asIdeal) → Nat.card (D ⧸ Q.asIdeal) ≤ (∑ j : Fin q, (g j).natDegree) →
        f i - g i ∈ (Q.asIdeal ^ (N + 1)).map (C : D →+* D[X])) :
    let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
    let c : Fin q → D := fun k ↦ a k + p
    Nat.card (D ⧸ P.asIdeal) ≤ (∑ j : Fin q, (g j).natDegree) ∧
    fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ (N - 1)} ∧
    (∀ j : Fin q, j.1 < q - 1 →
      P.intValuation ((f j).eval (c j)) = WithZero.exp (-((N - 1 : ℕ) : ℤ)) ∧
        ∀ i : Fin q, i ≠ j → P.intValuation ((f i).eval (c j)) = 1) ∧
    (P.intValuation ((f ⟨q - 1, by omega⟩).eval (c ⟨q - 1, by omega⟩)) =
        WithZero.exp (-(N : ℤ)) ∧
      ∀ i : Fin q, i ≠ ⟨q - 1, by omega⟩ →
        P.intValuation ((f i).eval (c ⟨q - 1, by omega⟩)) = 1) := by
  let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
  let c : Fin q → D := fun k ↦ a k + p
  let d : ℕ := ∑ j : Fin q, (g j).natDegree
  have hd_eq : d = (q - 1) * (N - 1) + N := by
    dsimp only [d]
    have hsplit := sum_fin_pred_add_last (by omega : 1 ≤ q) (fun j ↦ (g j).natDegree)
    rw [← hsplit]
    have hpred : ∑ i : Fin (q - 1), (g ⟨i.1, by omega⟩).natDegree = (q - 1) * (N - 1) := by
      have hconst : ∀ i : Fin (q - 1), (g ⟨i.1, by omega⟩).natDegree = N - 1 := fun i ↦ by
        rw [hg_deg]
        exact ite_eq_left i.2
      simp [hconst]
    have hlast : (g ⟨q - 1, by omega⟩).natDegree = N := by
      rw [hg_deg]
      exact ite_eq_right (lt_irrefl _)
    rw [hpred, hlast]
  have hcardP : Nat.card (D ⧸ P.asIdeal) = q :=
    (Nat.card_congr e.symm).trans (Nat.card_fin q)
  have hqd : Nat.card (D ⧸ P.asIdeal) ≤ d := by
    have hge1 : 1 ≤ N - 1 := by omega
    have hmul : q - 1 ≤ (q - 1) * (N - 1) := Nat.le_mul_of_pos_right _ hge1
    change Nat.card (D ⧸ P.asIdeal) ≤ d
    rw [hcardP]
    omega
  have hval_at_c : ∀ i j : Fin q,
      P.intValuation ((f i).eval (c j)) = P.intValuation ((g i).eval (c j)) := fun i j ↦ by
    refine intValuation_eval_eq_of_sub_mem_map_C (hcong i P hfinP hqd) (c j) (Or.inl ?_)
    by_cases hij : i = j
    · rw [(eval_g_intValuation_at_c hp e ha_eq hg_eq i j).1 hij, WithZero.exp_le_exp]
      split_ifs <;> omega
    · rw [(eval_g_intValuation_at_c hp e ha_eq hg_eq i j).2 hij]
      exact WithZero.exp_le_one_iff.mpr (by omega)
  have hw_lt : ∀ j : Fin q, j.1 < q - 1 →
      P.intValuation ((f j).eval (c j)) = WithZero.exp (-((N - 1 : ℕ) : ℤ)) ∧
        ∀ i : Fin q, i ≠ j → P.intValuation ((f i).eval (c j)) = 1 := fun j hj ↦ by
    refine ⟨?_, fun i hij ↦ ?_⟩
    · rw [hval_at_c j j, (eval_g_intValuation_at_c hp e ha_eq hg_eq j j).1 rfl,
        ite_eq_left hj]
    · rw [hval_at_c i j, (eval_g_intValuation_at_c hp e ha_eq hg_eq i j).2 hij]
  have hw_last : P.intValuation ((f ⟨q - 1, by omega⟩).eval (c ⟨q - 1, by omega⟩)) =
        WithZero.exp (-(N : ℤ)) ∧
      ∀ i : Fin q, i ≠ ⟨q - 1, by omega⟩ →
        P.intValuation ((f i).eval (c ⟨q - 1, by omega⟩)) = 1 := by
    refine ⟨?_, fun i hij ↦ ?_⟩
    · rw [hval_at_c _ _, (eval_g_intValuation_at_c hp e ha_eq hg_eq _ _).1 rfl,
        ite_eq_right (lt_irrefl _)]
    · rw [hval_at_c i _, (eval_g_intValuation_at_c hp e ha_eq hg_eq i _).2 hij]
  have hle_fd : fixedDivisorPoly D (∏ i : Fin q, f i) ≤ Ideal.span {p ^ (N - 1)} := by
    rw [fixedDivisorPoly_le_span_singleton_iff]
    intro x
    let i₀ : Fin q := e.symm (Ideal.Quotient.mk P.asIdeal x)
    have hx_mem : x - a i₀ ∈ P.asIdeal := Ideal.Quotient.eq.mp (by
      rw [ha_eq i₀]
      exact (e.apply_symm_apply _).symm)
    have hgi_mem : (g i₀).eval x ∈ P.asIdeal ^ (N - 1) := by
      rw [hg_eq i₀]
      split_ifs with hi₀
      · simpa only [eval_pow, eval_sub, eval_X, eval_C] using Ideal.pow_mem_pow hx_mem (N - 1)
      · exact Ideal.pow_le_pow_right (by omega : N - 1 ≤ N)
          (by simpa only [eval_pow, eval_sub, eval_X, eval_C] using Ideal.pow_mem_pow hx_mem N)
    have hfi_mem : (f i₀).eval x ∈ P.asIdeal ^ (N - 1) :=
      (mem_pow_iff_of_sub_mem_map_C (hcong i₀ P hfinP hqd) x (by omega : N - 1 ≤ N + 1)).mpr
        hgi_mem
    rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hfi_mem
    rw [eval_prod]
    exact hfi_mem.trans (Finset.dvd_prod_of_mem (fun i ↦ (f i).eval x) (Finset.mem_univ i₀))
  have hc0_val : P.intValuation ((∏ i : Fin q, f i).eval (c ⟨0, by omega⟩)) =
      WithZero.exp (-((N - 1 : ℕ) : ℤ)) := by
    have h0lt : (⟨0, by omega⟩ : Fin q).1 < q - 1 := by simp only; omega
    obtain ⟨hw0, hw_ne⟩ := hw_lt ⟨0, by omega⟩ h0lt
    rw [eval_prod, map_prod, Finset.prod_eq_single_of_mem ⟨0, by omega⟩ (Finset.mem_univ _)
      fun i _ hij ↦ hw_ne i hij, hw0]
  have hc0_ne0 : (∏ i : Fin q, f i).eval (c ⟨0, by omega⟩) ≠ 0 := fun h0 ↦ by
    rw [h0, Valuation.map_zero] at hc0_val
    exact WithZero.zero_ne_coe hc0_val
  have hc0_not_dvd : ¬ p ^ N ∣ (∏ i : Fin q, f i).eval (c ⟨0, by omega⟩) := by
    rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_le_exp_iff hp.irreducible,
      hc0_val, WithZero.exp_le_exp]
    omega
  have hge_fd : Ideal.span {p ^ (N - 1)} ≤ fixedDivisorPoly D (∏ i : Fin q, f i) := by
    obtain ⟨r, hr_span⟩ := Submodule.IsPrincipal.principal (fixedDivisorPoly D (∏ i : Fin q, f i))
    have hspan_r : fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {r} := hr_span
    have hr_dvd_c0 : r ∣ (∏ i : Fin q, f i).eval (c ⟨0, by omega⟩) :=
      Ideal.mem_span_singleton.mp (hspan_r ▸ eval_mem_fixedDivisorPoly _ _)
    have hr0 : r ≠ 0 := fun h0 ↦ hc0_ne0 (by simpa [h0] using hr_dvd_c0)
    have hpr : p ^ (N - 1) ∣ r := by
      rw [← Ideal.span_singleton_le_span_singleton, ← hspan_r]
      exact hle_fd
    obtain ⟨t, ht_eq⟩ := hpr
    have ht0 : t ≠ 0 := right_ne_zero_of_mul (ht_eq ▸ hr0)
    have htu : IsUnit t := by
      by_contra hnu
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu ht0
      have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
      by_cases hassoc : Associated π p
      · exact hc0_not_dvd <| (show p ^ N ∣ r from by
          rw [ht_eq, show N = (N - 1) + 1 by omega, pow_succ]
          exact mul_dvd_mul_left _ (hassoc.symm.dvd.trans hπ_dvd)).trans hr_dvd_c0
      · let Q := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hπ_irr
        have hQP : Q ≠ P := fun h ↦ hassoc <| by
          have hI : Ideal.span {π} = Ideal.span {p} := by
            simpa only [Q, P, IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal] using
              congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h
          exact Ideal.span_singleton_eq_span_singleton.mp hI
        obtain ⟨z, hz⟩ := exists_eval_notMem_prime_ne hp ha_small hg_eq hf_monic hf_deg hcong hQP
        have hz_dvd : π ∣ (∏ i : Fin q, f i).eval z :=
          hπ_dvd.trans ((dvd_mul_left t (p ^ (N - 1))).trans
            ((ht_eq ▸ Ideal.mem_span_singleton.mp (hspan_r ▸ eval_mem_fixedDivisorPoly _ z))))
        exact hz <| by
          rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal, Ideal.mem_span_singleton]
          exact hz_dvd
    rw [hspan_r, Ideal.span_singleton_le_span_singleton]
    obtain ⟨u, hu⟩ := htu
    exact ⟨(u⁻¹ : Dˣ), by rw [ht_eq, mul_assoc, ← hu, Units.mul_inv, mul_one]⟩
  exact ⟨hqd, le_antisymm hle_fd hge_fd, hw_lt, hw_last⟩

private lemma mul_le_mul_of_quintessential_eval {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K] {p : D} (hp : Prime p)
    {q N : ℕ} (hq : 2 ≤ q) (f : Fin q → D[X]) (c_last : D)
    (hlast : (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
      ((f ⟨q - 1, by omega⟩).eval c_last) = WithZero.exp (-(N : ℤ)))
    (hother : ∀ i : Fin q, i ≠ ⟨q - 1, by omega⟩ →
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
        ((f i).eval c_last) = 1)
    {a b : ℕ}
    (hmem : C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
        f ⟨q - 1, by omega⟩ ^ b).map (algebraMap D K)) ∈ intValued D K) :
    (N - 1) * a ≤ b * N := by
  let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
  let base : D[X] := ∏ i : Fin (q - 1), f ⟨i.1, by omega⟩
  let num : D[X] := base ^ a * f ⟨q - 1, by omega⟩ ^ b
  have hdvd : p ^ ((N - 1) * a) ∣ num.eval c_last :=
    (C_inv_mul_map_mem_intValued_iff_forall_dvd
      (pow_ne_zero ((N - 1) * a) hp.ne_zero)).mp hmem c_last
  have hval_base : P.intValuation (base.eval c_last) = 1 := by
    dsimp only [base]
    rw [eval_prod, map_prod]
    exact Finset.prod_eq_one fun i _ ↦
      hother ⟨i.1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
  have hval_num : P.intValuation (num.eval c_last) = WithZero.exp (-((b * N : ℕ) : ℤ)) := by
    dsimp only [num]
    rw [eval_mul, eval_pow, eval_pow, map_mul, map_pow, map_pow, hval_base, one_pow, one_mul,
      hlast, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, Nat.cast_mul]
  have hle := (IsDedekindDomain.HeightOneSpectrum.intValuation_ofIrreducible_le_exp_iff
    hp.irreducible (num.eval c_last) ((N - 1) * a)).mpr hdvd
  rw [hval_num, WithZero.exp_le_exp] at hle
  omega

private lemma le_of_quintessential_eval_associated {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K] {p : D} (hp : Prime p)
    {q N : ℕ} (hq : 2 ≤ q) (hN : 2 ≤ N) (f : Fin q → D[X]) (c_last : D)
    (hlast : (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
      ((f ⟨q - 1, by omega⟩).eval c_last) = WithZero.exp (-(N : ℤ)))
    (hother : ∀ i : Fin q, i ≠ ⟨q - 1, by omega⟩ →
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
        ((f i).eval c_last) = 1)
    {n a b : ℕ} (hn : n < N) (ha : a ≤ n)
    (hmem : C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
        f ⟨q - 1, by omega⟩ ^ b).map (algebraMap D K)) ∈ intValued D K) :
    a ≤ b := by
  have hineq := mul_le_mul_of_quintessential_eval hp hq f c_last hlast hother hmem
  by_contra! hlt
  have hge : b + 1 ≤ a := hlt
  have h1 : (N - 1) * (b + 1) ≤ (N - 1) * a := Nat.mul_le_mul_left _ hge
  have h2 : (N - 1) * (b + 1) ≤ b * N := h1.trans hineq
  have h2' : (N - 1) * b + (N - 1) ≤ (N - 1) * b + b := by
    calc
      (N - 1) * b + (N - 1) = (N - 1) * (b + 1) := by ring
      _ ≤ b * N := h2
      _ = b * ((N - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (N - 1) * b + b := by ring
  have hb_ge : N - 1 ≤ b := Nat.le_of_add_le_add_left h2'
  omega

private lemma isUnit_of_exp_zero {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    {p : D} {q N a b : ℕ} (hq : 2 ≤ q) (f : Fin q → D[X])
    {H : intValued D K}
    {hmem : C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
        f ⟨q - 1, by omega⟩ ^ b).map (algebraMap D K)) ∈ intValued D K}
    (ha : a = 0) (hb : b = 0)
    (hassoc : Associated H ⟨C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
        f ⟨q - 1, by omega⟩ ^ b).map (algebraMap D K)), hmem⟩) :
    IsUnit H := by
  subst ha hb
  have h1 : (⟨C (algebraMap D K (p ^ ((N - 1) * 0)))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ 0 *
        f ⟨q - 1, by omega⟩ ^ 0).map (algebraMap D K)), hmem⟩ : intValued D K) = 1 :=
    Subtype.ext (by simp)
  rw [h1] at hassoc
  exact hassoc.isUnit_iff.mpr isUnit_one

private lemma associated_F_of_exp_eq {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {p : D} (hp : Prime p) {q N : ℕ} (hq : 2 ≤ q)
    (f : Fin q → D[X])
    (hfd : fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ (N - 1)})
    {H : intValued D K} {a : ℕ} (hirr : Irreducible H)
    {hmem : C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
        f ⟨q - 1, by omega⟩ ^ a).map (algebraMap D K)) ∈ intValued D K}
    (hassoc : Associated H ⟨C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
        f ⟨q - 1, by omega⟩ ^ a).map (algebraMap D K)), hmem⟩) :
    a = 1 ∧ Associated H ⟨C (algebraMap D K (p ^ (N - 1)))⁻¹ *
      (∏ i : Fin q, f i).map (algebraMap D K), quintessential_mem_intValued hp.ne_zero hfd⟩ := by
  let F : intValued D K := ⟨C (algebraMap D K (p ^ (N - 1)))⁻¹ *
    (∏ i : Fin q, f i).map (algebraMap D K), quintessential_mem_intValued hp.ne_zero hfd⟩
  have hFa : (⟨C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
        f ⟨q - 1, by omega⟩ ^ a).map (algebraMap D K)), hmem⟩ : intValued D K) = F ^ a := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow]
    change C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
        (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
          f ⟨q - 1, by omega⟩ ^ a).map (algebraMap D K)) =
      (C (algebraMap D K (p ^ (N - 1)))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K)) ^ a
    rw [← prod_fin_pred_mul_last_local (by omega : 1 ≤ q) f, Polynomial.map_mul, mul_pow,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, mul_pow, ← C_pow, inv_pow,
      ← map_pow, ← pow_mul]
  have hHFa : Associated H (F ^ a) := hFa ▸ hassoc
  have ha1 : a = 1 := by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact absurd (hHFa.isUnit_iff.mpr (by simp)) hirr.not_isUnit
    · by_contra ha_ne1
      have ha2 : 2 ≤ a := by omega
      have hFp : Associated H (F * F ^ (a - 1)) := by
        rwa [← pow_succ', show (a - 1) + 1 = a by omega]
      have hFn : ¬ IsUnit F := fun hu ↦ hirr.not_isUnit (hHFa.isUnit_iff.mpr (hu.pow a))
      have hFpn : ¬ IsUnit (F ^ (a - 1)) := fun hu ↦
        hFn (isUnit_of_dvd_unit (dvd_pow_self F (by omega : a - 1 ≠ 0)) hu)
      have hirr_prod : Irreducible (F * F ^ (a - 1)) := hFp.irreducible hirr
      rcases hirr_prod.isUnit_or_isUnit rfl with hu | hu <;> [exact hFn hu; exact hFpn hu]
  have hHF : Associated H F := by rwa [ha1, pow_one] at hHFa
  exact ⟨ha1, hHF⟩

private lemma rel_associated_replicate_of_list {M : Type*} [CommMonoid M] (l : List M) (x : M)
    (hl : ∀ t : Fin l.length, Associated l[t] x) :
    Multiset.Rel Associated (l : Multiset M) (Multiset.replicate l.length x) := by
  induction l with
  | nil => exact Multiset.Rel.zero
  | cons a l ih =>
    simpa [Multiset.replicate_succ] using
      Multiset.Rel.cons (hl ⟨0, Nat.succ_pos _⟩) (ih fun t ↦ hl t.succ)

private lemma rel_associated_replicate_of_quintessential {D K : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] {p : D} (hp : Prime p) {q N : ℕ} (hq : 2 ≤ q)
    (f : Fin q → D[X]) (hfd : fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ (N - 1)})
    {m : ℕ} {L : Multiset (intValued D K)} (hirr : ∀ x ∈ L, Irreducible x)
    {l : List (intValued D K)} {a_exp b_exp : Fin l.length → ℕ}
    (hl_eq : (l : Multiset (intValued D K)) = L)
    (ha_sum : ∑ t : Fin l.length, a_exp t = m) (hb_sum : ∑ t : Fin l.length, b_exp t = m)
    (hle_ab : ∀ t : Fin l.length, a_exp t ≤ b_exp t)
    (hlt_assoc : ∀ t : Fin l.length, ∃ hmem : C (algebraMap D K (p ^ ((N - 1) * a_exp t)))⁻¹ *
        (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a_exp t *
          f ⟨q - 1, by omega⟩ ^ b_exp t).map (algebraMap D K)) ∈ intValued D K,
      Associated l[t] ⟨C (algebraMap D K (p ^ ((N - 1) * a_exp t)))⁻¹ *
        (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a_exp t *
          f ⟨q - 1, by omega⟩ ^ b_exp t).map (algebraMap D K)), hmem⟩) :
    Multiset.Rel Associated L (Multiset.replicate m
      ⟨C (algebraMap D K (p ^ (N - 1)))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K),
        quintessential_mem_intValued hp.ne_zero hfd⟩) := by
  have heq_ab : ∀ t : Fin l.length, a_exp t = b_exp t := fun t ↦
    (Finset.sum_eq_sum_iff_of_le fun s _ ↦ hle_ab s).mp
      (ha_sum.trans hb_sum.symm) t (Finset.mem_univ t)
  have hall_one : ∀ t : Fin l.length, a_exp t = 1 ∧ Associated l[t]
      ⟨C (algebraMap D K (p ^ (N - 1)))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K),
        quintessential_mem_intValued hp.ne_zero hfd⟩ := fun t ↦ by
    obtain ⟨hmem_t, ht_assoc⟩ := hlt_assoc t
    have hirr_t : Irreducible l[t] := hirr _ (hl_eq ▸ Multiset.mem_coe.mpr (List.getElem_mem _))
    have ht_mem' : C (algebraMap D K (p ^ ((N - 1) * a_exp t)))⁻¹ *
        (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a_exp t *
          f ⟨q - 1, by omega⟩ ^ a_exp t).map (algebraMap D K)) ∈ intValued D K := by
      simpa only [← heq_ab t] using hmem_t
    have ht_assoc' : Associated l[t] ⟨C (algebraMap D K (p ^ ((N - 1) * a_exp t)))⁻¹ *
        (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a_exp t *
          f ⟨q - 1, by omega⟩ ^ a_exp t).map (algebraMap D K)), ht_mem'⟩ := by
      simpa only [← heq_ab t] using ht_assoc
    exact associated_F_of_exp_eq hp hq f hfd hirr_t ht_assoc'
  have hcard_m : l.length = m := by
    calc
      l.length = ∑ t : Fin l.length, 1 := by simp
      _ = ∑ t : Fin l.length, a_exp t := Finset.sum_congr rfl fun t _ ↦ (hall_one t).1.symm
      _ = m := ha_sum
  rw [← hl_eq, ← hcard_m]
  exact rel_associated_replicate_of_list l _ fun t ↦ (hall_one t).2

private lemma eq_zero_one_of_associated_toIntValued_last {D K : Type*} [CommRing D] [IsDomain D]
    [Field K] [Algebra D K] [IsFractionRing D K] {p : D} (hp : Prime p) {q N : ℕ} (hq : 2 ≤ q)
    (hN : 2 ≤ N) (f : Fin q → D[X]) (hf_monic : ∀ i, (f i).Monic)
    (hlast_deg : (f ⟨q - 1, by omega⟩).natDegree = N) {a b : ℕ}
    {hmem : C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
        f ⟨q - 1, by omega⟩ ^ b).map (algebraMap D K)) ∈ intValued D K}
    (hassoc : Associated (toIntValuedAlgHom D K (f ⟨q - 1, by omega⟩))
      ⟨C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ *
        (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a *
          f ⟨q - 1, by omega⟩ ^ b).map (algebraMap D K)), hmem⟩) :
    a = 0 ∧ b = 1 := by
  obtain ⟨u, hu⟩ := hassoc
  obtain ⟨u₀, hu₀⟩ := isUnit_intValued_iff.mp u.isUnit
  have huK : ((u : intValued D K) : K[X]) = C (algebraMap D K (u₀ : D)) := by rw [hu₀]; rfl
  let base : D[X] := ∏ i : Fin (q - 1), f ⟨i.1, by omega⟩
  let num : D[X] := base ^ a * f ⟨q - 1, by omega⟩ ^ b
  have hK_eq : (f ⟨q - 1, by omega⟩).map (algebraMap D K) * C (algebraMap D K (u₀ : D)) =
      C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ * num.map (algebraMap D K) := by
    have hval := congrArg Subtype.val hu
    rw [Subalgebra.coe_mul, coe_toIntValuedAlgHom, huK] at hval
    exact hval
  have hp_neK : algebraMap D K (p ^ ((N - 1) * a)) ≠ 0 :=
    (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr
      (pow_ne_zero _ hp.ne_zero)
  have hmulK : C (algebraMap D K (p ^ ((N - 1) * a) * (u₀ : D))) *
      (f ⟨q - 1, by omega⟩).map (algebraMap D K) = num.map (algebraMap D K) := by
    calc
      C (algebraMap D K (p ^ ((N - 1) * a) * (u₀ : D))) *
          (f ⟨q - 1, by omega⟩).map (algebraMap D K)
          = C (algebraMap D K (p ^ ((N - 1) * a))) *
              ((f ⟨q - 1, by omega⟩).map (algebraMap D K) * C (algebraMap D K (u₀ : D))) := by
        rw [map_mul, C_mul]; ring
      _ = C (algebraMap D K (p ^ ((N - 1) * a))) *
            (C (algebraMap D K (p ^ ((N - 1) * a)))⁻¹ * num.map (algebraMap D K)) := by
        rw [hK_eq]
      _ = num.map (algebraMap D K) := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hp_neK, C_1, one_mul]
  have hmulD : C (p ^ ((N - 1) * a) * (u₀ : D)) * f ⟨q - 1, by omega⟩ = num := by
    apply map_injective (algebraMap D K) (IsFractionRing.injective D K)
    simpa only [Polynomial.map_mul, map_C] using hmulK
  have hnum_monic : num.Monic :=
    ((monic_prod_of_monic Finset.univ _ fun i _ ↦ hf_monic _).pow a).mul
      ((hf_monic ⟨q - 1, by omega⟩).pow b)
  have hcoeff_eq : p ^ ((N - 1) * a) * (u₀ : D) = 1 := by
    have hlc := congrArg leadingCoeff hmulD
    have hC_ne : (p ^ ((N - 1) * a) * (u₀ : D)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp.ne_zero) u₀.ne_zero
    have hprod_ne : (C (p ^ ((N - 1) * a) * (u₀ : D))).leadingCoeff *
        (f ⟨q - 1, by omega⟩).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_C, (hf_monic ⟨q - 1, by omega⟩).leadingCoeff, mul_one]
      exact hC_ne
    rw [leadingCoeff_mul' hprod_ne, leadingCoeff_C,
      (hf_monic ⟨q - 1, by omega⟩).leadingCoeff, mul_one, hnum_monic.leadingCoeff] at hlc
    exact hlc
  have ha0 : a = 0 := by
    by_contra hane
    have hdvd_p : p ∣ (1 : D) := (dvd_pow_self p (by
      have : (N - 1) * a ≠ 0 := Nat.mul_ne_zero (by omega) hane; exact this)).trans
      ⟨(u₀ : D), hcoeff_eq.symm⟩
    exact hp.not_isUnit (isUnit_of_dvd_one hdvd_p)
  have hdeg_eq : (C (p ^ ((N - 1) * 0) * (u₀ : D)) * f ⟨q - 1, by omega⟩).natDegree =
      (base ^ 0 * f ⟨q - 1, by omega⟩ ^ b).natDegree :=
    congrArg natDegree (ha0 ▸ hmulD)
  have hu0_ne : (p ^ ((N - 1) * 0) * (u₀ : D)) ≠ 0 := by simp [u₀.ne_zero]
  rw [natDegree_C_mul hu0_ne, pow_zero, one_mul, (hf_monic ⟨q - 1, by omega⟩).natDegree_pow,
    hlast_deg] at hdeg_eq
  exact ⟨ha0, Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) (by omega)⟩

private lemma g1_mem_intValued {D K : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    [Field K] [Algebra D K] [IsFractionRing D K] {p : D} (hp : Prime p) {q N : ℕ} (hq : 2 ≤ q)
    (hN : 2 ≤ N) (e : Fin q ≃ D ⧸ (IsDedekindDomain.HeightOneSpectrum.ofIrreducible
      hp.irreducible).asIdeal)
    {a : Fin q → D}
    (ha_eq : ∀ i : Fin q, Ideal.Quotient.mk
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).asIdeal (a i) = e i)
    {g f : Fin q → D[X]}
    (hg_eq : ∀ i : Fin q, g i = if i.1 < q - 1 then (X - C (a i)) ^ (N - 1) else (X - C (a i)) ^ N)
    (hcong : ∀ i : Fin q, f i - g i ∈ ((IsDedekindDomain.HeightOneSpectrum.ofIrreducible
      hp.irreducible).asIdeal ^ (N + 1)).map (C : D →+* D[X])) :
    C (algebraMap D K (p ^ (N * (N - 1))))⁻¹ *
      (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ N *
        f ⟨q - 1, by omega⟩ ^ (N - 1)).map (algebraMap D K)) ∈ intValued D K := by
  let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
  rw [C_inv_mul_map_mem_intValued_iff_forall_dvd (pow_ne_zero (N * (N - 1)) hp.ne_zero)]
  intro x
  let i₀ : Fin q := e.symm (Ideal.Quotient.mk P.asIdeal x)
  have hx_mem : x - a i₀ ∈ P.asIdeal := Ideal.Quotient.eq.mp (by
    rw [ha_eq i₀]
    exact (e.apply_symm_apply _).symm)
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow,
    ← IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hp.irreducible]
  rw [eval_mul, eval_pow, eval_pow]
  by_cases hi₀ : i₀.1 < q - 1
  · have hgi_mem : (g i₀).eval x ∈ P.asIdeal ^ (N - 1) := by
      rw [hg_eq i₀, ite_eq_left hi₀]
      simpa only [eval_pow, eval_sub, eval_X, eval_C] using Ideal.pow_mem_pow hx_mem (N - 1)
    have hfi_mem : (f i₀).eval x ∈ P.asIdeal ^ (N - 1) :=
      (mem_pow_iff_of_sub_mem_map_C (hcong i₀) x (by omega : N - 1 ≤ N + 1)).mpr hgi_mem
    have hbase_mem : (∏ i : Fin (q - 1), f ⟨i.1, by omega⟩).eval x ∈ P.asIdeal ^ (N - 1) := by
      rw [eval_prod, Finset.prod_eq_mul_prod_sdiff_singleton (⟨i₀.1, hi₀⟩ : Fin (q - 1))
        (fun i ↦ (f ⟨i.1, by omega⟩).eval x) (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact (P.asIdeal ^ (N - 1)).mul_mem_right _ hfi_mem
    have hpow_mem := Ideal.pow_mem_pow hbase_mem N
    rw [← pow_mul, mul_comm (N - 1) N] at hpow_mem
    exact Ideal.mul_mem_right _ _ hpow_mem
  · have hi₀_lt : i₀.1 < q := i₀.2
    have hi₀_eq : i₀ = ⟨q - 1, by omega⟩ := Fin.ext (show i₀.1 = q - 1 by omega)
    have hgi_mem : (g ⟨q - 1, by omega⟩).eval x ∈ P.asIdeal ^ N := by
      rw [hg_eq ⟨q - 1, by omega⟩, ite_eq_right (lt_irrefl _)]
      simpa only [eval_pow, eval_sub, eval_X, eval_C] using
        Ideal.pow_mem_pow (hi₀_eq ▸ hx_mem) N
    have hfi_mem : (f ⟨q - 1, by omega⟩).eval x ∈ P.asIdeal ^ N :=
      (mem_pow_iff_of_sub_mem_map_C (hcong ⟨q - 1, by omega⟩) x
        (by omega : N ≤ N + 1)).mpr hgi_mem
    have hpow_mem := Ideal.pow_mem_pow hfi_mem (N - 1)
    rw [← pow_mul] at hpow_mem
    exact Ideal.mul_mem_left _ _ hpow_mem

private lemma exists_unique_one_of_sum_eq_one {ι : Type*}
    {s : Finset ι} {b : ι → ℕ} (hs : ∑ i ∈ s, b i = 1) :
    ∃ t₁ ∈ s, b t₁ = 1 ∧ ∀ t ∈ s, t ≠ t₁ → b t = 0 := by
  classical
  have hex : ∃ t₁ ∈ s, 0 < b t₁ := by
    by_contra! h0
    have hsum0 : ∑ i ∈ s, b i = 0 := Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (h0 i hi)
    omega
  obtain ⟨t₁, ht₁, hb₁⟩ := hex
  have hsplit := Finset.add_sum_erase s b ht₁
  have hle1 : b t₁ ≤ 1 := by omega
  have hb1_eq : b t₁ = 1 := by omega
  have hrest0 : ∑ i ∈ s.erase t₁, b i = 0 := by omega
  refine ⟨t₁, ht₁, hb1_eq, fun t ht hne ↦ ?_⟩
  exact Finset.sum_eq_zero_iff.mp hrest0 t (Finset.mem_erase.mpr ⟨hne, ht⟩)

end Helpers

section MainTheorem

/-- **Main Theorem** (`\label{theorem:main}`, Section 3 of Nakato & Rissner, `arXiv:2405.16131v1`):
for every principal ideal domain `D` with fraction field `K` and infinitely many prime ideals of
finite index, and every integer `N ≥ 2`, there exists an irreducible element
`F ∈ Polynomial.intValued D K` such that:
1. `F ^ n` has a unique irreducible factorization for all `n < N`;
2. `F ^ N` has exactly two essentially different irreducible factorizations (`Nat.card
   (FactorizationClass (F ^ N)) = 2`), one of length `2` and one of length `N`. -/
theorem theorem_main {D K : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (hInf : Infinite {P : Ideal D // P.IsPrime ∧ Finite (D ⧸ P)}) {N : ℕ} (hN : 2 ≤ N) :
    ∃ F : intValued D K,
      Irreducible F ∧
      (∀ n : ℕ, n < N → HasUniqueIrreducibleFactorization (F ^ n)) ∧
      Nat.card (FactorizationClass (F ^ N)) = 2 ∧
      ∃ L₁ L₂ : Multiset (intValued D K),
        IsIrreducibleFactorization (F ^ N) L₁ ∧
        IsIrreducibleFactorization (F ^ N) L₂ ∧
        ¬ Multiset.Rel Associated L₁ L₂ ∧
        L₁.card = 2 ∧
        L₂.card = N := by
  classical
  have hInfD : Infinite D := infinite_of_infinite_prime_finite_quot hInf
  have hInfMax : Infinite {M : Ideal D // M.IsMaximal} :=
    infinite_isMaximal_of_infinite_prime_finite_quot hInf
  obtain ⟨P₀⟩ := @Infinite.nonempty _ hInf
  have hP₀_ne_bot : P₀.1 ≠ ⊥ := ne_bot_of_isPrime_finite_quot hInfD P₀.2.2
  obtain ⟨p, hp_span⟩ := Submodule.IsPrincipal.principal P₀.1
  have hp_span' : P₀.1 = Ideal.span {p} := hp_span
  have hp0 : p ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (by rw [← hp_span']; exact hP₀_ne_bot)
  have hp : Prime p := (Ideal.span_singleton_prime hp0).mp (by rw [← hp_span']; exact P₀.2.1)
  let P := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible
  have hP_eq : P.asIdeal = P₀.1 :=
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hp.irreducible).trans hp_span.symm
  have hfinP : Finite (D ⧸ P.asIdeal) := hP_eq ▸ P₀.2.2
  obtain ⟨hq2_raw, e, a, ha_eq, ha_small⟩ := exists_residue_system_small_prime_zero hp hfinP
  let q : ℕ := Nat.card (D ⧸ P.asIdeal)
  have hq2 : 2 ≤ q := hq2_raw
  let g : Fin q → D[X] := fun i ↦
    if i.1 < q - 1 then (X - C (a i)) ^ (N - 1) else (X - C (a i)) ^ N
  have hg_eq : ∀ i : Fin q,
      g i = if i.1 < q - 1 then (X - C (a i)) ^ (N - 1) else (X - C (a i)) ^ N := fun _ ↦ rfl
  have hg_monic : ∀ i : Fin q, (g i).Monic := fun i ↦ by
    dsimp only [g]; split_ifs <;> exact (monic_X_sub_C _).pow _
  have hg_deg : ∀ i : Fin q, (g i).natDegree = if i.1 < q - 1 then N - 1 else N := fun i ↦ by
    dsimp only [g]
    split_ifs <;> rw [(monic_X_sub_C (a i)).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hg_deg_pos : ∀ i : Fin q, 0 < (g i).natDegree := fun i ↦ by
    rw [hg_deg i]; split_ifs <;> omega
  obtain ⟨f, hf_monic, hf_deg, hf_irrK, hf_pair, hcong, _⟩ :=
    fact_irreducibleReplacements (K := K) hInfMax g hg_monic hg_deg_pos N
  have hf_irrD : ∀ i : Fin q, Irreducible (f i) := fun i ↦
    (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (hf_monic i)).mpr (hf_irrK i)
  obtain ⟨hqd, hfd, hw_lt, hw_last⟩ := fixedDivisorPoly_fprod_eq_and_vals hp hq2 hN e ha_eq
    ha_small hg_eq hg_deg hf_monic hf_deg hfinP hcong
  let c : Fin q → D := fun k ↦ a k + p
  let c_last : D := c ⟨q - 1, by omega⟩
  have hF_mem := quintessential_mem_intValued (K := K) hp.ne_zero hfd
  let F : intValued D K := ⟨C (algebraMap D K (p ^ (N - 1)))⁻¹ *
    (∏ i : Fin q, f i).map (algebraMap D K), hF_mem⟩
  have hf_last_deg : (f ⟨q - 1, by omega⟩).natDegree = N := by
    rw [hf_deg, hg_deg, ite_eq_right (lt_irrefl _)]
  have hfprod_deg : (F : K[X]).natDegree = ∑ i : Fin q, (f i).natDegree := by
    have hred : IsReducedFraction (∏ i : Fin q, f i) (p ^ (N - 1)) (F : K[X]) := by
      refine ⟨pow_ne_zero (N - 1) hp.ne_zero, fun r hr _ ↦ ?_, rfl⟩
      exact ⟨(∏ i : Fin q, f i).natDegree, fun hdvd ↦ hr.not_isUnit <| isUnit_of_dvd_one <| by
        simpa [(monic_prod_of_monic Finset.univ f fun i _ ↦ hf_monic i).leadingCoeff] using hdvd⟩
    rw [hred.natDegree_eq, natDegree_prod_of_monic Finset.univ f fun i _ ↦ hf_monic i]
  have hF_deg_gt : N < (F : K[X]).natDegree := by
    rw [hfprod_deg, ← sum_fin_pred_add_last (by omega : 1 ≤ q) fun i ↦ (f i).natDegree,
      hf_last_deg]
    have hfirst_pos : 0 < (f ⟨0, by omega⟩).natDegree := by rw [hf_deg]; exact hg_deg_pos _
    have hsum_pos : 0 < ∑ i : Fin (q - 1), (f ⟨i.1, by omega⟩).natDegree :=
      hfirst_pos.trans_le <|
        Finset.single_le_sum (f := fun i : Fin (q - 1) ↦ (f ⟨i.1, by omega⟩).natDegree)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (q - 1)))
    omega
  have hF_nu : ¬ IsUnit F := fun hu ↦ by
    have h0 := (isUnit_intValued_iff_natDegree_eq_zero_and.mp hu).1
    omega
  have hF_irr : Irreducible F := by
    refine ⟨hF_nu, fun G₁ G₂ hprod ↦ ?_⟩
    have hF_pow1 : Associated (G₁ * G₂) (F ^ 1) := by
      simpa only [pow_one] using Associated.of_eq hprod.symm
    obtain ⟨a₁, a₂, b₁, b₂, ha_sum, hb_sum, ⟨hmem₁, hG₁⟩, ⟨hmem₂, hG₂⟩⟩ :=
      fact_quintessential hp hq2 (by omega : 1 ≤ N - 1) hf_monic hf_irrD hfd
        (fun j hj ↦ ⟨c j, hw_lt j hj⟩) hF_pow1
    have h1 := mul_le_mul_of_quintessential_eval hp hq2 f c_last hw_last.1 hw_last.2 hmem₁
    have h2 := mul_le_mul_of_quintessential_eval hp hq2 f c_last hw_last.1 hw_last.2 hmem₂
    rcases Nat.eq_or_lt_of_le (by omega : a₁ ≤ 1) with ha1_1 | ha1_lt
    · have ha2_0 : a₂ = 0 := by omega
      have hb1_ne0 : b₁ ≠ 0 := fun hb1_0 ↦ by
        rw [ha1_1, hb1_0, mul_one, zero_mul] at h1; omega
      have hb2_0 : b₂ = 0 := by omega
      exact Or.inr (isUnit_of_exp_zero hq2 f ha2_0 hb2_0 hG₂)
    · have ha1_0 : a₁ = 0 := by omega
      have ha2_1 : a₂ = 1 := by omega
      have hb2_ne0 : b₂ ≠ 0 := fun hb2_0 ↦ by
        rw [ha2_1, hb2_0, mul_one, zero_mul] at h2; omega
      have hb1_0 : b₁ = 0 := by omega
      exact Or.inl (isUnit_of_exp_zero hq2 f ha1_0 hb1_0 hG₁)
  have hrep_lt : ∀ {n : ℕ} (hn : n < N) {L : Multiset (intValued D K)},
      IsIrreducibleFactorization (F ^ n) L → Multiset.Rel Associated L (Multiset.replicate n F) :=
    fun {n} hn {L} hL ↦ by
      obtain ⟨l, a_exp, b_exp, hl_eq, ha_sum, hb_sum, hlt_assoc⟩ :=
        quintessential_factorization_multiset hp hq2 (by omega : 1 ≤ N - 1) hf_monic hf_irrD hfd
          (fun j hj ↦ ⟨c j, hw_lt j hj⟩) hL.2
      have hle_ab : ∀ t : Fin l.length, a_exp t ≤ b_exp t := fun t ↦ by
        obtain ⟨hmem_t, _⟩ := hlt_assoc t
        exact le_of_quintessential_eval_associated hp hq2 hN f c_last hw_last.1 hw_last.2 hn
          (ha_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)) hmem_t
      exact rel_associated_replicate_of_quintessential hp hq2 f hfd hL.1 hl_eq ha_sum hb_sum
        hle_ab hlt_assoc
  have huniq_lt : ∀ n : ℕ, n < N → HasUniqueIrreducibleFactorization (F ^ n) := fun n hn ↦
    ⟨⟨Multiset.replicate n F, fun _ hq ↦ (Multiset.mem_replicate.mp hq).2 ▸ hF_irr,
        by simp [Multiset.prod_replicate]⟩,
      fun L₁ L₂ hL₁ hL₂ ↦ Associates.rel_associated_iff_map_eq_map.mpr
        ((Associates.rel_associated_iff_map_eq_map.mp (hrep_lt hn hL₁)).trans
          (Associates.rel_associated_iff_map_eq_map.mp (hrep_lt hn hL₂)).symm)⟩
  let base : D[X] := ∏ i : Fin (q - 1), f ⟨i.1, by omega⟩
  let f_last : D[X] := f ⟨q - 1, by omega⟩
  have hG₁_mem : C (algebraMap D K (p ^ (N * (N - 1))))⁻¹ *
      ((base ^ N * f_last ^ (N - 1)).map (algebraMap D K)) ∈ intValued D K :=
    g1_mem_intValued hp hq2 hN e ha_eq hg_eq fun i ↦ hcong i P hfinP hqd
  let G₁ : intValued D K :=
    ⟨C (algebraMap D K (p ^ (N * (N - 1))))⁻¹ *
      ((base ^ N * f_last ^ (N - 1)).map (algebraMap D K)), hG₁_mem⟩
  let G₂ : intValued D K := toIntValuedAlgHom D K f_last
  have hG₁G₂ : G₁ * G₂ = F ^ N := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
    change (C (algebraMap D K (p ^ (N * (N - 1))))⁻¹ *
          ((base ^ N * f_last ^ (N - 1)).map (algebraMap D K))) *
          f_last.map (algebraMap D K) =
        (C (algebraMap D K (p ^ (N - 1)))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K)) ^ N
    have hnum : (base ^ N * f_last ^ (N - 1)) * f_last = (∏ i : Fin q, f i) ^ N := by
      rw [mul_assoc, ← pow_succ, show (N - 1) + 1 = N by omega, ← mul_pow,
        prod_fin_pred_mul_last_local (by omega : 1 ≤ q) f]
    rw [mul_assoc, ← Polynomial.map_mul, hnum, mul_pow, Polynomial.map_pow, ← C_pow, inv_pow,
      ← map_pow, ← pow_mul, mul_comm (N - 1) N]
  have hFN_img : IsImagePrimitive (F ^ N) :=
    isImagePrimitive_pow (quintessential_isImagePrimitive hp.ne_zero hfd) N
  have hG₂_irr : Irreducible G₂ := by
    have hG₂_img : IsImagePrimitive G₂ := hFN_img.of_dvd ⟨G₁, hG₁G₂.symm.trans (mul_comm G₁ G₂)⟩
    have hG₂_irrK : Irreducible (G₂ : K[X]) := by simpa [G₂] using hf_irrK ⟨q - 1, by omega⟩
    exact irreducible_of_isImagePrimitive_of_irreducible_map hG₂_img hG₂_irrK
  have hG₁_irr : Irreducible G₁ := by
    have hG₁_nu : ¬ IsUnit G₁ := fun hu ↦ by
      have hdeg0 := (isUnit_intValued_iff_natDegree_eq_zero_and.mp hu).1
      have hG₁_red : IsReducedFraction (base ^ N * f_last ^ (N - 1)) (p ^ (N * (N - 1)))
          (G₁ : K[X]) := by
        refine ⟨pow_ne_zero _ hp.ne_zero, fun r hr _ ↦ ?_, rfl⟩
        have hmon : (base ^ N * f_last ^ (N - 1)).Monic :=
          ((monic_prod_of_monic Finset.univ _ fun i _ ↦ hf_monic _).pow N).mul
            ((hf_monic ⟨q - 1, by omega⟩).pow (N - 1))
        exact ⟨(base ^ N * f_last ^ (N - 1)).natDegree, fun hdvd ↦
          hr.not_isUnit <| isUnit_of_dvd_one <| by simpa [hmon.leadingCoeff] using hdvd⟩
      have hbase_ne : base ^ N ≠ 0 :=
        ((monic_prod_of_monic Finset.univ _ fun i _ ↦ hf_monic _).pow N).ne_zero
      have hlast_ne : f_last ^ (N - 1) ≠ 0 :=
        ((hf_monic ⟨q - 1, by omega⟩).pow (N - 1)).ne_zero
      rw [hG₁_red.natDegree_eq, natDegree_mul hbase_ne hlast_ne,
        Polynomial.Monic.natDegree_pow (hf_monic ⟨q - 1, by omega⟩) (N - 1), hf_last_deg] at hdeg0
      have hpos_mul : 0 < (N - 1) * N := Nat.mul_pos (by omega) (by omega)
      omega
    refine ⟨hG₁_nu, fun H₁ H₂ hH ↦ ?_⟩
    have hprod3 : Associated (∏ t : Fin 3, (![H₁, H₂, G₂] : Fin 3 → intValued D K) t) (F ^ N) :=
      Associated.of_eq <| by
        rw [Fin.prod_univ_three]
        simpa [← hH] using hG₁G₂
    obtain ⟨a_e, b_e, ha_s, hb_s, hG_a⟩ := quintessential_factorization_prod hp hq2
      (by omega : 1 ≤ N - 1) hf_monic hf_irrD hfd (fun j hj ↦ ⟨c j, hw_lt j hj⟩) N 3
      ![H₁, H₂, G₂] hprod3
    obtain ⟨hmem₀, hH₁⟩ := hG_a 0
    obtain ⟨hmem₁, hH₂⟩ := hG_a 1
    obtain ⟨_, hG₂_a⟩ := hG_a 2
    obtain ⟨ha2, hb2⟩ := eq_zero_one_of_associated_toIntValued_last (K := K) hp hq2 hN f hf_monic
      hf_last_deg (a := a_e 2) (b := b_e 2) hG₂_a
    rw [Fin.sum_univ_three, ha2, add_zero] at ha_s
    rw [Fin.sum_univ_three, hb2] at hb_s
    have hle₀ := mul_le_mul_of_quintessential_eval hp hq2 f c_last hw_last.1 hw_last.2 hmem₀
    have hle₁ := mul_le_mul_of_quintessential_eval hp hq2 f c_last hw_last.1 hw_last.2 hmem₁
    have hsum_eq : (N - 1) * a_e 0 + (N - 1) * a_e 1 = b_e 0 * N + b_e 1 * N := by
      calc
        (N - 1) * a_e 0 + (N - 1) * a_e 1 = (N - 1) * (a_e 0 + a_e 1) := by ring
        _ = (N - 1) * N := by rw [ha_s]
        _ = (b_e 0 + b_e 1) * N := by rw [show b_e 0 + b_e 1 = N - 1 by omega]
        _ = b_e 0 * N + b_e 1 * N := by ring
    have heq₀ : (N - 1) * a_e 0 = b_e 0 * N := by omega
    have hcop : Nat.Coprime (N - 1) N := by
      have hsucc : (N - 1) + 1 = N := by omega
      rw [← hsucc]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hdvd₀ : N ∣ a_e 0 :=
      hcop.symm.dvd_of_dvd_mul_left ⟨b_e 0, heq₀.trans (mul_comm (b_e 0) N)⟩
    have ha0_le : a_e 0 ≤ N := by omega
    obtain ⟨k, hk⟩ := hdvd₀
    rcases eq_or_ne k 0 with rfl | hk0
    · have ha0_0 : a_e 0 = 0 := by omega
      have hb0_0 : b_e 0 = 0 := by
        rw [ha0_0, mul_zero] at heq₀
        exact (mul_eq_zero.mp heq₀.symm).resolve_right (by omega)
      exact Or.inl (isUnit_of_exp_zero hq2 f ha0_0 hb0_0 hH₁)
    · have hk1 : k = 1 := by
        have hk_le : k ≤ 1 := by
          have : N * k ≤ N * 1 := by simpa only [← hk, mul_one] using ha0_le
          exact Nat.le_of_mul_le_mul_left this (by omega)
        omega
      have ha0_N : a_e 0 = N := by rw [hk, hk1, mul_one]
      have ha1_0 : a_e 1 = 0 := by omega
      have hb0_eq : b_e 0 = N - 1 := by
        rw [ha0_N] at heq₀
        exact (Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) heq₀).symm
      have hb1_0 : b_e 1 = 0 := by omega
      exact Or.inr (isUnit_of_exp_zero hq2 f ha1_0 hb1_0 hH₂)
  let L₁ : Multiset (intValued D K) := {G₁, G₂}
  let L₂ : Multiset (intValued D K) := Multiset.replicate N F
  have hL₁ : IsIrreducibleFactorization (F ^ N) L₁ :=
    ⟨fun x hx ↦ (Multiset.mem_cons.mp hx).elim (· ▸ hG₁_irr)
      fun hx' ↦ (Multiset.mem_singleton.mp hx') ▸ hG₂_irr,
     by simp [L₁, hG₁G₂]⟩
  have hL₂ : IsIrreducibleFactorization (F ^ N) L₂ :=
    ⟨fun _ hq ↦ (Multiset.mem_replicate.mp hq).2 ▸ hF_irr, by simp [L₂]⟩
  have hL₁_ne_L₂ : ¬ Multiset.Rel Associated L₁ L₂ := by
    intro hrel
    obtain ⟨y, hy, hG₂y⟩ := Multiset.exists_mem_of_rel_of_mem hrel
      (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self G₂))
    have hG₂F : Associated G₂ F := (Multiset.mem_replicate.mp hy).2 ▸ hG₂y
    have hdeg_eq := Polynomial.natDegree_eq_of_associated_intValued hG₂F
    have hG₂_deg : (G₂ : K[X]).natDegree = N := by
      rw [coe_toIntValuedAlgHom, natDegree_map_eq_of_injective (IsFractionRing.injective D K),
        hf_last_deg]
    omega
  have hall_N : ∀ L : Multiset (intValued D K), IsIrreducibleFactorization (F ^ N) L →
      Multiset.Rel Associated L L₁ ∨ Multiset.Rel Associated L L₂ := fun L hL ↦ by
    obtain ⟨l, a_exp, b_exp, hl_eq, ha_sum, hb_sum, hlt_assoc⟩ :=
      quintessential_factorization_multiset hp hq2 (by omega : 1 ≤ N - 1) hf_monic hf_irrD hfd
        (fun j hj ↦ ⟨c j, hw_lt j hj⟩) hL.2
    have hineq_all : ∀ t : Fin l.length, (N - 1) * a_exp t ≤ b_exp t * N := fun t ↦
      mul_le_mul_of_quintessential_eval hp hq2 f c_last hw_last.1 hw_last.2 (hlt_assoc t).1
    by_cases hle_all : ∀ t : Fin l.length, a_exp t ≤ b_exp t
    · right
      exact rel_associated_replicate_of_quintessential hp hq2 f hfd hL.1 hl_eq ha_sum hb_sum
        hle_all hlt_assoc
    · left
      push Not at hle_all
      obtain ⟨t₀, ht₀⟩ := hle_all
      have hineq₀ := hineq_all t₀
      have h1 : (N - 1) * (b_exp t₀ + 1) ≤ (N - 1) * a_exp t₀ := Nat.mul_le_mul_left _ ht₀
      have h2 : (N - 1) * (b_exp t₀ + 1) ≤ b_exp t₀ * N := h1.trans hineq₀
      have h2' : (N - 1) * b_exp t₀ + (N - 1) ≤ (N - 1) * b_exp t₀ + b_exp t₀ := by
        calc
          (N - 1) * b_exp t₀ + (N - 1) = (N - 1) * (b_exp t₀ + 1) := by ring
          _ ≤ b_exp t₀ * N := h2
          _ = b_exp t₀ * ((N - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = (N - 1) * b_exp t₀ + b_exp t₀ := by ring
      have hb₀_ge : N - 1 ≤ b_exp t₀ := Nat.le_of_add_le_add_left h2'
      have ha₀_ge : N ≤ a_exp t₀ := by omega
      have ha₀_le : a_exp t₀ ≤ N :=
        ha_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t₀)
      have ha₀_eq : a_exp t₀ = N := by omega
      have hb₀_eq : b_exp t₀ = N - 1 := by omega
      have ha_other : ∀ t : Fin l.length, t ≠ t₀ → a_exp t = 0 := fun t hne ↦ by
        have hsum_erase := Finset.add_sum_erase Finset.univ a_exp (Finset.mem_univ t₀)
        have hrest0 : ∑ s ∈ Finset.univ.erase t₀, a_exp s = 0 := by omega
        exact Finset.sum_eq_zero_iff.mp hrest0 t (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩)
      have hsum_b_erase : ∑ s ∈ Finset.univ.erase t₀, b_exp s = 1 := by
        have hsum_erase := Finset.add_sum_erase Finset.univ b_exp (Finset.mem_univ t₀)
        omega
      obtain ⟨t₁, ht₁_erase, hb₁_eq, hb_other⟩ := exists_unique_one_of_sum_eq_one hsum_b_erase
      have ht₁_ne : t₁ ≠ t₀ := (Finset.mem_erase.mp ht₁_erase).1
      have hmem_pair : ∀ t : Fin l.length, t = t₀ ∨ t = t₁ := fun t ↦ by
        by_contra hnot
        rw [not_or] at hnot
        have hat0 : a_exp t = 0 := ha_other t hnot.1
        have hbt0 : b_exp t = 0 := hb_other t (Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ t⟩)
          hnot.2
        have hirr_t : Irreducible l[t] := hL.1 _ (hl_eq ▸ Multiset.mem_coe.mpr (List.getElem_mem _))
        exact hirr_t.not_isUnit (isUnit_of_exp_zero hq2 f hat0 hbt0 (hlt_assoc t).2)
      have ht₀_G₁ : Associated l[t₀] G₁ := by
        obtain ⟨hmem_t₀, ht₀_assoc⟩ := hlt_assoc t₀
        have hG₁_eq : (⟨C (algebraMap D K (p ^ ((N - 1) * a_exp t₀)))⁻¹ *
            (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a_exp t₀ *
              f ⟨q - 1, by omega⟩ ^ b_exp t₀).map (algebraMap D K)), hmem_t₀⟩ :
              intValued D K) = G₁ := Subtype.ext <| by
          simp only [ha₀_eq, hb₀_eq, mul_comm (N - 1) N]
          rfl
        exact hG₁_eq ▸ ht₀_assoc
      have ht₁_G₂ : Associated l[t₁] G₂ := by
        obtain ⟨hmem_t₁, ht₁_assoc⟩ := hlt_assoc t₁
        have ha₁_0 : a_exp t₁ = 0 := ha_other t₁ ht₁_ne
        have hG₂_eq : (⟨C (algebraMap D K (p ^ ((N - 1) * a_exp t₁)))⁻¹ *
            (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a_exp t₁ *
              f ⟨q - 1, by omega⟩ ^ b_exp t₁).map (algebraMap D K)), hmem_t₁⟩ :
              intValued D K) = G₂ := Subtype.ext <| by
          simp [G₂, f_last, ha₁_0, hb₁_eq]
        exact hG₂_eq ▸ ht₁_assoc
      have hlen2 : l.length = 2 := by
        have hle2 : (Finset.univ : Finset (Fin l.length)).card ≤ ({t₀, t₁} : Finset _).card :=
          Finset.card_le_card (fun t _ ↦ by
            rcases hmem_pair t with rfl | rfl <;> simp)
        have hge2 : 2 ≤ l.length := by
          have h1 := t₀.2; have h2 := t₁.2
          have hne : t₀.1 ≠ t₁.1 := fun h ↦ ht₁_ne (Fin.ext h).symm
          omega
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair ht₁_ne.symm] at hle2
        omega
      obtain ⟨x₀, x₁, rfl⟩ := List.length_eq_two.mp hlen2
      have hx_eq : (( [x₀, x₁] : List (intValued D K) ) : Multiset (intValued D K)) = L := hl_eq
      rw [← hx_eq]
      change Multiset.Rel Associated {x₀, x₁} {G₁, G₂}
      rcases hmem_pair ⟨0, by simp⟩ with h0 | h0
      · have h1 : (⟨1, by simp⟩ : Fin [x₀, x₁].length) = t₁ :=
          (hmem_pair ⟨1, by simp⟩).resolve_left fun h ↦ by
            have := congrArg Fin.val (h0.trans h.symm); simp at this
        have hx₀ : Associated x₀ G₁ := by simpa [← h0] using ht₀_G₁
        have hx₁ : Associated x₁ G₂ := by simpa [← h1] using ht₁_G₂
        exact Multiset.Rel.cons hx₀ (Multiset.Rel.cons hx₁ Multiset.Rel.zero)
      · have h1 : (⟨1, by simp⟩ : Fin [x₀, x₁].length) = t₀ :=
          (hmem_pair ⟨1, by simp⟩).resolve_right fun h ↦ by
            have := congrArg Fin.val (h0.trans h.symm); simp at this
        have hx₀ : Associated x₀ G₂ := by simpa [← h0] using ht₁_G₂
        have hx₁ : Associated x₁ G₁ := by simpa [← h1] using ht₀_G₁
        rw [Multiset.pair_comm G₁ G₂]
        exact Multiset.Rel.cons hx₀ (Multiset.Rel.cons hx₁ Multiset.Rel.zero)
  refine ⟨F, hF_irr, huniq_lt, ?_, L₁, L₂, hL₁, hL₂, hL₁_ne_L₂, ?_, ?_⟩
  · exact natCard_factorizationClass_eq_two_iff.mpr ⟨L₁, L₂, hL₁, hL₂, hL₁_ne_L₂, hall_N⟩
  · simp [L₁]
  · simp [L₂]

end MainTheorem

section ConcreteIntWitnesses

/-- The ring of integers `ℤ` has infinitely many prime ideals of finite index. -/
theorem infinite_prime_finite_quotient_int :
    Infinite {P : Ideal ℤ // P.IsPrime ∧ Finite (ℤ ⧸ P)} := by
  have hinf : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  refine Infinite.of_injective (fun p : {p : ℕ // p.Prime} ↦
      ⟨Ideal.span {(p.1 : ℤ)},
        Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp p.2), by
          have : Fact p.1.Prime := ⟨p.2⟩
          exact Finite.of_equiv (ZMod p.1) (Int.quotientSpanNatEquivZMod p.1).toEquiv.symm⟩)
    fun p q hpq ↦ Subtype.ext ?_
  have hspan : Ideal.span {(p.1 : ℤ)} = Ideal.span {(q.1 : ℤ)} := congrArg Subtype.val hpq
  have hassoc : Associated (p.1 : ℤ) (q.1 : ℤ) := Ideal.span_singleton_eq_span_singleton.mp hspan
  exact Int.ofNat.inj (Int.eq_of_associated_of_nonneg hassoc (Int.natCast_nonneg _)
    (Int.natCast_nonneg _))

/-- Concrete `(ℤ, ℚ)` specialization of `theorem_main` for arbitrary `N ≥ 2`: establishes joint
intended-domain satisfiability of all hypotheses and conclusions of Theorem 1 in
`Polynomial.intValued ℤ ℚ`. -/
theorem theorem_main_int {N : ℕ} (hN : 2 ≤ N) :
    ∃ F : intValued ℤ ℚ,
      Irreducible F ∧
      (∀ n : ℕ, n < N → HasUniqueIrreducibleFactorization (F ^ n)) ∧
      Nat.card (FactorizationClass (F ^ N)) = 2 ∧
      ∃ L₁ L₂ : Multiset (intValued ℤ ℚ),
        IsIrreducibleFactorization (F ^ N) L₁ ∧
        IsIrreducibleFactorization (F ^ N) L₂ ∧
        ¬ Multiset.Rel Associated L₁ L₂ ∧
        L₁.card = 2 ∧
        L₂.card = N :=
  theorem_main infinite_prime_finite_quotient_int hN

/-- Concrete `(ℤ, ℚ)` witness at `N = 2`. -/
theorem theorem_main_int_two :
    ∃ F : intValued ℤ ℚ,
      Irreducible F ∧
      (∀ n : ℕ, n < 2 → HasUniqueIrreducibleFactorization (F ^ n)) ∧
      Nat.card (FactorizationClass (F ^ 2)) = 2 ∧
      ∃ L₁ L₂ : Multiset (intValued ℤ ℚ),
        IsIrreducibleFactorization (F ^ 2) L₁ ∧
        IsIrreducibleFactorization (F ^ 2) L₂ ∧
        ¬ Multiset.Rel Associated L₁ L₂ ∧
        L₁.card = 2 ∧
        L₂.card = 2 :=
  theorem_main_int le_rfl

/-- Concrete `(ℤ, ℚ)` witness at `N = 3`. -/
theorem theorem_main_int_three :
    ∃ F : intValued ℤ ℚ,
      Irreducible F ∧
      (∀ n : ℕ, n < 3 → HasUniqueIrreducibleFactorization (F ^ n)) ∧
      Nat.card (FactorizationClass (F ^ 3)) = 2 ∧
      ∃ L₁ L₂ : Multiset (intValued ℤ ℚ),
        IsIrreducibleFactorization (F ^ 3) L₁ ∧
        IsIrreducibleFactorization (F ^ 3) L₂ ∧
        ¬ Multiset.Rel Associated L₁ L₂ ∧
        L₁.card = 2 ∧
        L₂.card = 3 :=
  theorem_main_int (by decide)

end ConcreteIntWitnesses

end Papers.arxiv_2405_16131
