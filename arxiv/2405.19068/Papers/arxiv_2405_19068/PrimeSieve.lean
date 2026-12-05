module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikhamoni Nath, Arpan Chandra Mazumder,
   Dhiren Kumar Basnet, "Primitive normal pairs with prescribed traces over finite fields",
   arXiv:2405.19068 (v1), https://arxiv.org/abs/2405.19068. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19068.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.FieldTheory.Finite.FrobeniusOrder.Counting
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-Sieve Inequality and Refutations of Section 4 Sieve Bounds

This module formalizes Section 4 of *Primitive normal pairs with prescribed traces over finite
fields* (`arXiv:2405.19068v1`), together with membership of $1 / (X^k (X - 1))$ in
$\mathcal{R}_{q^m}^{k+1}$ and joint non-vacuity witnesses, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_19068.sieve1_ineq`: prime-sieve lower bound on full primitive normal pair
  counts.
- `Papers.arxiv_2405_19068.inRqm_inv_X_pow_mul_X_sub_one`,
  `Papers.arxiv_2405_19068.inRqm_four_inv_X_cubed_mul_X_sub_one`: membership of
  $1 / (X^k (X - 1))$ in $\mathcal{R}_{|E|}^{k+1}$.
- `Papers.arxiv_2405_19068.not_sieve2_bound`,
  `Papers.arxiv_2405_19068.sieve2_hypotheses_nonvacuous`: refutation and hypothesis non-vacuity
  for the polynomial-factor error bound in Section 4.
- `Papers.arxiv_2405_19068.not_psieve_theorem`,
  `Papers.arxiv_2405_19068.not_psieve_theorem_intended_l`,
  `Papers.arxiv_2405_19068.psieve_hypotheses_nonvacuous`: refutations and hypothesis non-vacuity
  for both the literal and intended-$l$ prime-sieve sufficient conditions.

## Source correspondence

* `main.tex` (`arXiv:2405.19068v1`):
  * Lemma `\label{sieve1}` (`main.tex:294-300`): `sieve1_ineq`.
  * Lemma `\label{sieve2}` (`main.tex:302-311`): `not_sieve2_bound`,
    `sieve2_hypotheses_nonvacuous`.
  * Theorem `\label{psieve}` (`main.tex:314-324`): `not_psieve_theorem`,
    `not_psieve_theorem_intended_l`, `psieve_hypotheses_nonvacuous`.

## Formalization Notes

* The refuted statements `not_sieve2_bound`, `not_psieve_theorem`, and
  `not_psieve_theorem_intended_l` are documented in `Papers/arxiv_2405_19068/README.md`.
-/

public section

open Polynomial PaperLib.Polynomial

namespace Papers.arxiv_2405_19068

/-! ### 1. Prime-Sieve Lower Bound -/

section PrimeSieveIneq

private lemma isMFree_of_dvd {E : Type*} [Field E] {m₁ m₂ : ℕ} (hdvd : m₁ ∣ m₂)
    (hm₂ : m₂ ∣ Nat.card E - 1) {x : E} (hx : PaperLib.FiniteField.IsMFree m₂ x) :
    PaperLib.FiniteField.IsMFree m₁ x := by
  rw [PaperLib.FiniteField.isMFree_iff] at hx ⊢
  exact ⟨hx.1, hdvd.trans hm₂, fun d hd β hβ ↦ hx.2.2 d (hd.trans hdvd) β hβ⟩

private lemma isMFree_card_sub_one_iff {E : Type*} [Field E] [Finite E] {d : ℕ}
    (hd : d ∣ Nat.card E - 1) (x : E) :
    PaperLib.FiniteField.IsMFree (Nat.card E - 1) x ↔
      PaperLib.FiniteField.IsMFree d x ∧
        ∀ p ∈ (Nat.card E - 1).primeFactors.filter (¬ · ∣ d),
          PaperLib.FiniteField.IsMFree (p * d) x := by
  set N := Nat.card E - 1
  constructor
  · intro hx
    refine ⟨isMFree_of_dvd hd dvd_rfl hx, fun p hp ↦ ?_⟩
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have hcop : Nat.Coprime p d := hp.1.1.coprime_iff_not_dvd.mpr hp.2
    exact isMFree_of_dvd (hcop.mul_dvd_of_dvd_of_dvd hp.1.2.1 hd) dvd_rfl hx
  · rintro ⟨hxd, hxp⟩
    rw [PaperLib.FiniteField.isMFree_iff] at hxd ⊢
    refine ⟨hxd.1, dvd_rfl, fun k hk β hβ ↦ ?_⟩
    have hN_pos : 0 < N := Nat.sub_pos_of_lt Finite.one_lt_card
    by_contra hk1
    obtain ⟨p, hp_prime, q, rfl⟩ := Nat.exists_prime_and_dvd hk1
    have hpow : (β ^ q) ^ p = x := by rw [← pow_mul, mul_comm, hβ]
    by_cases hpd : p ∣ d
    · exact hp_prime.ne_one (hxd.2.2 p hpd (β ^ q) hpow)
    · have hp_mem : p ∈ N.primeFactors.filter (¬ · ∣ d) := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, (dvd_mul_right p q).trans hk, hN_pos.ne'⟩, hpd⟩
      exact hp_prime.ne_one
        ((PaperLib.FiniteField.isMFree_iff.mp (hxp p hp_mem)).2.2 p
          (dvd_mul_right p d) (β ^ q) hpow)

private lemma isGFree_of_dvd {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    {M₁ M₂ : F[X]} (hdvd : M₁ ∣ M₂) (hM₂ : M₂ ∣ X ^ Module.finrank F E - 1) {x : E}
    (hx : PaperLib.FiniteField.IsGFree F M₂ x) :
    PaperLib.FiniteField.IsGFree F M₁ x := by
  rw [PaperLib.FiniteField.isGFree_iff] at hx ⊢
  exact ⟨hdvd.trans hM₂, fun h hh hd β hβ ↦ hx.2 h hh (hd.trans hdvd) β hβ⟩

private lemma isGFree_X_pow_finrank_sub_one_iff {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {g : F[X]}
    (hg : g ∣ X ^ Module.finrank F E - 1) (x : E) :
    PaperLib.FiniteField.IsGFree F (X ^ Module.finrank F E - 1) x ↔
      PaperLib.FiniteField.IsGFree F g x ∧
        ∀ h ∈ polyRemIrred (Module.finrank F E) g,
          PaperLib.FiniteField.IsGFree F (h * g) x := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  constructor
  · intro hx
    refine ⟨isGFree_of_dvd hg dvd_rfl hx, fun h hh ↦ ?_⟩
    rw [mem_polyRemIrred Module.finrank_pos] at hh
    have hcop : IsCoprime h g := (hh.2.1.isCoprime_or_dvd g).resolve_right hh.2.2
    exact isGFree_of_dvd (hcop.mul_dvd hh.1.2 hg) dvd_rfl hx
  · rintro ⟨hxg, hxh⟩
    rw [PaperLib.FiniteField.isGFree_iff] at hxg ⊢
    refine ⟨dvd_rfl, fun u hu_mon hu_dvd β hβ ↦ ?_⟩
    by_contra hu1
    have hu_nunit : ¬ IsUnit u := by rwa [hu_mon.isUnit_iff]
    obtain ⟨h₀, hh₀_irr, hh₀_dvd⟩ :=
      WfDvdMonoid.exists_irreducible_factor hu_nunit hu_mon.ne_zero
    let _ := Classical.decEq F
    set h := normalize h₀
    have hh_mon : h.Monic := monic_normalize hh₀_irr.ne_zero
    have hh_irr : Irreducible h := (normalize_associated h₀).symm.irreducible hh₀_irr
    obtain ⟨q, hq⟩ := (normalize_associated h₀).dvd.trans hh₀_dvd
    have hβ' : (let _ := Fintype.ofFinite F;
        Polynomial.aeval (FiniteField.frobeniusLinearMap F E) h
          (Polynomial.aeval (FiniteField.frobeniusLinearMap F E) q β) = x) := by
      simpa [hq, map_mul, mul_apply_eq_comp] using hβ
    by_cases hhg : h ∣ g
    · exact hh_irr.not_isUnit ((hxg.2 h hh_mon hhg _ hβ').symm ▸ isUnit_one)
    · have hh_mem : h ∈ polyRemIrred (Module.finrank F E) g :=
        (mem_polyRemIrred Module.finrank_pos).mpr
          ⟨⟨hh_mon, (dvd_mul_right h q).trans (hq ▸ hu_dvd)⟩, hh_irr, hhg⟩
      have hfree := (PaperLib.FiniteField.isGFree_iff F).mp (hxh h hh_mem)
      exact hh_irr.not_isUnit ((hfree.2 h hh_mon (dvd_mul_right h g) _ hβ').symm ▸ isUnit_one)

private lemma finset_card_filter_forall_ge {α ι : Type*} [DecidableEq α]
    {S : Finset α} {I : Finset ι} {A : ι → Finset α} (hsub : ∀ i ∈ I, A i ⊆ S) :
    ((S.filter fun x ↦ ∀ i ∈ I, x ∈ A i).card : ℤ) ≥
      (∑ i ∈ I, ((A i).card : ℤ)) - ((I.card : ℤ) - 1) * (S.card : ℤ) := by
  classical
  have hT : ((S.filter fun x ↦ ∀ i ∈ I, x ∈ A i).card : ℤ) =
      ∑ x ∈ S, if ∀ i ∈ I, x ∈ A i then (1 : ℤ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hA : ∀ i ∈ I, ((A i).card : ℤ) = ∑ x ∈ S, if x ∈ A i then (1 : ℤ) else 0 := by
    intro i hi
    have heq : A i = S.filter (· ∈ A i) := by
      ext x
      exact ⟨fun hx ↦ Finset.mem_filter.mpr ⟨hsub i hi hx, hx⟩,
        fun hx ↦ (Finset.mem_filter.mp hx).2⟩
    conv_lhs => rw [heq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hI : ((I.card : ℤ) - 1) * (S.card : ℤ) = ∑ _x ∈ S, ((I.card : ℤ) - 1) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hT, Finset.sum_congr rfl hA, Finset.sum_comm, hI, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with hx
  · have hsum : (∑ i ∈ I, if x ∈ A i then (1 : ℤ) else 0) = (I.card : ℤ) := by
      calc (∑ i ∈ I, if x ∈ A i then (1 : ℤ) else 0) = ∑ _i ∈ I, (1 : ℤ) :=
            Finset.sum_congr rfl fun i hi ↦ by simp [hx i hi]
        _ = (I.card : ℤ) := by simp
    omega
  · push Not at hx
    obtain ⟨i₀, hi₀, hnot⟩ := hx
    rw [← Finset.add_sum_erase I _ hi₀]
    simp only [hnot, ↓reduceIte, zero_add]
    have hle : (∑ i ∈ I.erase i₀, if x ∈ A i then (1 : ℤ) else 0) ≤
        ∑ _i ∈ I.erase i₀, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
    have h1le : 1 ≤ I.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    have hcard : ((I.erase i₀).card : ℤ) = (I.card : ℤ) - 1 := by
      rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub h1le, Nat.cast_one]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hle
    omega

/-- Prime-sieve lower bound on the count of primitive normal pairs with prescribed traces in terms
of single prime-divisor and monic-irreducible-factor extensions beyond $(d, d, g, g)$. -/
theorem sieve1_ineq {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    (f : RatFunc E) (a b : F) {d : ℕ} (hd : d ∣ Nat.card E - 1)
    {g : F[X]} (hg : g ∣ X ^ Module.finrank F E - 1) :
    let P := (Nat.card E - 1).primeFactors.filter (¬ · ∣ d)
    let G := polyRemIrred (Module.finrank F E) g
    ((countPairs F f a b (Nat.card E - 1) (Nat.card E - 1)
        (X ^ Module.finrank F E - 1) (X ^ Module.finrank F E - 1) : ℤ)) ≥
      (∑ p ∈ P, (countPairs F f a b (p * d) d g g : ℤ)) +
      (∑ p ∈ P, (countPairs F f a b d (p * d) g g : ℤ)) +
      (∑ h ∈ G, (countPairs F f a b d d (h * g) g : ℤ)) +
      (∑ h ∈ G, (countPairs F f a b d d g (h * g) : ℤ)) -
      (2 * (P.card : ℤ) + 2 * (G.card : ℤ) - 1) * (countPairs F f a b d d g g : ℤ) := by
  classical
  intro P G
  have : FiniteDimensional F E := Module.Finite.of_finite
  let mkSet : ℕ → ℕ → F[X] → F[X] → Finset E := fun e₁ e₂ g₁ g₂ ↦
    Finset.univ.filter fun ε : E ↦
      ε ∉ exclSet E f ∧
      PaperLib.FiniteField.IsMFree e₁ ε ∧
      PaperLib.FiniteField.IsGFree F g₁ ε ∧
      PaperLib.FiniteField.IsMFree e₂ (f.eval (RingHom.id E) ε) ∧
      PaperLib.FiniteField.IsGFree F g₂ (f.eval (RingHom.id E) ε) ∧
      Algebra.trace F E ε = a ∧ Algebra.trace F E (f.eval (RingHom.id E) ε) = b
  have hcount : ∀ e₁ e₂ g₁ g₂, countPairs F f a b e₁ e₂ g₁ g₂ = (mkSet e₁ e₂ g₁ g₂).card := by
    intro e₁ e₂ g₁ g₂
    rw [countPairs_def]
  let S := mkSet d d g g
  let I : Finset ((ℕ ⊕ ℕ) ⊕ (F[X] ⊕ F[X])) := (P.disjSum P).disjSum (G.disjSum G)
  let A : ((ℕ ⊕ ℕ) ⊕ (F[X] ⊕ F[X])) → Finset E :=
    Sum.elim (Sum.elim (fun p ↦ mkSet (p * d) d g g) (fun p ↦ mkSet d (p * d) g g))
      (Sum.elim (fun h ↦ mkSet d d (h * g) g) (fun h ↦ mkSet d d g (h * g)))
  have hm_dvd : ∀ p ∈ P, p * d ∣ Nat.card E - 1 := fun p hp ↦ by
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact (hp.1.1.coprime_iff_not_dvd.mpr hp.2).mul_dvd_of_dvd_of_dvd hp.1.2.1 hd
  have hg_dvd : ∀ h ∈ G, h * g ∣ X ^ Module.finrank F E - 1 := fun h hh ↦ by
    have hh' := (mem_polyRemIrred Module.finrank_pos).mp hh
    exact ((hh'.2.1.isCoprime_or_dvd g).resolve_right hh'.2.2).mul_dvd hh'.1.2 hg
  have hsub : ∀ i ∈ I, A i ⊆ S := by
    intro i hi ε hε
    simp only [I, Finset.mem_disjSum] at hi
    rcases hi with ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩ |
      ⟨_, ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩, rfl⟩
    · dsimp only [A, Sum.elim_inl, mkSet] at hε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε.1,
        isMFree_of_dvd (dvd_mul_left d p) (hm_dvd p hp) hε.2.1, hε.2.2⟩
    · dsimp only [A, Sum.elim_inl, Sum.elim_inr, mkSet] at hε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε.1, hε.2.1, hε.2.2.1,
        isMFree_of_dvd (dvd_mul_left d p) (hm_dvd p hp) hε.2.2.2.1, hε.2.2.2.2⟩
    · dsimp only [A, Sum.elim_inr, Sum.elim_inl, mkSet] at hε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε.1, hε.2.1,
        isGFree_of_dvd (dvd_mul_left g h) (hg_dvd h hh) hε.2.2.1, hε.2.2.2⟩
    · dsimp only [A, Sum.elim_inr, mkSet] at hε
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hε.1, hε.2.1, hε.2.2.1, hε.2.2.2.1,
        isGFree_of_dvd (dvd_mul_left g h) (hg_dvd h hh) hε.2.2.2.2.1, hε.2.2.2.2.2⟩
  have hfull : mkSet (Nat.card E - 1) (Nat.card E - 1)
        (X ^ Module.finrank F E - 1) (X ^ Module.finrank F E - 1) =
      S.filter (fun ε ↦ ∀ i ∈ I, ε ∈ A i) := by
    ext ε
    simp only [S, Finset.mem_filter]
    constructor
    · intro hfull_mem
      dsimp only [mkSet] at hfull_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfull_mem
      rcases hfull_mem with ⟨hS, hm1, hg1, hm2, hg2, htr⟩
      have hm1' := (isMFree_card_sub_one_iff hd ε).mp hm1
      have hm2' := (isMFree_card_sub_one_iff hd (f.eval (RingHom.id E) ε)).mp hm2
      have hg1' := (isGFree_X_pow_finrank_sub_one_iff hg ε).mp hg1
      have hg2' := (isGFree_X_pow_finrank_sub_one_iff hg (f.eval (RingHom.id E) ε)).mp hg2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hm1'.1, hg1'.1, hm2'.1, hg2'.1, htr⟩,
        fun i hi ↦ ?_⟩
      simp only [I, Finset.mem_disjSum] at hi
      rcases hi with ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩ |
        ⟨_, ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩, rfl⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hS, hm1'.2 p hp, hg1'.1, hm2'.1, hg2'.1, htr⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hS, hm1'.1, hg1'.1, hm2'.2 p hp, hg2'.1, htr⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hS, hm1'.1, hg1'.2 h hh, hm2'.1, hg2'.1, htr⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hS, hm1'.1, hg1'.1, hm2'.1, hg2'.2 h hh, htr⟩
    · rintro ⟨hS_mem, hall⟩
      dsimp only [mkSet] at hS_mem ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS_mem ⊢
      rcases hS_mem with ⟨hS, hm1, hg1, hm2, hg2, htr⟩
      refine ⟨hS, (isMFree_card_sub_one_iff hd ε).mpr ⟨hm1, fun p hp ↦ ?_⟩,
        (isGFree_X_pow_finrank_sub_one_iff hg ε).mpr ⟨hg1, fun h hh ↦ ?_⟩,
        (isMFree_card_sub_one_iff hd (f.eval (RingHom.id E) ε)).mpr ⟨hm2, fun p hp ↦ ?_⟩,
        (isGFree_X_pow_finrank_sub_one_iff hg (f.eval (RingHom.id E) ε)).mpr
          ⟨hg2, fun h hh ↦ ?_⟩, htr⟩
      · have hm := hall (Sum.inl (Sum.inl p)) (Finset.mem_disjSum.mpr
          (Or.inl ⟨_, Finset.mem_disjSum.mpr (Or.inl ⟨p, hp, rfl⟩), rfl⟩))
        exact (Finset.mem_filter.mp hm).2.2.1
      · have hm := hall (Sum.inr (Sum.inl h)) (Finset.mem_disjSum.mpr
          (Or.inr ⟨_, Finset.mem_disjSum.mpr (Or.inl ⟨h, hh, rfl⟩), rfl⟩))
        exact (Finset.mem_filter.mp hm).2.2.2.1
      · have hm := hall (Sum.inl (Sum.inr p)) (Finset.mem_disjSum.mpr
          (Or.inl ⟨_, Finset.mem_disjSum.mpr (Or.inr ⟨p, hp, rfl⟩), rfl⟩))
        exact (Finset.mem_filter.mp hm).2.2.2.2.1
      · have hm := hall (Sum.inr (Sum.inr h)) (Finset.mem_disjSum.mpr
          (Or.inr ⟨_, Finset.mem_disjSum.mpr (Or.inr ⟨h, hh, rfl⟩), rfl⟩))
        exact (Finset.mem_filter.mp hm).2.2.2.2.2.1
  have hineq := finset_card_filter_forall_ge hsub
  have hI_card : (I.card : ℤ) = 2 * (P.card : ℤ) + 2 * (G.card : ℤ) := by
    simp only [I, Finset.card_disjSum, Nat.cast_add]; ring
  have hsum_eq : (∑ i ∈ I, ((A i).card : ℤ)) =
      (∑ p ∈ P, (countPairs F f a b (p * d) d g g : ℤ)) +
      (∑ p ∈ P, (countPairs F f a b d (p * d) g g : ℤ)) +
      (∑ h ∈ G, (countPairs F f a b d d (h * g) g : ℤ)) +
      (∑ h ∈ G, (countPairs F f a b d d g (h * g) : ℤ)) := by
    simp only [I, Finset.sum_disjSum, A, Sum.elim_inl, Sum.elim_inr, hcount]; ring
  rw [hsum_eq, hI_card, ← hcount d d g g] at hineq
  rw [hcount, hfull]
  exact hineq

end PrimeSieveIneq

/-! ### 2. Rational Functions in $\mathcal{R}_{q^m}^n$ and Trace Nonvanishing -/

section RatFuncAndTrace

private lemma num_denom_inv_X_pow_mul_X_sub_one {E : Type*} [Field E] (k : ℕ) :
    let f : RatFunc E := 1 / (RatFunc.X ^ k * (RatFunc.X - 1))
    f.num = 1 ∧ f.denom = X ^ k * (X - 1) := by
  intro f
  set D : E[X] := X ^ k * (X - 1)
  have hD_mon : D.Monic := (monic_X_pow k).mul (by simpa using monic_X_sub_C (1 : E))
  have hf_eq : f = algebraMap E[X] (RatFunc E) 1 / algebraMap E[X] (RatFunc E) D := by
    simp [f, D, RatFunc.algebraMap_X]
  have hmul : f.num * D = f.denom := by
    have hD0 : algebraMap E[X] (RatFunc E) D ≠ 0 := RatFunc.algebraMap_ne_zero hD_mon.ne_zero
    have hrat : (algebraMap E[X] (RatFunc E) f.num / algebraMap E[X] (RatFunc E) f.denom) *
        algebraMap E[X] (RatFunc E) D = algebraMap E[X] (RatFunc E) 1 := by
      rw [RatFunc.num_div_denom, hf_eq, div_mul_cancel₀ _ hD0]
    have hden0 : algebraMap E[X] (RatFunc E) f.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
    rw [div_mul_eq_mul_div, div_eq_iff hden0, map_one, one_mul, ← map_mul] at hrat
    exact IsFractionRing.injective E[X] (RatFunc E) hrat
  have hD_dvd : D ∣ f.denom := ⟨f.num, by rw [← hmul, mul_comm]⟩
  have hden_dvd : f.denom ∣ D :=
    (RatFunc.isCoprime_num_denom f).symm.dvd_of_dvd_mul_left ⟨1, by rw [hmul, mul_one]⟩
  have hden_eq : f.denom = D :=
    eq_of_monic_of_associated (RatFunc.monic_denom f) hD_mon (associated_of_dvd_dvd hden_dvd hD_dvd)
  have hnum_eq : f.num = 1 := by
    rw [hden_eq] at hmul
    exact mul_right_cancel₀ hD_mon.ne_zero (by simpa using hmul)
  exact ⟨hnum_eq, hden_eq⟩

/-- For every finite field $E$ and $k \in \mathbb{N}$, the rational function
$1 / (X^k (X - 1))$ belongs to $\mathcal{R}_{|E|}^{k + 1}$. -/
theorem inRqm_inv_X_pow_mul_X_sub_one {E : Type*} [Field E] [Finite E] (k : ℕ) :
    InRqm (k + 1) (1 / (RatFunc.X ^ k * (RatFunc.X - 1)) : RatFunc E) := by
  set f : RatFunc E := 1 / (RatFunc.X ^ k * (RatFunc.X - 1))
  obtain ⟨hnum, hden⟩ := num_denom_inv_X_pow_mul_X_sub_one (E := E) k
  have hdegD : (X ^ k * (X - 1 : E[X])).natDegree = k + 1 := by
    rw [natDegree_mul (pow_ne_zero k X_ne_zero) (by simpa using X_sub_C_ne_zero (1 : E)),
      natDegree_X_pow, show (X - 1 : E[X]) = X - C 1 by simp, natDegree_X_sub_C]
  refine (inRqm_iff).mpr ⟨?_, ?_, ?_⟩
  · rw [hnum, hden, natDegree_one, zero_add, hdegD]
  · intro c j h d hd_dvd hd_ne1 hf
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.sub_pos_of_lt Finite.one_lt_card).ne' hd_dvd
    have hd2 : 2 ≤ d := by omega
    have hirr : Irreducible (X - 1 : E[X]) := by simpa using irreducible_X_sub_C (1 : E)
    have hprime : Prime (X - 1 : E[X]) := hirr.prime
    have hndvd_X : ¬ (X - 1 : E[X]) ∣ X := fun hdvd ↦ by
      have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd
        (by simp : (X - 1 : E[X]).eval 1 = 0)
      simp at hev
    have hndvd_C : ¬ (X - 1 : E[X]) ∣ C (c : E) := fun hdvd ↦
      hirr.not_isUnit (isUnit_of_dvd_unit hdvd (c.isUnit.map C))
    have hpol_exists : ∃ a b : ℕ,
        X ^ a * h.denom ^ d = C (c : E) * X ^ b * h.num ^ d * (X ^ k * (X - 1)) := by
      have hrat_h :
          h = algebraMap E[X] (RatFunc E) h.num / algebraMap E[X] (RatFunc E) h.denom :=
        (RatFunc.num_div_denom h).symm
      have hden_d0 : algebraMap E[X] (RatFunc E) (h.denom ^ d) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (pow_ne_zero d (RatFunc.denom_ne_zero h))
      have hD0 : algebraMap E[X] (RatFunc E) (X ^ k * (X - 1)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (mul_ne_zero (pow_ne_zero k X_ne_zero)
          (by simpa using X_sub_C_ne_zero (1 : E)))
      have hX0 : (RatFunc.X : RatFunc E) ≠ 0 := by
        rw [← RatFunc.algebraMap_X]; exact RatFunc.algebraMap_ne_zero X_ne_zero
      have hf_lhs : f = algebraMap E[X] (RatFunc E) 1 /
          algebraMap E[X] (RatFunc E) (X ^ k * (X - 1)) := by
        simp [f, RatFunc.algebraMap_X]
      have hpow_h : h ^ d = algebraMap E[X] (RatFunc E) (h.num ^ d) /
          algebraMap E[X] (RatFunc E) (h.denom ^ d) := by
        conv_lhs => rw [hrat_h]
        rw [div_pow, ← map_pow, ← map_pow]
      set D := algebraMap E[X] (RatFunc E) (X ^ k * (X - 1))
      set N := algebraMap E[X] (RatFunc E) (h.num ^ d)
      set B := algebraMap E[X] (RatFunc E) (h.denom ^ d)
      by_cases hj : 0 ≤ j
      · refine ⟨0, j.toNat, IsFractionRing.injective E[X] (RatFunc E) ?_⟩
        have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
        have hXj : (RatFunc.X : RatFunc E) ^ j =
            algebraMap E[X] (RatFunc E) (X ^ j.toNat) := by
          conv_lhs => rw [← hj']
          rw [zpow_natCast, ← RatFunc.algebraMap_X, map_pow]
        have hf' : algebraMap E[X] (RatFunc E) 1 / D =
            algebraMap E[X] (RatFunc E) (C (c : E) * X ^ j.toNat) * (N / B) := by
          rw [← hf_lhs, hf, ← hpow_h, hXj, ← RatFunc.algebraMap_C, ← map_mul]
        have hcl := congrArg (· * (D * B)) hf'
        have hl : (algebraMap E[X] (RatFunc E) 1 / D) * (D * B) = B := by
          rw [map_one, one_div, inv_mul_cancel_left₀ hD0]
        have hr : (algebraMap E[X] (RatFunc E) (C (c : E) * X ^ j.toNat) * (N / B)) * (D * B) =
            algebraMap E[X] (RatFunc E) (C (c : E) * X ^ j.toNat) * N * D := by
          rw [mul_assoc (algebraMap E[X] (RatFunc E) (C (c : E) * X ^ j.toNat)),
            mul_left_comm (N / B), div_mul_cancel₀ _ hden_d0]
          ring
        rw [hl, hr] at hcl
        simpa only [D, N, B, pow_zero, one_mul, map_mul] using hcl
      · set m : ℕ := (-j).toNat
        have hj_eq : j = -(m : ℤ) := by omega
        refine ⟨m, 0, IsFractionRing.injective E[X] (RatFunc E) ?_⟩
        have hf' : algebraMap E[X] (RatFunc E) 1 / D =
            algebraMap E[X] (RatFunc E) (C (c : E)) *
              ((RatFunc.X : RatFunc E) ^ m)⁻¹ * (N / B) := by
          rw [← hf_lhs, hf, ← hpow_h, hj_eq, zpow_neg, zpow_natCast, ← RatFunc.algebraMap_C]
        have hXm0 : (RatFunc.X : RatFunc E) ^ m ≠ 0 := pow_ne_zero m hX0
        have hcl := congrArg (· * ((RatFunc.X : RatFunc E) ^ m * D * B)) hf'
        have hl : (algebraMap E[X] (RatFunc E) 1 / D) *
            ((RatFunc.X : RatFunc E) ^ m * D * B) = (RatFunc.X : RatFunc E) ^ m * B := by
          rw [map_one, one_div]
          calc D⁻¹ * ((RatFunc.X : RatFunc E) ^ m * D * B)
              = (RatFunc.X : RatFunc E) ^ m * (D⁻¹ * D) * B := by ring
            _ = (RatFunc.X : RatFunc E) ^ m * B := by rw [inv_mul_cancel₀ hD0, mul_one]
        have hr : (algebraMap E[X] (RatFunc E) (C (c : E)) * ((RatFunc.X : RatFunc E) ^ m)⁻¹ *
              (N / B)) * ((RatFunc.X : RatFunc E) ^ m * D * B) =
            algebraMap E[X] (RatFunc E) (C (c : E)) * N * D := by
          calc (algebraMap E[X] (RatFunc E) (C (c : E)) * ((RatFunc.X : RatFunc E) ^ m)⁻¹ *
                  (N / B)) * ((RatFunc.X : RatFunc E) ^ m * D * B)
              = algebraMap E[X] (RatFunc E) (C (c : E)) *
                  (((RatFunc.X : RatFunc E) ^ m)⁻¹ * (RatFunc.X : RatFunc E) ^ m) *
                  ((N / B) * B) * D := by ring
            _ = algebraMap E[X] (RatFunc E) (C (c : E)) * N * D := by
                  rw [inv_mul_cancel₀ hXm0, mul_one, div_mul_cancel₀ _ hden_d0]
        rw [hl, hr] at hcl
        simpa only [D, N, B, pow_zero, mul_one, map_mul, map_pow, RatFunc.algebraMap_X] using hcl
    obtain ⟨a, b, hpol⟩ := hpol_exists
    have hdvd_lhs : (X - 1 : E[X]) ∣ X ^ a * h.denom ^ d :=
      ⟨C (c : E) * X ^ b * h.num ^ d * X ^ k, by rw [hpol]; ring⟩
    have hdvd_den : (X - 1 : E[X]) ∣ h.denom := by
      rcases hprime.dvd_or_dvd hdvd_lhs with hXa | hdenp
      · exact absurd (hprime.dvd_of_dvd_pow hXa) hndvd_X
      · exact hprime.dvd_of_dvd_pow hdenp
    have hdvd_sq : (X - 1 : E[X]) ^ 2 ∣ C (c : E) * X ^ b * h.num ^ d * (X ^ k * (X - 1)) := by
      rw [← hpol]
      exact dvd_mul_of_dvd_right
        ((pow_dvd_pow (X - 1) hd2).trans (pow_dvd_pow_of_dvd hdvd_den d)) (X ^ a)
    have hdvd_rem : (X - 1 : E[X]) ∣ C (c : E) * X ^ b * h.num ^ d * X ^ k := by
      obtain ⟨q, hq⟩ := hdvd_sq
      refine ⟨q, mul_right_cancel₀ hprime.ne_zero ?_⟩
      calc C (c : E) * X ^ b * h.num ^ d * X ^ k * (X - 1)
          = C (c : E) * X ^ b * h.num ^ d * (X ^ k * (X - 1)) := by ring
        _ = (X - 1) ^ 2 * q := hq
        _ = ((X - 1) * q) * (X - 1) := by ring
    have hdvd_num_pow : (X - 1 : E[X]) ∣ h.num ^ d := by
      rcases hprime.dvd_or_dvd hdvd_rem with h1 | hXk
      · rcases hprime.dvd_or_dvd h1 with h2 | hnump
        · rcases hprime.dvd_or_dvd h2 with hC | hXb
          · exact absurd hC hndvd_C
          · exact absurd (hprime.dvd_of_dvd_pow hXb) hndvd_X
        · exact hnump
      · exact absurd (hprime.dvd_of_dvd_pow hXk) hndvd_X
    exact hirr.not_isUnit
      ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd' (hprime.dvd_of_dvd_pow hdvd_num_pow) hdvd_den)
  · refine ⟨X - 1, by simpa using monic_X_sub_C (1 : E),
      by simpa using irreducible_X_sub_C (1 : E), 1, zero_lt_one, ?_, ?_, ?_⟩
    · rw [pow_one, hden]
      exact dvd_mul_left (X - 1) (X ^ k)
    · rw [hden]
      intro hdvd
      have hdvd' : (X - 1 : E[X]) ∣ X ^ k := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, mul_right_cancel₀ (by simpa using X_sub_C_ne_zero (1 : E)) ?_⟩
        calc X ^ k * (X - 1) = (X - 1) ^ (1 + 1) * q := hq
          _ = ((X - 1) * q) * (X - 1) := by ring
      have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd'
        (by simp : (X - 1 : E[X]).eval 1 = 0)
      simp at hev
    · exact Nat.not_dvd_of_pos_of_lt zero_lt_one Finite.one_lt_card

/-- For every finite field $E$, the rational function $1 / (X^3 (X - 1))$ belongs to
$\mathcal{R}_{|E|}^4$. -/
theorem inRqm_four_inv_X_cubed_mul_X_sub_one {E : Type*} [Field E] [Finite E] :
    InRqm 4 (1 / (RatFunc.X ^ 3 * (RatFunc.X - 1)) : RatFunc E) :=
  inRqm_inv_X_pow_mul_X_sub_one 3

private lemma isGFree_X_sub_one_trace_ne_zero {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {ε : E}
    (hε : PaperLib.FiniteField.IsGFree F (X - 1) ε) :
    Algebra.trace F E ε ≠ 0 := by
  classical
  let _ := Fintype.ofFinite F
  have : FiniteDimensional F E := Module.Finite.of_finite
  intro htr
  have hae : Polynomial.aeval (FiniteField.frobeniusLinearMap F E)
      (Polynomial.tracePoly F (Module.finrank F E)) ε = 0 := by
    rw [FiniteField.aeval_frobeniusLinearMap_tracePoly_eq_algebraMap_trace, htr, map_zero]
  have hfq : PaperLib.FiniteField.fqOrder F ε ∣ Polynomial.tracePoly F (Module.finrank F E) :=
    PaperLib.FiniteField.fqOrder_dvd_iff.mpr hae
  have hnorm : normalize (X - 1 : F[X]) = X - 1 :=
    (by simpa using monic_X_sub_C (1 : F) : (X - 1 : F[X]).Monic).normalize_eq_self
  have hdvd_X : (X - 1 : F[X]) ∣ X ^ Module.finrank F E - 1 :=
    ⟨Polynomial.tracePoly F (Module.finrank F E), (Polynomial.X_sub_one_mul_tracePoly F _).symm⟩
  have hmem : ε ∈ {a : E | PaperLib.FiniteField.fqOrder F a ∣
      (X ^ Module.finrank F E - 1) /ₘ normalize (X - 1)} := by
    change PaperLib.FiniteField.fqOrder F ε ∣ (X ^ Module.finrank F E - 1) /ₘ normalize (X - 1)
    rw [hnorm, Polynomial.X_pow_sub_one_divByMonic_X_sub_one]
    exact hfq
  rw [← PaperLib.FiniteField.range_frobeniusLinearMap_eq_setOf_fqOrder_dvd hdvd_X] at hmem
  obtain ⟨β, hβ⟩ := hmem
  have h1 := ((PaperLib.FiniteField.isGFree_iff F).mp hε).2 (X - 1)
    (by simpa using monic_X_sub_C (1 : F)) dvd_rfl β hβ
  have hdeg := congrArg Polynomial.natDegree h1
  rw [show (X - 1 : F[X]) = X - C 1 by simp, natDegree_X_sub_C, natDegree_one] at hdeg
  omega

private lemma trace_surjective_of_finite (F E : Type*) [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] :
    Function.Surjective (Algebra.trace F E) := by
  let _ := Fintype.ofFinite F
  obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement F E
  have hne : Algebra.trace F E α ≠ 0 := hα.trace_ne_zero F
  intro y
  refine ⟨(y / Algebra.trace F E α) • α, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]

private lemma countPairs_eq_zero_of {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {f : RatFunc E} {a b : F} {e₁ e₂ : ℕ} {g₁ g₂ : F[X]}
    (h : ∀ ε : E, ε ∉ exclSet E f → PaperLib.FiniteField.IsMFree e₁ ε →
      PaperLib.FiniteField.IsGFree F g₁ ε →
      PaperLib.FiniteField.IsMFree e₂ (f.eval (RingHom.id E) ε) →
      PaperLib.FiniteField.IsGFree F g₂ (f.eval (RingHom.id E) ε) →
      Algebra.trace F E ε = a → Algebra.trace F E (f.eval (RingHom.id E) ε) = b → False) :
    countPairs F f a b e₁ e₂ g₁ g₂ = 0 := by
  classical
  rw [countPairs_def, Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr fun ε _ hε ↦
    h ε hε.1 hε.2.1 hε.2.2.1 hε.2.2.2.1 hε.2.2.2.2.1 hε.2.2.2.2.2.1 hε.2.2.2.2.2.2

private lemma exists_of_countPairs_pos {F E : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {f : RatFunc E} {a b : F} {e₁ e₂ : ℕ} {g₁ g₂ : F[X]}
    (h : 0 < countPairs F f a b e₁ e₂ g₁ g₂) :
    ∃ ε : E, ε ∉ exclSet E f ∧ PaperLib.FiniteField.IsMFree e₁ ε ∧
      PaperLib.FiniteField.IsGFree F g₁ ε ∧
      PaperLib.FiniteField.IsMFree e₂ (f.eval (RingHom.id E) ε) ∧
      PaperLib.FiniteField.IsGFree F g₂ (f.eval (RingHom.id E) ε) ∧
      Algebra.trace F E ε = a ∧ Algebra.trace F E (f.eval (RingHom.id E) ε) = b := by
  classical
  rw [countPairs_def, Finset.card_pos] at h
  obtain ⟨ε, hε⟩ := h
  exact ⟨ε, (Finset.mem_filter.mp hε).2⟩

end RatFuncAndTrace

/-! ### 3. Refutations of the Section 4 Sieve Error Bound and Sufficient Condition -/

section Sieve2AndPsieveRefutations

/-- Refutes the polynomial-factor error bound $|N_{f,a,b}(d, d, h g, g) - \Theta(h) N_{f,a,b}(d, d,
g, g)| \le (2n+1) \Theta(h) \theta(d)^2 \Theta(g)^2 W(d)^2 W(g)^2 q^{m/2}$ over all $a, b \in F$,
witnessed at $F = \mathbb{F}_2$, $m = 10$, $f = 1 / (X - 1)$, $d = 1$, $e = 3$, $g = 1$,
$h = X - 1$, and $a = 0$. -/
theorem not_sieve2_bound :
    ¬ (∀ (F : Type) [Field F] [Fintype F]
        (E : Type) [Field E] [Fintype E] [Algebra F E],
        5 ≤ Module.finrank F E →
        ∀ (n : ℕ) (f : RatFunc E), InRqm n f →
        ∀ (a b : F) (d e : ℕ) (g h : F[X]),
          0 < d → d ∣ Nat.card E - 1 →
          g.Monic → g ∣ X ^ Module.finrank F E - 1 →
          Nat.Prime e → e ∣ Nat.card E - 1 → ¬ e ∣ d →
          h.Monic → Irreducible h → h ∣ X ^ Module.finrank F E - 1 → ¬ h ∣ g →
          |(countPairs F f a b d d (h * g) g : ℝ) -
              thetaPoly F h * (countPairs F f a b d d g g : ℝ)| ≤
            (2 * (n : ℝ) + 1) * thetaPoly F h * (theta d) ^ 2 * (thetaPoly F g) ^ 2 *
              (sqfreeDivCount d : ℝ) ^ 2 * (polySqfreeDivCount g : ℝ) ^ 2 *
              (Nat.card F : ℝ) ^ ((Module.finrank F E : ℝ) / 2)) := by
  classical
  intro H
  obtain ⟨E, _, _, _, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (by decide : 1 ≤ 10)
  have hf_in : InRqm 1 (1 / (RatFunc.X - 1) : RatFunc E) := by
    simpa using inRqm_inv_X_pow_mul_X_sub_one (E := E) 0
  set f : RatFunc E := 1 / (RatFunc.X - 1)
  have hnum1 : f.num = 1 := by
    simpa [f] using (num_denom_inv_X_pow_mul_X_sub_one (E := E) 0).1
  have hden1 : f.denom = X - 1 := by
    simpa [f] using (num_denom_inv_X_pow_mul_X_sub_one (E := E) 0).2
  have hcount_zero : ∀ b : ZMod 2, countPairs (ZMod 2) f 0 b 1 1 (X - 1) 1 = 0 := fun b ↦
    countPairs_eq_zero_of fun _ _ _ hg1 _ _ htr _ ↦ isGFree_X_sub_one_trace_ne_zero hg1 htr
  have hexcl : exclSet E f = {0, 1} := by
    ext ε; simp [mem_exclSet, hnum1, hden1, sub_eq_zero]
  have hcount_one : ∀ b : ZMod 2,
      countPairs (ZMod 2) f 0 b 1 1 1 1 =
        (Finset.univ.filter fun ε : E ↦
          ε ∉ ({0, 1} : Finset E) ∧ Algebra.trace (ZMod 2) E ε = 0 ∧
            Algebra.trace (ZMod 2) E (f.eval (RingHom.id E) ε) = b).card := by
    intro b
    rw [countPairs_def]
    refine congrArg Finset.card (Finset.ext fun ε ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hexcl]
    have hm1 : ∀ x : E, PaperLib.FiniteField.IsMFree 1 x ↔ x ≠ 0 := fun x ↦ by
      rw [PaperLib.FiniteField.isMFree_iff]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, one_dvd _, fun d hd _ _ ↦ Nat.eq_one_of_dvd_one hd⟩⟩
    have hg1 : ∀ x : E, PaperLib.FiniteField.IsGFree (ZMod 2) 1 x := fun x ↦ by
      rw [PaperLib.FiniteField.isGFree_iff]
      exact ⟨one_dvd _, fun u hu hd _ _ ↦ hu.eq_one_of_isUnit (isUnit_of_dvd_one hd)⟩
    have hev0 : ∀ ε ∉ ({0, 1} : Finset E), f.eval (RingHom.id E) ε ≠ 0 := by
      intro x hnot hev
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [RatFunc.eval, hnum1, hden1, Polynomial.eval₂_one,
        show (X - 1 : E[X]) = X - C 1 by simp, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C, RingHom.id_apply] at hev
      exact div_ne_zero one_ne_zero (sub_ne_zero.mpr hnot.2) hev
    exact ⟨fun ⟨hS, _, _, _, _, htr⟩ ↦ ⟨hS, htr⟩, fun ⟨hS, htr⟩ ↦
      ⟨hS, (hm1 ε).mpr (fun h0 ↦ hS (by simp [h0])), hg1 ε, (hm1 _).mpr (hev0 ε hS), hg1 _, htr⟩⟩
  have hcardE : Nat.card E = 2 ^ 10 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod, hfin]
  have hker_card : (Finset.univ.filter fun ε : E ↦ Algebra.trace (ZMod 2) E ε = 0).card = 512 := by
    have hmul := AddSubgroup.card_ker_mul_card_of_surjective
      (f := (Algebra.trace (ZMod 2) E).toAddMonoidHom) (trace_surjective_of_finite (ZMod 2) E)
    rw [Nat.card_zmod, hcardE] at hmul
    have heq : (Finset.univ.filter fun ε : E ↦ Algebra.trace (ZMod 2) E ε = 0).card =
        Nat.card (Algebra.trace (ZMod 2) E).toAddMonoidHom.ker := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
    omega
  have h01_sub : ({0, 1} : Finset E) ⊆
      Finset.univ.filter (fun ε : E ↦ Algebra.trace (ZMod 2) E ε = 0) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    rcases hx with rfl | rfl
    · exact map_zero _
    · rw [← map_one (algebraMap (ZMod 2) E), Algebra.trace_algebraMap, hfin]; decide
  have hsum_510 : ∑ b : ZMod 2, countPairs (ZMod 2) f 0 b 1 1 1 1 = 510 := by
    simp_rw [hcount_one]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun ε : E ↦ Algebra.trace (ZMod 2) E (f.eval (RingHom.id E) ε))
      (s := Finset.univ.filter fun ε : E ↦
        ε ∉ ({0, 1} : Finset E) ∧ Algebra.trace (ZMod 2) E ε = 0)
      (t := (Finset.univ : Finset (ZMod 2))) (fun _ _ ↦ Finset.mem_univ _)
    have hsum_eq : ∑ b : ZMod 2, (Finset.univ.filter fun ε : E ↦
          ε ∉ ({0, 1} : Finset E) ∧ Algebra.trace (ZMod 2) E ε = 0 ∧
            Algebra.trace (ZMod 2) E (f.eval (RingHom.id E) ε) = b).card =
        (Finset.univ.filter fun ε : E ↦
          ε ∉ ({0, 1} : Finset E) ∧ Algebra.trace (ZMod 2) E ε = 0).card := by
      rw [hfib]
      refine Finset.sum_congr rfl fun b _ ↦ congrArg Finset.card ?_
      ext ε; simp [and_assoc]
    rw [hsum_eq, show (Finset.univ.filter fun ε : E ↦
          ε ∉ ({0, 1} : Finset E) ∧ Algebra.trace (ZMod 2) E ε = 0) =
        Finset.univ.filter (fun ε : E ↦ Algebra.trace (ZMod 2) E ε = 0) \ ({0, 1} : Finset E) by
        ext ε; simp [and_comm],
      Finset.card_sdiff_of_subset h01_sub, hker_card, Finset.card_pair (zero_ne_one : (0 : E) ≠ 1)]
  obtain ⟨b, hb⟩ : ∃ b : ZMod 2, 255 ≤ countPairs (ZMod 2) f 0 b 1 1 1 1 := by
    have h2 : countPairs (ZMod 2) f 0 0 1 1 1 1 + countPairs (ZMod 2) f 0 1 1 1 1 1 = 510 := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [← hsum_510, huniv, Finset.sum_pair (zero_ne_one : (0 : ZMod 2) ≠ 1)]
    by_cases h0 : 255 ≤ countPairs (ZMod 2) f 0 0 1 1 1 1
    · exact ⟨0, h0⟩
    · exact ⟨1, by omega⟩
  have hE1 : Nat.card E - 1 = 1023 := by omega
  have hX10 : (X - 1 : (ZMod 2)[X]) ∣ X ^ Module.finrank (ZMod 2) E - 1 :=
    ⟨Polynomial.tracePoly (ZMod 2) (Module.finrank (ZMod 2) E),
      (Polynomial.X_sub_one_mul_tracePoly (ZMod 2) _).symm⟩
  have hndvd : ¬ (X - 1 : (ZMod 2)[X]) ∣ 1 := fun hdvd ↦ by
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    rw [show (X - 1 : (ZMod 2)[X]) = X - C 1 by simp, natDegree_X_sub_C, natDegree_one] at hdeg
    omega
  have hbound := H (ZMod 2) E (by omega) 1 f hf_in 0 b 1 3 1 (X - 1)
    one_pos (one_dvd _) monic_one (one_dvd _) (by decide) (by omega) (by decide)
    (by simpa using monic_X_sub_C (1 : ZMod 2))
    (by simpa using irreducible_X_sub_C (1 : ZMod 2)) hX10 hndvd
  have htheta1 : theta 1 = 1 := by simp [theta_def]
  have hthetaP1 : thetaPoly (ZMod 2) 1 = 1 := by simp [thetaPoly_def, eulerTotient_one]
  have hthetaPh : thetaPoly (ZMod 2) (X - 1) = 1 / 2 := by
    rw [thetaPoly_def, eulerTotient_X_sub_one_zmod_two,
      show (X - 1 : (ZMod 2)[X]) = X - C 1 by simp, natDegree_X_sub_C, Nat.card_zmod]
    norm_num
  have hW1 : sqfreeDivCount 1 = 1 := by
    have hfilt : ((1 : ℕ).divisors.filter Squarefree) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.divisors_one, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ squarefree_one⟩⟩
    rw [sqfreeDivCount_def, hfilt, Finset.card_singleton]
  have hWP1 : polySqfreeDivCount (1 : (ZMod 2)[X]) = 1 := by
    have hfilt : ((1 : (ZMod 2)[X]).monicDivisors.filter Squarefree) = {1} := by
      ext d
      simp only [Finset.mem_filter, mem_monicDivisors (one_ne_zero : (1 : (ZMod 2)[X]) ≠ 0),
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hm, hd⟩, _⟩
        exact hm.eq_one_of_isUnit (isUnit_of_dvd_one hd)
      · rintro rfl
        exact ⟨⟨monic_one, dvd_rfl⟩, isUnit_one.squarefree⟩
    rw [polySqfreeDivCount_def, hfilt, Finset.card_singleton]
  have hpow2 : (Nat.card (ZMod 2) : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) = 32 := by
    rw [Nat.card_zmod, hfin]; norm_num
  rw [mul_one, hcount_zero b, hthetaPh, htheta1, hthetaP1, hW1, hWP1, hpow2] at hbound
  have hb' : (255 : ℝ) ≤ (countPairs (ZMod 2) f 0 b 1 1 1 1 : ℝ) := by exact_mod_cast hb
  rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hbound
  linarith

/-- Joint non-vacuity witness for all hypotheses of `not_sieve2_bound`. -/
theorem sieve2_hypotheses_nonvacuous :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (n : ℕ) (f : RatFunc E) (a b : F) (d e : ℕ) (g h : F[X]),
      5 ≤ Module.finrank F E ∧ InRqm n f ∧ 0 < d ∧ d ∣ Nat.card E - 1 ∧
        g.Monic ∧ g ∣ X ^ Module.finrank F E - 1 ∧
        Nat.Prime e ∧ e ∣ Nat.card E - 1 ∧ ¬ e ∣ d ∧
        h.Monic ∧ Irreducible h ∧ h ∣ X ^ Module.finrank F E - 1 ∧ ¬ h ∣ g ∧
        a = 0 ∧ b = 0 := by
  obtain ⟨E, hEf, hEft, hEalg, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (by decide : 1 ≤ 10)
  have hf_in : InRqm 1 (1 / (RatFunc.X - 1) : RatFunc E) := by
    simpa using inRqm_inv_X_pow_mul_X_sub_one (E := E) 0
  have hcardE : Nat.card E - 1 = 1023 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod, hfin]
    decide
  have hX10 : (X - 1 : (ZMod 2)[X]) ∣ X ^ Module.finrank (ZMod 2) E - 1 :=
    ⟨Polynomial.tracePoly (ZMod 2) (Module.finrank (ZMod 2) E),
      (Polynomial.X_sub_one_mul_tracePoly (ZMod 2) _).symm⟩
  have hndvd : ¬ (X - 1 : (ZMod 2)[X]) ∣ 1 := fun hdvd ↦ by
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
    rw [show (X - 1 : (ZMod 2)[X]) = X - C 1 by simp, natDegree_X_sub_C, natDegree_one] at hdeg
    omega
  exact ⟨ZMod 2, inferInstance, inferInstance, E, hEf, hEft, hEalg,
    1, 1 / (RatFunc.X - 1), 0, 0, 1, 3, 1, X - 1,
    by omega, hf_in, one_pos, one_dvd _, monic_one, one_dvd _,
    by decide, by omega, by decide,
    by simpa using monic_X_sub_C (1 : ZMod 2),
    by simpa using irreducible_X_sub_C (1 : ZMod 2), hX10, hndvd, rfl, rfl⟩

/-- Joint non-vacuity witness for all hypotheses of `not_psieve_theorem` (`c = 1`) and
`not_psieve_theorem_intended_l` (`c = 2`). -/
theorem psieve_hypotheses_nonvacuous (c : ℝ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F)
      (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra F E)
      (n : ℕ) (f : RatFunc E) (a b : F) (d : ℕ) (g : F[X]),
      5 ≤ Module.finrank F E ∧ InRqm n f ∧ 0 < d ∧ d ∣ Nat.card E - 1 ∧
        g.Monic ∧ g ∣ X ^ Module.finrank F E - 1 ∧
        (let P := (Nat.card E - 1).primeFactors.filter (¬ · ∣ d)
         let G := polyRemIrred (Module.finrank F E) g
         let l : ℝ := 1 - 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) -
           c * ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree
         let Lambda : ℝ := (2 * ((P.card : ℝ) + (G.card : ℝ)) - 1) / l + 2
         0 < l ∧
           (2 * (n : ℝ) + 1) * (sqfreeDivCount d : ℝ) ^ 2 *
               (polySqfreeDivCount g : ℝ) ^ 2 * Lambda <
             (Nat.card F : ℝ) ^ ((Module.finrank F E : ℝ) / 2 - 2)) ∧
        a = 0 ∧ b = 0 := by
  classical
  obtain ⟨E, hEf, hEft, hEalg, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (by decide : 1 ≤ 32)
  have hf_in : InRqm 1 (1 / (RatFunc.X - 1) : RatFunc E) := by
    simpa using inRqm_inv_X_pow_mul_X_sub_one (E := E) 0
  set d : ℕ := 3 * 5 * 17 * 257
  set g : (ZMod 2)[X] := X ^ 32 - 1
  have hcardE : Nat.card E - 1 = d * 65537 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod, hfin]
    norm_num [d]
  have hd_dvd : d ∣ Nat.card E - 1 := ⟨65537, hcardE⟩
  have hg_mon : g.Monic := monic_X_pow_sub_one (by decide)
  have hg_dvd : g ∣ X ^ Module.finrank (ZMod 2) E - 1 := by rw [hfin]
  have hP : (Nat.card E - 1).primeFactors.filter (¬ · ∣ d) = {65537} := by
    rw [hcardE]
    have hfac : (d * 65537).primeFactors = {3, 5, 17, 257, 65537} := by
      have hprod : ∏ p ∈ ({3, 5, 17, 257, 65537} : Finset ℕ), p = d * 65537 := by norm_num [d]
      rw [← hprod, Nat.primeFactors_prod]
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    rw [hfac]
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl, hnd⟩
      · exact absurd (by norm_num [d] : 3 ∣ d) hnd
      · exact absurd (by norm_num [d] : 5 ∣ d) hnd
      · exact absurd (by norm_num [d] : 17 ∣ d) hnd
      · exact absurd (by norm_num [d] : 257 ∣ d) hnd
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by norm_num [d]⟩
  have hG : polyRemIrred (Module.finrank (ZMod 2) E) g = ∅ := by
    rw [polyRemIrred_def, hfin, Finset.filter_eq_empty_iff]
    intro h hh ⟨_, hnd⟩
    exact hnd ((mem_monicDivisors hg_mon.ne_zero).mp hh).2
  have hW_d : sqfreeDivCount d = 16 := by
    have hfac : d.primeFactors = {3, 5, 17, 257} := by
      have hprod : ∏ p ∈ ({3, 5, 17, 257} : Finset ℕ), p = d := by norm_num [d]
      rw [← hprod, Nat.primeFactors_prod]
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> norm_num
    have heqv : (d.divisors.filter Squarefree) ≃ d.primeFactors.powerset :=
      { toFun := fun ⟨k, hk⟩ ↦ ⟨k.primeFactors, Finset.mem_powerset.mpr
          (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1)
            (by norm_num [d]))⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨∏ p ∈ s, p, Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ _
            (Finset.mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd d), by norm_num [d]⟩,
          (Nat.squarefree_prod_primeFactors d).squarefree_of_dvd
            (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs))⟩⟩
        left_inv := fun ⟨k, hk⟩ ↦ Subtype.ext
          (Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hk).2)
        right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext
          (Nat.primeFactors_prod fun p hp ↦
            Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)) }
    rw [sqfreeDivCount_def, ← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_coe,
      Finset.card_powerset, hfac]
    decide
  have hW_g : polySqfreeDivCount g ≤ 2 := by
    rw [polySqfreeDivCount_def]
    have hg_pow : g = (X - 1 : (ZMod 2)[X]) ^ 32 := by
      have hchar : (X - 1 : (ZMod 2)[X]) ^ (2 ^ 5) = X ^ (2 ^ 5) - 1 := by
        rw [sub_pow_char_pow, one_pow]
      simpa [g] using hchar.symm
    have hsub : (g.monicDivisors.filter Squarefree) ⊆ {1, X - 1} := by
      intro u hu
      rw [Finset.mem_filter, mem_monicDivisors hg_mon.ne_zero] at hu
      rcases hu with ⟨⟨hu_mon, hu_dvd⟩, hu_sq⟩
      rw [hg_pow] at hu_dvd
      have hirr : Irreducible (X - 1 : (ZMod 2)[X]) := by
        simpa using irreducible_X_sub_C (1 : ZMod 2)
      obtain ⟨i, _, hi_assoc⟩ := (dvd_prime_pow hirr.prime 32).mp hu_dvd
      have hu_eq : u = (X - 1 : (ZMod 2)[X]) ^ i := eq_of_monic_of_associated hu_mon
        ((by simpa using monic_X_sub_C (1 : ZMod 2) : (X - 1 : (ZMod 2)[X]).Monic).pow i) hi_assoc
      have hi_lt : i < 2 := by
        by_contra hi2
        have hdvd_sq : (X - 1 : (ZMod 2)[X]) * (X - 1) ∣ u := by
          rw [hu_eq, ← pow_two]; exact pow_dvd_pow (X - 1) (by omega)
        exact hirr.not_isUnit (hu_sq (X - 1) hdvd_sq)
      interval_cases i <;> simp [hu_eq]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  refine ⟨ZMod 2, inferInstance, inferInstance, E, hEf, hEft, hEalg,
    1, 1 / (RatFunc.X - 1), 0, 0, d, g,
    by omega, hf_in, by norm_num [d], hd_dvd, hg_mon, hg_dvd, ?_, rfl, rfl⟩
  dsimp only
  rw [hP, hG]
  refine ⟨by norm_num, ?_⟩
  rw [hW_d, Nat.card_zmod, hfin]
  have hWg_sq : (polySqfreeDivCount g : ℝ) ^ 2 ≤ 4 := by
    have hWg_le : (polySqfreeDivCount g : ℝ) ≤ 2 := Nat.cast_le.mpr hW_g
    have hWg_nn : (0 : ℝ) ≤ (polySqfreeDivCount g : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlam :
      (2 * (((({65537} : Finset ℕ).card : ℝ)) + ((∅ : Finset (ZMod 2)[X]).card : ℝ)) - 1) /
        (1 - 2 * ∑ p ∈ ({65537} : Finset ℕ), (1 : ℝ) / p -
          c * ∑ h ∈ (∅ : Finset (ZMod 2)[X]),
            (1 : ℝ) / ((2 : ℕ) : ℝ) ^ h.natDegree) + 2 = 65537 / 65535 + 2 := by
    norm_num
  rw [hlam, show ((2 : ℕ) : ℝ) ^ (((32 : ℕ) : ℝ) / 2 - 2) = 16384 by norm_num]
  norm_num
  nlinarith

private lemma psieve_counterexample (c : ℝ) :
    ¬ (∀ (F : Type) [Field F] [Fintype F]
        (E : Type) [Field E] [Fintype E] [Algebra F E],
        5 ≤ Module.finrank F E →
        ∀ (n : ℕ) (f : RatFunc E), InRqm n f →
        ∀ (a b : F) (d : ℕ) (g : F[X]),
          0 < d → d ∣ Nat.card E - 1 →
          g.Monic → g ∣ X ^ Module.finrank F E - 1 →
          let P := (Nat.card E - 1).primeFactors.filter (¬ · ∣ d)
          let G := polyRemIrred (Module.finrank F E) g
          let l : ℝ := 1 - 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) -
            c * ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree
          let Lambda : ℝ := (2 * ((P.card : ℝ) + (G.card : ℝ)) - 1) / l + 2
          0 < l →
          (2 * (n : ℝ) + 1) * (sqfreeDivCount d : ℝ) ^ 2 *
              (polySqfreeDivCount g : ℝ) ^ 2 * Lambda <
            (Nat.card F : ℝ) ^ ((Module.finrank F E : ℝ) / 2 - 2) →
          0 < countPairs F f a b (Nat.card E - 1) (Nat.card E - 1)
            (X ^ Module.finrank F E - 1) (X ^ Module.finrank F E - 1)) := by
  intro H
  obtain ⟨F, hFf, hFft, E, hEf, hEft, hEalg, n, f, _, b, d, g,
    hfin, hf_in, hd_pos, hd_dvd, hg_mon, hg_dvd, ⟨hl_pos, hcond⟩, _, _⟩ :=
    psieve_hypotheses_nonvacuous c
  let _ := hFf; let _ := hFft; let _ := hEf; let _ := hEft; let _ := hEalg
  have hpos := H F E hfin n f hf_in 0 b d g hd_pos hd_dvd hg_mon hg_dvd hl_pos hcond
  obtain ⟨ε, _, _, hg1, _, _, htr, _⟩ := exists_of_countPairs_pos hpos
  have hgfree : PaperLib.FiniteField.IsGFree F (X - 1) ε :=
    isGFree_of_dvd ⟨Polynomial.tracePoly F (Module.finrank F E),
      (Polynomial.X_sub_one_mul_tracePoly F _).symm⟩ dvd_rfl hg1
  exact isGFree_X_sub_one_trace_ne_zero hgfree htr

/-- Refutes the literal prime-sieve sufficient condition (with coefficient $1$ on the polynomial
irreducible-divisor sum in $l$) over all trace targets $a, b \in F$. -/
theorem not_psieve_theorem :
    ¬ (∀ (F : Type) [Field F] [Fintype F]
        (E : Type) [Field E] [Fintype E] [Algebra F E],
        5 ≤ Module.finrank F E →
        ∀ (n : ℕ) (f : RatFunc E), InRqm n f →
        ∀ (a b : F) (d : ℕ) (g : F[X]),
          0 < d → d ∣ Nat.card E - 1 →
          g.Monic → g ∣ X ^ Module.finrank F E - 1 →
          let P := (Nat.card E - 1).primeFactors.filter (¬ · ∣ d)
          let G := polyRemIrred (Module.finrank F E) g
          let l : ℝ := 1 - 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) -
            ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree
          let Lambda : ℝ := (2 * ((P.card : ℝ) + (G.card : ℝ)) - 1) / l + 2
          0 < l →
          (2 * (n : ℝ) + 1) * (sqfreeDivCount d : ℝ) ^ 2 *
              (polySqfreeDivCount g : ℝ) ^ 2 * Lambda <
            (Nat.card F : ℝ) ^ ((Module.finrank F E : ℝ) / 2 - 2) →
          0 < countPairs F f a b (Nat.card E - 1) (Nat.card E - 1)
            (X ^ Module.finrank F E - 1) (X ^ Module.finrank F E - 1)) := by
  simpa only [one_mul] using psieve_counterexample 1

/-- Refutes the intended-$l$ prime-sieve sufficient condition (with coefficient $2$ on both the
integer and polynomial irreducible-divisor sums in $l$) over all trace targets $a, b \in F$. -/
theorem not_psieve_theorem_intended_l :
    ¬ (∀ (F : Type) [Field F] [Fintype F]
        (E : Type) [Field E] [Fintype E] [Algebra F E],
        5 ≤ Module.finrank F E →
        ∀ (n : ℕ) (f : RatFunc E), InRqm n f →
        ∀ (a b : F) (d : ℕ) (g : F[X]),
          0 < d → d ∣ Nat.card E - 1 →
          g.Monic → g ∣ X ^ Module.finrank F E - 1 →
          let P := (Nat.card E - 1).primeFactors.filter (¬ · ∣ d)
          let G := polyRemIrred (Module.finrank F E) g
          let l : ℝ := 1 - 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) -
            2 * ∑ h ∈ G, (1 : ℝ) / (Nat.card F : ℝ) ^ h.natDegree
          let Lambda : ℝ := (2 * ((P.card : ℝ) + (G.card : ℝ)) - 1) / l + 2
          0 < l →
          (2 * (n : ℝ) + 1) * (sqfreeDivCount d : ℝ) ^ 2 *
              (polySqfreeDivCount g : ℝ) ^ 2 * Lambda <
            (Nat.card F : ℝ) ^ ((Module.finrank F E : ℝ) / 2 - 2) →
          0 < countPairs F f a b (Nat.card E - 1) (Nat.card E - 1)
            (X ^ Module.finrank F E - 1) (X ^ Module.finrank F E - 1)) :=
  psieve_counterexample 2

end Sieve2AndPsieveRefutations

end Papers.arxiv_2405_19068
