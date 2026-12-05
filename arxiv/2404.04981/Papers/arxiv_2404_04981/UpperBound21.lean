module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen You, "On Completely multiplicative
   $\pm1$ sequences that omit many consecutive $+1$ values", arXiv:2404.04981,
   https://arxiv.org/abs/2404.04981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2404_04981.ExtensionAndMeanValue

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Totient

/-!
# Upper Bound $\delta(k) \le \frac{1}{2}k$ (Section 2.1)

Formalizes Section 2.1 of Yichen You,
*On Completely multiplicative $\pm 1$ sequences that omit many consecutive $+1$ values*
(`arXiv:2404.04981v1`, lines 289–322):

* **Section 2.1.1 (`delta_le_half_of_principal`)**: For a principal character $\chi_q = 1$
  modulo $q \ge 1$ and any $\eta : \mathbb{N} \to \{+1, -1\}$, averaging over $q^\alpha$ shifts
  yields a strictly positive mean value $\lim_{\alpha \to \infty} A(q^\alpha) > 0$, whence
  $S_q(\tilde{\chi}_q, k) > 0$ and $\delta_q(\tilde{\chi}_q, k) \le \frac{1}{2} k$.
* **Section 2.1.2 (`delta_le_half_of_nonprincipal`)**: For a non-principal real character
  $\chi_q \ne 1$ modulo $q > 1$, logarithmic averaging and Lemma 2.2
  (`norm_sum_modifiedCharacter_div_le`) yield $S_q(\tilde{\chi}_q, k) \ge 0$ and hence
  $\delta_q(\tilde{\chi}_q, k) \le \frac{1}{2} k$.
* **Combined upper bound (`minModifiedPrimes_le_half`, `maxModifiedPrimes_le_half`)**:
  $\delta_q(\tilde{\chi}_q, k) \le \frac{1}{2} k$ for all $q \ge 1$ and
  $\delta(k) \le \frac{1}{2} k$.

## Main declarations

* `Papers.«arxiv-2404.04981».delta_le_half_of_principal`
* `Papers.«arxiv-2404.04981».delta_le_half_of_nonprincipal`
* `Papers.«arxiv-2404.04981».minModifiedPrimes_le_half`
* `Papers.«arxiv-2404.04981».maxModifiedPrimes_le_half`

## Source correspondence

* `main.tex` (Section 2.1, lines 289–322):
  * Section 2.1.1 (lines 291–304): `delta_le_half_of_principal`.
  * Section 2.1.2 (lines 305–322): `delta_le_half_of_nonprincipal`.
  * Section 2.1 summary (lines 289–290): `minModifiedPrimes_le_half`, `maxModifiedPrimes_le_half`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2404_04981

/-! ### Section 2.1.1: Principal character upper bound -/

section PrincipalUpperBound

private lemma prime_dvd_finset_prod'' {ι : Type*} {p : ℕ} (hp : p.Prime)
    {S : Finset ι} {g : ι → ℕ} (hdvd : p ∣ ∏ r ∈ S, g r) : ∃ r ∈ S, p ∣ g r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpS
    · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
    · obtain ⟨r, hr, hpr⟩ := ih hpS
      exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩

private lemma isQuadratic_one_dirichletCharacter (q : ℕ) :
    (1 : DirichletCharacter ℂ q).IsQuadratic := by
  intro a
  by_cases hu : IsUnit a
  · right; left; exact MulChar.one_apply hu
  · left; exact MulChar.map_nonunit _ hu

private lemma alternating_geom_sum_ge_one_sub {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    1 - (1 : ℝ) / (p : ℝ) ≤ ∑ e ∈ Finset.range (N + 1), (-(1 : ℝ) / (p : ℝ)) ^ e := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega : 0 < p)
  have h1p_le1 : (1 : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]; simpa using (Nat.cast_le (α := ℝ)).mpr (by omega : 1 ≤ p)
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases N with _ | _ | M
    · simp
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [neg_div, sub_eq_add_neg]
    · rw [Finset.sum_range_succ]
      rcases Nat.even_or_odd (M + 2) with hev2 | hodd2
      · have hM1 : 1 - (1 : ℝ) / (p : ℝ) ≤
            ∑ e ∈ Finset.range (M + 2), (-(1 : ℝ) / (p : ℝ)) ^ e := ih (M + 1) (by omega)
        simp only [neg_div] at hM1 ⊢
        rw [hev2.neg_pow]
        have hpos_term : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (M + 2) := by positivity
        linarith
      · rw [Finset.sum_range_succ]
        have hM : 1 - (1 : ℝ) / (p : ℝ) ≤
            ∑ e ∈ Finset.range (M + 1), (-(1 : ℝ) / (p : ℝ)) ^ e := ih M (by omega)
        have hev1 : Even (M + 1) := by
          rcases Nat.even_or_odd (M + 1) with h | h
          · exact h
          · exact absurd h.add_one (Nat.not_even_iff_odd.mpr hodd2)
        have hpow_step : ((1 : ℝ) / (p : ℝ)) ^ (M + 2) ≤ ((1 : ℝ) / (p : ℝ)) ^ (M + 1) := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) h1p_le1
        have hpair : 0 ≤ (-(1 : ℝ) / (p : ℝ)) ^ (M + 1) + (-(1 : ℝ) / (p : ℝ)) ^ (M + 2) := by
          rw [neg_div, hev1.neg_pow, hodd2.neg_pow]
          exact sub_nonneg.mpr hpow_step
        linarith

private lemma prod_range_pow_eq_sum_pi (S : Finset ℕ) (B : ℕ → ℕ) (c : ℕ → ℝ) :
    (∏ p ∈ S, ∑ e ∈ Finset.range (B p + 1), c p ^ e) =
      ∑ g ∈ S.pi (fun p ↦ Finset.range (B p + 1)),
        ∏ p ∈ S.attach, c p.1 ^ (g p.1 p.2) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.pi_insert ha, Finset.sum_biUnion]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_image]
      · refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [Finset.attach_insert, Finset.prod_insert (by simp [ha]), Finset.Pi.cons_same]
        congr 1
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun x _ ↦ ?_
          rcases x with ⟨p, hp⟩
          have hp_ne : p ≠ a := fun h ↦ ha (h ▸ hp)
          have hp_mem : p ∈ a ::ₘ S.val := Multiset.mem_cons.mpr (Or.inr hp)
          simp only [Finset.Pi.cons, Multiset.Pi.cons_ne hp_mem hp_ne]
        · intro _ _ _ _ hxy
          exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ insert a S} → ℕ) hxy)
      · intro g₁ _ g₂ _ heq
        ext p hp
        have h1 : Finset.Pi.cons S a e g₁ p (Finset.mem_insert_of_mem hp) =
            Finset.Pi.cons S a e g₂ p (Finset.mem_insert_of_mem hp) :=
          congrFun (congrFun heq p) (Finset.mem_insert_of_mem hp)
        have hp_ne : p ≠ a := fun h ↦ ha (h ▸ hp)
        have hp_mem : p ∈ a ::ₘ S.val := Multiset.mem_cons.mpr (Or.inr hp)
        simp only [Finset.Pi.cons, Multiset.Pi.cons_ne hp_mem hp_ne] at h1
        exact h1
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      rcases Finset.mem_image.mp hg1 with ⟨g₁, _, rfl⟩
      rcases Finset.mem_image.mp hg2 with ⟨g₂, _, heq⟩
      have h1 := congrFun (congrFun heq a) (Finset.mem_insert_self a S)
      rw [Finset.Pi.cons_same, Finset.Pi.cons_same] at h1
      exact hne h1.symm

private lemma sum_inv_divisors_pow_le {q : ℕ} [NeZero q] (M : ℕ) :
    ∑ d ∈ (q ^ M).divisors, (1 : ℝ) / (d : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hmul_tot :
      (∑ d ∈ (q ^ M).divisors, (1 : ℝ) / (d : ℝ)) * (Nat.totient q : ℝ) ≤ (q : ℝ) := by
    have htot_eq : (Nat.totient q : ℝ) =
        (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
      rw [Nat.totient_eq_div_primeFactors_mul q]
      have hprod_ne : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≠ 0 := by
        push_cast
        exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
          Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hdvd_prod : (∏ p ∈ q.primeFactors, p) ∣ q := Nat.prod_primeFactors_dvd q
      rw [Nat.cast_mul, Nat.cast_div hdvd_prod hprod_ne]
      push_cast
      have hratio : (∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ)) /
          (∏ p ∈ q.primeFactors, (p : ℝ)) =
          ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) :=
          Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        rw [Nat.cast_sub hp1, Nat.cast_one]
        field_simp
      rw [div_mul_eq_mul_div, mul_div_assoc, hratio]
    have hdom : (∑ d ∈ (q ^ M).divisors, (1 : ℝ) / (d : ℝ)) ≤
        ∏ p ∈ q.primeFactors, ∑ e ∈ Finset.range (M * q.factorization p + 1),
          ((1 : ℝ) / (p : ℝ)) ^ e := by
      rw [prod_range_pow_eq_sum_pi q.primeFactors (fun p ↦ M * q.factorization p)
        (fun p ↦ (1 : ℝ) / (p : ℝ))]
      refine Finset.sum_le_sum_of_injOn
        (fun d : ℕ ↦ fun (p : ℕ) (_ : p ∈ q.primeFactors) ↦ d.factorization p)
        ?_ (Finset.image_subset_iff.mpr ?_) ?_
        (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          pow_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) _)
      · intro d₁ hd₁ d₂ hd₂ heq
        obtain ⟨hd1_dvd, _⟩ := Nat.mem_divisors.mp hd₁
        obtain ⟨hd2_dvd, _⟩ := Nat.mem_divisors.mp hd₂
        have hd1_ne : d₁ ≠ 0 :=
          Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd1_dvd (pow_pos (NeZero.pos q) M))
        have hd2_ne : d₂ ≠ 0 :=
          Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd2_dvd (pow_pos (NeZero.pos q) M))
        have hfac_all : ∀ p : ℕ, d₁.factorization p = d₂.factorization p := by
          intro p
          by_cases hp : p ∈ q.primeFactors
          · exact congrFun (congrFun heq p) hp
          · by_cases hprime : p.Prime
            · have hnotq : ¬ p ∣ q := fun hpq ↦
                hp (Nat.mem_primeFactors.mpr ⟨hprime, hpq, NeZero.ne q⟩)
              have h1 : d₁.factorization p = 0 :=
                Nat.factorization_eq_zero_of_not_dvd fun hpd ↦
                  hnotq (hprime.dvd_of_dvd_pow (hpd.trans hd1_dvd))
              have h2 : d₂.factorization p = 0 :=
                Nat.factorization_eq_zero_of_not_dvd fun hpd ↦
                  hnotq (hprime.dvd_of_dvd_pow (hpd.trans hd2_dvd))
              rw [h1, h2]
            · simp [Nat.factorization_eq_zero_of_not_prime _ hprime]
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd1_ne]
        conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd2_ne]
        have hsupp : d₁.primeFactors = d₂.primeFactors := by
          ext p
          simp only [Nat.mem_primeFactors, ne_eq, hd1_ne, not_false_eq_true, and_true, hd2_ne]
          refine ⟨fun ⟨hp, hpd⟩ ↦ ⟨hp, (hp.dvd_iff_one_le_factorization hd2_ne).mpr
            (hfac_all p ▸ (hp.dvd_iff_one_le_factorization hd1_ne).mp hpd)⟩,
            fun ⟨hp, hpd⟩ ↦ ⟨hp, (hp.dvd_iff_one_le_factorization hd1_ne).mpr
            (hfac_all p ▸ (hp.dvd_iff_one_le_factorization hd2_ne).mp hpd)⟩⟩
        rw [hsupp]
        refine Finset.prod_congr rfl fun p _ ↦ by rw [hfac_all p]
      · intro d hd
        rw [Finset.mem_pi]
        intro p hp
        rw [Finset.mem_range]
        obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
        have hd_ne : d ≠ 0 :=
          Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (NeZero.pos q) M))
        have hle :=
          (Nat.factorization_le_iff_dvd hd_ne (pow_ne_zero M (NeZero.ne q))).mpr hd_dvd p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
        omega
      · intro d hd
        obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
        have hd_ne : d ≠ 0 :=
          Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (NeZero.pos q) M))
        have hd_pf : d.primeFactors ⊆ q.primeFactors := by
          intro p hp
          have hprime := Nat.prime_of_mem_primeFactors hp
          exact Nat.mem_primeFactors.mpr ⟨hprime,
            hprime.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans hd_dvd),
            NeZero.ne q⟩
        have hprod_d : (∏ p ∈ q.primeFactors, (p : ℝ) ^ d.factorization p) = (d : ℝ) := by
          rw [← Finset.prod_subset hd_pf]
          · have hnat : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d :=
              (Nat.prod_primeFactors_pow_factorization hd_ne).symm
            simpa [Nat.cast_prod, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℝ) hnat
          · intro p _ hnot
            have h0 : d.factorization p = 0 :=
              Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
            simp [h0]
        rw [← hprod_d, one_div, ← Finset.prod_inv_distrib,
          Finset.prod_attach q.primeFactors
            (fun p ↦ ((1 : ℝ) / (p : ℝ)) ^ d.factorization p)]
        exact le_of_eq (Finset.prod_congr rfl fun p _ ↦ by rw [one_div, inv_pow])
    have hnonneg_prod : 0 ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
        Nat.cast_le.mpr (Nat.prime_of_mem_primeFactors hp).two_le
      have h1p : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have hprod_unit : ∀ S : Finset ℕ,
        ∏ p ∈ S, (∑ e ∈ Finset.range (M * q.factorization p + 1), ((1 : ℝ) / (p : ℝ)) ^ e) *
          (1 - 1 / (p : ℝ)) ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S hp ih =>
        rw [Finset.prod_insert hp]
        have hle1 : (∑ e ∈ Finset.range (M * q.factorization p + 1),
            ((1 : ℝ) / (p : ℝ)) ^ e) * (1 - 1 / (p : ℝ)) ≤ 1 := by
          rw [geom_sum_mul_neg]
          have hnonneg_pow : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (M * q.factorization p + 1) := by
            positivity
          exact sub_le_self 1 hnonneg_pow
        have htail_nn : 0 ≤ ∏ r ∈ S,
            (∑ e ∈ Finset.range (M * q.factorization r + 1), ((1 : ℝ) / (r : ℝ)) ^ e) *
              (1 - 1 / (r : ℝ)) := by
          refine Finset.prod_nonneg fun r _ ↦ ?_
          have hr1 : 0 ≤ ∑ e ∈ Finset.range (M * q.factorization r + 1),
              ((1 : ℝ) / (r : ℝ)) ^ e := by positivity
          have hr2 : 0 ≤ 1 - 1 / (r : ℝ) := by
            rcases Nat.eq_zero_or_pos r with rfl | hr0
            · simp
            · have : 1 / (r : ℝ) ≤ 1 := by
                rw [div_le_one (Nat.cast_pos.mpr hr0)]; simpa using (Nat.cast_le (α := ℝ)).mpr hr0
              linarith
          exact mul_nonneg hr1 hr2
        exact (mul_le_mul_of_nonneg_right hle1 htail_nn).trans (by simpa using ih)
    rw [htot_eq, ← mul_assoc, mul_comm _ (q : ℝ), mul_assoc]
    calc
      (q : ℝ) * ((∑ d ∈ (q ^ M).divisors, (1 : ℝ) / (d : ℝ)) *
          ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)))
          ≤ (q : ℝ) * ((∏ p ∈ q.primeFactors,
                ∑ e ∈ Finset.range (M * q.factorization p + 1), ((1 : ℝ) / (p : ℝ)) ^ e) *
              ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdom hnonneg_prod) hq_pos.le
      _ = (q : ℝ) * ∏ p ∈ q.primeFactors,
            (∑ e ∈ Finset.range (M * q.factorization p + 1), ((1 : ℝ) / (p : ℝ)) ^ e) *
              (1 - 1 / (p : ℝ)) := by rw [Finset.prod_mul_distrib]
      _ ≤ (q : ℝ) * 1 := mul_le_mul_of_nonneg_left (hprod_unit q.primeFactors) hq_pos.le
      _ = (q : ℝ) := mul_one _
  exact (le_div_iff₀ hphi_pos).mpr hmul_tot

private lemma sum_modifiedCharacter_principal_pow_pos {q : ℕ} [NeZero q] (hq : 1 < q)
    {η : ℕ → ℂ} (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) :
    ∃ α₀ : ℕ, ∀ α : ℕ, α₀ ≤ α →
      0 < ∑ t ∈ Finset.Icc 1 (q ^ α),
        (modifiedCharacter (1 : DirichletCharacter ℂ q) η t).re := by
  let χ₀ : DirichletCharacter ℂ q := 1
  have hf := isPmOneCompletelyMultiplicative_modifiedCharacter
    (isQuadratic_one_dirichletCharacter q) hη
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let C_err : ℝ := (q : ℝ) ^ 3 / (Nat.totient q : ℝ)
  let C_main : ℝ := (Nat.totient q : ℝ) ^ 2 / (q : ℝ)
  have hC_main_pos : 0 < C_main := by positivity
  obtain ⟨α₀, hα₀⟩ := exists_pow_lt_of_lt_one
    (show 0 < C_main / (2 * (C_err + 1)) by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨α₀ + 2, fun α hα ↦ ?_⟩
  have hα_ge2 : 2 ≤ α := by omega
  have hα_sub : α - 1 + 1 = α := Nat.sub_add_cancel (by omega)
  let M_exp : ℕ := α * q
  have hM_exp_ge : α - 1 ≤ M_exp := by dsimp only [M_exp]; nlinarith
  let smoothPart : ℕ → ℕ := fun n ↦ ∏ p ∈ q.primeFactors, p ^ n.factorization p
  have hsmooth_split : ∀ n : ℕ, 1 ≤ n →
      smoothPart n ∣ n ∧ (n / smoothPart n).Coprime q ∧
        modifiedCharacter χ₀ η n = modifiedCharacter χ₀ η (smoothPart n) := by
    intro n hn
    have hsp_pos : 0 < smoothPart n := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hdvd_n : smoothPart n ∣ n := by
      have h1 : smoothPart n ∣ ∏ r ∈ n.primeFactors, r ^ n.factorization r := by
        have heq : smoothPart n = ∏ r ∈ q.primeFactors ∩ n.primeFactors,
            r ^ n.factorization r := by
          dsimp only [smoothPart]
          rw [← Finset.prod_subset Finset.inter_subset_left]
          intro r _ hnot
          have hr_not : r ∉ n.primeFactors := fun hmem ↦
            hnot (Finset.mem_inter.mpr ⟨‹_›, hmem⟩)
          have h0 : n.factorization r = 0 :=
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hr_not)
          simp [h0]
        rw [heq]
        exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
      exact h1.trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization (by omega)).symm)
    have hcop : (n / smoothPart n).Coprime q := by
      refine Nat.coprime_of_dvd fun p hp hp_div hpq ↦ ?_
      have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩
      have hpow_dvd : p ^ (n.factorization p + 1) ∣ n := by
        rw [pow_succ]
        have h1 : p ^ n.factorization p ∣ smoothPart n :=
          Finset.dvd_prod_of_mem (fun r : ℕ ↦ r ^ n.factorization r) hp_mem
        have h2 : p ^ n.factorization p * p ∣ smoothPart n * (n / smoothPart n) :=
          mul_dvd_mul h1 hp_div
        rwa [Nat.mul_div_cancel' hdvd_n] at h2
      exact Nat.pow_succ_factorization_not_dvd (by omega) hp hpow_dvd
    have hn_eq : n = smoothPart n * (n / smoothPart n) := (Nat.mul_div_cancel' hdvd_n).symm
    have hmul := hf.1.map_mul (smoothPart n) (n / smoothPart n)
    rw [← hn_eq] at hmul
    have hunit : IsUnit (((n / smoothPart n : ℕ) : ZMod q)) :=
      (ZMod.isUnit_iff_coprime _ q).mpr hcop
    rw [hmul, modifiedCharacter_eq_of_coprime χ₀ η
      (Nat.div_pos (Nat.le_of_dvd hn hdvd_n) hsp_pos).ne' hcop,
      show χ₀ (n / smoothPart n) = 1 from MulChar.one_apply hunit, mul_one]
    exact ⟨hdvd_n, hcop, rfl⟩
  have hsmooth_dvd_pow : ∀ n ∈ Finset.Icc 1 (q ^ α), smoothPart n ∣ q ^ M_exp := by
    intro n hn
    have hn_le : n ≤ q ^ α := (Finset.mem_Icc.mp hn).2
    have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsp_pos : 0 < smoothPart n := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    rw [← Nat.factorization_le_iff_dvd hsp_pos.ne' (pow_ne_zero M_exp (NeZero.ne q))]
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpq : p ∣ q
    · by_cases hprime : p.Prime
      · have hfq : 1 ≤ q.factorization p := hprime.factorization_pos_of_dvd (NeZero.ne q) hpq
        have hfn_le_aq : n.factorization p ≤ M_exp := by
          have hpow_le : p ^ n.factorization p ≤ n :=
            Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
          have h1 : 2 ^ n.factorization p ≤ q ^ α :=
            (Nat.pow_le_pow_left hprime.two_le _).trans (hpow_le.trans hn_le)
          have h2 : q ^ α ≤ (2 ^ q) ^ α :=
            Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) α
          rw [← pow_mul] at h2
          have h3 : n.factorization p ≤ q * α :=
            (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
          dsimp only [M_exp]
          rw [mul_comm α q]
          exact h3
        have hfac_sp : (smoothPart n).factorization p ≤ n.factorization p :=
          (Nat.factorization_le_iff_dvd hsp_pos.ne' (by omega)).mpr (hsmooth_split n hn_pos).1 p
        nlinarith
      · simp [Nat.factorization_eq_zero_of_not_prime _ hprime]
    · have h0 : (smoothPart n).factorization p = 0 := by
        by_cases hprime : p.Prime
        · refine Nat.factorization_eq_zero_of_not_dvd fun hpd ↦ ?_
          obtain ⟨r, hr, hr_dvd⟩ := prime_dvd_finset_prod'' hprime hpd
          have hpr : p = r := Nat.prime_eq_prime_of_dvd_pow hprime
            (Nat.prime_of_mem_primeFactors hr) hr_dvd
          exact hpq (hpr ▸ (Nat.mem_primeFactors.mp hr).2.1)
        · exact Nat.factorization_eq_zero_of_not_prime _ hprime
      simp [h0]
  let copCount : ℕ → ℕ := fun B ↦ ((Finset.Icc 1 B).filter (fun u ↦ u.Coprime q)).card
  have hreindex : (∑ t ∈ Finset.Icc 1 (q ^ α), (modifiedCharacter χ₀ η t).re) =
      ∑ d ∈ (q ^ M_exp).divisors,
        (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ) := by
    let instDecCop : DecidablePred (fun du : Σ _ : ℕ, ℕ ↦ du.2.Coprime q) := Classical.decPred _
    let sigSet : Finset (Σ _ : ℕ, ℕ) :=
      ((q ^ M_exp).divisors.sigma fun d ↦ Finset.Icc 1 (q ^ α / d)).filter (fun du ↦ du.2.Coprime q)
    have hsum_sig : (∑ t ∈ Finset.Icc 1 (q ^ α), (modifiedCharacter χ₀ η t).re) =
        ∑ du ∈ sigSet, (modifiedCharacter χ₀ η du.1).re := by
      refine Finset.sum_bij
        (fun (t : ℕ) (_ : t ∈ Finset.Icc 1 (q ^ α)) ↦
          (⟨smoothPart t, t / smoothPart t⟩ : Σ _ : ℕ, ℕ))
        ?_ ?_ ?_ ?_
      · intro t ht
        obtain ⟨hdvd, hcop, _⟩ := hsmooth_split t (Finset.mem_Icc.mp ht).1
        have hsp_pos : 0 < smoothPart t := Finset.prod_pos fun p hp ↦
          pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
        dsimp only [sigSet]
        rw [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Icc]
        refine ⟨⟨⟨hsmooth_dvd_pow t ht, pow_ne_zero M_exp (NeZero.ne q)⟩,
          Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp ht).1 hdvd) hsp_pos,
          Nat.div_le_div_right (Finset.mem_Icc.mp ht).2⟩, hcop⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        obtain ⟨hd1, _, _⟩ := hsmooth_split t₁ (Finset.mem_Icc.mp ht₁).1
        obtain ⟨hd2, _, _⟩ := hsmooth_split t₂ (Finset.mem_Icc.mp ht₂).1
        have h1 : smoothPart t₁ = smoothPart t₂ := congrArg Sigma.fst heq
        have h2 : t₁ / smoothPart t₁ = t₂ / smoothPart t₂ := by
          have := congrArg Sigma.snd heq; simpa using this
        calc
          t₁ = smoothPart t₁ * (t₁ / smoothPart t₁) := (Nat.mul_div_cancel' hd1).symm
          _ = smoothPart t₂ * (t₂ / smoothPart t₂) := by congr 1
          _ = t₂ := Nat.mul_div_cancel' hd2
      · rintro ⟨d, u⟩ hdu
        dsimp only [sigSet] at hdu
        rw [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Icc] at hdu
        obtain ⟨⟨⟨hd_dvd, _⟩, hu1, hu_le⟩, hcop⟩ := hdu
        dsimp only at hu1 hu_le hcop
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (NeZero.pos q) M_exp)
        have hdu_pos : 1 ≤ d * u := Nat.mul_pos hd_pos hu1
        have hdu_le : d * u ≤ q ^ α :=
          (Nat.mul_le_mul_left d hu_le).trans (Nat.mul_div_le (q ^ α) d)
        have hsp_eq : smoothPart (d * u) = d := by
          have hfac_eq : ∀ p ∈ q.primeFactors, (d * u).factorization p = d.factorization p := by
            intro p hp
            have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
            have hprime := Nat.prime_of_mem_primeFactors hp
            rw [Nat.factorization_mul hd_pos.ne' (by omega), Finsupp.add_apply]
            have hu0 : u.factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd fun hpu ↦
                Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hprime, hpu, hpq⟩ hcop
            omega
          trans (∏ p ∈ q.primeFactors, p ^ d.factorization p)
          · exact Finset.prod_congr rfl fun p hp ↦ by rw [hfac_eq p hp]
          · have hd_pf : d.primeFactors ⊆ q.primeFactors := by
              intro p hp
              have hprime := Nat.prime_of_mem_primeFactors hp
              exact Nat.mem_primeFactors.mpr ⟨hprime,
                hprime.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans hd_dvd),
                NeZero.ne q⟩
            rw [← Finset.prod_subset hd_pf]
            · exact (Nat.prod_primeFactors_pow_factorization hd_pos.ne').symm
            · intro p _ hnot
              have h0 : d.factorization p = 0 :=
                Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
              simp [h0]
        refine ⟨d * u, Finset.mem_Icc.mpr ⟨hdu_pos, hdu_le⟩, ?_⟩
        ext
        · exact hsp_eq
        · dsimp only
          rw [hsp_eq, Nat.mul_div_cancel_left u hd_pos]
      · intro t ht
        obtain ⟨_, _, hmul⟩ := hsmooth_split t (Finset.mem_Icc.mp ht).1
        rw [hmul]
    rw [hsum_sig]
    dsimp only [sigSet, copCount]
    rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only
    trans ∑ s ∈ (Finset.Icc 1 (q ^ α / d)).filter (fun u ↦ u.Coprime q),
        (modifiedCharacter χ₀ η d).re
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> rfl
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcop_mul : ∀ m : ℕ, copCount (m * q) = m * Nat.totient q := by
    intro m
    induction m with
    | zero => simp [copCount]
    | succ m ih =>
      have hsplit : (Finset.Icc 1 ((m + 1) * q)).filter (fun u ↦ u.Coprime q) =
          ((Finset.Icc 1 (m * q)).filter (fun u ↦ u.Coprime q)) ∪
          ((Finset.Icc (m * q + 1) ((m + 1) * q)).filter (fun u ↦ u.Coprime q)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]
        have hmul_q : (m + 1) * q = m * q + q := by ring
        omega
      have hdisj : Disjoint
          ((Finset.Icc 1 (m * q)).filter (fun u ↦ u.Coprime q))
          ((Finset.Icc (m * q + 1) ((m + 1) * q)).filter (fun u ↦ u.Coprime q)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hu1 hu2
        omega
      have hcop_shift : ∀ v : ℕ, (v + m * q).Coprime q ↔ v.Coprime q := by
        intro v
        rw [← ZMod.isUnit_iff_coprime (v + m * q) q, ← ZMod.isUnit_iff_coprime v q]
        have hcast : ((v + m * q : ℕ) : ZMod q) = (v : ZMod q) := by
          push_cast
          simp
        rw [hcast]
      have hblock : ((Finset.Icc (m * q + 1) ((m + 1) * q)).filter (fun u ↦ u.Coprime q)).card =
          Nat.totient q := by
        have htot_eq : Nat.totient q = ((Finset.Icc 1 q).filter (fun u ↦ u.Coprime q)).card := by
          rw [Nat.totient_eq_card_coprime]
          refine Finset.card_bij
            (fun (a : ℕ) (_ : a ∈ (Finset.range q).filter (fun a ↦ q.Coprime a)) ↦ a)
            ?_ (fun _ _ _ _ h ↦ h) ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc,
              Nat.coprime_comm] at ha ⊢
            refine ⟨⟨?_, by omega⟩, ha.2⟩
            by_contra h0
            have ha0 : a = 0 := by omega
            subst ha0
            rw [Nat.coprime_zero_right] at ha
            omega
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
              Nat.coprime_comm] at hu ⊢
            by_cases huq : u = q
            · subst huq
              simp only [Nat.coprime_self] at hu
              omega
            · exact ⟨u, ⟨by omega, hu.2⟩, rfl⟩
        rw [htot_eq]
        refine Finset.card_bij (fun (u : ℕ) (_ : u ∈ (Finset.Icc (m * q + 1) ((m + 1) * q)).filter
            (fun u ↦ u.Coprime q)) ↦ u - m * q) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
          have hmul_q : (m + 1) * q = m * q + q := by ring
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hu_eq : u = (u - m * q) + m * q := (Nat.sub_add_cancel (by omega)).symm
          have hcop' := hu.2
          rw [hu_eq, hcop_shift] at hcop'
          exact hcop'
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [Finset.mem_filter, Finset.mem_Icc] at hu₁ hu₂
          omega
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_Icc] at hv ⊢
          have hmul_q : (m + 1) * q = m * q + q := by ring
          refine ⟨v + m * q, ⟨⟨by omega, by omega⟩, (hcop_shift v).mpr hv.2⟩, by omega⟩
      dsimp only [copCount] at ih ⊢
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, hblock]
      ring
  let D_all := (q ^ M_exp).divisors
  let D_prev := (q ^ (α - 1)).divisors
  have hD_sub : D_prev ⊆ D_all := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    refine ⟨hd.1.trans (Nat.pow_dvd_pow q hM_exp_ge), pow_ne_zero M_exp (NeZero.ne q)⟩
  let D_top := D_all \ D_prev
  have hsplit_D : ∑ d ∈ D_all, (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ) =
      (∑ d ∈ D_prev, (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ)) +
      (∑ d ∈ D_top, (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ)) := by
    rw [← Finset.sum_sdiff hD_sub, add_comm]
  have hmain_exact : (∑ d ∈ D_prev, (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ)) =
      (q : ℝ) ^ (α - 1) * (Nat.totient q : ℝ) *
        ∑ d ∈ D_prev, (modifiedCharacter χ₀ η d).re / (d : ℝ) := by
    have hterm : ∀ d ∈ D_prev,
        (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ) =
          (q : ℝ) ^ (α - 1) * (Nat.totient q : ℝ) *
            ((modifiedCharacter χ₀ η d).re / (d : ℝ)) := by
      intro d hd
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (NeZero.pos q) (α - 1))
      have hdiv_eq : q ^ α / d = (q ^ (α - 1) / d) * q := by
        conv_lhs => rw [← hα_sub, pow_succ]
        rw [mul_comm (q ^ (α - 1)) q, Nat.mul_div_assoc q hd_dvd, mul_comm]
      rw [hdiv_eq, hcop_mul, Nat.cast_mul]
      have hd_cast : ((q ^ (α - 1) / d : ℕ) : ℝ) = (q : ℝ) ^ (α - 1) / (d : ℝ) := by
        rw [Nat.cast_div hd_dvd (Nat.cast_ne_zero.mpr hd_pos.ne'), Nat.cast_pow]
      rw [hd_cast]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hmain_lower : C_main * (q : ℝ) ^ (α - 1) ≤
      ∑ d ∈ D_prev, (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ) := by
    have hprod_pi : (∏ p ∈ q.primeFactors,
          ∑ e ∈ Finset.range ((α - 1) * q.factorization p + 1),
            ((modifiedCharacter χ₀ η p).re / (p : ℝ)) ^ e) =
        ∑ d ∈ D_prev, (modifiedCharacter χ₀ η d).re / (d : ℝ) := by
      rw [prod_range_pow_eq_sum_pi q.primeFactors (fun p ↦ (α - 1) * q.factorization p)
        (fun p ↦ (modifiedCharacter χ₀ η p).re / (p : ℝ))]
      symm
      refine Finset.sum_bij
        (fun (d : ℕ) (_ : d ∈ D_prev) ↦ fun (p : ℕ) (_ : p ∈ q.primeFactors) ↦ d.factorization p)
        ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_pi]
        intro p hp
        rw [Finset.mem_range]
        obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
        have hd_ne : d ≠ 0 :=
          Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (NeZero.pos q) (α - 1)))
        have hle :=
          (Nat.factorization_le_iff_dvd hd_ne (pow_ne_zero (α - 1) (NeZero.ne q))).mpr hd_dvd p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
        omega
      · intro d₁ hd₁ d₂ hd₂ heq
        obtain ⟨hd1_dvd, _⟩ := Nat.mem_divisors.mp hd₁
        obtain ⟨hd2_dvd, _⟩ := Nat.mem_divisors.mp hd₂
        have hd1_ne : d₁ ≠ 0 :=
          Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd1_dvd (pow_pos (NeZero.pos q) (α - 1)))
        have hd2_ne : d₂ ≠ 0 :=
          Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd2_dvd (pow_pos (NeZero.pos q) (α - 1)))
        have hfac_all : ∀ p : ℕ, d₁.factorization p = d₂.factorization p := by
          intro p
          by_cases hp : p ∈ q.primeFactors
          · exact congrFun (congrFun heq p) hp
          · by_cases hprime : p.Prime
            · have hnotq : ¬ p ∣ q := fun hpq ↦
                hp (Nat.mem_primeFactors.mpr ⟨hprime, hpq, NeZero.ne q⟩)
              have h1 : d₁.factorization p = 0 :=
                Nat.factorization_eq_zero_of_not_dvd fun hpd ↦
                  hnotq (hprime.dvd_of_dvd_pow (hpd.trans hd1_dvd))
              have h2 : d₂.factorization p = 0 :=
                Nat.factorization_eq_zero_of_not_dvd fun hpd ↦
                  hnotq (hprime.dvd_of_dvd_pow (hpd.trans hd2_dvd))
              rw [h1, h2]
            · simp [Nat.factorization_eq_zero_of_not_prime _ hprime]
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd1_ne]
        conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd2_ne]
        have hsupp : d₁.primeFactors = d₂.primeFactors := by
          ext p
          simp only [Nat.mem_primeFactors, ne_eq, hd1_ne, not_false_eq_true, and_true, hd2_ne]
          refine ⟨fun ⟨hp, hpd⟩ ↦ ⟨hp, (hp.dvd_iff_one_le_factorization hd2_ne).mpr
            (hfac_all p ▸ (hp.dvd_iff_one_le_factorization hd1_ne).mp hpd)⟩,
            fun ⟨hp, hpd⟩ ↦ ⟨hp, (hp.dvd_iff_one_le_factorization hd1_ne).mpr
            (hfac_all p ▸ (hp.dvd_iff_one_le_factorization hd2_ne).mp hpd)⟩⟩
        rw [hsupp]
        refine Finset.prod_congr rfl fun p _ ↦ by rw [hfac_all p]
      · intro g hg
        rw [Finset.mem_pi] at hg
        let d := ∏ p ∈ q.primeFactors.attach, p.1 ^ (g p.1 p.2)
        have hd_pos : 0 < d := Finset.prod_pos fun p _ ↦
          pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
        have hd_dvd : d ∣ q ^ (α - 1) := by
          rw [← Nat.factorization_le_iff_dvd hd_pos.ne' (pow_ne_zero (α - 1) (NeZero.ne q))]
          intro p
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          by_cases hp : p ∈ q.primeFactors
          · have hfac_d : d.factorization p = g p hp := by
              have hsplit_p : d = p ^ (g p hp) *
                  ∏ r ∈ q.primeFactors.attach.erase ⟨p, hp⟩, r.1 ^ (g r.1 r.2) := by
                dsimp only [d]
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach _ ⟨p, hp⟩)]
              have hprime := Nat.prime_of_mem_primeFactors hp
              have htail_pos : 0 < ∏ r ∈ q.primeFactors.attach.erase ⟨p, hp⟩, r.1 ^ (g r.1 r.2) :=
                Finset.prod_pos fun r _ ↦ pow_pos (Nat.prime_of_mem_primeFactors r.2).pos _
              have htail_ndvd :
                  ¬ p ∣ ∏ r ∈ q.primeFactors.attach.erase ⟨p, hp⟩, r.1 ^ (g r.1 r.2) := by
                intro hdvd_tail
                obtain ⟨r, hr, hr_dvd⟩ := prime_dvd_finset_prod'' hprime hdvd_tail
                have hpr : p = r.1 := Nat.prime_eq_prime_of_dvd_pow hprime
                  (Nat.prime_of_mem_primeFactors r.2) hr_dvd
                have hne := (Finset.mem_erase.mp hr).1
                exact hne (Subtype.ext hpr.symm)
              rw [hsplit_p, Nat.factorization_mul (pow_ne_zero _ hprime.ne_zero) htail_pos.ne',
                Finsupp.add_apply, hprime.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd htail_ndvd, add_zero]
            have hlt := Finset.mem_range.mp (hg p hp)
            omega
          · have hfac0 : d.factorization p = 0 := by
              by_cases hprime : p.Prime
              · refine Nat.factorization_eq_zero_of_not_dvd fun hpd ↦ ?_
                dsimp only [d] at hpd
                obtain ⟨r, hr, hr_dvd⟩ := prime_dvd_finset_prod'' hprime hpd
                have hpr : p = r.1 := Nat.prime_eq_prime_of_dvd_pow hprime
                  (Nat.prime_of_mem_primeFactors r.2) hr_dvd
                exact hp (hpr ▸ r.2)
              · exact Nat.factorization_eq_zero_of_not_prime _ hprime
            omega
        refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd, pow_ne_zero (α - 1) (NeZero.ne q)⟩, ?_⟩
        ext p hp
        have hsplit_p : d = p ^ (g p hp) *
            ∏ r ∈ q.primeFactors.attach.erase ⟨p, hp⟩, r.1 ^ (g r.1 r.2) := by
          dsimp only [d]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_attach _ ⟨p, hp⟩)]
        have hprime := Nat.prime_of_mem_primeFactors hp
        have htail_pos : 0 < ∏ r ∈ q.primeFactors.attach.erase ⟨p, hp⟩, r.1 ^ (g r.1 r.2) :=
          Finset.prod_pos fun r _ ↦ pow_pos (Nat.prime_of_mem_primeFactors r.2).pos _
        have htail_ndvd :
            ¬ p ∣ ∏ r ∈ q.primeFactors.attach.erase ⟨p, hp⟩, r.1 ^ (g r.1 r.2) := by
          intro hdvd_tail
          obtain ⟨r, hr, hr_dvd⟩ := prime_dvd_finset_prod'' hprime hdvd_tail
          have hpr : p = r.1 := Nat.prime_eq_prime_of_dvd_pow hprime
            (Nat.prime_of_mem_primeFactors r.2) hr_dvd
          have hne := (Finset.mem_erase.mp hr).1
          exact hne (Subtype.ext hpr.symm)
        rw [hsplit_p, Nat.factorization_mul (pow_ne_zero _ hprime.ne_zero) htail_pos.ne',
          Finsupp.add_apply, hprime.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd htail_ndvd, add_zero]
      · intro d hd
        obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
        have hd_ne : d ≠ 0 :=
          Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (NeZero.pos q) (α - 1)))
        have hd_pf : d.primeFactors ⊆ q.primeFactors := by
          intro p hp
          have hprime := Nat.prime_of_mem_primeFactors hp
          exact Nat.mem_primeFactors.mpr ⟨hprime,
            hprime.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans hd_dvd),
            NeZero.ne q⟩
        have hprod_num : (modifiedCharacter χ₀ η d).re =
            ∏ p ∈ q.primeFactors, ((modifiedCharacter χ₀ η p).re) ^ d.factorization p := by
          have hd_eq : d = ∏ p ∈ q.primeFactors, p ^ d.factorization p := by
            rw [← Finset.prod_subset hd_pf]
            · exact Nat.prod_primeFactors_pow_factorization hd_ne
            · intro p _ hnot
              have h0 : d.factorization p = 0 :=
                Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
              simp [h0]
          conv_lhs => rw [hd_eq]
          rw [hf.1.map_prod]
          have hreal_prod : ∀ S : Finset ℕ, (∀ p ∈ S, (modifiedCharacter χ₀ η p).im = 0) →
              (∏ p ∈ S, modifiedCharacter χ₀ η p ^ d.factorization p).re =
                ∏ p ∈ S, ((modifiedCharacter χ₀ η p).re) ^ d.factorization p := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simp
            | @insert a S ha ih =>
              intro hS
              rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.mul_re]
              have ha_im : (modifiedCharacter χ₀ η a).im = 0 := hS a (Finset.mem_insert_self a S)
              have ha_pow_im : (modifiedCharacter χ₀ η a ^ d.factorization a).im = 0 := by
                have heq_re : modifiedCharacter χ₀ η a = ((modifiedCharacter χ₀ η a).re : ℂ) :=
                  Complex.ext rfl ha_im
                rw [heq_re, ← Complex.ofReal_pow, Complex.ofReal_im]
              have ha_pow_re : (modifiedCharacter χ₀ η a ^ d.factorization a).re =
                  ((modifiedCharacter χ₀ η a).re) ^ d.factorization a := by
                have heq_re : modifiedCharacter χ₀ η a = ((modifiedCharacter χ₀ η a).re : ℂ) :=
                  Complex.ext rfl ha_im
                rw [heq_re, ← Complex.ofReal_pow, Complex.ofReal_re]
                rfl
              rw [ha_pow_re, ha_pow_im, zero_mul, sub_zero,
                ih (fun p hp ↦ hS p (Finset.mem_insert_of_mem hp))]
          have hcongr : (∏ p ∈ q.primeFactors, modifiedCharacter χ₀ η (p ^ d.factorization p)).re =
              (∏ p ∈ q.primeFactors, modifiedCharacter χ₀ η p ^ d.factorization p).re := by
            congr 1
            exact Finset.prod_congr rfl fun p _ ↦ hf.1.map_pow p (d.factorization p)
          rw [hcongr, hreal_prod q.primeFactors fun p _ ↦ hf.im_apply p]
        have hprod_den : (d : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) ^ d.factorization p := by
          rw [← Finset.prod_subset hd_pf]
          · have hnat : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
              Nat.prod_primeFactors_pow_factorization hd_ne
            simpa [Nat.cast_prod, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℝ) hnat
          · intro p _ hnot
            have h0 : d.factorization p = 0 :=
              Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
            simp [h0]
        rw [hprod_num, hprod_den, ← Finset.prod_div_distrib,
          Finset.prod_attach q.primeFactors
            (fun p ↦ ((modifiedCharacter χ₀ η p).re / (p : ℝ)) ^ d.factorization p)]
        exact Finset.prod_congr rfl fun p _ ↦ (div_pow _ _ _).symm
    have hprod_ge_tot : (Nat.totient q : ℝ) / (q : ℝ) ≤
        ∑ d ∈ D_prev, (modifiedCharacter χ₀ η d).re / (d : ℝ) := by
      rw [← hprod_pi]
      have htot_eq : (Nat.totient q : ℝ) / (q : ℝ) =
          ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
        rw [Nat.totient_eq_div_primeFactors_mul q]
        have hprod_ne : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≠ 0 := by
          push_cast
          exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
            Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
        have hdvd_prod : (∏ p ∈ q.primeFactors, p) ∣ q := Nat.prod_primeFactors_dvd q
        rw [Nat.cast_mul, Nat.cast_div hdvd_prod hprod_ne]
        push_cast
        rw [mul_div_assoc, div_mul_eq_mul_div, mul_div_cancel₀ _ hq_pos.ne',
          ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) :=
          Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        rw [Nat.cast_sub hp1, Nat.cast_one]
        field_simp
      rw [htot_eq]
      have hterm_ge : ∀ p ∈ q.primeFactors,
          0 ≤ 1 - 1 / (p : ℝ) ∧
          1 - 1 / (p : ℝ) ≤
            ∑ e ∈ Finset.range ((α - 1) * q.factorization p + 1),
              ((modifiedCharacter χ₀ η p).re / (p : ℝ)) ^ e := by
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hprime.two_le
        have h1p : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        refine ⟨by linarith, ?_⟩
        rw [modifiedCharacter_prime_of_dvd χ₀ η hprime hpq]
        rcases hη p hprime hpq with h1 | hneg1
        · rw [h1, Complex.one_re]
          have hpos_ge : 1 ≤ ∑ e ∈ Finset.range ((α - 1) * q.factorization p + 1),
              ((1 : ℝ) / (p : ℝ)) ^ e := by
            rw [Finset.sum_range_succ']
            simp only [pow_zero]
            have htail : 0 ≤ ∑ x ∈ Finset.range ((α - 1) * q.factorization p),
                ((1 : ℝ) / (p : ℝ)) ^ (x + 1) := by positivity
            linarith
          have h1p_nn : 0 ≤ 1 / (p : ℝ) := by positivity
          linarith
        · rw [hneg1, Complex.neg_re, Complex.one_re]
          exact alternating_geom_sum_ge_one_sub hprime.two_le ((α - 1) * q.factorization p)
      generalize q.primeFactors = S at hterm_ge ⊢
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ⟨ha0, hale⟩ := hterm_ge a (Finset.mem_insert_self a S)
        have hS0 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
          Finset.prod_nonneg fun p hp ↦ (hterm_ge p (Finset.mem_insert_of_mem hp)).1
        exact mul_le_mul hale
          (ih fun p hp ↦ hterm_ge p (Finset.mem_insert_of_mem hp)) hS0 (ha0.trans hale)
    rw [hmain_exact]
    calc
      C_main * (q : ℝ) ^ (α - 1) =
          (q : ℝ) ^ (α - 1) * (Nat.totient q : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) := by
        dsimp only [C_main]; field_simp
      _ ≤ (q : ℝ) ^ (α - 1) * (Nat.totient q : ℝ) *
          ∑ d ∈ D_prev, (modifiedCharacter χ₀ η d).re / (d : ℝ) :=
        mul_le_mul_of_nonneg_left hprod_ge_tot (by positivity)
  have herr_upper :
      |∑ d ∈ D_top, (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ)| ≤
        C_err * ((1 / 2 : ℝ) ^ (α - 1)) * (q : ℝ) ^ (α - 1) := by
    have hcop_le : ∀ B : ℕ, (copCount B : ℝ) ≤ (B : ℝ) := by
      intro B
      have hcard : copCount B ≤ B :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact Nat.cast_le.mpr hcard
    have hdiv_bound : ∑ d ∈ D_top, (1 : ℝ) / (d : ℝ) ≤
        ((q : ℝ) ^ 2 / (Nat.totient q : ℝ)) * ((1 / 2 : ℝ) ^ (α - 1)) := by
      have hcover : D_top ⊆ q.primeFactors.biUnion fun p ↦
          D_all.filter (fun d ↦ p ^ ((α - 1) * q.factorization p + 1) ∣ d) := by
        intro d hd
        rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors] at hd
        obtain ⟨⟨hd_all, _⟩, hnot_prev⟩ := hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_all (pow_pos (NeZero.pos q) M_exp)
        have hex_p : ∃ p : ℕ, ¬ d.factorization p ≤ (q ^ (α - 1)).factorization p := by
          by_contra hall
          push Not at hall
          exact hnot_prev ⟨(Nat.factorization_le_iff_dvd hd_pos.ne'
            (pow_ne_zero (α - 1) (NeZero.ne q))).mp hall, pow_ne_zero (α - 1) (NeZero.ne q)⟩
        obtain ⟨p, hp_gt⟩ := hex_p
        push Not at hp_gt
        have hprime : p.Prime := by
          by_contra hnp
          simp [Nat.factorization_eq_zero_of_not_prime _ hnp] at hp_gt
        have hpq : p ∣ q := by
          by_contra hnq
          have hd0 : d.factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hpd ↦
              hnq (hprime.dvd_of_dvd_pow (hpd.trans hd_all))
          omega
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp_gt
        refine Finset.mem_biUnion.mpr ⟨p,
          Nat.mem_primeFactors.mpr ⟨hprime, hpq, NeZero.ne q⟩,
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_all, pow_ne_zero M_exp (NeZero.ne q)⟩,
            (hprime.pow_dvd_iff_le_factorization hd_pos.ne').mpr (by omega)⟩⟩
      have hsum_inv : ∑ d ∈ D_all, (1 : ℝ) / (d : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) :=
        sum_inv_divisors_pow_le M_exp
      have hterm_p : ∀ p ∈ q.primeFactors,
          (∑ d ∈ D_all.filter (fun d ↦ p ^ ((α - 1) * q.factorization p + 1) ∣ d),
              (1 : ℝ) / (d : ℝ)) ≤
            ((q : ℝ) / (Nat.totient q : ℝ)) * ((1 / 2 : ℝ) ^ (α - 1)) := by
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
        have hfq : 1 ≤ q.factorization p := hprime.factorization_pos_of_dvd (NeZero.ne q) hpq
        let E := (α - 1) * q.factorization p + 1
        have hE_ge : α ≤ E := by dsimp only [E]; nlinarith
        have hpE_pos : (0 : ℝ) < ((p : ℝ) ^ E) := pow_pos (Nat.cast_pos.mpr hprime.pos) E
        have hsub_sum : (∑ d ∈ D_all.filter (fun d ↦ p ^ E ∣ d), (1 : ℝ) / (d : ℝ)) ≤
            (1 / ((p : ℝ) ^ E)) * ∑ d' ∈ D_all, (1 : ℝ) / (d' : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum_of_injOn (fun d : ℕ ↦ d / p ^ E)
            ?_ (Finset.image_subset_iff.mpr ?_) ?_
            (fun _ _ _ ↦ by positivity)
          · intro d₁ hd₁ d₂ hd₂ heq
            dsimp only at heq
            have hdvd1 := (Finset.mem_filter.mp hd₁).2
            have hdvd2 := (Finset.mem_filter.mp hd₂).2
            calc
              d₁ = d₁ / p ^ E * p ^ E := (Nat.div_mul_cancel hdvd1).symm
              _ = d₂ / p ^ E * p ^ E := by rw [heq]
              _ = d₂ := Nat.div_mul_cancel hdvd2
          · intro d hd
            rw [Finset.mem_filter, Nat.mem_divisors] at hd
            rw [Nat.mem_divisors]
            refine ⟨(Nat.div_dvd_of_dvd hd.2).trans hd.1.1, pow_ne_zero M_exp (NeZero.ne q)⟩
          · intro d hd
            have hdvd := (Finset.mem_filter.mp hd).2
            have hd_cast : (d : ℝ) = ((d / p ^ E : ℕ) : ℝ) * ((p : ℝ) ^ E) := by
              have hnat : d = (d / p ^ E) * p ^ E := (Nat.div_mul_cancel hdvd).symm
              simpa [Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℝ) hnat
            rw [hd_cast, one_div_mul_one_div, mul_comm]
        have hpE_le : (1 : ℝ) / ((p : ℝ) ^ E) ≤ (1 / 2 : ℝ) ^ (α - 1) := by
          have hp1_real : (1 : ℝ) ≤ (p : ℝ) := by
            simpa using (Nat.cast_le (α := ℝ)).mpr hprime.one_lt.le
          have h2_le : (2 : ℝ) ^ (α - 1) ≤ (p : ℝ) ^ E := by
            calc
              (2 : ℝ) ^ (α - 1) ≤ (p : ℝ) ^ (α - 1) :=
                pow_le_pow_left₀ (by norm_num) (Nat.cast_le.mpr hprime.two_le) _
              _ ≤ (p : ℝ) ^ E :=
                pow_le_pow_right₀ hp1_real (by omega)
          rw [one_div_pow, one_div_le_one_div hpE_pos (by positivity)]
          exact h2_le
        calc
          (∑ d ∈ D_all.filter (fun d ↦ p ^ E ∣ d), (1 : ℝ) / (d : ℝ))
              ≤ (1 / ((p : ℝ) ^ E)) * ∑ d' ∈ D_all, (1 : ℝ) / (d' : ℝ) := hsub_sum
          _ ≤ ((1 / 2 : ℝ) ^ (α - 1)) * ((q : ℝ) / (Nat.totient q : ℝ)) :=
              mul_le_mul hpE_le hsum_inv (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = ((q : ℝ) / (Nat.totient q : ℝ)) * ((1 / 2 : ℝ) ^ (α - 1)) := mul_comm _ _
      have hcard_pf : (q.primeFactors.card : ℝ) ≤ (q : ℝ) := by
        have hsub_pf : q.primeFactors ⊆ Finset.Icc 1 q := fun p hp ↦
          Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
            Nat.le_of_dvd (NeZero.pos q) (Nat.dvd_of_mem_primeFactors hp)⟩
        calc
          (q.primeFactors.card : ℝ) ≤ ((Finset.Icc 1 q).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub_pf)
          _ = (q : ℝ) := by simp
      have hbiUnion_le :
          (∑ d ∈ q.primeFactors.biUnion (fun p ↦
              D_all.filter (fun d ↦ p ^ ((α - 1) * q.factorization p + 1) ∣ d)),
              (1 : ℝ) / (d : ℝ)) ≤
            ∑ p ∈ q.primeFactors,
              ∑ d ∈ D_all.filter (fun d ↦ p ^ ((α - 1) * q.factorization p + 1) ∣ d),
                (1 : ℝ) / (d : ℝ) := by
        generalize q.primeFactors = S
        let F : ℕ → Finset ℕ := fun p ↦
          D_all.filter (fun d ↦ p ^ ((α - 1) * q.factorization p + 1) ∣ d)
        change (∑ d ∈ S.biUnion F, (1 : ℝ) / (d : ℝ)) ≤ ∑ p ∈ S, ∑ d ∈ F p, (1 : ℝ) / (d : ℝ)
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hunion_le : (∑ d ∈ F a ∪ S.biUnion F, (1 : ℝ) / (d : ℝ)) ≤
              (∑ d ∈ F a, (1 : ℝ) / (d : ℝ)) + (∑ d ∈ S.biUnion F, (1 : ℝ) / (d : ℝ)) := by
            have hident := Finset.sum_union_inter (s₁ := F a) (s₂ := S.biUnion F)
              (f := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ))
            have hinter_nn : 0 ≤ ∑ d ∈ F a ∩ S.biUnion F, (1 : ℝ) / (d : ℝ) :=
              Finset.sum_nonneg fun _ _ ↦ by positivity
            linarith
          exact hunion_le.trans (add_le_add_right ih _)
      calc
        ∑ d ∈ D_top, (1 : ℝ) / (d : ℝ)
            ≤ ∑ d ∈ q.primeFactors.biUnion (fun p ↦
                D_all.filter (fun d ↦ p ^ ((α - 1) * q.factorization p + 1) ∣ d)),
                (1 : ℝ) / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ by positivity)
        _ ≤ ∑ p ∈ q.primeFactors,
              ∑ d ∈ D_all.filter (fun d ↦ p ^ ((α - 1) * q.factorization p + 1) ∣ d),
                (1 : ℝ) / (d : ℝ) := hbiUnion_le
        _ ≤ ∑ _p ∈ q.primeFactors,
              ((q : ℝ) / (Nat.totient q : ℝ)) * ((1 / 2 : ℝ) ^ (α - 1)) :=
              Finset.sum_le_sum hterm_p
        _ = (q.primeFactors.card : ℝ) *
              (((q : ℝ) / (Nat.totient q : ℝ)) * ((1 / 2 : ℝ) ^ (α - 1))) := by simp
        _ ≤ (q : ℝ) * (((q : ℝ) / (Nat.totient q : ℝ)) * ((1 / 2 : ℝ) ^ (α - 1))) :=
              mul_le_mul_of_nonneg_right hcard_pf (by positivity)
        _ = ((q : ℝ) ^ 2 / (Nat.totient q : ℝ)) * ((1 / 2 : ℝ) ^ (α - 1)) := by ring
    calc
      |∑ d ∈ D_top, (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ)|
          ≤ ∑ d ∈ D_top, |(modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ D_top, 1 * ((q : ℝ) ^ α / (d : ℝ)) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (Finset.mem_sdiff.mp hd).1
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (NeZero.pos q) M_exp)
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (copCount (q ^ α / d)) : (0 : ℝ) ≤ _)]
            have hre_le : |(modifiedCharacter χ₀ η d).re| ≤ 1 :=
              (Complex.abs_re_le_norm _).trans (by rw [hf.norm_apply hd_pos])
            have hdiv_cast : ((q ^ α / d : ℕ) : ℝ) ≤ (q : ℝ) ^ α / (d : ℝ) := by
              simpa [Nat.cast_pow] using (Nat.cast_div_le (α := ℝ) (m := q ^ α) (n := d))
            exact mul_le_mul hre_le ((hcop_le _).trans hdiv_cast)
              (Nat.cast_nonneg _) zero_le_one
      _ = (q : ℝ) ^ α * ∑ d ∈ D_top, (1 : ℝ) / (d : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ ≤ (q : ℝ) ^ α * (((q : ℝ) ^ 2 / (Nat.totient q : ℝ)) * ((1 / 2 : ℝ) ^ (α - 1))) :=
            mul_le_mul_of_nonneg_left hdiv_bound (by positivity)
      _ = C_err * ((1 / 2 : ℝ) ^ (α - 1)) * (q : ℝ) ^ (α - 1) := by
            have hq_pow_eq : (q : ℝ) ^ α = (q : ℝ) * (q : ℝ) ^ (α - 1) := by
              conv_lhs => rw [← hα_sub, pow_succ']
            rw [hq_pow_eq]
            dsimp only [C_err]
            ring
  have hpow_lt : C_err * ((1 / 2 : ℝ) ^ (α - 1)) < C_main / 2 := by
    have hpow_le : (1 / 2 : ℝ) ^ (α - 1) ≤ (1 / 2 : ℝ) ^ α₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hlt1 : (1 / 2 : ℝ) ^ (α - 1) < C_main / (2 * (C_err + 1)) :=
      hpow_le.trans_lt hα₀
    have h1 : C_err * ((1 / 2 : ℝ) ^ (α - 1)) < C_err * (C_main / (2 * (C_err + 1))) :=
      mul_lt_mul_of_pos_left hlt1 (by positivity)
    have h2 : C_err * (C_main / (2 * (C_err + 1))) ≤ C_main / 2 := by
      have hpos_den : 0 < 2 * (C_err + 1) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hpos_den (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ (α - 1) := pow_pos hq_pos _
  have herr_gt : -(C_main / 2 * (q : ℝ) ^ (α - 1)) <
      ∑ d ∈ D_top, (modifiedCharacter χ₀ η d).re * (copCount (q ^ α / d) : ℝ) := by
    have h1 := (abs_lt.mp (herr_upper.trans_lt
      (mul_lt_mul_of_pos_right hpow_lt hq_pow_pos))).1
    linarith
  have hmain_split : C_main * (q : ℝ) ^ (α - 1) =
      C_main / 2 * (q : ℝ) ^ (α - 1) + C_main / 2 * (q : ℝ) ^ (α - 1) := by ring
  have hhalf_pos : 0 < C_main / 2 * (q : ℝ) ^ (α - 1) := mul_pos (half_pos hC_main_pos) hq_pow_pos
  rw [hreindex, hsplit_D]
  linarith

/-- **Section 2.1.1**: For the principal character $\chi_q = 1$ modulo $q \ge 1$ and any
$\eta : \mathbb{N} \to \{+1, -1\}$, $\delta_q(\tilde{\chi}_q, k) \le \frac{1}{2} k$. -/
theorem delta_le_half_of_principal {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    {η : ℕ → ℂ} (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) :
    minModifiedPrimes (1 : DirichletCharacter ℂ q) η k ≤ k / 2 := by
  let χ₀ : DirichletCharacter ℂ q := 1
  have hχ₀_quad : χ₀.IsQuadratic := isQuadratic_one_dirichletCharacter q
  have hf := isPmOneCompletelyMultiplicative_modifiedCharacter hχ₀_quad hη
  have hS_pos : 0 < maxIntervalCharacterSum χ₀ η k := by
    rcases eq_or_ne q 1 with rfl | hq_ne1
    · have h0_le : ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ₀ η (0 + m)).re ≤
          maxIntervalCharacterSum χ₀ η k := by
        refine le_csSup ?_ ⟨0, rfl⟩
        refine ⟨(k : ℝ), ?_⟩
        rintro _ ⟨n, rfl⟩
        dsimp only
        calc
          ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ₀ η (n + m)).re
              ≤ ∑ _m ∈ Finset.Icc 1 k, (1 : ℝ) := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hm1 : 1 ≤ n + m := by have := (Finset.mem_Icc.mp hm).1; omega
                rcases hf.2 (n + m) hm1 with h | h <;> simp [h]
          _ = (k : ℝ) := by simp
      have h0_eq : ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ₀ η (0 + m)).re = (k : ℝ) := by
        calc
          ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ₀ η (0 + m)).re
              = ∑ _m ∈ Finset.Icc 1 k, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun m hm ↦ ?_
                have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
                rw [zero_add,
                  modifiedCharacter_eq_of_coprime χ₀ η (by omega) (Nat.coprime_one_right m)]
                have hunit : IsUnit ((m : ℕ) : ZMod 1) := isUnit_of_subsingleton _
                rw [show χ₀ m = 1 from MulChar.one_apply hunit, Complex.one_re]
          _ = (k : ℝ) := by simp
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      linarith
    · have hq_gt1 : 1 < q := Nat.lt_of_le_of_ne (NeZero.pos q) hq_ne1.symm
      obtain ⟨α₀, hα₀⟩ := sum_modifiedCharacter_principal_pow_pos hq_gt1 hη
      let α := max α₀ (k + 1)
      have hpos_sum := hα₀ α (le_max_left _ _)
      have hα_ge : k + 1 ≤ α := le_max_right _ _
      by_contra hle0
      push Not at hle0
      have hblock_le : ∀ n : ℕ,
          ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ₀ η (n + m)).re ≤ 0 := by
        intro n
        have hmem : ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ₀ η (n + m)).re ≤
            maxIntervalCharacterSum χ₀ η k := by
          refine le_csSup ?_ ⟨n, rfl⟩
          refine ⟨(k : ℝ), ?_⟩
          rintro _ ⟨r, rfl⟩
          dsimp only
          calc
            ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ₀ η (r + m)).re
                ≤ ∑ _m ∈ Finset.Icc 1 k, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun m hm ↦ ?_
                  have hm1 : 1 ≤ r + m := by have := (Finset.mem_Icc.mp hm).1; omega
                  rcases hf.2 (r + m) hm1 with h | h <;> simp [h]
            _ = (k : ℝ) := by simp
        exact hmem.trans hle0
      have hdouble_le :
          ∑ n ∈ Finset.range (q ^ α),
            ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ₀ η (n + m)).re ≤ 0 :=
        Finset.sum_nonpos fun n _ ↦ hblock_le n
      have hshift_eq : ∀ m ∈ Finset.Icc 1 k,
          (∑ n ∈ Finset.range (q ^ α), (modifiedCharacter χ₀ η (n + m)).re) =
            ∑ t ∈ Finset.Icc 1 (q ^ α), (modifiedCharacter χ₀ η t).re := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
        have hqα_ge : k ≤ q ^ α :=
          le_trans (by omega) (le_trans (Nat.lt_two_pow_self (n := α)).le
            (Nat.pow_le_pow_left (by omega : 2 ≤ q) α))
        have hsplit_r : Finset.range (q ^ α) =
            Finset.Icc 0 (q ^ α - m) ∪ Finset.Icc (q ^ α - m + 1) (q ^ α - 1) := by
          ext n
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
          omega
        have hdisj_r : Disjoint (Finset.Icc 0 (q ^ α - m))
            (Finset.Icc (q ^ α - m + 1) (q ^ α - 1)) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          simp only [Finset.mem_Icc] at hn1 hn2
          omega
        have hsplit_t : Finset.Icc 1 (q ^ α) =
            Finset.Icc 1 (m - 1) ∪ Finset.Icc m (q ^ α) := by
          ext t
          simp only [Finset.mem_union, Finset.mem_Icc]
          omega
        have hdisj_t : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m (q ^ α)) := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          simp only [Finset.mem_Icc] at ht1 ht2
          omega
        have hpart1 : (∑ n ∈ Finset.Icc 0 (q ^ α - m), (modifiedCharacter χ₀ η (n + m)).re) =
            ∑ t ∈ Finset.Icc m (q ^ α), (modifiedCharacter χ₀ η t).re := by
          refine Finset.sum_bij (fun (n : ℕ) (_ : n ∈ Finset.Icc 0 (q ^ α - m)) ↦ n + m)
            ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro n hn
            simp only [Finset.mem_Icc] at hn ⊢
            omega
          · intro n₁ _ n₂ _ heq; omega
          · intro t ht
            simp only [Finset.mem_Icc] at ht ⊢
            exact ⟨t - m, ⟨by omega, by omega⟩, by omega⟩
        have hpart2 : (∑ n ∈ Finset.Icc (q ^ α - m + 1) (q ^ α - 1),
              (modifiedCharacter χ₀ η (n + m)).re) =
            ∑ t ∈ Finset.Icc 1 (m - 1), (modifiedCharacter χ₀ η t).re := by
          refine Finset.sum_bij (fun (n : ℕ) (_ : n ∈ Finset.Icc (q ^ α - m + 1) (q ^ α - 1)) ↦
              n + m - q ^ α) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_Icc] at hn ⊢
            omega
          · intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_Icc] at hn₁ hn₂
            omega
          · intro t ht
            simp only [Finset.mem_Icc] at ht ⊢
            exact ⟨q ^ α + t - m, ⟨by omega, by omega⟩, by omega⟩
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            set j := n + m - q ^ α
            have hj1 : 1 ≤ j := by omega
            have hjk : j < k := by omega
            have hnm_eq : n + m = q ^ α + j := by omega
            have hmod : n + m ≡ j [MOD q ^ α] := by
              rw [hnm_eq, Nat.ModEq, Nat.add_mod_left]
            have hq_dvd_pow : q ∣ q ^ α := dvd_pow_self q (by omega)
            have hexp : ∀ p : ℕ, p.Prime → p ∣ q →
                p ^ (j.factorization p + q.factorization p) ∣ q ^ α := by
              intro p hprime hpq
              have hfj_lt : j.factorization p < k := by
                have hpow_le : p ^ j.factorization p ≤ j :=
                  Nat.le_of_dvd (by omega) (Nat.ordProj_dvd j p)
                have h2_le : j.factorization p < p ^ j.factorization p :=
                  Nat.lt_pow_self hprime.one_lt
                omega
              have hfq : 1 ≤ q.factorization p := hprime.factorization_pos_of_dvd (NeZero.ne q) hpq
              have hle_exp : j.factorization p + q.factorization p ≤ α * q.factorization p := by
                nlinarith
              have hdvd1 : p ^ (α * q.factorization p) ∣ q ^ α := by
                rw [mul_comm α, pow_mul]
                exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd q p) α
              exact (Nat.pow_dvd_pow p hle_exp).trans hdvd1
            congr 1
            exact modifiedCharacter_eq_of_modEq χ₀ η (by omega) (by omega) hq_dvd_pow hexp hmod
        rw [hsplit_r, Finset.sum_union hdisj_r, hpart1, hpart2,
          hsplit_t, Finset.sum_union hdisj_t, add_comm]
      rw [Finset.sum_comm, Finset.sum_congr rfl hshift_eq, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hdouble_le
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      nlinarith
  have heq := minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum hk hχ₀_quad hη
  have hreal : (minModifiedPrimes χ₀ η k : ℝ) < (k : ℝ) / 2 := by linarith
  have hnat : 2 * minModifiedPrimes χ₀ η k < k := by
    exact_mod_cast (by linarith : (2 * (minModifiedPrimes χ₀ η k : ℝ)) < (k : ℝ))
  dsimp only [χ₀] at hnat
  omega

end PrincipalUpperBound

/-! ### Section 2.1.2: Non-principal character upper bound and combined upper bound -/

section NonPrincipalAndCombinedUpperBound

/-- **Section 2.1.2**: For a non-principal real character $\chi_q \ne 1$ modulo $q > 1$ and any
$\eta : \mathbb{N} \to \{+1, -1\}$, $\delta_q(\tilde{\chi}_q, k) \le \frac{1}{2} k$. -/
theorem delta_le_half_of_nonprincipal {q k : ℕ} [NeZero q] (hq : 1 < q) (hk : 1 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ_quad : χ.IsQuadratic)
    {η : ℕ → ℂ} (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) :
    minModifiedPrimes χ η k ≤ k / 2 := by
  have hf := isPmOneCompletelyMultiplicative_modifiedCharacter hχ_quad hη
  have hS_nonneg : 0 ≤ maxIntervalCharacterSum χ η k := by
    by_contra hlt0
    push Not at hlt0
    let ε : ℝ := -maxIntervalCharacterSum χ η k
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hblock_le : ∀ n : ℕ,
        ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re ≤ -ε := by
      intro n
      have hmem : ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re ≤
          maxIntervalCharacterSum χ η k := by
        refine le_csSup ?_ ⟨n, rfl⟩
        refine ⟨(k : ℝ), ?_⟩
        rintro _ ⟨r, rfl⟩
        dsimp only
        calc
          ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (r + m)).re
              ≤ ∑ _m ∈ Finset.Icc 1 k, (1 : ℝ) := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hm1 : 1 ≤ r + m := by have := (Finset.mem_Icc.mp hm).1; omega
                rcases hf.2 (r + m) hm1 with h | h <;> simp [h]
          _ = (k : ℝ) := by simp
      dsimp only [ε]; linarith
    let C₀ : ℝ := (k : ℝ) * ((q : ℝ) ^ 2 / (Nat.totient q : ℝ) + 3 * (k : ℝ))
    have hharm_bound : ∀ M : ℕ,
        ε * (∑ n ∈ Finset.range M, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ C₀ := by
      intro M
      have hre_idx : (∑ n ∈ Finset.range M, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) =
          ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_bij (fun (n : ℕ) (_ : n ∈ Finset.range M) ↦ n + 1)
          (fun n hn ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hn; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
            by have := Finset.mem_Icc.mp hm; omega⟩)
          (fun _ _ ↦ rfl)
      rw [hre_idx]
      have hlow : ∑ n ∈ Finset.Icc 1 M,
          (∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re) / (n : ℝ) ≤
          -(ε * ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) := by
        calc
          ∑ n ∈ Finset.Icc 1 M,
              (∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re) / (n : ℝ)
              ≤ ∑ n ∈ Finset.Icc 1 M, (-ε) / (n : ℝ) :=
                Finset.sum_le_sum fun n _ ↦
                  div_le_div_of_nonneg_right (hblock_le n) (Nat.cast_nonneg n)
          _ = -(ε * ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun n _ ↦ by ring
      have hswap : (∑ n ∈ Finset.Icc 1 M,
            (∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re) / (n : ℝ)) =
          ∑ m ∈ Finset.Icc 1 k,
            (∑ n ∈ Finset.Icc 1 M, modifiedCharacter χ η (n + m) / (n : ℂ)).re := by
        have h1 : ∀ n ∈ Finset.Icc 1 M,
            (∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re) / (n : ℝ) =
              ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m) / (n : ℂ)).re := by
          intro n _
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Complex.div_natCast_re]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ by rw [Complex.re_sum]
      have hterm_m : ∀ m ∈ Finset.Icc 1 k,
          ‖∑ n ∈ Finset.Icc 1 M, modifiedCharacter χ η (n + m) / (n : ℂ)‖ ≤
            (q : ℝ) ^ 2 / (Nat.totient q : ℝ) + 3 * (k : ℝ) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
        have hdiff_id : (∑ n ∈ Finset.Icc 1 M, modifiedCharacter χ η (n + m) / (n : ℂ)) =
            (∑ n ∈ Finset.Icc 1 M, modifiedCharacter χ η (n + m) / ((n + m : ℕ) : ℂ)) +
            ∑ n ∈ Finset.Icc 1 M,
              (m : ℂ) * modifiedCharacter χ η (n + m) / ((n : ℂ) * ((n + m : ℕ) : ℂ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hnm_ne : ((n + m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          symm
          rw [div_add_div _ _ hnm_ne (mul_ne_zero hn_ne hnm_ne)]
          have hnum : modifiedCharacter χ η (n + m) * ((n : ℂ) * ((n + m : ℕ) : ℂ)) +
              ((n + m : ℕ) : ℂ) * ((m : ℂ) * modifiedCharacter χ η (n + m)) =
              (modifiedCharacter χ η (n + m) * ((n + m : ℕ) : ℂ)) * ((n + m : ℕ) : ℂ) := by
            push_cast; ring
          have hden : ((n + m : ℕ) : ℂ) * ((n : ℂ) * ((n + m : ℕ) : ℂ)) =
              ((n : ℂ) * ((n + m : ℕ) : ℂ)) * ((n + m : ℕ) : ℂ) := by ring
          rw [hnum, hden, mul_div_mul_right _ _ hnm_ne, mul_div_mul_right _ _ hnm_ne]
        have htail_le : ‖∑ n ∈ Finset.Icc 1 M,
              (m : ℂ) * modifiedCharacter χ η (n + m) / ((n : ℂ) * ((n + m : ℕ) : ℂ))‖ ≤
            (k : ℝ) := by
          calc
            ‖∑ n ∈ Finset.Icc 1 M,
                  (m : ℂ) * modifiedCharacter χ η (n + m) / ((n : ℂ) * ((n + m : ℕ) : ℂ))‖
                ≤ ∑ n ∈ Finset.Icc 1 M,
                    ‖(m : ℂ) * modifiedCharacter χ η (n + m) / ((n : ℂ) * ((n + m : ℕ) : ℂ))‖ :=
                  norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.Icc 1 M,
                  (m : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
                  refine Finset.sum_le_sum fun n hn ↦ ?_
                  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
                  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
                    Complex.norm_natCast, hf.norm_apply (by omega), mul_one]
                  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
                  have hnm_ge : ((n + 1 : ℕ) : ℝ) ≤ ((n + m : ℕ) : ℝ) :=
                    Nat.cast_le.mpr (by omega : n + 1 ≤ n + m)
                  have hden_le : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * ((n + m : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_left hnm_ge hn_pos.le
                  calc
                    (m : ℝ) / ((n : ℝ) * ((n + m : ℕ) : ℝ))
                        ≤ (m : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
                          div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hden_le
                    _ = (m : ℝ) * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
                          push_cast; field_simp; ring
            _ ≤ (m : ℝ) := by
                  rw [← Finset.mul_sum]
                  have htel : ∑ n ∈ Finset.Icc 1 M, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
                    have htel_eq : ∀ r : ℕ,
                        (∑ n ∈ Finset.Icc 1 r, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))) =
                          1 - 1 / ((r + 1 : ℕ) : ℝ) := by
                      intro r
                      induction r with
                      | zero => simp
                      | succ r ihr =>
                        have hIcc_r : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
                          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                        have hnot_r : r + 1 ∉ Finset.Icc 1 r := by simp
                        rw [hIcc_r, Finset.sum_insert hnot_r, ihr]
                        push_cast; ring
                    rw [htel_eq]
                    have hpos_m1 : 0 ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
                    linarith
                  exact mul_le_of_le_one_right (Nat.cast_nonneg m) htel
            _ ≤ (k : ℝ) := Nat.cast_le.mpr hmk
        have hshift_sum : (∑ n ∈ Finset.Icc 1 M,
              modifiedCharacter χ η (n + m) / ((n + m : ℕ) : ℂ)) =
            ∑ t ∈ Finset.Icc (m + 1) (M + m), modifiedCharacter χ η t / (t : ℂ) := by
          refine Finset.sum_bij (fun (n : ℕ) (_ : n ∈ Finset.Icc 1 M) ↦ n + m)
            (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hn; omega,
              by have := Finset.mem_Icc.mp hn; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun t ht ↦ ⟨t - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp ht; omega,
              by have := Finset.mem_Icc.mp ht; omega⟩, by have := Finset.mem_Icc.mp ht; omega⟩)
            (fun _ _ ↦ rfl)
        have hmain_le : ‖∑ t ∈ Finset.Icc (m + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)‖ ≤
            (q : ℝ) ^ 2 / (Nat.totient q : ℝ) + 2 * (k : ℝ) := by
          have hdiff_id2 : (∑ t ∈ Finset.Icc (m + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)) =
              (∑ t ∈ Finset.Icc 1 M, modifiedCharacter χ η t / (t : ℂ)) +
              (∑ t ∈ Finset.Icc (M + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)) -
              ∑ t ∈ Finset.Icc 1 m, modifiedCharacter χ η t / (t : ℂ) := by
            have hu1 : Finset.Icc 1 (M + m) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (M + m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hd1 : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (M + m)) := by
              rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            have hu2 : Finset.Icc 1 (M + m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (M + m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hd2 : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (M + m)) := by
              rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
            have hsum_eq : (∑ t ∈ Finset.Icc 1 M, modifiedCharacter χ η t / (t : ℂ)) +
                (∑ t ∈ Finset.Icc (M + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)) =
                (∑ t ∈ Finset.Icc 1 m, modifiedCharacter χ η t / (t : ℂ)) +
                ∑ t ∈ Finset.Icc (m + 1) (M + m), modifiedCharacter χ η t / (t : ℂ) := by
              rw [← Finset.sum_union hd1, ← hu1, hu2, Finset.sum_union hd2]
            linear_combination -hsum_eq
          have hb1 : ‖∑ t ∈ Finset.Icc (M + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)‖ ≤
              (k : ℝ) := by
            calc
              ‖∑ t ∈ Finset.Icc (M + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)‖
                  ≤ ∑ t ∈ Finset.Icc (M + 1) (M + m), ‖modifiedCharacter χ η t / (t : ℂ)‖ :=
                    norm_sum_le _ _
              _ ≤ ∑ _t ∈ Finset.Icc (M + 1) (M + m), (1 : ℝ) := by
                    refine Finset.sum_le_sum fun t ht ↦ ?_
                    have ht1 : 1 ≤ t := by have := (Finset.mem_Icc.mp ht).1; omega
                    rw [norm_div, hf.norm_apply ht1, Complex.norm_natCast]
                    exact div_le_one_of_le₀ (by exact_mod_cast ht1) (Nat.cast_nonneg t)
              _ = (m : ℝ) := by simp
              _ ≤ (k : ℝ) := Nat.cast_le.mpr hmk
          have hb2 : ‖∑ t ∈ Finset.Icc 1 m, modifiedCharacter χ η t / (t : ℂ)‖ ≤ (k : ℝ) := by
            calc
              ‖∑ t ∈ Finset.Icc 1 m, modifiedCharacter χ η t / (t : ℂ)‖
                  ≤ ∑ t ∈ Finset.Icc 1 m, ‖modifiedCharacter χ η t / (t : ℂ)‖ := norm_sum_le _ _
              _ ≤ ∑ _t ∈ Finset.Icc 1 m, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun t ht ↦ ?_
                    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
                    rw [norm_div, hf.norm_apply ht1, Complex.norm_natCast]
                    exact div_le_one_of_le₀ (by exact_mod_cast ht1) (Nat.cast_nonneg t)
              _ = (m : ℝ) := by simp
              _ ≤ (k : ℝ) := Nat.cast_le.mpr hmk
          rw [hdiff_id2]
          calc
            ‖(∑ t ∈ Finset.Icc 1 M, modifiedCharacter χ η t / (t : ℂ)) +
                (∑ t ∈ Finset.Icc (M + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)) -
                ∑ t ∈ Finset.Icc 1 m, modifiedCharacter χ η t / (t : ℂ)‖
                ≤ ‖(∑ t ∈ Finset.Icc 1 M, modifiedCharacter χ η t / (t : ℂ)) +
                    ∑ t ∈ Finset.Icc (M + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)‖ +
                  ‖∑ t ∈ Finset.Icc 1 m, modifiedCharacter χ η t / (t : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖∑ t ∈ Finset.Icc 1 M, modifiedCharacter χ η t / (t : ℂ)‖ +
                  ‖∑ t ∈ Finset.Icc (M + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)‖ +
                  ‖∑ t ∈ Finset.Icc 1 m, modifiedCharacter χ η t / (t : ℂ)‖ := by
                linarith [norm_add_le
                  (∑ t ∈ Finset.Icc 1 M, modifiedCharacter χ η t / (t : ℂ))
                  (∑ t ∈ Finset.Icc (M + 1) (M + m), modifiedCharacter χ η t / (t : ℂ))]
            _ ≤ (q : ℝ) ^ 2 / (Nat.totient q : ℝ) + (k : ℝ) + (k : ℝ) := by
                linarith [norm_sum_modifiedCharacter_div_le hq hχ hχ_quad hη M]
            _ = (q : ℝ) ^ 2 / (Nat.totient q : ℝ) + 2 * (k : ℝ) := by ring
        rw [hdiff_id, hshift_sum]
        calc
          ‖(∑ t ∈ Finset.Icc (m + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)) +
              ∑ n ∈ Finset.Icc 1 M,
                (m : ℂ) * modifiedCharacter χ η (n + m) / ((n : ℂ) * ((n + m : ℕ) : ℂ))‖
              ≤ ‖∑ t ∈ Finset.Icc (m + 1) (M + m), modifiedCharacter χ η t / (t : ℂ)‖ +
                ‖∑ n ∈ Finset.Icc 1 M,
                  (m : ℂ) * modifiedCharacter χ η (n + m) / ((n : ℂ) * ((n + m : ℕ) : ℂ))‖ :=
                norm_add_le _ _
          _ ≤ ((q : ℝ) ^ 2 / (Nat.totient q : ℝ) + 2 * (k : ℝ)) + (k : ℝ) :=
                add_le_add hmain_le htail_le
          _ = (q : ℝ) ^ 2 / (Nat.totient q : ℝ) + 3 * (k : ℝ) := by ring
      have habs_swap : |∑ n ∈ Finset.Icc 1 M,
            (∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re) / (n : ℝ)| ≤ C₀ := by
        rw [hswap]
        calc
          |∑ m ∈ Finset.Icc 1 k,
                (∑ n ∈ Finset.Icc 1 M, modifiedCharacter χ η (n + m) / (n : ℂ)).re|
              ≤ ∑ m ∈ Finset.Icc 1 k,
                  |(∑ n ∈ Finset.Icc 1 M, modifiedCharacter χ η (n + m) / (n : ℂ)).re| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 k, ((q : ℝ) ^ 2 / (Nat.totient q : ℝ) + 3 * (k : ℝ)) :=
                Finset.sum_le_sum fun m hm ↦
                  (Complex.abs_re_le_norm _).trans (hterm_m m hm)
          _ = C₀ := by simp [C₀]; ring
      have hneg_le := (abs_le.mp habs_swap).1
      linarith
    have hlim_harm : Tendsto
        (fun M : ℕ ↦ ε * (∑ n ∈ Finset.range M, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)))
        atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        Tendsto.const_mul_atTop hε_pos Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hev_gt := (tendsto_atTop.mp hlim_harm) (C₀ + 1)
    rw [Filter.eventually_atTop] at hev_gt
    obtain ⟨M₀, hM₀⟩ := hev_gt
    linarith [hM₀ M₀ le_rfl, hharm_bound M₀]
  have heq := minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum hk hχ_quad hη
  have hreal : (minModifiedPrimes χ η k : ℝ) ≤ (k : ℝ) / 2 := by linarith
  have hnat : 2 * minModifiedPrimes χ η k ≤ k := by
    exact_mod_cast (by linarith : (2 * (minModifiedPrimes χ η k : ℝ)) ≤ (k : ℝ))
  omega

/-- **Section 2.1**: For every modulus $q \ge 1$ and every modified real character
$\tilde{\chi}_q$ modulo $q$, $\delta_q(\tilde{\chi}_q, k) \le \frac{1}{2} k$. -/
theorem minModifiedPrimes_le_half {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ_quad : χ.IsQuadratic)
    {η : ℕ → ℂ} (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) :
    minModifiedPrimes χ η k ≤ k / 2 := by
  by_cases hχ1 : χ = 1
  · subst hχ1
    exact delta_le_half_of_principal hk hη
  · have hq_gt1 : 1 < q := by
      rcases eq_or_ne q 1 with rfl | hne
      · exfalso
        apply hχ1
        ext a
        have ha1 : a = 1 := Subsingleton.elim a 1
        subst ha1
        simp
      · exact Nat.lt_of_le_of_ne (NeZero.pos q) hne.symm
    exact delta_le_half_of_nonprincipal hq_gt1 hk hχ1 hχ_quad hη

/-- **Section 2.1 (`main.tex` line 290)**: $\delta(k) \le \frac{1}{2} k$ for all $k \ge 1$. -/
theorem maxModifiedPrimes_le_half {k : ℕ} (hk : 1 ≤ k) :
    maxModifiedPrimes k ≤ k / 2 :=
  maxModifiedPrimes_le hk fun _ _ _ _ hχ hη ↦ minModifiedPrimes_le_half hk hχ hη

end NonPrincipalAndCombinedUpperBound

end Papers.arxiv_2404_04981
