module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On CLT and non-CLT
   groups", arXiv:2403.05774, https://arxiv.org/abs/2403.05774, DOI:
   https://doi.org/10.1007/s10231-024-01450-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Papers.arxiv_2403_05774.Defs

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.GroupTheory.Sylow
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Prime-Power Proper-Subgroup Lower Bounds and Equality Characterization

This module formalizes the prime-power proper-subgroup lower bound on $D(G)$ and
$d_{\mathrm{CLT}}(G)$ and the equality characterization via proper subgroups of prime-power order
from Section 1 of Marius Tărnăuceanu, *On CLT and non-CLT groups* (`arXiv:2403.05774`), proved
unconditionally under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2403_05774`:
* `sum_factorization_add_two_le_subgroupOrderCount`,
  `sum_factorization_add_two_div_le_cltDegree`, `sum_add_two_div_prod_le_cltDegree`:
  lower bounds on `subgroupOrderCount` and `cltDegree` in terms of the prime factorization of
  $|G|$ when $|\pi(G)| \ge 2$.
* `forall_nontrivial_proper_isPrimePow_iff_lt_top`,
  `forall_nontrivial_proper_isPrimePow_iff_primeFactors_le_one`,
  `subgroupOrderCount_eq_sum_factorization_add_two_iff`,
  `cltDegree_eq_sum_factorization_add_two_div_iff`, `cltDegree_eq_sum_add_two_div_prod_iff`:
  equality characterization in terms of proper subgroups having prime-power order.

## Source correspondence

* `main.tex` (`arXiv:2403.05774`, Section 1, lines 82--86; note
  `main.tex` has no `\label` anchors):
  * Lower bound on $d_{\mathrm{CLT}}(G)$: `sum_factorization_add_two_le_subgroupOrderCount`,
    `sum_factorization_add_two_div_le_cltDegree`, `sum_add_two_div_prod_le_cltDegree`.
  * Equality characterization: `forall_nontrivial_proper_isPrimePow_iff_lt_top`,
    `forall_nontrivial_proper_isPrimePow_iff_primeFactors_le_one`,
    `subgroupOrderCount_eq_sum_factorization_add_two_iff`,
    `cltDegree_eq_sum_factorization_add_two_div_iff`, `cltDegree_eq_sum_add_two_div_prod_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05774

/-! ### 1. Prime-Power Lower Bounds on `subgroupOrderCount` and `cltDegree` -/

section LowerBound

private lemma card_filter_isPrimePow_divisors {m : ℕ} (hm : m ≠ 0) :
    (m.divisors.filter IsPrimePow).card = ∑ p ∈ m.primeFactors, m.factorization p := by
  classical
  let ι := Σ p : m.primeFactors, Fin (m.factorization p)
  let f : ι → ℕ := fun x ↦ (x.1 : ℕ) ^ (x.2.val + 1)
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨k₁, hk₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨k₂, hk₂⟩⟩ h
    have hp₁' : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
    have hp₂' : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
    have hpf : (p₁ ^ (k₁ + 1)).primeFactors = (p₂ ^ (k₂ + 1)).primeFactors :=
      congrArg Nat.primeFactors h
    rw [Nat.primeFactors_pow p₁ (Nat.succ_ne_zero k₁),
      Nat.primeFactors_pow p₂ (Nat.succ_ne_zero k₂),
      hp₁'.primeFactors, hp₂'.primeFactors, Finset.singleton_inj] at hpf
    subst hpf
    have hk : k₁ + 1 = k₂ + 1 := Nat.pow_right_injective hp₁'.one_lt h
    exact Sigma.ext (Subtype.ext rfl) (heq_of_eq (Fin.ext (Nat.succ.inj hk)))
  have hrange : Set.range f = (m.divisors.filter IsPrimePow : Set ℕ) := by
    ext d
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨p, hp⟩, ⟨k, hk⟩⟩, rfl⟩
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      refine ⟨⟨?_, hm⟩, ⟨p, k + 1, hp'.prime, Nat.succ_pos k, rfl⟩⟩
      exact (pow_dvd_pow p (Nat.succ_le_of_lt hk)).trans (Nat.ordProj_dvd m p)
    · rintro ⟨⟨hd_dvd, _⟩, hd_pp⟩
      obtain ⟨p, k, hp', hk_pos, rfl⟩ := (isPrimePow_nat_iff d).mp hd_pp
      have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp', (dvd_pow_self p hk_pos.ne').trans hd_dvd, hm⟩
      have hk_le : k ≤ m.factorization p := (hp'.pow_dvd_iff_le_factorization hm).mp hd_dvd
      refine ⟨⟨⟨p, hp_mem⟩, ⟨k - 1, (Nat.sub_lt hk_pos Nat.one_pos).trans_le hk_le⟩⟩, ?_⟩
      simp [f, Nat.sub_add_cancel hk_pos]
  have hf_card : Fintype.card ι = (m.divisors.filter IsPrimePow).card := by
    rw [← Fintype.card_of_subtype (m.divisors.filter IsPrimePow) fun _ ↦ Iff.rfl]
    refine Fintype.card_of_bijective (f := fun x ↦ ⟨f x, ?_⟩)
      ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨d, hd⟩ ↦ ?_⟩
    · rw [← Finset.mem_coe, ← hrange]
      exact ⟨x, rfl⟩
    · have hd' : d ∈ Set.range f := hrange ▸ hd
      obtain ⟨x, hx⟩ := hd'
      exact ⟨x, Subtype.ext hx⟩
  rw [← hf_card]
  simp only [ι, Fintype.card_sigma, Fintype.card_fin]
  exact Finset.sum_coe_sort m.primeFactors (fun p ↦ m.factorization p)

private lemma insert_card_isPrimePow_subset_realized (G : Type*) [Group G] [Finite G]
    [DecidablePred fun d : ℕ ↦ ∃ H : Subgroup G, Nat.card H = d]
    (hpf : 2 ≤ (Nat.card G).primeFactors.card) :
    insert 1 (insert (Nat.card G) ((Nat.card G).divisors.filter IsPrimePow)) ⊆
        ((Nat.card G).divisors.filter fun d ↦ ∃ H : Subgroup G, Nat.card H = d) ∧
      1 ∉ insert (Nat.card G) ((Nat.card G).divisors.filter IsPrimePow) ∧
      Nat.card G ∉ (Nat.card G).divisors.filter IsPrimePow := by
  have hne0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hnot_pp_G : ¬ IsPrimePow (Nat.card G) := by
    intro hpp
    obtain ⟨p, k, hp, hk, hcard⟩ := (isPrimePow_nat_iff (Nat.card G)).mp hpp
    have hcard_pf : (Nat.card G).primeFactors.card = 1 := by
      rw [← hcard, Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.card_singleton]
    omega
  have hne_one_G : 1 ≠ Nat.card G := by
    intro h1
    rw [← h1, Nat.primeFactors_one, Finset.card_empty] at hpf
    omega
  have hsub : insert 1 (insert (Nat.card G) ((Nat.card G).divisors.filter IsPrimePow)) ⊆
      (Nat.card G).divisors.filter fun d ↦ ∃ H : Subgroup G, Nat.card H = d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hne0, ⟨⊥, Subgroup.card_bot⟩⟩
    · rcases Finset.mem_insert.mp hd' with rfl | hd''
      · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hne0⟩, ⟨⊤, Subgroup.card_top⟩⟩
      · obtain ⟨hd_div, hd_pp⟩ := Finset.mem_filter.mp hd''
        obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff d).mp hd_pp
        have : Fact p.Prime := ⟨hp⟩
        exact Finset.mem_filter.mpr
          ⟨hd_div, Sylow.exists_subgroup_card_pow_prime p (Nat.dvd_of_mem_divisors hd_div)⟩
  have h1_not : 1 ∉ insert (Nat.card G) ((Nat.card G).divisors.filter IsPrimePow) := by
    rw [Finset.mem_insert]
    rintro (h1 | h1)
    · exact hne_one_G h1
    · exact not_isPrimePow_one (Finset.mem_filter.mp h1).2
  exact ⟨hsub, h1_not, fun h ↦ hnot_pp_G (Finset.mem_filter.mp h).2⟩

/-- Lower bound on `subgroupOrderCount`: if `|G|` has at least two distinct prime factors,
then $D(G) \ge \sum_{p \in \pi(G)} v_p(|G|) + 2$. -/
theorem sum_factorization_add_two_le_subgroupOrderCount (G : Type*) [Group G] [Finite G]
    (hpf : 2 ≤ (Nat.card G).primeFactors.card) :
    (∑ p ∈ (Nat.card G).primeFactors, (Nat.card G).factorization p) + 2 ≤
      subgroupOrderCount G := by
  classical
  have h := insert_card_isPrimePow_subset_realized G hpf
  rw [subgroupOrderCount_eq_card_filter, ← card_filter_isPrimePow_divisors Nat.card_pos.ne']
  have hle := Finset.card_le_card h.1
  rwa [Finset.card_insert_of_notMem h.2.1, Finset.card_insert_of_notMem h.2.2] at hle

/-- Canonical lower bound on `cltDegree`: if `|G|` has at least two distinct prime factors, then
$$d_{\mathrm{CLT}}(G) \ge
  \frac{\sum_{p \in \pi(G)} v_p(|G|) + 2}{\prod_{p \in \pi(G)} (v_p(|G|) + 1)}.$$ -/
theorem sum_factorization_add_two_div_le_cltDegree (G : Type*) [Group G] [Finite G]
    (hpf : 2 ≤ (Nat.card G).primeFactors.card) :
    ((∑ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p : ℝ)) + 2) /
        (∏ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p + 1 : ℝ)) ≤
      cltDegree G := by
  rw [cltDegree_def, Nat.card_divisors Nat.card_pos.ne']
  have hnum : (∑ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p : ℝ)) + 2 ≤
      (subgroupOrderCount G : ℝ) := by
    exact_mod_cast sum_factorization_add_two_le_subgroupOrderCount G hpf
  have hden_eq : (∏ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p + 1 : ℝ)) =
      ((∏ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p + 1) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hden_eq]
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)

private lemma primeFactors_and_factorization_of_prod_prime_pow {m k : ℕ} (p n : Fin k → ℕ)
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (hn : ∀ i, 1 ≤ n i)
    (hm : m = ∏ i, p i ^ n i) :
    m.primeFactors = Finset.univ.image p ∧ ∀ i, m.factorization (p i) = n i := by
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin k)), p i ^ n i ≠ 0 :=
    fun i _ ↦ pow_ne_zero (n i) (hp i).ne_zero
  have hm_ne : m ≠ 0 := by
    rw [hm]
    exact Finset.prod_ne_zero_iff.mpr hne
  have hpf : m.primeFactors = Finset.univ.image p := by
    ext q
    simp only [Nat.mem_primeFactors, hm_ne, ne_eq, not_false_eq_true, and_true, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hq, hdvd⟩
      rw [hm] at hdvd
      have hex : ∀ s : Finset (Fin k), q ∣ ∏ i ∈ s, p i ^ n i → ∃ i ∈ s, q ∣ p i ^ n i := by
        intro s
        refine Finset.induction_on s (fun h ↦ absurd (Nat.dvd_one.mp h) hq.ne_one) ?_
        intro a s ha ih hprod
        rw [Finset.prod_insert ha] at hprod
        rcases hq.dvd_mul.mp hprod with ha_dvd | hs_dvd
        · exact ⟨a, Finset.mem_insert_self a s, ha_dvd⟩
        · obtain ⟨i, hi, hi_dvd⟩ := ih hs_dvd
          exact ⟨i, Finset.mem_insert_of_mem hi, hi_dvd⟩
      obtain ⟨i, _, hi_dvd⟩ := hex Finset.univ hdvd
      exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hq (hp i)).mp (hq.dvd_of_dvd_pow hi_dvd)).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨hp i, ?_⟩
      rw [hm]
      exact (dvd_pow_self (p i) (by have := hn i; omega)).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hfac : ∀ i, m.factorization (p i) = n i := by
    intro i
    rw [hm, Nat.factorization_prod_apply hne]
    rw [Finset.sum_eq_single i]
    · simp [(hp i).factorization_pow]
    · intro j _ hji
      rw [(hp j).factorization_pow, Finsupp.single_apply, ite_eq_right_iff]
      intro h
      exact (hji (hp_inj h)).elim
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  exact ⟨hpf, hfac⟩

/-- Indexed lower bound on `cltDegree`: if `|G| = ∏ i : Fin k, p i ^ n i` for `k ≥ 2`
distinct primes `p i` with positive exponents `n i ≥ 1`, then
$$d_{\mathrm{CLT}}(G) \ge \frac{\sum_{i} n_i + 2}{\prod_{i} (n_i + 1)}.$$ -/
theorem sum_add_two_div_prod_le_cltDegree (G : Type*) [Group G] [Finite G] {k : ℕ}
    (hk : 2 ≤ k) (p n : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hn : ∀ i, 1 ≤ n i) (hcard : Nat.card G = ∏ i, p i ^ n i) :
    ((∑ i : Fin k, (n i : ℝ)) + 2) / (∏ i : Fin k, ((n i : ℝ) + 1)) ≤ cltDegree G := by
  obtain ⟨hpf_eq, hfac⟩ := primeFactors_and_factorization_of_prod_prime_pow p n hp hp_inj hn hcard
  have hpf : 2 ≤ (Nat.card G).primeFactors.card := by
    rw [hpf_eq, Finset.card_image_of_injective Finset.univ hp_inj, Finset.card_univ,
      Fintype.card_fin]
    exact hk
  have hsum : ∑ q ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization q : ℝ) =
      ∑ i : Fin k, (n i : ℝ) := by
    rw [hpf_eq, Finset.sum_image (fun i _ j _ h ↦ hp_inj h)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hfac i]
  have hprod : ∏ q ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization q + 1 : ℝ) =
      ∏ i : Fin k, ((n i : ℝ) + 1) := by
    rw [hpf_eq, Finset.prod_image (fun i _ j _ h ↦ hp_inj h)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hfac i]
  simpa only [hsum, hprod] using sum_factorization_add_two_div_le_cltDegree G hpf

end LowerBound

/-! ### 2. Equality Characterization via Proper Subgroups of Prime-Power Order -/

section EqualityCharacterization

/-- Equivalence between prime-power order on nontrivial proper subgroups and trivial-or-prime-power
order on proper subgroups. -/
theorem forall_nontrivial_proper_isPrimePow_iff_lt_top (G : Type*) [Group G] :
    (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H)) ↔
      (∀ H : Subgroup G, H < ⊤ → H = ⊥ ∨ IsPrimePow (Nat.card H)) := by
  constructor
  · intro h H hH
    by_cases hbot : H = ⊥
    · exact Or.inl hbot
    · exact Or.inr (h H hbot hH.ne)
  · intro h H hbot htop
    exact (h H (lt_top_iff_ne_top.mpr htop)).resolve_left hbot

/-- Equivalence between prime-power order on nontrivial proper subgroups and having at most one
prime factor on every proper subgroup for finite groups. -/
theorem forall_nontrivial_proper_isPrimePow_iff_primeFactors_le_one (G : Type*) [Group G]
    [Finite G] :
    (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H)) ↔
      (∀ H : Subgroup G, H < ⊤ → (Nat.card H).primeFactors.card ≤ 1) := by
  rw [forall_nontrivial_proper_isPrimePow_iff_lt_top]
  refine forall_congr' fun H ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (rfl | hpp)
    · simp
    · obtain ⟨p, k, hp, hk, hcard⟩ := (isPrimePow_nat_iff (Nat.card H)).mp hpp
      rw [← hcard, Nat.primeFactors_pow p hk.ne', hp.primeFactors, Finset.card_singleton]
  · intro hcard
    by_cases hbot : H = ⊥
    · exact Or.inl hbot
    · right
      have h1 : 1 < Nat.card H := (Subgroup.one_lt_card_iff_ne_bot H).mpr hbot
      have hpf_ne : (Nat.card H).primeFactors ≠ ∅ := by
        intro he
        have hc := (Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := H)).ne').symm
        rw [he, Finset.prod_empty] at hc
        omega
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hpf_ne
      have hpf_eq : (Nat.card H).primeFactors = {p} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hp, fun q hq ↦ by
          by_contra hne
          have h2 : 2 ≤ (Nat.card H).primeFactors.card :=
            Finset.one_lt_card.mpr ⟨q, hq, p, hp, hne⟩
          omega⟩
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hcard_eq : Nat.card H = p ^ (Nat.card H).factorization p := by
        have hc := Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := H)).ne'
        rwa [hpf_eq, Finset.prod_singleton] at hc
      have hk_pos : 0 < (Nat.card H).factorization p :=
        Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, pow_zero] at hcard_eq; omega
      exact (isPrimePow_nat_iff (Nat.card H)).mpr ⟨p, (Nat.card H).factorization p, hp', hk_pos,
        hcard_eq.symm⟩

/-- Equality in the subgroup-order lower bound holds if and only if every nontrivial proper
subgroup of `G` has prime-power order. -/
theorem subgroupOrderCount_eq_sum_factorization_add_two_iff (G : Type*) [Group G] [Finite G]
    (hpf : 2 ≤ (Nat.card G).primeFactors.card) :
    subgroupOrderCount G = (∑ p ∈ (Nat.card G).primeFactors, (Nat.card G).factorization p) + 2 ↔
      ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H) := by
  classical
  have h := insert_card_isPrimePow_subset_realized G hpf
  set PP := (Nat.card G).divisors.filter IsPrimePow
  set R := (Nat.card G).divisors.filter fun d ↦ ∃ H : Subgroup G, Nat.card H = d
  rw [subgroupOrderCount_eq_card_filter, ← card_filter_isPrimePow_divisors Nat.card_pos.ne']
  have hcard_ins : (insert 1 (insert (Nat.card G) PP)).card = PP.card + 2 := by
    rw [Finset.card_insert_of_notMem h.2.1, Finset.card_insert_of_notMem h.2.2]
  constructor
  · intro heq H hbot htop
    have hR_eq : insert 1 (insert (Nat.card G) PP) = R :=
      Finset.eq_of_subset_of_card_le h.1 (by rw [hcard_ins, heq])
    have hmem : Nat.card H ∈ R := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Subgroup.card_subgroup_dvd_card H, Nat.card_pos.ne'⟩, ⟨H, rfl⟩⟩
    rw [← hR_eq, Finset.mem_insert, Finset.mem_insert] at hmem
    rcases hmem with h1 | hG | hpp
    · exact absurd (Subgroup.card_eq_one.mp h1) hbot
    · exact absurd (Subgroup.eq_top_of_card_eq H hG) htop
    · exact (Finset.mem_filter.mp hpp).2
  · intro hprop
    have hR_sub : R ⊆ insert 1 (insert (Nat.card G) PP) := by
      intro d hd
      obtain ⟨hd_div, H, rfl⟩ := Finset.mem_filter.mp hd
      by_cases hbot : H = ⊥
      · simp [hbot]
      · by_cases htop : H = ⊤
        · simp [htop]
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hd_div, hprop H hbot htop⟩))
    change R.card = PP.card + 2
    rw [Finset.Subset.antisymm hR_sub h.1, hcard_ins]

/-- Equality in the canonical CLT-degree lower bound holds if and only if every nontrivial
proper subgroup of `G` has prime-power order. -/
theorem cltDegree_eq_sum_factorization_add_two_div_iff (G : Type*) [Group G] [Finite G]
    (hpf : 2 ≤ (Nat.card G).primeFactors.card) :
    cltDegree G =
        ((∑ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p : ℝ)) + 2) /
          (∏ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p + 1 : ℝ)) ↔
      ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H) := by
  rw [cltDegree_def, Nat.card_divisors Nat.card_pos.ne']
  have hden_pos : (0 : ℝ) <
      ((∏ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p + 1) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p _ ↦ Nat.succ_pos _
  have hden_eq : (∏ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p + 1 : ℝ)) =
      ((∏ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p + 1) : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hden_eq, div_left_inj₀ hden_pos.ne']
  have hnum_eq : ((subgroupOrderCount G : ℝ) =
      (∑ p ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization p : ℝ)) + 2) ↔
      subgroupOrderCount G =
        (∑ p ∈ (Nat.card G).primeFactors, (Nat.card G).factorization p) + 2 := by
    norm_cast
  rw [hnum_eq, subgroupOrderCount_eq_sum_factorization_add_two_iff G hpf]

/-- Equality in the indexed CLT-degree lower bound holds if and only if every nontrivial proper
subgroup of `G` has prime-power order. -/
theorem cltDegree_eq_sum_add_two_div_prod_iff (G : Type*) [Group G] [Finite G] {k : ℕ}
    (hk : 2 ≤ k) (p n : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    (hn : ∀ i, 1 ≤ n i) (hcard : Nat.card G = ∏ i, p i ^ n i) :
    cltDegree G = ((∑ i : Fin k, (n i : ℝ)) + 2) / (∏ i : Fin k, ((n i : ℝ) + 1)) ↔
      ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsPrimePow (Nat.card H) := by
  obtain ⟨hpf_eq, hfac⟩ := primeFactors_and_factorization_of_prod_prime_pow p n hp hp_inj hn hcard
  have hpf : 2 ≤ (Nat.card G).primeFactors.card := by
    rw [hpf_eq, Finset.card_image_of_injective Finset.univ hp_inj, Finset.card_univ,
      Fintype.card_fin]
    exact hk
  have hsum : ∑ q ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization q : ℝ) =
      ∑ i : Fin k, (n i : ℝ) := by
    rw [hpf_eq, Finset.sum_image (fun i _ j _ h ↦ hp_inj h)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hfac i]
  have hprod : ∏ q ∈ (Nat.card G).primeFactors, ((Nat.card G).factorization q + 1 : ℝ) =
      ∏ i : Fin k, ((n i : ℝ) + 1) := by
    rw [hpf_eq, Finset.prod_image (fun i _ j _ h ↦ hp_inj h)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hfac i]
  simpa only [hsum, hprod] using cltDegree_eq_sum_factorization_add_two_div_iff G hpf

end EqualityCharacterization

end Papers.arxiv_2403_05774

end
