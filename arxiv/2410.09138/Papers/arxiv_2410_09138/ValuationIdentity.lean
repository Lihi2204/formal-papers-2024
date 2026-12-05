module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of an Erd\H{o}s'
   problem on least common multiples", arXiv:2410.09138 (v1), https://arxiv.org/abs/2410.09138.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2410_09138.IntroExamples

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime-Power Factorizations and the Consecutive LCM Valuation Identity

This module defines the prime-power product
$m = \prod_{p \le \sqrt{k}} p^{\lfloor \log_p(k) \rfloor}$ alongside
$M = \mathrm{lcm}\{1, 2, \dots, k\} = \mathrm{Nat.lcmUpto}\ k$, establishes the exact
$p$-adic valuation expansion of $\prod_{i=0}^{L-1} (a + i) / \mathrm{lcm}\{a, \dots, a + L - 1\}$,
and proves Claim 4 as well as the sieve-regime valuation
inequalities for Subsection 2.1 of Stijn Cambie, *"Resolution of an Erd\H{o}s' problem on least
common multiples"*, `arXiv:2410.09138v1`.

## Main declarations

- `Papers.arxiv_2410_09138.smallPrimePowProd`:
  $m = \prod_{p \le \sqrt{k}} p^{\lfloor \log_p(k) \rfloor}$.
- `Papers.arxiv_2410_09138.lcmUpto_eq_smallPrimePowProd_mul`: decomposition
  $M = m \cdot \prod_{\sqrt{k} < p \le k} p$ (`main.tex`, line 167).
- `Papers.arxiv_2410_09138.factorization_prod_sub_consecLcm`: exact $p$-adic valuation formula for
  $\prod_{i=0}^{L-1} (a + i) / \mathrm{lcm}\{a, \dots, a + L - 1\}$.
- `Papers.arxiv_2410_09138.prod_consecLcm_identity`: Claim 4.
- `Papers.arxiv_2410_09138.prod_consecLcm_sieve_ineq`: $p$-adic valuation product bound for
  Subsection 2.1 (`\label{subsec:reduction_to_sieveQ}`, lines 265–272).

## Source correspondence

- `main.tex` (Section 2, line 167):
  `smallPrimePowProd`, `smallPrimePowProd_pos`, `smallPrimePowProd_dvd_lcmUpto`,
  `lcmUpto_eq_smallPrimePowProd_mul`.
- `main.tex` (`\label{clm:ineq_ofratios}`, lines 215–236):
  `prod_consecLcm_identity`.
- `main.tex` (`\label{subsec:reduction_to_sieveQ}`, lines 265–272):
  `prod_consecLcm_sieve_ineq`.

## Formalization Notes

None in Claim 4.
-/

@[expose] public section

namespace Papers.arxiv_2410_09138

open Finset

private lemma finsupp_sum_apply {α : Type*} (s : Finset α) (g : α → ℕ →₀ ℕ) (p : ℕ) :
    (∑ x ∈ s, g x) p = ∑ x ∈ s, g x p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-! ### Prime-Power Decomposition of $M$ and $m$ -/

/-- Product $m = \prod_{p \le \sqrt{k}} p^{\lfloor \log_p(k) \rfloor}$ of maximal prime powers
bounded by $k$ for primes $p \le \sqrt{k}$ (`main.tex`, line 167). -/
def smallPrimePowProd (k : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE k.sqrt, p ^ p.log k

/-- `smallPrimePowProd k` is positive for every $k$. -/
theorem smallPrimePowProd_pos (k : ℕ) : 0 < smallPrimePowProd k :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos _

/-- `smallPrimePowProd k` divides `Nat.lcmUpto k`. -/
theorem smallPrimePowProd_dvd_lcmUpto (k : ℕ) :
    smallPrimePowProd k ∣ Nat.lcmUpto k := by
  rw [smallPrimePowProd, Nat.lcmUpto_eq_prod_pow_log]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ ?_
  rw [Nat.mem_primesLE] at hp ⊢
  exact ⟨hp.1.trans (Nat.sqrt_le_self k), hp.2⟩

/-- Factorization of `smallPrimePowProd k` at any prime $p$. -/
theorem factorization_smallPrimePowProd {k p : ℕ} (hp : p.Prime) :
    (smallPrimePowProd k).factorization p = if p ≤ k.sqrt then p.log k else 0 := by
  rw [smallPrimePowProd, Nat.factorization_prod fun q hq ↦
    pow_ne_zero _ (Nat.prime_of_mem_primesLE hq).ne_zero, finsupp_sum_apply]
  split_ifs with hle
  · have hmem : p ∈ Nat.primesLE k.sqrt := Nat.mem_primesLE.mpr ⟨hle, hp⟩
    rw [Finset.sum_eq_single p]
    · simp [hp.factorization]
    · intro q hq hqp
      have hq_prime : q.Prime := Nat.prime_of_mem_primesLE hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_prime.factorization,
        Finsupp.single_eq_of_ne hqp.symm, mul_zero]
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primesLE hq
    have hq_le : q ≤ k.sqrt := (Nat.mem_primesLE.mp hq).1
    have hqp : q ≠ p := fun h ↦ hle (h ▸ hq_le)
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq_prime.factorization,
      Finsupp.single_eq_of_ne hqp.symm, mul_zero]

/-- Decomposition $M = m \cdot \prod_{\sqrt{k} < p \le k} p$ (`main.tex`, line 167). -/
theorem lcmUpto_eq_smallPrimePowProd_mul (k : ℕ) :
    Nat.lcmUpto k =
      smallPrimePowProd k * ∏ p ∈ (Finset.Ioc k.sqrt k).filter Nat.Prime, p := by
  rw [smallPrimePowProd, Nat.lcmUpto_eq_prod_pow_log]
  have hpart : Nat.primesLE k =
      Nat.primesLE k.sqrt ∪ (Finset.Ioc k.sqrt k).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpk, hp⟩
      by_cases hpsq : p ≤ k.sqrt
      · exact Or.inl ⟨hpsq, hp⟩
      · exact Or.inr ⟨⟨by omega, hpk⟩, hp⟩
    · rintro (⟨hpsq, hp⟩ | ⟨⟨_, hpk⟩, hp⟩)
      · exact ⟨hpsq.trans (Nat.sqrt_le_self k), hp⟩
      · exact ⟨hpk, hp⟩
  have hdisj : Disjoint (Nat.primesLE k.sqrt) ((Finset.Ioc k.sqrt k).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Nat.mem_primesLE] at hp1
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp2
    omega
  rw [hpart, Finset.prod_union hdisj]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hlog : p.log k = 1 := by
    rw [Nat.log_eq_iff (Or.inr ⟨hp.2.one_lt, by omega⟩)]
    refine ⟨by simpa using hp.1.2, ?_⟩
    rw [pow_two]
    exact Nat.sqrt_lt.mp hp.1.1
  rw [hlog, pow_one]

/-- Lower bound $\mathrm{lcmUpto}(\lfloor \sqrt{k} \rfloor) \le m(k)$. -/
theorem lcmUpto_sqrt_le_smallPrimePowProd (k : ℕ) :
    Nat.lcmUpto k.sqrt ≤ smallPrimePowProd k := by
  rw [Nat.lcmUpto_eq_prod_pow_log, smallPrimePowProd]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
  exact Nat.pow_le_pow_right hp_prime.pos (Nat.log_mono_right (Nat.sqrt_le_self k))

/-! ### Exact $p$-Adic Valuation Expansion of Consecutive Products vs. LCM -/

/-- `consecLcm a L` divides $\prod_{i < L} (a + i)$. -/
theorem consecLcm_dvd_prod (a L : ℕ) :
    consecLcm a L ∣ ∏ i ∈ Finset.range L, (a + i) := by
  rw [consecLcm_dvd_iff]
  intro z hz
  rw [Finset.mem_Ico] at hz
  have hmem : z - a ∈ Finset.range L := Finset.mem_range.mpr (by omega)
  have heq : a + (z - a) = z := by omega
  rw [← heq]
  exact Finset.dvd_prod_of_mem _ hmem

private lemma factorization_le_of_pos {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    n.factorization p ≤ n := by
  have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn hdvd
  exact (Nat.lt_pow_self hp.one_lt).le.trans hle

private lemma factorization_eq_sum_Icc {n p B : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hB : n.factorization p ≤ B) :
    n.factorization p = ∑ s ∈ Finset.Icc 1 B, if p ^ s ∣ n then 1 else 0 := by
  have hsub : (Finset.Icc 1 B).filter (fun s ↦ p ^ s ∣ n) = Finset.Icc 1 (n.factorization p) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hs1, _⟩, hdvd⟩
      exact ⟨hs1, (hp.pow_dvd_iff_le_factorization hn).mp hdvd⟩
    · rintro ⟨hs1, hs2⟩
      exact ⟨⟨hs1, hs2.trans hB⟩, (hp.pow_dvd_iff_le_factorization hn).mpr hs2⟩
  have hcard : ((Finset.Icc 1 B).filter (fun s ↦ p ^ s ∣ n)).card = n.factorization p := by
    rw [hsub, Nat.card_Icc]
    omega
  rw [← hcard, Finset.card_filter]

/-- Exact $p$-adic valuation of $\prod_{i=0}^{L-1} (a + i) / \mathrm{lcm}\{a, \dots, a + L - 1\}$:
for every prime $p$ and any exponent bound $B$ dominating all $(a + i).\mathrm{factorization}\ p$,
$$v_p\Bigl(\prod_{i < L} (a + i)\Bigr) - v_p(\mathrm{consecLcm}\ a\ L)
  = \sum_{s = 1}^{B} \max\bigl(0, \#\{i < L : p^s \mid a + i\} - 1\bigr).$$ -/
theorem factorization_prod_sub_consecLcm {a L p B : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hB : ∀ i ∈ Finset.range L, (a + i).factorization p ≤ B) :
    (∏ i ∈ Finset.range L, (a + i)).factorization p - (consecLcm a L).factorization p =
      ∑ s ∈ Finset.Icc 1 B, (((Finset.range L).filter (fun i ↦ p ^ s ∣ a + i)).card - 1) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hlcm_ne : consecLcm a L ≠ 0 := (consecLcm_pos ha).ne'
  have hIco : Finset.Ico a (a + L) = (Finset.range L).image (fun i ↦ a + i) := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨z - a, by omega, by omega⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩
    exact ⟨by omega, by omega⟩
  have hlcm_fact : (consecLcm a L).factorization p =
      (Finset.range L).sup (fun i ↦ (a + i).factorization p) := by
    rw [consecLcm_def, hIco, Finset.lcm_image, Function.id_comp,
      Finset.factorization_lcm (p := p) (fun i _ ↦ (by omega : a + i ≠ 0))]
  have hlcm_le_B : (consecLcm a L).factorization p ≤ B := by
    rw [hlcm_fact]
    exact Finset.sup_le fun i hi ↦ hB i hi
  have hlcm_sum : (consecLcm a L).factorization p =
      ∑ s ∈ Finset.Icc 1 B,
        if ((Finset.range L).filter (fun i ↦ p ^ s ∣ a + i)).Nonempty then 1 else 0 := by
    rw [factorization_eq_sum_Icc hlcm_ne hp hlcm_le_B]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hiff : p ^ s ∣ consecLcm a L ↔
        ((Finset.range L).filter (fun i ↦ p ^ s ∣ a + i)).Nonempty := by
      rw [hp.pow_dvd_iff_le_factorization hlcm_ne, hlcm_fact,
        Finset.le_sup_iff (by omega : 0 < s)]
      constructor
      · rintro ⟨i, hi, hle⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
        exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle
      · rintro ⟨i, hi⟩
        rw [Finset.mem_filter] at hi
        exact ⟨i, hi.1, (hp.pow_dvd_iff_le_factorization (by omega)).mp hi.2⟩
    by_cases h : p ^ s ∣ consecLcm a L
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  have hprod_sum : (∏ i ∈ Finset.range L, (a + i)).factorization p =
      ∑ s ∈ Finset.Icc 1 B, ((Finset.range L).filter (fun i ↦ p ^ s ∣ a + i)).card := by
    rw [Nat.factorization_prod fun i _ ↦ by omega, finsupp_sum_apply]
    calc ∑ i ∈ Finset.range L, (a + i).factorization p
        = ∑ i ∈ Finset.range L, ∑ s ∈ Finset.Icc 1 B, if p ^ s ∣ a + i then 1 else 0 :=
          Finset.sum_congr rfl fun i hi ↦ factorization_eq_sum_Icc (by omega) hp (hB i hi)
      _ = ∑ s ∈ Finset.Icc 1 B, ∑ i ∈ Finset.range L, if p ^ s ∣ a + i then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ s ∈ Finset.Icc 1 B, ((Finset.range L).filter (fun i ↦ p ^ s ∣ a + i)).card := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.card_filter]
  rw [hprod_sum, hlcm_sum, ← Finset.sum_tsub_distrib]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    set S := (Finset.range L).filter (fun i ↦ p ^ s ∣ a + i)
    rcases S.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · simp [hne]
  · intro s _
    set S := (Finset.range L).filter (fun i ↦ p ^ s ∣ a + i)
    rcases S.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
      simp [hne, hpos]

/-! ### Counting Multiples in Consecutive Intervals -/

/-- If $L \le d$, at most one element of $[a, a + L)$ is divisible by $d$. -/
theorem card_filter_dvd_le_one {a L d : ℕ} (hLd : L ≤ d) :
    ((Finset.range L).filter (fun i ↦ d ∣ a + i)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  rw [Finset.mem_filter, Finset.mem_range] at hi hj
  obtain ⟨u, hu⟩ := hi.2
  obtain ⟨v, hv⟩ := hj.2
  have huv : u = v := by nlinarith
  subst huv
  omega

/-- Congruence modulo $m$ preserves divisibility counts by any $d \mid m$. -/
theorem card_filter_dvd_congr {a b L d m : ℕ} (hdm : d ∣ m) (hab : a % m = b % m) :
    ((Finset.range L).filter (fun i ↦ d ∣ a + i)).card =
      ((Finset.range L).filter (fun i ↦ d ∣ b + i)).card := by
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  have had : a % d = b % d := by
    rw [← Nat.mod_mod_of_dvd a hdm, ← Nat.mod_mod_of_dvd b hdm, hab]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod a i d,
    Nat.add_mod b i d, had]

private lemma dvd_add_rem_shift {a d : ℕ} (hd : 0 < d) (q : ℕ) :
    d ∣ a + (q * d + (d - a % d) % d) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have hmod_a : a % d < d := Nat.mod_lt a hd
  by_cases ha0 : a % d = 0
  · simp [ha0, Nat.add_mod, Nat.mul_mod_left]
  · have hsub_lt : d - a % d < d := by omega
    rw [Nat.mod_eq_of_lt hsub_lt,
      show a + (q * d + (d - a % d)) = (a + (d - a % d)) + q * d by ring,
      Nat.add_mul_mod_self_right, Nat.add_mod, Nat.mod_eq_of_lt hsub_lt,
      show a % d + (d - a % d) = d by omega, Nat.mod_self]

/-- Number of multiples of $d$ in $[a, a + L)$ is at least $L / d$. -/
theorem div_le_card_filter_dvd {a L d : ℕ} (hd : 0 < d) :
    L / d ≤ ((Finset.range L).filter (fun i ↦ d ∣ a + i)).card := by
  let r₀ : ℕ := (d - a % d) % d
  let f : ℕ → ℕ := fun q ↦ q * d + r₀
  have hinj : Set.InjOn f (Finset.range (L / d)) := by
    intro q₁ _ q₂ _ h
    dsimp only [f] at h
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have hsub : (Finset.range (L / d)).image f ⊆
      (Finset.range L).filter (fun i ↦ d ∣ a + i) := by
    intro i hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_range]
    have hr₀_lt : r₀ < d := Nat.mod_lt _ hd
    have hqd_le : (q + 1) * d ≤ (L / d) * d := Nat.mul_le_mul_right d hq
    have hLd_le : (L / d) * d ≤ L := Nat.div_mul_le_self L d
    have hq_expand : (q + 1) * d = q * d + d := by ring
    refine ⟨?_, dvd_add_rem_shift hd q⟩
    dsimp only [f]
    omega
  calc L / d
      = ((Finset.range (L / d)).image f).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ ((Finset.range L).filter (fun i ↦ d ∣ a + i)).card := Finset.card_le_card hsub

private lemma eq_of_div_eq_of_dvd_add {a d i j : ℕ} (hd : 0 < d)
    (hi : d ∣ a + i) (hj : d ∣ a + j) (hdiv : i / d = j / d) : i = j := by
  have hi_mod : (a % d + i % d) % d = 0 := by
    rw [← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact hi
  have hj_mod : (a % d + j % d) % d = 0 := by
    rw [← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact hj
  have ha_lt : a % d < d := Nat.mod_lt a hd
  have hi_lt : i % d < d := Nat.mod_lt i hd
  have hj_lt : j % d < d := Nat.mod_lt j hd
  have hmod_eq : i % d = j % d := by
    by_cases ha0 : a % d = 0
    · simp only [ha0, zero_add, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hi_mod hj_mod
      omega
    · have hsum_i : a % d + i % d = d := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h1 | h2
        · rw [Nat.mod_eq_of_lt h1] at hi_mod; omega
        · have hsub : a % d + i % d - d < d := by omega
          rw [Nat.mod_eq_sub_mod h2.le, Nat.mod_eq_of_lt hsub] at hi_mod; omega
      have hsum_j : a % d + j % d = d := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h1 | h2
        · rw [Nat.mod_eq_of_lt h1] at hj_mod; omega
        · have hsub : a % d + j % d - d < d := by omega
          rw [Nat.mod_eq_sub_mod h2.le, Nat.mod_eq_of_lt hsub] at hj_mod; omega
      omega
  have hi_eq := Nat.div_add_mod i d
  have hj_eq := Nat.div_add_mod j d
  rw [hdiv, hmod_eq] at hi_eq
  omega

/-- Number of multiples of $d$ in $[a, a + L)$ is at most $L / d + 1$. -/
theorem card_filter_dvd_le_div_add_one {a L d : ℕ} (hd : 0 < d) :
    ((Finset.range L).filter (fun i ↦ d ∣ a + i)).card ≤ L / d + 1 := by
  let g : ℕ → ℕ := fun i ↦ i / d
  have hinj : Set.InjOn g ((Finset.range L).filter (fun i ↦ d ∣ a + i)) := by
    intro i hi j hj h
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    exact eq_of_div_eq_of_dvd_add hd hi.2 hj.2 h
  have hsub : ((Finset.range L).filter (fun i ↦ d ∣ a + i)).image g ⊆
      Finset.range (L / d + 1) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hi.1.le)
  calc ((Finset.range L).filter (fun i ↦ d ∣ a + i)).card
      = (((Finset.range L).filter (fun i ↦ d ∣ a + i)).image g).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (L / d + 1)).card := Finset.card_le_card hsub
    _ = L / d + 1 := Finset.card_range _

/-- Exact count of multiples of $d$ in $[x, x + k)$ when $1 \le x \bmod d \le d - (k \bmod d)$. -/
theorem card_filter_dvd_eq_div_of_mod_le {x k d : ℕ} (hd : 0 < d)
    (hx1 : 1 ≤ x % d) (hx2 : x % d ≤ d - k % d) :
    ((Finset.range k).filter (fun i ↦ d ∣ x + i)).card = k / d := by
  refine le_antisymm ?_ (div_le_card_filter_dvd hd)
  let g : ℕ → ℕ := fun i ↦ i / d
  have hinj : Set.InjOn g ((Finset.range k).filter (fun i ↦ d ∣ x + i)) := by
    intro i hi j hj h
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    exact eq_of_div_eq_of_dvd_add hd hi.2 hj.2 h
  have hsub : ((Finset.range k).filter (fun i ↦ d ∣ x + i)).image g ⊆ Finset.range (k / d) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    dsimp only [g]
    have hi_mod : (x % d + i % d) % d = 0 := by
      rw [← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]; exact hi.2
    have hx_lt : x % d < d := Nat.mod_lt x hd
    have hi_lt : i % d < d := Nat.mod_lt i hd
    have hsum_i : x % d + i % d = d := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · rw [Nat.mod_eq_of_lt h1] at hi_mod; omega
      · have hsub : x % d + i % d - d < d := by omega
        rw [Nat.mod_eq_sub_mod h2.le, Nat.mod_eq_of_lt hsub] at hi_mod; omega
    have hi_eq := Nat.div_add_mod i d
    have hk_eq := Nat.div_add_mod k d
    by_contra hge
    have hq_ge : k / d ≤ i / d := by omega
    have hmul : d * (k / d) ≤ d * (i / d) := Nat.mul_le_mul_left d hq_ge
    omega
  calc ((Finset.range k).filter (fun i ↦ d ∣ x + i)).card
      = (((Finset.range k).filter (fun i ↦ d ∣ x + i)).image g).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (k / d)).card := Finset.card_le_card hsub
    _ = k / d := Finset.card_range _

/-- Lower bound $(L - 1) / d + 1$ on multiples of $d$ in $[y, y + L)$ when
$y \bmod d = 0$ or $d - ((L - 1) \bmod d) \le y \bmod d$. -/
theorem div_add_one_le_card_filter_dvd {y L d : ℕ} (hL : 1 ≤ L) (hd : 0 < d)
    (hy : y % d = 0 ∨ d - (L - 1) % d ≤ y % d) :
    (L - 1) / d + 1 ≤ ((Finset.range L).filter (fun i ↦ d ∣ y + i)).card := by
  let r₀ : ℕ := (d - y % d) % d
  let f : ℕ → ℕ := fun q ↦ q * d + r₀
  have hinj : Set.InjOn f (Finset.range ((L - 1) / d + 1)) := by
    intro q₁ _ q₂ _ h
    dsimp only [f] at h
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have hr₀_le : r₀ ≤ (L - 1) % d := by
    dsimp only [r₀]
    rcases hy with hy0 | hyge
    · simp [hy0]
    · have hy_lt : y % d < d := Nat.mod_lt y hd
      have hmod_L : (L - 1) % d < d := Nat.mod_lt (L - 1) hd
      have hsub_lt : d - y % d < d := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      omega
  have hsub : (Finset.range ((L - 1) / d + 1)).image f ⊆
      (Finset.range L).filter (fun i ↦ d ∣ y + i) := by
    intro i hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_range]
    have hqd_le : q * d ≤ ((L - 1) / d) * d := Nat.mul_le_mul_right d (by omega)
    have hLd_eq : ((L - 1) / d) * d + (L - 1) % d = L - 1 := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (L - 1) d
    have hlt_sub : f q ≤ L - 1 := by
      dsimp only [f]
      omega
    have hlt_L : f q < L := Nat.lt_of_le_of_lt hlt_sub (Nat.sub_lt hL zero_lt_one)
    exact ⟨hlt_L, dvd_add_rem_shift hd q⟩
  calc (L - 1) / d + 1
      = ((Finset.range ((L - 1) / d + 1)).image f).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ ((Finset.range L).filter (fun i ↦ d ∣ y + i)).card := Finset.card_le_card hsub

/-- Exact count of multiples of $d$ in $[y, y + k + 1)$ when $y \bmod d = 0$ or
$d - (k \bmod d) \le y \bmod d$. -/
theorem card_filter_dvd_succ_eq_div_add_one {y k d : ℕ} (hd : 0 < d)
    (hy : y % d = 0 ∨ d - k % d ≤ y % d) :
    ((Finset.range (k + 1)).filter (fun i ↦ d ∣ y + i)).card = k / d + 1 := by
  refine le_antisymm ?_
    (by simpa using div_add_one_le_card_filter_dvd (Nat.le_add_left 1 k) hd (by simpa using hy))
  rcases hy with hy0 | hyge
  · rcases eq_or_ne d 1 with rfl | hd1
    · calc ((Finset.range (k + 1)).filter (fun i ↦ 1 ∣ y + i)).card
          ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
        _ = k / 1 + 1 := by simp
    · have hsplit : Finset.range (k + 1) = insert 0 ((Finset.range k).image (· + 1)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert]
        constructor
        · intro hi
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        · rintro (rfl | hmem)
          · omega
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
            rw [Finset.mem_range] at hj
            omega
      rw [hsplit, Finset.filter_insert]
      have hdvd0 : d ∣ y + 0 := Nat.dvd_of_mod_eq_zero (by simpa using hy0)
      have h0_not : (0 : ℕ) ∉ (Finset.range k).image (· + 1) := by
        intro h
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        omega
      simp only [hdvd0, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp [h0_not])]
      have hshift : ((Finset.range k).image (· + 1)).filter (fun i ↦ d ∣ y + i) =
          ((Finset.range k).filter (fun j ↦ d ∣ (y + 1) + j)).image (· + 1) := by
        ext i
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨hmem, hdvd⟩
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
          refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, rfl⟩
          convert hdvd using 1; ring
        · intro hmem
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
          rw [Finset.mem_filter] at hj
          refine ⟨Finset.mem_image.mpr ⟨j, hj.1, rfl⟩, ?_⟩
          convert hj.2 using 1; ring
      have hy1_mod : (y + 1) % d = 1 := by
        rw [Nat.add_mod, hy0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hk_mod_lt : k % d < d := Nat.mod_lt k hd
      have hcard_eq : ((Finset.range k).filter (fun j ↦ d ∣ (y + 1) + j)).card = k / d :=
        card_filter_dvd_eq_div_of_mod_le hd (by omega) (by omega)
      rw [hshift, Finset.card_image_of_injective _ (add_left_injective 1), hcard_eq]
  · have hy_lt : y % d < d := Nat.mod_lt y hd
    have hk_mod_lt : k % d < d := Nat.mod_lt k hd
    have hk0 : k % d ≠ 0 := by
      intro h0
      rw [h0, Nat.sub_zero] at hyge
      omega
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk_mod_lt) with hfull | hlast
    · have hk_succ : (k + 1) / d = k / d := by
        have hk_eq : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
        have h1 : k + 1 = d * (k / d) + (k % d + 1) := by omega
        rw [h1, Nat.mul_add_div hd, Nat.div_eq_of_lt hfull, add_zero]
      have hle := card_filter_dvd_le_div_add_one (a := y) (L := k + 1) hd
      omega
    · have hlast' : k % d + 1 = d := hlast
      have hk_succ_mod : (k + 1) % d = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), hlast', Nat.mod_self]
      have hk_succ_div : (k + 1) / d = k / d + 1 := by
        have hk_eq : k = d * (k / d) + k % d := (Nat.div_add_mod k d).symm
        have h1 : k + 1 = d * (k / d + 1) := by
          calc k + 1 = d * (k / d) + (k % d + 1) := by omega
            _ = d * (k / d) + d := by rw [hlast']
            _ = d * (k / d + 1) := by ring
        rw [h1, Nat.mul_div_cancel_left _ hd]
      have hcard_eq := card_filter_dvd_eq_div_of_mod_le (x := y) (k := k + 1) hd
        (by omega) (by rw [hk_succ_mod]; omega)
      omega

/-! ### Claim 4 -/

/-- Claim 4 (`\label{clm:ineq_ofratios}`, `main.tex` lines 215–236): for $k \ge 1$ and positive
integers $x, y$ satisfying $x \equiv 1 \pmod{m(k)}$, $y \equiv 0 \pmod{m(k)}$, and for every prime
$\sqrt{k} < p \le k$, $1 \le x \bmod p \le p - (k \bmod p)$ and
($y \bmod p = 0$ or $p - (k \bmod p) \le y \bmod p$), we have
$$\mathrm{lcm}\{x, \dots, x+k-1\} \cdot \prod_{i=0}^{k} (y + i)
  = M(k) \cdot \mathrm{lcm}\{y, \dots, y+k\} \cdot \prod_{i=0}^{k-1} (x + i).$$ -/
theorem prod_consecLcm_identity {k x y : ℕ} (hk : 1 ≤ k) (hx : 0 < x) (hy : 0 < y)
    (hxm : x % smallPrimePowProd k = 1 % smallPrimePowProd k)
    (hym : y % smallPrimePowProd k = 0)
    (hxp : ∀ p : ℕ, k.sqrt < p → p ≤ k → p.Prime → 1 ≤ x % p ∧ x % p ≤ p - k % p)
    (hyp : ∀ p : ℕ, k.sqrt < p → p ≤ k → p.Prime → y % p = 0 ∨ p - k % p ≤ y % p) :
    consecLcm x k * ∏ i ∈ Finset.range (k + 1), (y + i) =
      Nat.lcmUpto k * consecLcm y (k + 1) * ∏ i ∈ Finset.range k, (x + i) := by
  set px := ∏ i ∈ Finset.range k, (x + i)
  set py := ∏ i ∈ Finset.range (k + 1), (y + i)
  set lx := consecLcm x k
  set ly := consecLcm y (k + 1)
  set M := Nat.lcmUpto k
  have hpx_pos : 0 < px := Finset.prod_pos fun _ _ ↦ by omega
  have hpy_pos : 0 < py := Finset.prod_pos fun _ _ ↦ by omega
  have hlx_pos : 0 < lx := consecLcm_pos hx
  have hly_pos : 0 < ly := consecLcm_pos hy
  have hM_pos : 0 < M := Nat.lcmUpto_pos k
  have hdvd_x : lx ∣ px := consecLcm_dvd_prod x k
  have hdvd_y : ly ∣ py := consecLcm_dvd_prod y (k + 1)
  refine Nat.eq_of_factorization_eq (mul_pos hlx_pos hpy_pos).ne'
    (mul_pos (mul_pos hM_pos hly_pos) hpx_pos).ne' fun p ↦ ?_
  by_cases hp : p.Prime
  · simp only [Nat.factorization_mul hlx_pos.ne' hpy_pos.ne',
      Nat.factorization_mul (mul_pos hM_pos hly_pos).ne' hpx_pos.ne',
      Nat.factorization_mul hM_pos.ne' hly_pos.ne', Finsupp.add_apply]
    have hle_vx : lx.factorization p ≤ px.factorization p :=
      (Nat.factorization_le_iff_dvd hlx_pos.ne' hpx_pos.ne').mpr hdvd_x p
    have hle_vy : ly.factorization p ≤ py.factorization p :=
      (Nat.factorization_le_iff_dvd hly_pos.ne' hpy_pos.ne').mpr hdvd_y p
    suffices hdiff : py.factorization p - ly.factorization p =
        M.factorization p + (px.factorization p - lx.factorization p) by omega
    let B : ℕ := max (x + k) (y + k + 1)
    have hBx : ∀ i ∈ Finset.range k, (x + i).factorization p ≤ B := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact (factorization_le_of_pos (by omega) hp).trans (le_max_of_le_left (by omega))
    have hBy : ∀ i ∈ Finset.range (k + 1), (y + i).factorization p ≤ B := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact (factorization_le_of_pos (by omega) hp).trans (le_max_of_le_right (by omega))
    rw [factorization_prod_sub_consecLcm hy hp hBy, factorization_prod_sub_consecLcm hx hp hBx,
      Nat.factorization_lcmUpto k hp]
    by_cases hp_small : p ≤ k.sqrt
    · -- Case 1: p ≤ √k
      have hlog_le_B : p.log k ≤ B :=
        (Nat.log_le_self p k).trans ((by omega : k ≤ x + k).trans (le_max_left _ _))
      have hsplit_B : Finset.Icc 1 B = Finset.Icc 1 (p.log k) ∪ Finset.Ioc (p.log k) B := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj_B : Disjoint (Finset.Icc 1 (p.log k)) (Finset.Ioc (p.log k) B) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rw [Finset.mem_Icc] at hs1
        rw [Finset.mem_Ioc] at hs2
        omega
      rw [hsplit_B, Finset.sum_union hdisj_B, Finset.sum_union hdisj_B]
      have hzero_y : ∑ s ∈ Finset.Ioc (p.log k) B,
          (((Finset.range (k + 1)).filter (fun i ↦ p ^ s ∣ y + i)).card - 1) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_Ioc] at hs
        have hgt : k < p ^ s := (Nat.lt_pow_succ_log_self hp.one_lt k).trans_le
          (Nat.pow_le_pow_right hp.pos hs.1)
        have hcard := card_filter_dvd_le_one (a := y) (L := k + 1) (d := p ^ s) (by omega)
        omega
      have hzero_x : ∑ s ∈ Finset.Ioc (p.log k) B,
          (((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card - 1) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_Ioc] at hs
        have hgt : k < p ^ s := (Nat.lt_pow_succ_log_self hp.one_lt k).trans_le
          (Nat.pow_le_pow_right hp.pos hs.1)
        have hcard := card_filter_dvd_le_one (a := x) (L := k) (d := p ^ s) (by omega)
        omega
      rw [hzero_y, hzero_x, add_zero, add_zero]
      have hterm : ∀ s ∈ Finset.Icc 1 (p.log k),
          ((Finset.range (k + 1)).filter (fun i ↦ p ^ s ∣ y + i)).card - 1 =
            1 + (((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card - 1) := by
        intro s hs
        rw [Finset.mem_Icc] at hs
        have hdvd_m : p ^ s ∣ smallPrimePowProd k := by
          refine dvd_trans (Nat.pow_dvd_pow p hs.2) ?_
          rw [smallPrimePowProd]
          exact Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.mpr ⟨hp_small, hp⟩)
        have hdvd_y : p ^ s ∣ y + 0 := by simpa using dvd_trans hdvd_m (Nat.dvd_of_mod_eq_zero hym)
        have hsplit_y : Finset.range (k + 1) = insert 0 ((Finset.range k).image (· + 1)) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_insert]
          constructor
          · intro hi
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · exact Or.inl rfl
            · exact Or.inr (Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          · rintro (rfl | hmem)
            · omega
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
              rw [Finset.mem_range] at hj
              omega
        rw [hsplit_y, Finset.filter_insert]
        have h0_not : (0 : ℕ) ∉ (Finset.range k).image (· + 1) := by
          intro h
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          omega
        simp only [hdvd_y, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [h0_not])]
        have hshift : ((Finset.range k).image (· + 1)).filter (fun i ↦ p ^ s ∣ y + i) =
            ((Finset.range k).filter (fun j ↦ p ^ s ∣ (y + 1) + j)).image (· + 1) := by
          ext i
          rw [Finset.mem_filter]
          constructor
          · rintro ⟨hmem, hdvd⟩
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, rfl⟩
            convert hdvd using 1; ring
          · intro hmem
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem
            rw [Finset.mem_filter] at hj
            refine ⟨Finset.mem_image.mpr ⟨j, hj.1, rfl⟩, ?_⟩
            convert hj.2 using 1; ring
        rw [hshift, Finset.card_image_of_injective _ (add_left_injective 1)]
        have hcongr_xy : x % smallPrimePowProd k = (y + 1) % smallPrimePowProd k := by
          rw [hxm, Nat.add_mod y 1 _, hym, zero_add, Nat.mod_mod]
        rw [← card_filter_dvd_congr hdvd_m hcongr_xy]
        have hge1 : 1 ≤ ((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card := by
          have := div_le_card_filter_dvd (a := x) (L := k) (pow_pos hp.pos s)
          have hps_le : p ^ s ≤ k := (Nat.pow_le_pow_right hp.pos hs.2).trans
            (Nat.pow_log_le_self p (by omega))
          have hdiv_pos : 1 ≤ k / p ^ s := Nat.div_pos hps_le (pow_pos hp.pos s)
          omega
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
      simp only [smul_eq_mul, mul_one]
      omega
    · by_cases hp_mid : p ≤ k
      · -- Case 2: √k < p ≤ k
        have hlog1 : p.log k = 1 := by
          rw [Nat.log_eq_iff (Or.inr ⟨hp.one_lt, by omega⟩)]
          refine ⟨by simpa using hp_mid, ?_⟩
          rw [pow_two]
          exact Nat.sqrt_lt.mp (by omega)
        rw [hlog1]
        have hB1 : 1 ≤ B := (by omega : 1 ≤ x + k).trans (le_max_left _ _)
        rw [Finset.Icc_eq_cons_Ioc hB1, Finset.sum_cons, Finset.sum_cons]
        have hzero_y : ∑ s ∈ Finset.Ioc 1 B,
            (((Finset.range (k + 1)).filter (fun i ↦ p ^ s ∣ y + i)).card - 1) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_Ioc] at hs
          have hp2 : k < p ^ 2 := by
            rw [pow_two]
            exact Nat.sqrt_lt.mp (by omega)
          have hgt : k + 1 ≤ p ^ s := (Nat.succ_le_of_lt hp2).trans
            (Nat.pow_le_pow_right hp.pos hs.1)
          have hcard := card_filter_dvd_le_one (a := y) (L := k + 1) (d := p ^ s) hgt
          omega
        have hzero_x : ∑ s ∈ Finset.Ioc 1 B,
            (((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card - 1) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_Ioc] at hs
          have hp2 : k < p ^ 2 := by
            rw [pow_two]
            exact Nat.sqrt_lt.mp (by omega)
          have hgt : k ≤ p ^ s := hp2.le.trans (Nat.pow_le_pow_right hp.pos hs.1)
          have hcard := card_filter_dvd_le_one (a := x) (L := k) (d := p ^ s) hgt
          omega
        rw [hzero_y, hzero_x, add_zero, add_zero, pow_one]
        obtain ⟨hx1, hx2⟩ := hxp p (by omega) hp_mid hp
        have hy_cond := hyp p (by omega) hp_mid hp
        rw [card_filter_dvd_eq_div_of_mod_le hp.pos hx1 hx2,
          card_filter_dvd_succ_eq_div_add_one hp.pos hy_cond]
        have hdiv_pos : 1 ≤ k / p := Nat.div_pos hp_mid hp.pos
        omega
      · -- Case 3: p > k
        have hlog0 : p.log k = 0 := Nat.log_of_lt (by omega)
        rw [hlog0, zero_add]
        have hzero_y : ∑ s ∈ Finset.Icc 1 B,
            (((Finset.range (k + 1)).filter (fun i ↦ p ^ s ∣ y + i)).card - 1) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_Icc] at hs
          have hs_ne : s ≠ 0 := by omega
          have hgt : k + 1 ≤ p ^ s := (by omega : k + 1 ≤ p).trans (Nat.le_self_pow hs_ne p)
          have hcard := card_filter_dvd_le_one (a := y) (L := k + 1) (d := p ^ s) hgt
          omega
        have hzero_x : ∑ s ∈ Finset.Icc 1 B,
            (((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card - 1) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_Icc] at hs
          have hs_ne : s ≠ 0 := by omega
          have hgt : k ≤ p ^ s := (by omega : k ≤ p).trans (Nat.le_self_pow hs_ne p)
          have hcard := card_filter_dvd_le_one (a := x) (L := k) (d := p ^ s) hgt
          omega
        rw [hzero_y, hzero_x]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-! ### Sieve-Regime Valuation Inequality (`\label{subsec:reduction_to_sieveQ}`, lines 265–272) -/

/-- Valuation comparison bound for Subsection 2.1 (`\label{subsec:reduction_to_sieveQ}`,
lines 265–272): for $1 \le C \le k$, positive $x, y$, and a partition $G \sqcup B$ of
`midPrimes k` such that every $p \in G$ satisfies $1 \le x \bmod p \le p - (k \bmod p)$ and
$p - ((k + C - 1) \bmod p) \le y \bmod p$, we have
$$\Bigl(\prod_{p \in G} p\Bigr) \cdot \mathrm{lcm}\{y, \dots, y + k + C - 1\}
    \cdot \prod_{i=0}^{k-1} (x + i)
  \le m(k) \cdot \Bigl(\prod_{p \in B} p\Bigr) \cdot \mathrm{lcm}\{x, \dots, x + k - 1\}
    \cdot \prod_{i=0}^{k+C-1} (y + i).$$ -/
theorem prod_consecLcm_sieve_ineq {k C x y : ℕ} (hC : 1 ≤ C) (hCk : C ≤ k) (hx : 0 < x)
    (hy : 0 < y) {G B : Finset ℕ} (hpart : G ∪ B = midPrimes k) (hdisj : Disjoint G B)
    (hG : ∀ p ∈ G, 1 ≤ x % p ∧ x % p ≤ p - k % p ∧ p - (k + C - 1) % p ≤ y % p) :
    (∏ p ∈ G, p) * consecLcm y (k + C) * ∏ i ∈ Finset.range k, (x + i) ≤
      smallPrimePowProd k * (∏ p ∈ B, p) * consecLcm x k * ∏ i ∈ Finset.range (k + C), (y + i) := by
  set m := smallPrimePowProd k
  set pG := ∏ p ∈ G, p
  set pB := ∏ p ∈ B, p
  set px := ∏ i ∈ Finset.range k, (x + i)
  set py := ∏ i ∈ Finset.range (k + C), (y + i)
  set lx := consecLcm x k
  set ly := consecLcm y (k + C)
  have hG_prime : ∀ p ∈ G, p.Prime := fun p hp ↦
    (mem_midPrimes.mp (hpart ▸ Finset.mem_union_left B hp)).2.2
  have hB_prime : ∀ p ∈ B, p.Prime := fun p hp ↦
    (mem_midPrimes.mp (hpart ▸ Finset.mem_union_right G hp)).2.2
  have hm_pos : 0 < m := smallPrimePowProd_pos k
  have hpG_pos : 0 < pG := Finset.prod_pos fun p hp ↦ (hG_prime p hp).pos
  have hpB_pos : 0 < pB := Finset.prod_pos fun p hp ↦ (hB_prime p hp).pos
  have hpx_pos : 0 < px := Finset.prod_pos fun _ _ ↦ by omega
  have hpy_pos : 0 < py := Finset.prod_pos fun _ _ ↦ by omega
  have hlx_pos : 0 < lx := consecLcm_pos hx
  have hly_pos : 0 < ly := consecLcm_pos hy
  refine Nat.le_of_dvd (mul_pos (mul_pos (mul_pos hm_pos hpB_pos) hlx_pos) hpy_pos) ?_
  rw [← Nat.factorization_le_iff_dvd (mul_pos (mul_pos hpG_pos hly_pos) hpx_pos).ne'
    (mul_pos (mul_pos (mul_pos hm_pos hpB_pos) hlx_pos) hpy_pos).ne']
  intro p
  by_cases hp : p.Prime
  · simp only [Nat.factorization_mul (mul_pos hpG_pos hly_pos).ne' hpx_pos.ne',
      Nat.factorization_mul hpG_pos.ne' hly_pos.ne',
      Nat.factorization_mul (mul_pos (mul_pos hm_pos hpB_pos) hlx_pos).ne' hpy_pos.ne',
      Nat.factorization_mul (mul_pos hm_pos hpB_pos).ne' hlx_pos.ne',
      Nat.factorization_mul hm_pos.ne' hpB_pos.ne', Finsupp.add_apply]
    have hle_vx : lx.factorization p ≤ px.factorization p :=
      (Nat.factorization_le_iff_dvd hlx_pos.ne' hpx_pos.ne').mpr (consecLcm_dvd_prod x k) p
    have hle_vy : ly.factorization p ≤ py.factorization p :=
      (Nat.factorization_le_iff_dvd hly_pos.ne' hpy_pos.ne').mpr (consecLcm_dvd_prod y (k + C)) p
    suffices hdiff : pG.factorization p + (px.factorization p - lx.factorization p) ≤
        m.factorization p + pB.factorization p + (py.factorization p - ly.factorization p) by omega
    let M₀ : ℕ := max (x + k) (y + k + C)
    have hBx : ∀ i ∈ Finset.range k, (x + i).factorization p ≤ M₀ := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact (factorization_le_of_pos (by omega) hp).trans (le_max_of_le_left (by omega))
    have hBy : ∀ i ∈ Finset.range (k + C), (y + i).factorization p ≤ M₀ := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact (factorization_le_of_pos (by omega) hp).trans (le_max_of_le_right (by omega))
    rw [factorization_prod_sub_consecLcm hx hp hBx, factorization_prod_sub_consecLcm hy hp hBy,
      factorization_smallPrimePowProd hp]
    have hpG_val : pG.factorization p = if p ∈ G then 1 else 0 := by
      rw [Nat.factorization_prod fun q hq ↦ (hG_prime q hq).ne_zero, finsupp_sum_apply]
      split_ifs with hmem
      · rw [Finset.sum_eq_single p]
        · rw [hp.factorization, Finsupp.single_eq_same]
        · intro q hq hqp
          rw [(hG_prime q hq).factorization, Finsupp.single_eq_of_ne hqp.symm]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        intro q hq
        have hqp : q ≠ p := fun h ↦ hmem (h ▸ hq)
        rw [(hG_prime q hq).factorization, Finsupp.single_eq_of_ne hqp.symm]
    have hpB_val : pB.factorization p = if p ∈ B then 1 else 0 := by
      rw [Nat.factorization_prod fun q hq ↦ (hB_prime q hq).ne_zero, finsupp_sum_apply]
      split_ifs with hmem
      · rw [Finset.sum_eq_single p]
        · rw [hp.factorization, Finsupp.single_eq_same]
        · intro q hq hqp
          rw [(hB_prime q hq).factorization, Finsupp.single_eq_of_ne hqp.symm]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        intro q hq
        have hqp : q ≠ p := fun h ↦ hmem (h ▸ hq)
        rw [(hB_prime q hq).factorization, Finsupp.single_eq_of_ne hqp.symm]
    rw [hpG_val, hpB_val]
    by_cases hp_small : p ≤ k.sqrt
    · -- Case 1: p ≤ √k
      have hp_not_mid : p ∉ midPrimes k := by
        rw [mem_midPrimes]; omega
      have hp_not_G : p ∉ G := fun h ↦ hp_not_mid (hpart ▸ Finset.mem_union_left B h)
      have hp_not_B : p ∉ B := fun h ↦ hp_not_mid (hpart ▸ Finset.mem_union_right G h)
      simp only [hp_small, hp_not_G, hp_not_B, ↓reduceIte, zero_add]
      have hlog_le_M₀ : p.log k ≤ M₀ :=
        (Nat.log_le_self p k).trans ((by omega : k ≤ x + k).trans (le_max_left _ _))
      have hsplit_M₀ : Finset.Icc 1 M₀ = Finset.Icc 1 (p.log k) ∪ Finset.Ioc (p.log k) M₀ := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj_M₀ : Disjoint (Finset.Icc 1 (p.log k)) (Finset.Ioc (p.log k) M₀) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rw [Finset.mem_Icc] at hs1
        rw [Finset.mem_Ioc] at hs2
        omega
      rw [hsplit_M₀, Finset.sum_union hdisj_M₀, Finset.sum_union hdisj_M₀]
      have hzero_x : ∑ s ∈ Finset.Ioc (p.log k) M₀,
          (((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card - 1) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_Ioc] at hs
        have hgt : k < p ^ s := (Nat.lt_pow_succ_log_self hp.one_lt k).trans_le
          (Nat.pow_le_pow_right hp.pos hs.1)
        have hcard := card_filter_dvd_le_one (a := x) (L := k) (d := p ^ s) (by omega)
        omega
      rw [hzero_x, add_zero]
      have hsum_Icc : ∑ s ∈ Finset.Icc 1 (p.log k),
            (((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card - 1) ≤
          p.log k + ∑ s ∈ Finset.Icc 1 (p.log k),
            (((Finset.range (k + C)).filter (fun i ↦ p ^ s ∣ y + i)).card - 1) := by
        have hcount : p.log k = ∑ _ ∈ Finset.Icc 1 (p.log k), 1 := by
          simp [Nat.card_Icc]
        conv_rhs => arg 1; rw [hcount]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have h1 : ((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card ≤ k / p ^ s + 1 :=
          card_filter_dvd_le_div_add_one (pow_pos hp.pos s)
        have h2 : (k + C) / p ^ s ≤
            ((Finset.range (k + C)).filter (fun i ↦ p ^ s ∣ y + i)).card :=
          div_le_card_filter_dvd (pow_pos hp.pos s)
        have hdiv_mono : k / p ^ s ≤ (k + C) / p ^ s := Nat.div_le_div_right (by omega)
        omega
      exact hsum_Icc.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    · by_cases hp_lt_k : p < k
      · -- Case 2: √k < p < k (i.e. p ∈ midPrimes k)
        have hp_mid : p ∈ midPrimes k := mem_midPrimes.mpr ⟨by omega, hp_lt_k, hp⟩
        have hM₀1 : 1 ≤ M₀ := (by omega : 1 ≤ x + k).trans (le_max_left _ _)
        rw [Finset.Icc_eq_cons_Ioc hM₀1, Finset.sum_cons, Finset.sum_cons]
        have hp2 : k < p ^ 2 := by
          rw [pow_two]; exact Nat.sqrt_lt.mp (by omega)
        have hzero_x : ∑ s ∈ Finset.Ioc 1 M₀,
            (((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card - 1) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_Ioc] at hs
          have hgt : k ≤ p ^ s := hp2.le.trans (Nat.pow_le_pow_right hp.pos hs.1)
          have hcard := card_filter_dvd_le_one (a := x) (L := k) (d := p ^ s) hgt
          omega
        rw [hzero_x, add_zero, pow_one]
        have hmem_union : p ∈ G ∪ B := hpart ▸ hp_mid
        rcases Finset.mem_union.mp hmem_union with hpG | hpB
        · have hp_not_B : p ∉ B := Finset.disjoint_left.mp hdisj hpG
          simp only [hp_small, hpG, hp_not_B, ↓reduceIte, zero_add]
          obtain ⟨hx1, hx2, hy_ge⟩ := hG p hpG
          rw [card_filter_dvd_eq_div_of_mod_le hp.pos hx1 hx2]
          have hy_le := div_add_one_le_card_filter_dvd (y := y) (L := k + C) (d := p)
            (by omega) hp.pos (Or.inr (by simpa using hy_ge))
          have hdiv_pos : 1 ≤ k / p := Nat.div_pos hp_lt_k.le hp.pos
          have hdiv_mono : k / p ≤ (k + C - 1) / p := Nat.div_le_div_right (by omega)
          omega
        · have hp_not_G : p ∉ G := Finset.disjoint_right.mp hdisj hpB
          simp only [hp_small, hp_not_G, hpB, ↓reduceIte, zero_add]
          have hx_le := card_filter_dvd_le_div_add_one (a := x) (L := k) hp.pos
          have hy_ge := div_le_card_filter_dvd (a := y) (L := k + C) hp.pos
          have hdiv_pos : 1 ≤ k / p := Nat.div_pos hp_lt_k.le hp.pos
          have hdiv_mono : k / p ≤ (k + C) / p := Nat.div_le_div_right (by omega)
          omega
      · -- Case 3: p ≥ k
        have hp_not_mid : p ∉ midPrimes k := by rw [mem_midPrimes]; omega
        have hp_not_G : p ∉ G := fun h ↦ hp_not_mid (hpart ▸ Finset.mem_union_left B h)
        have hp_not_B : p ∉ B := fun h ↦ hp_not_mid (hpart ▸ Finset.mem_union_right G h)
        simp only [hp_small, hp_not_G, hp_not_B, ↓reduceIte, zero_add]
        have hzero_x : ∑ s ∈ Finset.Icc 1 M₀,
            (((Finset.range k).filter (fun i ↦ p ^ s ∣ x + i)).card - 1) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          rw [Finset.mem_Icc] at hs
          have hs_ne : s ≠ 0 := by omega
          have hgt : k ≤ p ^ s := (by omega : k ≤ p).trans (Nat.le_self_pow hs_ne p)
          have hcard := card_filter_dvd_le_one (a := x) (L := k) (d := p ^ s) hgt
          omega
        rw [hzero_x]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Papers.arxiv_2410_09138
