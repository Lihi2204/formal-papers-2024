module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rogelio Tomás García,
"Farey fractions with equal numerators and the rank of unit fractions",
arXiv:2404.08283 (v1), https://arxiv.org/abs/2404.08283v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2404_08283/README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.TotientSum
public import PaperLib.NumberTheory.Farey.Sequence

import PaperLib.NumberTheory.Farey.MoebiusDilation

/-!
# Positive Farey Sequences, Equal-Numerator Counts, and Rank Foundations

This module formalizes the foundational definitions, Möbius divisor-sum identities, cumulative
numerator-count formula, and concrete $F_5$ and $F_8$ benchmarks for positive Farey sequences
$F_n = \mathcal{F}(n) \setminus \{0\}$ of order $n \in \mathbb{N}$:

- **Möbius and coprime-interval helpers** (`Nat.card_coprime_Ioc_eq_sum_divisors_moebius`,
  `Nat.sum_divisors_moebius_div_eq_totient_div`, `Nat.sum_divisors_moebius_mul_natDiv_eq`,
  `Nat.sum_divisors_moebius_fract_add_mul`): divisor-sum Möbius sieve on half-open integer
  intervals $(a, b]$, fractional-part decomposition of integer quotients, and periodicity of
  $\sum_{d \mid h} \mu(d)\{n / d\}$ under shifts $n \mapsto n + p h$.
- **Positive and truncated Farey finite sets** (`Rat.posFareyFinset`, `Rat.posFareyLtFinset`):
  the positive Farey sequence $F_n = \{r \in \mathbb{Q} : 0 < r \le 1,\; r.\mathrm{den} \le n\}$
  excluding $0 / 1$ and its upper truncation $F_n^x = \{\alpha \in F_n : \alpha < x\}$.
- **Equal-numerator counts and Farey rank** (`Rat.fareyNumCount`, `Rat.fareyLtNumCount`,
  `Rat.fareyRank`, `Rat.floorModTwo`): the equal-numerator counting functions
  $\mathcal{N}_n(h)$ and $\mathcal{N}_n^x(h)$, the Farey rank $I_n(x) = |F_n^x|$ and its
  numerator-fiber decompositions at $x = 1 / k$ and $x = 2 / k$, and the floor-parity function
  $w(x) = \lfloor x \rfloor \bmod 2 = 2\{x / 2\} - \{x\}$.
- **Cumulative numerator-count Möbius formula and $F_5$/$F_8$ benchmarks**: the finite and
  infinite-series forms of $\sum_{h=1}^m \mathcal{N}_n(h)$ together with explicit evaluations of
  $F_5$, $F_8$, and $\mathcal{N}_5(3)$, $\mathcal{N}_8(3)$, $\mathcal{N}_8(2)$, $\mathcal{N}_8(4)$,
  and $\mathcal{N}_8(6)$.

## Main declarations

- `Nat.card_coprime_Ioc_eq_sum_divisors_moebius`,
  `Nat.sum_divisors_moebius_div_eq_totient_div`,
  `Nat.sum_divisors_moebius_mul_natDiv_eq`,
  `Nat.sum_divisors_moebius_fract_add_mul`
- `Rat.num_natCast_div_natCast_of_coprime`, `Rat.den_natCast_div_natCast_of_coprime`
- `Rat.posFareyFinset`, `Rat.posFareyLtFinset`, `Rat.fareyNumCount`, `Rat.fareyLtNumCount`,
  `Rat.fareyRank`, `Rat.floorModTwo`
- `Rat.fareyNumCount_eq_card_coprime_Ioc`, `Rat.fareyLtNumCount_eq_card_coprime_filter`,
  `Rat.fareyRank_eq_sum_fareyLtNumCount`, `Rat.fareyRank_one_div_eq_sum`,
  `Rat.fareyRank_two_div_eq_sum`, `Rat.cast_floorModTwo_eq_two_mul_fract_sub_fract`
- `Rat.sum_Icc_fareyNumCount_eq_half_add_sum_moebius`,
  `Rat.summable_moebius_mul_div_sub_half_div`,
  `Rat.sum_Icc_fareyNumCount_eq_half_add_tsum_moebius`
- `Rat.posFareyFinset_five`, `Rat.posFareyFinset_eight`, `Rat.fareyNumCount_five_three`,
  `Rat.fareyNumCount_eight_three`, `Rat.fareyNumCount_eight_two`,
  `Rat.fareyNumCount_eight_four`, `Rat.fareyNumCount_eight_six`

## Source correspondence

- `main.tex` (Section 1, lines 37–63; Section 2, lines 92–108,
  148–150, 166, 186, 192–244; Section 3, lines 291–296; Section 4, lines 347–350):
  - Positive Farey sequence $F_n$ and truncated Farey sequence $F_n^x$ (lines 39–45):
    `Rat.posFareyFinset`, `Rat.posFareyLtFinset`, `Rat.num_natCast_div_natCast_of_coprime`,
    `Rat.den_natCast_div_natCast_of_coprime`.
  - Equal-numerator counts $\mathcal{N}_n(h)$ and $\mathcal{N}_n^x(h)$ and Farey rank $I_n(x)$
    (lines 49, 55, 59, 294): `Rat.fareyNumCount`, `Rat.fareyLtNumCount`, `Rat.fareyRank`,
    `Rat.fareyRank_one_div_eq_sum`, `Rat.fareyRank_two_div_eq_sum`.
  - Equation (1) (`\label{ansumN}`, lines 50–52):
    `Rat.sum_Icc_fareyNumCount_eq_half_add_sum_moebius`,
    `Rat.summable_moebius_mul_div_sub_half_div`,
    `Rat.sum_Icc_fareyNumCount_eq_half_add_tsum_moebius`.
  - Möbius sieve and fractional-part helpers (lines 94–108, 148–150):
    `Nat.card_coprime_Ioc_eq_sum_divisors_moebius`,
    `Nat.sum_divisors_moebius_div_eq_totient_div`,
    `Nat.sum_divisors_moebius_mul_natDiv_eq`,
    `Nat.sum_divisors_moebius_fract_add_mul`.
  - Floor-parity function $w(x) = \lfloor x \rfloor \bmod 2$ (lines 166, 186):
    `Rat.floorModTwo`, `Rat.floorModTwo_eq_zero_or_one`,
    `Rat.cast_floorModTwo_eq_two_mul_fract_sub_fract`.
  - Concrete $F_5$ and $F_8$ examples (lines 192–244):
    `Rat.posFareyFinset_five`, `Rat.posFareyFinset_eight`, `Rat.fareyNumCount_five_three`,
    `Rat.fareyNumCount_eight_three`, `Rat.fareyNumCount_eight_two`,
    `Rat.fareyNumCount_eight_four`, `Rat.fareyNumCount_eight_six`.

-/

public section

namespace Papers.arxiv_2404_08283

namespace Nat

private lemma card_filter_dvd_Ioc_zero (X : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Finset.Ioc 0 X).filter (d ∣ ·)).card = X / d := by
  have heq : (Finset.Ioc 0 X).filter (d ∣ ·) = (Finset.Ioc 0 (X / d)).image (d * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk0, hkX⟩, q, rfl⟩
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hpos
        · simp at hk0
        · exact hpos
      exact ⟨q, ⟨hq0, (Nat.le_div_iff_mul_le hd).mpr (mul_comm d q ▸ hkX)⟩, rfl⟩
    · rintro ⟨q, ⟨hq0, hqX⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hq0, (Nat.mul_le_mul_left d hqX).trans (Nat.mul_div_le X d)⟩,
        dvd_mul_right d q⟩
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Ioc,
    Nat.sub_zero]

private lemma card_filter_dvd_Ioc {a b d : ℕ} (hd : 0 < d) (hab : a ≤ b) :
    (((Finset.Ioc a b).filter (d ∣ ·)).card : ℤ) =
      ((b / d : ℕ) : ℤ) - ((a / d : ℕ) : ℤ) := by
  have hunion : Finset.Ioc 0 a ∪ Finset.Ioc a b = Finset.Ioc 0 b :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab
  have hdisj : Disjoint ((Finset.Ioc 0 a).filter (d ∣ ·)) ((Finset.Ioc a b).filter (d ∣ ·)) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk₁ hk₂
    omega
  have hfilt : (Finset.Ioc 0 a).filter (d ∣ ·) ∪ (Finset.Ioc a b).filter (d ∣ ·) =
      (Finset.Ioc 0 b).filter (d ∣ ·) := by
    rw [← Finset.filter_union, hunion]
  have hcard : ((Finset.Ioc 0 a).filter (d ∣ ·)).card + ((Finset.Ioc a b).filter (d ∣ ·)).card =
      ((Finset.Ioc 0 b).filter (d ∣ ·)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hfilt]
  rw [card_filter_dvd_Ioc_zero a hd, card_filter_dvd_Ioc_zero b hd] at hcard
  omega

private lemma sum_divisors_moebius_eq_ite (m : ℕ) :
    ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

/-- Möbius divisor-sum formula for the number of integers in $(a, b]$ coprime to $h > 0$:
$|\{k \in (a, b] : \gcd(h, k) = 1\}| = \sum_{d \mid h} \mu(d) (\lfloor b / d \rfloor -
\lfloor a / d \rfloor)$. -/
theorem card_coprime_Ioc_eq_sum_divisors_moebius {h a b : ℕ} (hh : 0 < h) (hab : a ≤ b) :
    (((Finset.Ioc a b).filter (h.Coprime ·)).card : ℤ) =
      ∑ d ∈ h.divisors,
        ArithmeticFunction.moebius d * (((b / d : ℕ) : ℤ) - ((a / d : ℕ) : ℤ)) := by
  have hcard : (((Finset.Ioc a b).filter (h.Coprime ·)).card : ℤ) =
      ∑ k ∈ Finset.Ioc a b, if h.Coprime k then (1 : ℤ) else 0 := by
    simp [Finset.sum_boole]
  rw [hcard]
  have hterm : ∀ k ∈ Finset.Ioc a b,
      (if h.Coprime k then (1 : ℤ) else 0) =
        ∑ d ∈ h.divisors, if d ∣ k then ArithmeticFunction.moebius d else 0 := by
    intro k _
    have hg_pos : 0 < Nat.gcd h k := Nat.gcd_pos_of_pos_left k hh
    have hcop_iff : h.Coprime k ↔ Nat.gcd h k = 1 := Nat.coprime_iff_gcd_eq_one
    rw [if_congr hcop_iff rfl rfl, ← sum_divisors_moebius_eq_ite (Nat.gcd h k)]
    have hdiv_eq : (Nat.gcd h k).divisors = h.divisors.filter (· ∣ k) := by
      ext d
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hh.ne', hg_pos.ne']
    rw [hdiv_eq, Finset.sum_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm, card_filter_dvd_Ioc hd_pos hab]

/-- Classical Möbius divisor identity $\sum_{d \mid h} \mu(d) / d = \varphi(h) / h$ over
$\mathbb{Q}$ for $h > 0$. -/
theorem sum_divisors_moebius_div_eq_totient_div {h : ℕ} (hh : 0 < h) :
    ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) / (d : ℚ) =
      (h.totient : ℚ) / (h : ℚ) := by
  have htotZ := Nat.cast_totient_eq_sum_moebius h
  have htotQ : (h.totient : ℚ) =
      ∑ x ∈ h.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℚ) * (x.2 : ℚ) := by
    exact_mod_cast htotZ
  rw [Nat.sum_divisorsAntidiagonal
    (f := fun d q ↦ (ArithmeticFunction.moebius d : ℚ) * (q : ℚ))] at htotQ
  have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  rw [htotQ, eq_div_iff hh0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ h := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hdivQ : ((h / d : ℕ) : ℚ) = (h : ℚ) / (d : ℚ) := by
    rw [eq_div_iff hd0]
    exact_mod_cast Nat.div_mul_cancel hd_dvd
  rw [hdivQ]
  field_simp [hd0]

private lemma cast_natDiv_eq_div_sub_fract (n : ℕ) {d : ℕ} (hd : 0 < d) :
    ((n / d : ℕ) : ℚ) = (n : ℚ) / (d : ℚ) - Int.fract ((n : ℚ) / (d : ℚ)) := by
  have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hfloor : ⌊(n : ℚ) / (d : ℚ)⌋ = ((n / d : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    refine ⟨(le_div_iff₀ hdQ).mpr (by exact_mod_cast Nat.div_mul_le_self n d), ?_⟩
    rw [div_lt_iff₀ hdQ]
    have hlt : n < (n / d + 1) * d := by
      linarith [Nat.lt_div_mul_add (a := n) (b := d) hd, Nat.add_one_mul (n / d) d]
    exact_mod_cast hlt
  have hsub := Int.self_sub_fract ((n : ℚ) / (d : ℚ))
  rw [hfloor, Int.cast_natCast] at hsub
  exact hsub.symm

/-- Fractional-part decomposition of the Möbius-weighted quotient sum: for $h > 0$ and any
$n \in \mathbb{N}$,
$\sum_{d \mid h} \mu(d) \lfloor n / d \rfloor = n \frac{\varphi(h)}{h} -
\sum_{d \mid h} \mu(d) \{n / d\}$. -/
theorem sum_divisors_moebius_mul_natDiv_eq {h : ℕ} (hh : 0 < h) (n : ℕ) :
    ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * ((n / d : ℕ) : ℚ) =
      (n : ℚ) * ((h.totient : ℚ) / (h : ℚ)) -
        ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  have hcongr : ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * ((n / d : ℕ) : ℚ) =
      ∑ d ∈ h.divisors,
        ((ArithmeticFunction.moebius d : ℚ) * ((n : ℚ) / (d : ℚ)) -
          (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ))) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [cast_natDiv_eq_div_sub_fract n (Nat.pos_of_mem_divisors hd), mul_sub]
  rw [hcongr, Finset.sum_sub_distrib]
  congr 1
  rw [← sum_divisors_moebius_div_eq_totient_div hh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Periodicity of the Möbius fractional-part sum $\sum_{d \mid h} \mu(d) \{n / d\}$ under shifts
$n \mapsto n + p h$ for all $h, n, p \in \mathbb{N}$. -/
theorem sum_divisors_moebius_fract_add_mul (h n p : ℕ) :
    ∑ d ∈ h.divisors,
        (ArithmeticFunction.moebius d : ℚ) * Int.fract (((n + p * h : ℕ) : ℚ) / (d : ℚ)) =
      ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨q, hq⟩ := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have hshift : (((n + p * h : ℕ) : ℚ) / (d : ℚ)) =
      (n : ℚ) / (d : ℚ) + ((p * q : ℕ) : ℤ) := by
    rw [hq]
    push_cast
    field_simp [hd0]
  rw [hshift, Int.fract_add_intCast]

end Nat

namespace Rat

/-! ### Reduced Numerators and Denominators of Positive Coprime Ratios -/

/-- For coprime natural numbers $a, b$ with $b > 0$, the reduced numerator of $(a : \mathbb{Q}) / b$
is $a$. -/
theorem num_natCast_div_natCast_of_coprime {a b : ℕ} (hb : 0 < b) (hcop : a.Coprime b) :
    ((a : ℚ) / (b : ℚ)).num = (a : ℤ) := by
  simpa using Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ))
    (Int.natCast_pos.mpr hb) (by simpa using hcop)

/-- For coprime natural numbers $a, b$ with $b > 0$, the reduced denominator of
$(a : \mathbb{Q}) / b$ is $b$. -/
theorem den_natCast_div_natCast_of_coprime {a b : ℕ} (hb : 0 < b) (hcop : a.Coprime b) :
    ((a : ℚ) / (b : ℚ)).den = b := by
  have hdenZ : ((((a : ℤ) : ℚ) / ((b : ℤ) : ℚ)).den : ℤ) = (b : ℤ) :=
    Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr hb) (by simpa using hcop)
  exact Int.ofNat_inj.mp (by simpa using hdenZ)

/-! ### Positive Farey Set $F_n$ and Truncated Farey Set $F_n^x$ -/

/-- The positive Farey finite set $F_n = \mathcal{F}(n) \setminus \{0\}$ of order $n \in
\mathbb{N}$, consisting of all reduced rationals $r \in (0, 1]$ with denominator
$r.\mathrm{den} \le n$. -/
def posFareyFinset (n : ℕ) : Finset ℚ :=
  (Rat.fareyFinset n).erase 0

/-- Definitional unfolding of `Rat.posFareyFinset`. -/
theorem posFareyFinset_def (n : ℕ) : posFareyFinset n = (Rat.fareyFinset n).erase 0 := by
  rfl

/-- `Rat.posFareyFinset n` equals `Rat.fareyFinset n \ {0}`. -/
theorem posFareyFinset_eq_sdiff (n : ℕ) : posFareyFinset n = Rat.fareyFinset n \ {0} := by
  rw [posFareyFinset_def, Finset.erase_eq]

/-- A rational number $r$ belongs to `Rat.posFareyFinset n` if and only if $0 < r \le 1$ and
$r.\mathrm{den} \le n$. -/
@[simp, grind =]
theorem mem_posFareyFinset {n : ℕ} {r : ℚ} :
    r ∈ posFareyFinset n ↔ (0 < r ∧ r ≤ 1) ∧ r.den ≤ n := by
  rw [posFareyFinset_def, Finset.mem_erase, Rat.mem_fareyFinset]
  constructor
  · rintro ⟨hne, ⟨hr0, hr1⟩, hden⟩
    exact ⟨⟨lt_of_le_of_ne hr0 hne.symm, hr1⟩, hden⟩
  · rintro ⟨⟨hr0, hr1⟩, hden⟩
    exact ⟨hr0.ne', ⟨hr0.le, hr1⟩, hden⟩

/-- At order $n = 0$, `Rat.posFareyFinset 0` is empty. -/
@[simp, grind =]
theorem posFareyFinset_zero : posFareyFinset 0 = ∅ := by
  simp [posFareyFinset_def]

/-- For $n \ge 1$, $1$ belongs to `Rat.posFareyFinset n`. -/
theorem one_mem_posFareyFinset {n : ℕ} (hn : 1 ≤ n) : (1 : ℚ) ∈ posFareyFinset n := by
  simp [hn]

/-- For every $n \in \mathbb{N}$, $0$ does not belong to `Rat.posFareyFinset n`. -/
theorem zero_notMem_posFareyFinset (n : ℕ) : (0 : ℚ) ∉ posFareyFinset n := by
  simp

/-- `Rat.posFareyFinset` is monotone in the Farey order $n$. -/
theorem posFareyFinset_mono : Monotone posFareyFinset := by
  intro m n hmn r hr
  rw [mem_posFareyFinset] at hr ⊢
  exact ⟨hr.1, hr.2.trans hmn⟩

/-- The cardinality of `Rat.posFareyFinset n` equals `Nat.totientPartialSum n`. -/
@[simp, grind =]
theorem card_posFareyFinset (n : ℕ) : (posFareyFinset n).card = Nat.totientPartialSum n := by
  rw [posFareyFinset_eq_sdiff, Rat.card_fareyFinset_sdiff_zero, Nat.totientPartialSum_def]

/-- The cardinality of `Rat.posFareyFinset n` equals $\sum_{i=1}^n \varphi(i)$. -/
theorem card_posFareyFinset_eq_sum_totient (n : ℕ) :
    (posFareyFinset n).card = ∑ i ∈ Finset.Icc 1 n, i.totient := by
  rw [card_posFareyFinset, Nat.totientPartialSum_def]

/-- Every element of `Rat.posFareyFinset n` has strictly positive reduced numerator. -/
theorem num_pos_of_mem_posFareyFinset {n : ℕ} {r : ℚ} (hr : r ∈ posFareyFinset n) : 0 < r.num :=
  Rat.num_pos.mpr (mem_posFareyFinset.mp hr).1.1

/-- Every element of `Rat.posFareyFinset n` has reduced numerator at most its denominator. -/
theorem num_le_den_of_mem_posFareyFinset {n : ℕ} {r : ℚ} (hr : r ∈ posFareyFinset n) :
    r.num ≤ (r.den : ℤ) := by
  have hr1 : r ≤ 1 := (mem_posFareyFinset.mp hr).1.2
  have hQ : (r.num : ℚ) ≤ (r.den : ℚ) := by
    rwa [← r.num_div_den, div_le_one (Nat.cast_pos.mpr r.den_pos)] at hr1
  exact_mod_cast hQ

/-- For coprime positive integers $a, b$, the fraction $(a : \mathbb{Q}) / b$ belongs to
`Rat.posFareyFinset n` if and only if $a \le b$ and $b \le n$. -/
theorem div_mem_posFareyFinset_iff {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    (a : ℚ) / (b : ℚ) ∈ posFareyFinset n ↔ a ≤ b ∧ b ≤ n := by
  rw [mem_posFareyFinset, den_natCast_div_natCast_of_coprime hb hcop]
  have haQ : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hpos : 0 < (a : ℚ) / (b : ℚ) := div_pos haQ hbQ
  have hle1 : (a : ℚ) / (b : ℚ) ≤ 1 ↔ a ≤ b := by
    rw [div_le_one hbQ, Nat.cast_le]
  exact ⟨fun ⟨⟨_, h1⟩, hbn⟩ ↦ ⟨hle1.mp h1, hbn⟩, fun ⟨hab, hbn⟩ ↦ ⟨⟨hpos, hle1.mpr hab⟩, hbn⟩⟩

/-- The truncated positive Farey finite set $F_n^x = \{\alpha \in F_n : \alpha < x\}$ consisting of
all elements of `Rat.posFareyFinset n` strictly below $x \in \mathbb{Q}$. -/
def posFareyLtFinset (n : ℕ) (x : ℚ) : Finset ℚ :=
  (posFareyFinset n).filter (· < x)

/-- Definitional unfolding of `Rat.posFareyLtFinset`. -/
theorem posFareyLtFinset_def (n : ℕ) (x : ℚ) :
    posFareyLtFinset n x = (posFareyFinset n).filter (· < x) := by
  rfl

/-- Membership characterization for `Rat.posFareyLtFinset`. -/
@[simp, grind =]
theorem mem_posFareyLtFinset {n : ℕ} {x r : ℚ} :
    r ∈ posFareyLtFinset n x ↔ r ∈ posFareyFinset n ∧ r < x := by
  rw [posFareyLtFinset_def, Finset.mem_filter]

/-- At order $n = 0$, `Rat.posFareyLtFinset 0 x` is empty. -/
@[simp, grind =]
theorem posFareyLtFinset_zero_left (x : ℚ) : posFareyLtFinset 0 x = ∅ := by
  simp [posFareyLtFinset_def]

/-- When $x \le 0$, `Rat.posFareyLtFinset n x` is empty because every element of $F_n$ is
strictly positive. -/
theorem posFareyLtFinset_of_nonpos {n : ℕ} {x : ℚ} (hx : x ≤ 0) : posFareyLtFinset n x = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rcases mem_posFareyLtFinset.mp hr with ⟨hrF, hrx⟩
  exact not_lt_of_ge hx ((mem_posFareyFinset.mp hrF).1.1.trans hrx)

/-- When $x > 1$, `Rat.posFareyLtFinset n x` coincides with `Rat.posFareyFinset n`. -/
theorem posFareyLtFinset_eq_posFareyFinset {n : ℕ} {x : ℚ} (hx : 1 < x) :
    posFareyLtFinset n x = posFareyFinset n := by
  rw [posFareyLtFinset_def, Finset.filter_eq_self]
  exact fun r hr ↦ (mem_posFareyFinset.mp hr).1.2.trans_lt hx

/-- `Rat.posFareyLtFinset n x` is a subset of `Rat.posFareyFinset n`. -/
theorem posFareyLtFinset_subset (n : ℕ) (x : ℚ) : posFareyLtFinset n x ⊆ posFareyFinset n := by
  rw [posFareyLtFinset_def]
  exact Finset.filter_subset _ _

/-- Monotonicity of `Rat.posFareyLtFinset` in the upper threshold $x$. -/
theorem posFareyLtFinset_mono_right {n : ℕ} {x y : ℚ} (hxy : x ≤ y) :
    posFareyLtFinset n x ⊆ posFareyLtFinset n y := by
  intro r hr
  rw [mem_posFareyLtFinset] at hr ⊢
  exact ⟨hr.1, hr.2.trans_le hxy⟩

/-! ### Equal-Numerator Counting Functions $\mathcal{N}_n(h)$ and $\mathcal{N}_n^x(h)$ -/

/-- The number $\mathcal{N}_n(h)$ of fractions in the positive Farey set $F_n$ whose reduced
numerator equals $h$. -/
def fareyNumCount (n h : ℕ) : ℕ :=
  ((posFareyFinset n).filter fun r ↦ r.num = (h : ℤ)).card

/-- Definitional unfolding of `Rat.fareyNumCount`. -/
theorem fareyNumCount_def (n h : ℕ) :
    fareyNumCount n h = ((posFareyFinset n).filter fun r ↦ r.num = (h : ℤ)).card := by
  rfl

/-- At order $n = 0$, `Rat.fareyNumCount 0 h = 0`. -/
@[simp, grind =]
theorem fareyNumCount_zero_left (h : ℕ) : fareyNumCount 0 h = 0 := by
  simp [fareyNumCount_def]

/-- No positive Farey fraction has reduced numerator $0$, so `Rat.fareyNumCount n 0 = 0`. -/
@[simp, grind =]
theorem fareyNumCount_zero_right (n : ℕ) : fareyNumCount n 0 = 0 := by
  rw [fareyNumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr
  exact (num_pos_of_mem_posFareyFinset hr).ne'

/-- When $n < h$, no fraction in $F_n$ can have numerator $h$, so `Rat.fareyNumCount n h = 0`. -/
theorem fareyNumCount_of_lt {n h : ℕ} (hnh : n < h) : fareyNumCount n h = 0 := by
  rw [fareyNumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr
  have hle : r.num ≤ (n : ℤ) :=
    (num_le_den_of_mem_posFareyFinset hr).trans (Int.ofNat_le.mpr (mem_posFareyFinset.mp hr).2)
  omega

/-- For $n > 1$, no reduced fraction in $F_n$ has numerator $n$, so `Rat.fareyNumCount n n = 0`. -/
theorem fareyNumCount_self_of_one_lt {n : ℕ} (hn : 1 < n) : fareyNumCount n n = 0 := by
  rw [fareyNumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr hnum
  have hle_den : r.num ≤ (r.den : ℤ) := num_le_den_of_mem_posFareyFinset hr
  have hden_le : r.den ≤ n := (mem_posFareyFinset.mp hr).2
  have hden_eq : r.den = n := by omega
  have hcop : n.Coprime n := by
    have hred := r.reduced
    rw [hnum, Int.natAbs_natCast, hden_eq] at hred
    exact hred
  rw [Nat.coprime_self] at hcop
  omega

private lemma fareyNumCount_eq_card_coprime_Icc {n h : ℕ} (hh : 0 < h) :
    fareyNumCount n h = ((Finset.Icc h n).filter (h.Coprime ·)).card := by
  rw [fareyNumCount_def]
  refine Finset.card_bij (fun r _ ↦ r.den)
    (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hden ↦ ?_) (fun m hm ↦ ?_)
  · rw [Finset.mem_filter] at hr
    have hle : (h : ℤ) ≤ (r.den : ℤ) := hr.2 ▸ num_le_den_of_mem_posFareyFinset hr.1
    have hcop : h.Coprime r.den := by
      have hred := r.reduced
      rwa [hr.2, Int.natAbs_natCast] at hred
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Int.ofNat_le.mp hle, (mem_posFareyFinset.mp hr.1).2⟩, hcop⟩
  · rw [Finset.mem_filter] at hr₁ hr₂
    rw [← r₁.num_div_den, ← r₂.num_div_den, hr₁.2, hr₂.2, hden]
  · rw [Finset.mem_filter, Finset.mem_Icc] at hm
    have hm_pos : 0 < m := lt_of_lt_of_le hh hm.1.1
    refine ⟨(h : ℚ) / (m : ℚ), ?_, den_natCast_div_natCast_of_coprime hm_pos hm.2⟩
    exact Finset.mem_filter.mpr
      ⟨(div_mem_posFareyFinset_iff hh hm_pos hm.2).mpr ⟨hm.1.1, hm.1.2⟩,
        num_natCast_div_natCast_of_coprime hm_pos hm.2⟩

/-- For $0 < h \le n$, $\mathcal{N}_n(h)$ equals $\delta_{1,h} + |\{k \in (h, n] :
\gcd(h, k) = 1\}|$. -/
theorem fareyNumCount_eq_card_coprime_Ioc {n h : ℕ} (hh : 0 < h) (hnh : h ≤ n) :
    fareyNumCount n h =
      (if 1 = h then 1 else 0) + ((Finset.Ioc h n).filter (h.Coprime ·)).card := by
  rw [fareyNumCount_eq_card_coprime_Icc hh]
  have hIcc : Finset.Icc h n = insert h (Finset.Ioc h n) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with hcop h1h h1h
  · exact Finset.card_insert_of_notMem (by simp) |>.trans (add_comm _ _)
  · rw [Nat.coprime_self] at hcop
    exact absurd hcop.symm h1h
  · exact absurd (h1h ▸ Nat.coprime_one_left 1) hcop
  · simp

/-- For every $n \in \mathbb{N}$, the number of unit fractions $1 / k$ in $F_n$ is
$\mathcal{N}_n(1) = n$. -/
@[simp, grind =]
theorem fareyNumCount_one_right (n : ℕ) : fareyNumCount n 1 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [fareyNumCount_eq_card_coprime_Ioc Nat.one_pos hn]
    have hfilt : (Finset.Ioc 1 n).filter (Nat.Coprime 1 ·) = Finset.Ioc 1 n :=
      Finset.filter_eq_self.mpr fun m _ ↦ Nat.coprime_one_left m
    rw [hfilt, Nat.card_Ioc]
    simp only [↓reduceIte]
    omega

/-- The number $\mathcal{N}_n^x(h)$ of fractions in the truncated positive Farey set $F_n^x$ whose
reduced numerator equals $h$. -/
def fareyLtNumCount (n : ℕ) (x : ℚ) (h : ℕ) : ℕ :=
  ((posFareyLtFinset n x).filter fun r ↦ r.num = (h : ℤ)).card

/-- Definitional unfolding of `Rat.fareyLtNumCount`. -/
theorem fareyLtNumCount_def (n : ℕ) (x : ℚ) (h : ℕ) :
    fareyLtNumCount n x h = ((posFareyLtFinset n x).filter fun r ↦ r.num = (h : ℤ)).card := by
  rfl

/-- At order $n = 0$, `Rat.fareyLtNumCount 0 x h = 0`. -/
@[simp, grind =]
theorem fareyLtNumCount_zero_left (x : ℚ) (h : ℕ) : fareyLtNumCount 0 x h = 0 := by
  simp [fareyLtNumCount_def]

/-- No element of $F_n^x$ has numerator $0$, so `Rat.fareyLtNumCount n x 0 = 0`. -/
@[simp, grind =]
theorem fareyLtNumCount_zero_right (n : ℕ) (x : ℚ) : fareyLtNumCount n x 0 = 0 := by
  rw [fareyLtNumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr
  exact (num_pos_of_mem_posFareyFinset (mem_posFareyLtFinset.mp hr).1).ne'

/-- When $x \le 0$, `Rat.fareyLtNumCount n x h = 0`. -/
theorem fareyLtNumCount_of_nonpos {n h : ℕ} {x : ℚ} (hx : x ≤ 0) : fareyLtNumCount n x h = 0 := by
  rw [fareyLtNumCount_def, posFareyLtFinset_of_nonpos hx]
  simp

/-- When $x > 1$, `Rat.fareyLtNumCount n x h` coincides with `Rat.fareyNumCount n h`. -/
theorem fareyLtNumCount_eq_fareyNumCount_of_one_lt {n h : ℕ} {x : ℚ} (hx : 1 < x) :
    fareyLtNumCount n x h = fareyNumCount n h := by
  rw [fareyLtNumCount_def, fareyNumCount_def, posFareyLtFinset_eq_posFareyFinset hx]

/-- For $n > 0$, $h > 0$, and $x \le h / n$, every fraction in $F_n$ with numerator $h$ is at least
$h / n \ge x$, so `Rat.fareyLtNumCount n x h = 0`. -/
theorem fareyLtNumCount_of_le_div {n h : ℕ} {x : ℚ} (hn : 0 < n) (hh : 0 < h)
    (hx : x ≤ (h : ℚ) / (n : ℚ)) : fareyLtNumCount n x h = 0 := by
  rw [fareyLtNumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr hnum
  rcases mem_posFareyLtFinset.mp hr with ⟨hrF, hrx⟩
  have hnQ : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  have hhQ : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr hh
  have hr_denQ : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  have hden_le : (r.den : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr (mem_posFareyFinset.mp hrF).2
  have hge : (h : ℚ) / (n : ℚ) ≤ r := by
    rw [← r.num_div_den, hnum, Int.cast_natCast, div_le_div_iff₀ hnQ hr_denQ]
    exact mul_le_mul_of_nonneg_left hden_le hhQ.le
  exact not_lt_of_ge (hx.trans hge) hrx

/-- Interval decomposition of `Rat.fareyLtNumCount`: for $x \le y$, splitting $F_n^y$ at $x$ yields
$\mathcal{N}_n^x(h) + |\{r \in F_n : x \le r < y,\; r.\mathrm{num} = h\}| = \mathcal{N}_n^y(h)$. -/
theorem fareyLtNumCount_add_card_Ico {n : ℕ} {x y : ℚ} (hxy : x ≤ y) (h : ℕ) :
    fareyLtNumCount n x h +
      ((posFareyFinset n).filter fun r ↦ x ≤ r ∧ r < y ∧ r.num = (h : ℤ)).card =
    fareyLtNumCount n y h := by
  rw [fareyLtNumCount_def, fareyLtNumCount_def, posFareyLtFinset_def, posFareyLtFinset_def]
  set B := (posFareyLtFinset n y).filter fun r ↦ r.num = (h : ℤ)
  have hsplit := B.card_filter_add_card_filter_not (· < x)
  have hleft : B.filter (· < x) =
      ((posFareyFinset n).filter (· < x)).filter (fun r ↦ r.num = (h : ℤ)) := by
    ext r
    simp only [B, Finset.mem_filter, mem_posFareyLtFinset]
    exact ⟨fun ⟨⟨⟨hrF, _⟩, hnum⟩, hrx⟩ ↦ ⟨⟨hrF, hrx⟩, hnum⟩,
      fun ⟨⟨hrF, hrx⟩, hnum⟩ ↦ ⟨⟨⟨hrF, hrx.trans_le hxy⟩, hnum⟩, hrx⟩⟩
  have hright : B.filter (fun r ↦ ¬ r < x) =
      (posFareyFinset n).filter (fun r ↦ x ≤ r ∧ r < y ∧ r.num = (h : ℤ)) := by
    ext r
    simp only [B, Finset.mem_filter, mem_posFareyLtFinset, not_lt]
    tauto
  have hB : B = ((posFareyFinset n).filter (· < y)).filter (fun r ↦ r.num = (h : ℤ)) := by
    rw [← posFareyLtFinset_def]
  rw [← hleft, ← hright, ← hB]
  exact hsplit

/-- Complement decomposition of `Rat.fareyLtNumCount`:
$\mathcal{N}_n^x(h) + |\{r \in F_n : x \le r,\; r.\mathrm{num} = h\}| = \mathcal{N}_n(h)$. -/
theorem fareyLtNumCount_add_card_ge (n : ℕ) (x : ℚ) (h : ℕ) :
    fareyLtNumCount n x h +
      ((posFareyFinset n).filter fun r ↦ x ≤ r ∧ r.num = (h : ℤ)).card =
    fareyNumCount n h := by
  rw [fareyLtNumCount_def, posFareyLtFinset_def, fareyNumCount_def]
  set B := (posFareyFinset n).filter fun r ↦ r.num = (h : ℤ)
  have hsplit := B.card_filter_add_card_filter_not (· < x)
  have hleft : B.filter (· < x) =
      ((posFareyFinset n).filter (· < x)).filter (fun r ↦ r.num = (h : ℤ)) := by
    ext r
    simp only [B, Finset.mem_filter]
    tauto
  have hright : B.filter (fun r ↦ ¬ r < x) =
      (posFareyFinset n).filter (fun r ↦ x ≤ r ∧ r.num = (h : ℤ)) := by
    ext r
    simp only [B, Finset.mem_filter, not_lt]
    tauto
  rw [← hleft, ← hright]
  exact hsplit

/-- Denominator parameterization of `Rat.fareyLtNumCount`: for $h > 0$ and $x \le 1$,
$\mathcal{N}_n^x(h) = |\{m \in \{1, \dots, n\} : \gcd(h, m) = 1 \text{ and } h / m < x\}|$. -/
theorem fareyLtNumCount_eq_card_coprime_filter {n h : ℕ} {x : ℚ} (hh : 0 < h) (hx : x ≤ 1) :
    fareyLtNumCount n x h =
      ((Finset.Icc 1 n).filter fun m ↦ h.Coprime m ∧ (h : ℚ) / (m : ℚ) < x).card := by
  rw [fareyLtNumCount_def]
  refine Finset.card_bij (fun r _ ↦ r.den)
    (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hden ↦ ?_) (fun m hm ↦ ?_)
  · rw [Finset.mem_filter, mem_posFareyLtFinset] at hr
    rcases hr with ⟨⟨hrF, hrx⟩, hnum⟩
    have hcop : h.Coprime r.den := by
      have hred := r.reduced
      rwa [hnum, Int.natAbs_natCast] at hred
    have hdiv_eq : (h : ℚ) / (r.den : ℚ) = r := by
      rw [← Int.cast_natCast, ← hnum, r.num_div_den]
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨r.den_pos, (mem_posFareyFinset.mp hrF).2⟩, hcop, ?_⟩
    rw [hdiv_eq]
    exact hrx
  · rw [Finset.mem_filter] at hr₁ hr₂
    rw [← r₁.num_div_den, ← r₂.num_div_den, hr₁.2, hr₂.2, hden]
  · rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmn⟩, hcop, hlt⟩
    have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm1
    have hlt1 : (h : ℚ) / (m : ℚ) < 1 := hlt.trans_le hx
    have hhm : h ≤ m := Nat.cast_le.mp ((div_lt_one hmQ).mp hlt1).le
    refine ⟨(h : ℚ) / (m : ℚ), ?_, den_natCast_div_natCast_of_coprime hm1 hcop⟩
    rw [Finset.mem_filter, mem_posFareyLtFinset]
    exact ⟨⟨(div_mem_posFareyFinset_iff hh hm1 hcop).mpr ⟨hhm, hmn⟩, hlt⟩,
      num_natCast_div_natCast_of_coprime hm1 hcop⟩

/-! ### Farey Rank $I_n(x) = |F_n^x|$ and Numerator-Fiber Decompositions -/

/-- The Farey rank $I_n(x) = |F_n^x|$ of $x \in \mathbb{Q}$ in the positive Farey sequence $F_n$,
defined as the number of elements of $F_n$ strictly less than $x$. -/
def fareyRank (n : ℕ) (x : ℚ) : ℕ :=
  (posFareyLtFinset n x).card

/-- Definitional unfolding of `Rat.fareyRank`. -/
theorem fareyRank_def (n : ℕ) (x : ℚ) : fareyRank n x = (posFareyLtFinset n x).card := by
  rfl

/-- At order $n = 0$, `Rat.fareyRank 0 x = 0`. -/
@[simp, grind =]
theorem fareyRank_zero_left (x : ℚ) : fareyRank 0 x = 0 := by
  simp [fareyRank_def]

/-- When $x \le 0$, `Rat.fareyRank n x = 0`. -/
theorem fareyRank_of_nonpos {n : ℕ} {x : ℚ} (hx : x ≤ 0) : fareyRank n x = 0 := by
  rw [fareyRank_def, posFareyLtFinset_of_nonpos hx, Finset.card_empty]

/-- Monotonicity of `Rat.fareyRank` in the threshold $x$. -/
theorem fareyRank_mono_right {n : ℕ} {x y : ℚ} (hxy : x ≤ y) : fareyRank n x ≤ fareyRank n y :=
  Finset.card_le_card (posFareyLtFinset_mono_right hxy)

/-- Numerator-fiber decomposition of `Rat.fareyRank`: if every fraction in $F_n^x$ has reduced
numerator at most $M$, then $I_n(x) = \sum_{j=1}^M \mathcal{N}_n^x(j)$. -/
theorem fareyRank_eq_sum_fareyLtNumCount {n M : ℕ} {x : ℚ}
    (hM : ∀ r ∈ posFareyLtFinset n x, r.num ≤ (M : ℤ)) :
    fareyRank n x = ∑ j ∈ Finset.Icc 1 M, fareyLtNumCount n x j := by
  rw [fareyRank_def, Finset.card_eq_sum_card_fiberwise
    (f := fun r : ℚ ↦ r.num.natAbs) (t := Finset.Icc 1 M) (fun r hr ↦ by
      rw [Finset.mem_coe] at hr ⊢
      dsimp only
      have hpos : 0 < r.num := num_pos_of_mem_posFareyFinset (mem_posFareyLtFinset.mp hr).1
      have habs : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hpos.le
      have hle : r.num ≤ (M : ℤ) := hM r hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fareyLtNumCount_def]
  congr 1
  ext r
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hr, hnat⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hnum⟩ ↦ ⟨hr, ?_⟩⟩
  · have hpos : 0 < r.num := num_pos_of_mem_posFareyFinset (mem_posFareyLtFinset.mp hr).1
    have habs : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hpos.le
    omega
  · rw [hnum, Int.natAbs_natCast]

/-- For $k > 0$, the Farey rank of the unit fraction $1 / k$ decomposes over numerators
$1 \le j \le \lfloor n / k \rfloor$:
$I_n(1 / k) = \sum_{j=1}^{\lfloor n / k \rfloor} \mathcal{N}_n^{1 / k}(j)$. -/
theorem fareyRank_one_div_eq_sum {n k : ℕ} (hk : 0 < k) :
    fareyRank n (1 / (k : ℚ)) =
      ∑ j ∈ Finset.Icc 1 (n / k), fareyLtNumCount n (1 / (k : ℚ)) j := by
  refine fareyRank_eq_sum_fareyLtNumCount fun r hr ↦ ?_
  rcases mem_posFareyLtFinset.mp hr with ⟨hrF, hrx⟩
  have hnum_pos : 0 < r.num := num_pos_of_mem_posFareyFinset hrF
  have habs : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hr_denQ : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  have hmulQ : (r.num : ℚ) * (k : ℚ) < (r.den : ℚ) := by
    have hlt : (r.num : ℚ) / (r.den : ℚ) < 1 / (k : ℚ) := by rwa [r.num_div_den]
    linarith [(div_lt_div_iff₀ hr_denQ hkQ).mp hlt]
  have hmulN : r.num.natAbs * k ≤ n := by
    have hN : r.num.natAbs * k < r.den := by
      have hZ : (r.num : ℤ) * (k : ℤ) < (r.den : ℤ) := by exact_mod_cast hmulQ
      rw [← habs] at hZ
      exact_mod_cast hZ
    exact hN.le.trans (mem_posFareyFinset.mp hrF).2
  have hle_div : r.num.natAbs ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr hmulN
  omega

/-- For $k > 0$, the Farey rank of $2 / k$ decomposes over numerators
$1 \le j \le \lfloor 2 n / k \rfloor$:
$I_n(2 / k) = \sum_{j=1}^{\lfloor 2 n / k \rfloor} \mathcal{N}_n^{2 / k}(j)$. -/
theorem fareyRank_two_div_eq_sum {n k : ℕ} (hk : 0 < k) :
    fareyRank n (2 / (k : ℚ)) =
      ∑ j ∈ Finset.Icc 1 ((2 * n) / k), fareyLtNumCount n (2 / (k : ℚ)) j := by
  refine fareyRank_eq_sum_fareyLtNumCount fun r hr ↦ ?_
  rcases mem_posFareyLtFinset.mp hr with ⟨hrF, hrx⟩
  have hnum_pos : 0 < r.num := num_pos_of_mem_posFareyFinset hrF
  have habs : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
  have hr_denQ : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  have hmulQ : (r.num : ℚ) * (k : ℚ) < 2 * (r.den : ℚ) := by
    have hlt : (r.num : ℚ) / (r.den : ℚ) < 2 / (k : ℚ) := by rwa [r.num_div_den]
    linarith [(div_lt_div_iff₀ hr_denQ hkQ).mp hlt]
  have hmulN : r.num.natAbs * k ≤ 2 * n := by
    have hN : r.num.natAbs * k < 2 * r.den := by
      have hZ : (r.num : ℤ) * (k : ℤ) < 2 * (r.den : ℤ) := by exact_mod_cast hmulQ
      rw [← habs] at hZ
      exact_mod_cast hZ
    have hden : r.den ≤ n := (mem_posFareyFinset.mp hrF).2
    omega
  have hle_div : r.num.natAbs ≤ (2 * n) / k := (Nat.le_div_iff_mul_le hk).mpr hmulN
  omega

/-! ### Floor-Parity Function $w(x) = \lfloor x \rfloor \bmod 2$ -/

/-- The floor-parity function $w(x) = \lfloor x \rfloor \bmod 2$ on $\mathbb{Q}$ taking values in
$\{0, 1\} \subset \mathbb{Z}$. -/
def floorModTwo (x : ℚ) : ℤ :=
  ⌊x⌋ % 2

/-- Definitional unfolding of `Rat.floorModTwo`. -/
theorem floorModTwo_def (x : ℚ) : floorModTwo x = ⌊x⌋ % 2 := by
  rfl

/-- For every $x \in \mathbb{Q}$, `Rat.floorModTwo x` equals $0$ or $1$. -/
theorem floorModTwo_eq_zero_or_one (x : ℚ) : floorModTwo x = 0 ∨ floorModTwo x = 1 := by
  rw [floorModTwo_def]
  omega

/-- Fractional-part representation of `Rat.floorModTwo`: for every $x \in \mathbb{Q}$,
$w(x) = 2 \{x / 2\} - \{x\}$. -/
theorem cast_floorModTwo_eq_two_mul_fract_sub_fract (x : ℚ) :
    (floorModTwo x : ℚ) = 2 * Int.fract (x / 2) - Int.fract x := by
  set m : ℤ := ⌊x⌋
  set q : ℤ := m / 2
  set r : ℤ := m % 2
  have hm_div : m = 2 * q + r := by omega
  have hr0 : 0 ≤ r := by omega
  have hr1 : r ≤ 1 := by omega
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hx_eq : x = (m : ℚ) + Int.fract x := (Int.floor_add_fract x).symm
  have hx2_eq : x / 2 = (q : ℚ) + ((r : ℚ) + Int.fract x) / 2 := by
    calc
      x / 2 = ((m : ℚ) + Int.fract x) / 2 := congrArg (· / 2) hx_eq
      _ = (q : ℚ) + ((r : ℚ) + Int.fract x) / 2 := by rw [hm_div]; push_cast; ring
  have hrQ0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr0
  have hrQ1 : (r : ℚ) ≤ 1 := by exact_mod_cast hr1
  have hfloor2 : ⌊x / 2⌋ = q := by
    rw [Int.floor_eq_iff, hx2_eq]
    refine ⟨by linarith, by linarith⟩
  have hfract2 : Int.fract (x / 2) = ((r : ℚ) + Int.fract x) / 2 := by
    rw [Int.fract, hfloor2, hx2_eq]
    ring
  rw [floorModTwo_def, show ⌊x⌋ % 2 = r from rfl, hfract2]
  ring

/-! ### Cumulative Numerator-Count Möbius Formula -/

private lemma sum_Icc_divisors_eq_sum_Icc_div (m : ℕ) (Φ : ℕ → ℕ → ℚ) :
    ∑ h ∈ Finset.Icc 1 m, ∑ d ∈ h.divisors, Φ d (h / d) =
      ∑ d ∈ Finset.Icc 1 m, ∑ q ∈ Finset.Icc 1 (m / d), Φ d q := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun ⟨h, d⟩ _ ↦ ⟨d, h / d⟩)
    (fun ⟨d, q⟩ _ ↦ ⟨d * q, d⟩)
    (fun ⟨h, d⟩ hh ↦ ?_)
    (fun ⟨d, q⟩ hq ↦ ?_)
    (fun ⟨h, d⟩ hh ↦ ?_)
    (fun ⟨d, q⟩ hq ↦ ?_)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hh ⊢
    rcases hh with ⟨⟨hh1, hhm⟩, hd_dvd, _⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hh1
    have hd_le : d ≤ h := Nat.le_of_dvd hh1 hd_dvd
    exact ⟨⟨hd_pos, hd_le.trans hhm⟩, ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hhm⟩⟩
  · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hd1, _⟩, ⟨hq1, hqm⟩⟩
    have hmul : d * q ≤ m := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd1).mp hqm
    exact ⟨⟨Nat.mul_pos hd1 hq1, hmul⟩, dvd_mul_right d q, (Nat.mul_pos hd1 hq1).ne'⟩
  · simp only [Finset.mem_sigma, Nat.mem_divisors] at hh
    exact Sigma.ext (Nat.mul_div_cancel' hh.2.1) HEq.rfl
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_right q hq.1.1))

private lemma sum_Icc_natCast_eq_half (K : ℕ) :
    ∑ q ∈ Finset.Icc 1 K, (q : ℚ) = ((K : ℚ) * ((K : ℚ) + 1)) / 2 := by
  have htri : 2 * ∑ q ∈ Finset.Icc 1 K, q = K * (K + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
      ring
  have hQ := congrArg (Nat.cast : ℕ → ℚ) htri
  push_cast at hQ
  linarith

/-- Cumulative equal-numerator Möbius identity over $\mathbb{Q}$: for $1 \le m \le n$,
$\sum_{h=1}^m \mathcal{N}_n(h) = \frac{1}{2} + \sum_{d=1}^m \mu(d) \lfloor m / d \rfloor
\bigl(\lfloor n / d \rfloor - \frac{1}{2} \lfloor m / d \rfloor\bigr)$. -/
theorem sum_Icc_fareyNumCount_eq_half_add_sum_moebius {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ h ∈ Finset.Icc 1 m, (fareyNumCount n h : ℚ)) =
      (1 / 2 : ℚ) +
        ∑ d ∈ Finset.Icc 1 m,
          (ArithmeticFunction.moebius d : ℚ) * ((m / d : ℕ) : ℚ) *
            (((n / d : ℕ) : ℚ) - (1 / 2 : ℚ) * ((m / d : ℕ) : ℚ)) := by
  have hstep1 : ∑ h ∈ Finset.Icc 1 m, (fareyNumCount n h : ℚ) =
      ∑ h ∈ Finset.Icc 1 m,
        ((if 1 = h then (1 : ℚ) else 0) +
          ∑ d ∈ h.divisors,
            (ArithmeticFunction.moebius d : ℚ) *
              (((n / d : ℕ) : ℚ) - ((h / d : ℕ) : ℚ))) := by
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhm⟩
    have hh_le_n : h ≤ n := hhm.trans hmn
    rw [fareyNumCount_eq_card_coprime_Ioc hh1 hh_le_n, Nat.cast_add]
    congr 1
    · split_ifs <;> simp
    · have hZ := Nat.card_coprime_Ioc_eq_sum_divisors_moebius hh1 hh_le_n
      have hQ := congrArg (Int.cast : ℤ → ℚ) hZ
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hQ
  rw [hstep1, Finset.sum_add_distrib]
  have hdelta : (∑ h ∈ Finset.Icc 1 m, if 1 = h then (1 : ℚ) else 0) = 1 := by
    have h1mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    rw [Finset.sum_eq_single 1 (fun h _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd h1mem hnot)]
    simp
  rw [hdelta, sum_Icc_divisors_eq_sum_Icc_div m
    (fun d q ↦ (ArithmeticFunction.moebius d : ℚ) * (((n / d : ℕ) : ℚ) - (q : ℚ)))]
  have hinner : ∑ d ∈ Finset.Icc 1 m,
        ∑ q ∈ Finset.Icc 1 (m / d),
          (ArithmeticFunction.moebius d : ℚ) * (((n / d : ℕ) : ℚ) - (q : ℚ)) =
      ∑ d ∈ Finset.Icc 1 m,
        ((ArithmeticFunction.moebius d : ℚ) * ((m / d : ℕ) : ℚ) *
          (((n / d : ℕ) : ℚ) - (1 / 2 : ℚ) * ((m / d : ℕ) : ℚ)) -
          (1 / 2 : ℚ) * ((ArithmeticFunction.moebius d : ℚ) * ((m / d : ℕ) : ℚ))) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, sum_Icc_natCast_eq_half]
    ring
  have hmeisselZ := ArithmeticFunction.sum_Icc_moebius_mul_div_eq_one hm
  have hmeisselQ :
      ∑ d ∈ Finset.Icc 1 m, (ArithmeticFunction.moebius d : ℚ) * ((m / d : ℕ) : ℚ) = 1 := by
    have hQ := congrArg (Int.cast : ℤ → ℚ) hmeisselZ
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hQ
  rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum, hmeisselQ]
  ring

/-- For all $m, n \in \mathbb{N}$, the Möbius series indexed by $\{d \in \mathbb{N} : 1 \le d\}$ in
the cumulative equal-numerator identity has finite support and is therefore summable. -/
theorem summable_moebius_mul_div_sub_half_div (m n : ℕ) :
    Summable fun d : {d : ℕ // 1 ≤ d} ↦
      (ArithmeticFunction.moebius (d : ℕ) : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ) *
        (((n / (d : ℕ) : ℕ) : ℝ) - (1 / 2 : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ)) := by
  refine summable_of_ne_finset_zero (s := (Finset.Icc 1 m).subtype (1 ≤ ·)) fun d hd ↦ ?_
  rw [Finset.mem_subtype, Finset.mem_Icc] at hd
  have hgt : m < (d : ℕ) := by
    have hd1 := d.2
    omega
  rw [Nat.div_eq_of_lt hgt]
  simp

/-- Cumulative equal-numerator Möbius series identity over $\mathbb{R}$: for $1 \le m \le n$,
$\sum_{h=1}^m \mathcal{N}_n(h) = \frac{1}{2} + \sum_{d \ge 1} \mu(d) \lfloor m / d \rfloor
\bigl(\lfloor n / d \rfloor - \frac{1}{2} \lfloor m / d \rfloor\bigr)$. -/
theorem sum_Icc_fareyNumCount_eq_half_add_tsum_moebius {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ h ∈ Finset.Icc 1 m, (fareyNumCount n h : ℝ)) =
      (1 / 2 : ℝ) +
        ∑' d : {d : ℕ // 1 ≤ d},
          (ArithmeticFunction.moebius (d : ℕ) : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ) *
            (((n / (d : ℕ) : ℕ) : ℝ) - (1 / 2 : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ)) := by
  have htsum : (∑' d : {d : ℕ // 1 ≤ d},
        (ArithmeticFunction.moebius (d : ℕ) : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ) *
          (((n / (d : ℕ) : ℕ) : ℝ) - (1 / 2 : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ))) =
      ∑ d ∈ (Finset.Icc 1 m).subtype (1 ≤ ·),
        (ArithmeticFunction.moebius (d : ℕ) : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ) *
          (((n / (d : ℕ) : ℕ) : ℝ) - (1 / 2 : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ)) := by
    refine tsum_eq_sum fun d hd ↦ ?_
    rw [Finset.mem_subtype, Finset.mem_Icc] at hd
    have hgt : m < (d : ℕ) := by
      have hd1 := d.2
      omega
    rw [Nat.div_eq_of_lt hgt]
    simp
  have hsub : (∑ d ∈ (Finset.Icc 1 m).subtype (1 ≤ ·),
        (ArithmeticFunction.moebius (d : ℕ) : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ) *
          (((n / (d : ℕ) : ℕ) : ℝ) - (1 / 2 : ℝ) * ((m / (d : ℕ) : ℕ) : ℝ))) =
      ∑ d ∈ Finset.Icc 1 m,
        (ArithmeticFunction.moebius d : ℝ) * ((m / d : ℕ) : ℝ) *
          (((n / d : ℕ) : ℝ) - (1 / 2 : ℝ) * ((m / d : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun d _ ↦ (d : ℕ))
      (fun d hd ↦ (Finset.mem_subtype.mp hd))
      (fun d₁ _ d₂ _ h ↦ Subtype.ext h)
      (fun d hd ↦ ⟨⟨d, (Finset.mem_Icc.mp hd).1⟩, Finset.mem_subtype.mpr hd, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [htsum, hsub]
  have hQ := congrArg (Rat.cast : ℚ → ℝ) (sum_Icc_fareyNumCount_eq_half_add_sum_moebius hm hmn)
  simpa [Rat.cast_sum] using hQ

/-! ### Concrete $F_5$ and $F_8$ Benchmarks -/

private def coprimeLePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 ≤ p.2 ∧ p.1.Coprime p.2

private lemma posFareyFinset_eq_image_coprimeLePairs (n : ℕ) :
    posFareyFinset n = (coprimeLePairs n).image fun p ↦ (p.1 : ℚ) / (p.2 : ℚ) := by
  ext r
  simp only [coprimeLePairs, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · intro hr
    have hnum_pos : 0 < r.num := num_pos_of_mem_posFareyFinset hr
    have habs : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
    have hle : r.num ≤ (r.den : ℤ) := num_le_den_of_mem_posFareyFinset hr
    have hden_le : r.den ≤ n := (mem_posFareyFinset.mp hr).2
    refine ⟨(r.num.natAbs, r.den), ⟨⟨⟨by omega, by omega⟩, ⟨r.den_pos, hden_le⟩⟩,
      by omega, r.reduced⟩, ?_⟩
    have hcast : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by rw [← Int.cast_natCast, habs]
    rw [hcast, r.num_div_den]
  · rintro ⟨⟨a, b⟩, ⟨⟨⟨ha1, _⟩, ⟨hb1, hbn⟩⟩, hab, hcop⟩, rfl⟩
    exact (div_mem_posFareyFinset_iff ha1 hb1 hcop).mpr ⟨hab, hbn⟩

/-- Explicit enumeration of the positive Farey set $F_5$ of order $5$. -/
theorem posFareyFinset_five :
    posFareyFinset 5 =
      {1 / 5, 1 / 4, 1 / 3, 2 / 5, 1 / 2, 3 / 5, 2 / 3, 3 / 4, 4 / 5, 1} := by
  have hpairs : coprimeLePairs 5 =
      {(1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (3, 5), (2, 3), (3, 4), (4, 5), (1, 1)} := by
    decide
  rw [posFareyFinset_eq_image_coprimeLePairs, hpairs]
  norm_num

/-- Explicit enumeration of the positive Farey set $F_8$ of order $8$. -/
theorem posFareyFinset_eight :
    posFareyFinset 8 =
      {1 / 8, 1 / 7, 1 / 6, 1 / 5, 1 / 4, 2 / 7, 1 / 3, 3 / 8, 2 / 5, 3 / 7, 1 / 2,
        4 / 7, 3 / 5, 5 / 8, 2 / 3, 5 / 7, 3 / 4, 4 / 5, 5 / 6, 6 / 7, 7 / 8, 1} := by
  have hpairs : coprimeLePairs 8 =
      {(1, 8), (1, 7), (1, 6), (1, 5), (1, 4), (2, 7), (1, 3), (3, 8), (2, 5), (3, 7),
        (1, 2), (4, 7), (3, 5), (5, 8), (2, 3), (5, 7), (3, 4), (4, 5), (5, 6), (6, 7),
        (7, 8), (1, 1)} := by
    decide
  rw [posFareyFinset_eq_image_coprimeLePairs, hpairs]
  norm_num

/-- In $F_5$, there are $2$ fractions with reduced numerator $3$ ($3 / 5$ and $3 / 4$). -/
theorem fareyNumCount_five_three : fareyNumCount 5 3 = 2 := by
  rw [fareyNumCount_eq_card_coprime_Ioc (by decide) (by decide)]
  decide

/-- In $F_8$, there are $4$ fractions with reduced numerator $3$ ($3 / 8$, $3 / 7$, $3 / 5$, and
$3 / 4$). -/
theorem fareyNumCount_eight_three : fareyNumCount 8 3 = 4 := by
  rw [fareyNumCount_eq_card_coprime_Ioc (by decide) (by decide)]
  decide

/-- In $F_8$, there are $3$ fractions with reduced numerator $2$ ($2 / 7$, $2 / 5$, and
$2 / 3$). -/
theorem fareyNumCount_eight_two : fareyNumCount 8 2 = 3 := by
  rw [fareyNumCount_eq_card_coprime_Ioc (by decide) (by decide)]
  decide

/-- In $F_8$, there are $2$ fractions with reduced numerator $4$ ($4 / 7$ and $4 / 5$). -/
theorem fareyNumCount_eight_four : fareyNumCount 8 4 = 2 := by
  rw [fareyNumCount_eq_card_coprime_Ioc (by decide) (by decide)]
  decide

/-- In $F_8$, there is $1$ fraction with reduced numerator $6$ ($6 / 7$). -/
theorem fareyNumCount_eight_six : fareyNumCount 8 6 = 1 := by
  rw [fareyNumCount_eq_card_coprime_Ioc (by decide) (by decide)]
  decide

end Rat

end Papers.arxiv_2404_08283
