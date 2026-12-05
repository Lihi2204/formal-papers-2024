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

public import Papers.arxiv_2404_08283.EqualNumerators

/-!
# Rank of Unit Fractions in Positive Farey Sequences

This module formalizes analytical expressions and shift-difference identities for the Farey rank
$I_n(1 / k) = |F_n^{1 / k}|$ of unit fractions $1 / k$ in the positive Farey sequence
$F_n = \mathcal{F}(n) \setminus \{0\}$:

- **Least-common-multiple fractional-part periodicity**
  (`Nat.sum_Icc_divisors_moebius_fract_add_lcm`,
  `Nat.sum_Icc_divisors_moebius_fract_eq_zero_of_lcm_dvd`): invariance of the double sum
  $\sum_{j=1}^c \sum_{d \mid j} \mu(d)\{n / d\}$ under shifts
  $n \mapsto n + p\,\mathrm{lcm}(1, \dots, c)$ and vanishing when
  $\mathrm{lcm}(1, \dots, c) \mid n$.
- **Exact unit-fraction Farey rank formula** (`Rat.cast_fareyRank_one_div`,
  `Rat.cast_fareyRank_one_div_of_lcm_dvd`): proves for $0 < k \le n$ that
  $I_n(1 / k) = n \sum_{j=1}^{\lfloor n / k \rfloor} \frac{\varphi(j)}{j} -
  k \Phi(\lfloor n / k \rfloor) -
  \sum_{j=1}^{\lfloor n / k \rfloor} \sum_{d \mid j} \mu(d)\{n / d\}$
  together with its exact cancellation when
  $\mathrm{lcm}(1, \dots, \lfloor n / k \rfloor) \mid n$.
- **Linear shift, difference, and slope identities along $\mathrm{lcm}$-progressions**
  (`Rat.cast_fareyRank_mul_one_div_add_lcm`, `Rat.intCast_fareyRank_mul_one_div_sub_eq`,
  `Rat.fareyRank_mul_one_div_sub_eq`, `Rat.cast_fareyRank_mul_one_div_div_eq`): relates
  $I_{c k'}(1 / k')$, $I_{c k}(1 / k)$, and $I_{c (k' - k)}(1 / (k' - k))$ for
  $k' = k + p\,\mathrm{lcm}(1, \dots, c)$.
- **Concrete benchmarks** (`Rat.fareyRank_five_one_half`, `Rat.fareyRank_eight_one_third`,
  `Rat.fareyRank_four_one_half`): explicit evaluations $I_5(1 / 2) = 4$, $I_8(1 / 3) = 6$, and
  $I_4(1 / 2) = 2$.

## Main declarations

- `Nat.sum_Icc_divisors_moebius_fract_add_lcm`,
  `Nat.sum_Icc_divisors_moebius_fract_eq_zero_of_lcm_dvd`
- `Rat.cast_fareyRank_one_div`, `Rat.cast_fareyRank_one_div_of_lcm_dvd`
- `Rat.cast_fareyRank_mul_one_div_add_lcm`, `Rat.intCast_fareyRank_mul_one_div_sub_eq`,
  `Rat.fareyRank_mul_one_div_sub_eq`, `Rat.cast_fareyRank_mul_one_div_div_eq`
- `Rat.fareyRank_five_one_half`, `Rat.fareyRank_eight_one_third`, `Rat.fareyRank_four_one_half`

## Source correspondence

- `main.tex` (Section 3, `\label{sec2}`, lines 280–316):
  - `\label{Ink}` and divisibility specialization (lines 283–299):
    `Rat.cast_fareyRank_one_div`, `Rat.cast_fareyRank_one_div_of_lcm_dvd`.
  - `\label{cor2}` and fractional-part $\mathrm{lcm}$-periodicity (lines 301–316):
    `Nat.sum_Icc_divisors_moebius_fract_add_lcm`,
    `Nat.sum_Icc_divisors_moebius_fract_eq_zero_of_lcm_dvd`,
    `Rat.cast_fareyRank_mul_one_div_add_lcm`,
    `Rat.intCast_fareyRank_mul_one_div_sub_eq`,
    `Rat.fareyRank_mul_one_div_sub_eq`,
    `Rat.cast_fareyRank_mul_one_div_div_eq`.
  - Concrete unit-fraction rank evaluations on $F_4$, $F_5$, and $F_8$ (lines 192–228, 283–289):
    `Rat.fareyRank_five_one_half`, `Rat.fareyRank_eight_one_third`, `Rat.fareyRank_four_one_half`.

-/

public section

namespace Papers.arxiv_2404_08283

namespace Nat

/-- Periodicity of the cumulative Möbius fractional-part sum
$\sum_{j=1}^c \sum_{d \mid j} \mu(d)\{n / d\}$ under shifts by integer multiples of
$\mathrm{lcm}(1, \dots, c)$ for all $c, n, p \in \mathbb{N}$. -/
theorem sum_Icc_divisors_moebius_fract_add_lcm (c n p : ℕ) :
    ∑ j ∈ Finset.Icc 1 c,
        ∑ d ∈ j.divisors,
          (ArithmeticFunction.moebius d : ℚ) *
            Int.fract (((n + p * (Finset.Icc 1 c).lcm id : ℕ) : ℚ) / (d : ℚ)) =
      ∑ j ∈ Finset.Icc 1 c,
        ∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨q, hq⟩ : j ∣ (Finset.Icc 1 c).lcm id := Finset.dvd_lcm hj
  have hmul : p * (Finset.Icc 1 c).lcm id = (p * q) * j := by
    rw [hq]
    ring
  rw [hmul]
  exact sum_divisors_moebius_fract_add_mul j n (p * q)

/-- When $\mathrm{lcm}(1, \dots, c)$ divides $n$, every divisor $d \mid j$ for $1 \le j \le c$
divides $n$, so the cumulative Möbius fractional-part sum vanishes. -/
theorem sum_Icc_divisors_moebius_fract_eq_zero_of_lcm_dvd {c n : ℕ}
    (hdvd : (Finset.Icc 1 c).lcm id ∣ n) :
    ∑ j ∈ Finset.Icc 1 c,
        ∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) =
      0 := by
  obtain ⟨p, rfl⟩ := hdvd
  have hshift : (Finset.Icc 1 c).lcm id * p = 0 + p * (Finset.Icc 1 c).lcm id := by ring
  rw [hshift, sum_Icc_divisors_moebius_fract_add_lcm]
  simp

end Nat

namespace Rat

/-! ### Exact Analytical Formula for the Unit-Fraction Farey Rank $I_n(1 / k)$ -/

/-- Exact analytical formula for the Farey rank $I_n(1 / k) = |F_n^{1 / k}|$ of a unit fraction
$1 / k$ over $\mathbb{Q}$ when $0 < k \le n$:
$I_n(1 / k) = n \sum_{j=1}^{\lfloor n / k \rfloor} \frac{\varphi(j)}{j} -
k \Phi(\lfloor n / k \rfloor) -
\sum_{j=1}^{\lfloor n / k \rfloor} \sum_{d \mid j} \mu(d)\{n / d\}$. -/
theorem cast_fareyRank_one_div {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (fareyRank n (1 / (k : ℚ)) : ℚ) =
      (n : ℚ) * ∑ j ∈ Finset.Icc 1 (n / k), (j.totient : ℚ) / (j : ℚ) -
        (k : ℚ) * (Nat.totientPartialSum (n / k) : ℚ) -
        ∑ j ∈ Finset.Icc 1 (n / k),
          ∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  have hm_pos : 0 < n / k := Nat.div_pos hkn hk
  have hm_le : n / k ≤ n := Nat.div_le_self n k
  rw [fareyRank_one_div_eq_sum hk, Nat.cast_sum]
  have hcongr : ∑ j ∈ Finset.Icc 1 (n / k), (fareyLtNumCount n (1 / (k : ℚ)) j : ℚ) =
      ∑ j ∈ Finset.Icc 1 (n / k),
        ((fareyNumCount n j : ℚ) - (if 1 = j then 1 else 0) -
          ((k : ℚ) - 1) * (j.totient : ℚ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj_le⟩
    have hjk : j * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hj_le
    have hZ := congrArg (Int.cast : ℤ → ℚ) (intCast_fareyLtNumCount_one_div_eq_sub hj1 hk hjk)
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ite,
      Int.cast_zero] using hZ
  have hdelta : (∑ j ∈ Finset.Icc 1 (n / k), if 1 = j then (1 : ℚ) else 0) = 1 := by
    have h1mem : 1 ∈ Finset.Icc 1 (n / k) := Finset.mem_Icc.mpr ⟨le_rfl, hm_pos⟩
    rw [Finset.sum_eq_single 1 (fun j _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd h1mem hnot)]
    simp
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hdelta,
    sum_Icc_cast_fareyNumCount_of_le hm_pos hm_le, ← Finset.mul_sum, ← Nat.cast_sum,
    ← Nat.totientPartialSum_def]
  ring

/-- Specialization of `Rat.cast_fareyRank_one_div` when
$\mathrm{lcm}(1, \dots, \lfloor n / k \rfloor)$ divides $n$: for $0 < k \le n$,
$I_n(1 / k) = n \sum_{j=1}^{\lfloor n / k \rfloor} \frac{\varphi(j)}{j} -
k \Phi(\lfloor n / k \rfloor)$. -/
theorem cast_fareyRank_one_div_of_lcm_dvd {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hdvd : (Finset.Icc 1 (n / k)).lcm id ∣ n) :
    (fareyRank n (1 / (k : ℚ)) : ℚ) =
      (n : ℚ) * ∑ j ∈ Finset.Icc 1 (n / k), (j.totient : ℚ) / (j : ℚ) -
        (k : ℚ) * (Nat.totientPartialSum (n / k) : ℚ) := by
  rw [cast_fareyRank_one_div hk hkn,
    Nat.sum_Icc_divisors_moebius_fract_eq_zero_of_lcm_dvd hdvd, sub_zero]

/-! ### Progression Identities Along Multiples of $\mathrm{lcm}(1, \dots, c)$ -/

private lemma lcm_Icc_pos (c : ℕ) : 0 < (Finset.Icc 1 c).lcm id := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  simp only [id_eq] at hx0
  omega

/-- Linear progression identity for unit-fraction Farey ranks along multiples of
$\mathrm{lcm}(1, \dots, c)$: for $c > 0$, $k > 0$, $p \in \mathbb{N}$, and
$k' = k + p\,\mathrm{lcm}(1, \dots, c)$,
$I_{c k'}(1 / k') = I_{c k}(1 / k) + (k' - k)\bigl(c \sum_{j=1}^c \frac{\varphi(j)}{j} -
\Phi(c)\bigr)$. -/
theorem cast_fareyRank_mul_one_div_add_lcm {c k : ℕ} (hc : 0 < c) (hk : 0 < k) (p : ℕ) :
    let k' := k + p * (Finset.Icc 1 c).lcm id
    (fareyRank (c * k') (1 / (k' : ℚ)) : ℚ) =
      (fareyRank (c * k) (1 / (k : ℚ)) : ℚ) +
        ((k' : ℚ) - (k : ℚ)) *
          ((c : ℚ) * ∑ j ∈ Finset.Icc 1 c, (j.totient : ℚ) / (j : ℚ) -
            (Nat.totientPartialSum c : ℚ)) := by
  intro k'
  have hk' : 0 < k' := lt_of_lt_of_le hk (Nat.le_add_right k _)
  have hk_le : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  have hk'_le : k' ≤ c * k' := Nat.le_mul_of_pos_left k' hc
  have hdiv_k : (c * k) / k = c := Nat.mul_div_left c hk
  have hdiv_k' : (c * k') / k' = c := Nat.mul_div_left c hk'
  have hmul_shift : c * k' = c * k + (c * p) * (Finset.Icc 1 c).lcm id := by
    dsimp only [k']
    ring
  have hfract : ∑ j ∈ Finset.Icc 1 c,
        ∑ d ∈ j.divisors,
          (ArithmeticFunction.moebius d : ℚ) * Int.fract (((c * k' : ℕ) : ℚ) / (d : ℚ)) =
      ∑ j ∈ Finset.Icc 1 c,
        ∑ d ∈ j.divisors,
          (ArithmeticFunction.moebius d : ℚ) * Int.fract (((c * k : ℕ) : ℚ) / (d : ℚ)) := by
    rw [hmul_shift]
    exact Nat.sum_Icc_divisors_moebius_fract_add_lcm c (c * k) (c * p)
  rw [cast_fareyRank_one_div hk' hk'_le, cast_fareyRank_one_div hk hk_le,
    hdiv_k', hdiv_k, hfract, Nat.cast_mul, Nat.cast_mul]
  ring

/-- Integer difference identity for unit-fraction Farey ranks: for $c > 0$, $k > 0$, $p > 0$, and
$k' = k + p\,\mathrm{lcm}(1, \dots, c)$,
$I_{c k'}(1 / k') - I_{c k}(1 / k) = I_{c (k' - k)}(1 / (k' - k))$. -/
theorem intCast_fareyRank_mul_one_div_sub_eq {c k p : ℕ} (hc : 0 < c) (hk : 0 < k) (hp : 0 < p) :
    let k' := k + p * (Finset.Icc 1 c).lcm id
    (fareyRank (c * k') (1 / (k' : ℚ)) : ℤ) - (fareyRank (c * k) (1 / (k : ℚ)) : ℤ) =
      (fareyRank (c * (k' - k)) (1 / ((k' - k : ℕ) : ℚ)) : ℤ) := by
  intro k'
  set d := k' - k
  have hd_eq : d = p * (Finset.Icc 1 c).lcm id := Nat.add_sub_cancel_left k _
  have hd_pos : 0 < d := hd_eq ▸ Nat.mul_pos hp (lcm_Icc_pos c)
  have hd_le : d ≤ c * d := Nat.le_mul_of_pos_left d hc
  have hdiv_d : (c * d) / d = c := Nat.mul_div_left c hd_pos
  have hdvd : (Finset.Icc 1 ((c * d) / d)).lcm id ∣ c * d := by
    rw [hdiv_d, hd_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ p) c
  have hrhs := cast_fareyRank_one_div_of_lcm_dvd hd_pos hd_le hdvd
  rw [hdiv_d, Nat.cast_mul] at hrhs
  have hlhs := cast_fareyRank_mul_one_div_add_lcm hc hk p
  have hd_cast : (d : ℚ) = (k' : ℚ) - (k : ℚ) := by
    dsimp only [d, k']
    rw [Nat.cast_sub (Nat.le_add_right k _)]
  have hQ : (((fareyRank (c * k') (1 / (k' : ℚ)) : ℤ) -
        (fareyRank (c * k) (1 / (k : ℚ)) : ℤ) : ℤ) : ℚ) =
      ((fareyRank (c * d) (1 / (d : ℚ)) : ℤ) : ℚ) := by
    push_cast
    rw [hlhs, hrhs, hd_cast]
    ring
  exact Int.cast_injective hQ

/-- Natural-number difference identity for unit-fraction Farey ranks: for $c > 0$, $k > 0$,
$p > 0$, and $k' = k + p\,\mathrm{lcm}(1, \dots, c)$,
$I_{c k'}(1 / k') - I_{c k}(1 / k) = I_{c (k' - k)}(1 / (k' - k))$. -/
theorem fareyRank_mul_one_div_sub_eq {c k p : ℕ} (hc : 0 < c) (hk : 0 < k) (hp : 0 < p) :
    let k' := k + p * (Finset.Icc 1 c).lcm id
    fareyRank (c * k') (1 / (k' : ℚ)) - fareyRank (c * k) (1 / (k : ℚ)) =
      fareyRank (c * (k' - k)) (1 / ((k' - k : ℕ) : ℚ)) := by
  intro k'
  have hZ := intCast_fareyRank_mul_one_div_sub_eq hc hk hp
  dsimp only [k'] at hZ ⊢
  omega

/-- Normalized ratio identity for unit-fraction Farey ranks: for $c > 0$, $k > 0$, $p > 0$, and
$k' = k + p\,\mathrm{lcm}(1, \dots, c)$,
$\frac{I_{c (k' - k)}(1 / (k' - k))}{k' - k} = c \sum_{j=1}^c \frac{\varphi(j)}{j} - \Phi(c)$. -/
theorem cast_fareyRank_mul_one_div_div_eq {c k p : ℕ} (hc : 0 < c) (hk : 0 < k) (hp : 0 < p) :
    let k' := k + p * (Finset.Icc 1 c).lcm id
    (fareyRank (c * (k' - k)) (1 / ((k' - k : ℕ) : ℚ)) : ℚ) / ((k' : ℚ) - (k : ℚ)) =
      (c : ℚ) * ∑ j ∈ Finset.Icc 1 c, (j.totient : ℚ) / (j : ℚ) -
        (Nat.totientPartialSum c : ℚ) := by
  intro k'
  have hlhs := cast_fareyRank_mul_one_div_add_lcm hc hk p
  have hsub := congrArg (Int.cast : ℤ → ℚ) (intCast_fareyRank_mul_one_div_sub_eq hc hk hp)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at hsub
  dsimp only [k'] at hlhs hsub ⊢
  have hpos : 0 < p * (Finset.Icc 1 c).lcm id := Nat.mul_pos hp (lcm_Icc_pos c)
  have hne : ((k + p * (Finset.Icc 1 c).lcm id : ℕ) : ℚ) - (k : ℚ) ≠ 0 := by
    have hgt : (k : ℚ) < ((k + p * (Finset.Icc 1 c).lcm id : ℕ) : ℚ) :=
      Nat.cast_lt.mpr (by omega)
    linarith
  rw [div_eq_iff hne, ← hsub, hlhs]
  ring

/-! ### Concrete Unit-Fraction Rank Benchmarks -/

/-- In $F_5$, there are $4$ fractions strictly less than $1 / 2$
($1 / 5$, $1 / 4$, $1 / 3$, and $2 / 5$), so $I_5(1 / 2) = 4$. -/
theorem fareyRank_five_one_half : fareyRank 5 (1 / 2) = 4 := by
  rw [fareyRank_def, posFareyLtFinset_def, posFareyFinset_five]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  norm_num

/-- In $F_8$, there are $6$ fractions strictly less than $1 / 3$
($1 / 8$, $1 / 7$, $1 / 6$, $1 / 5$, $1 / 4$, and $2 / 7$), so $I_8(1 / 3) = 6$. -/
theorem fareyRank_eight_one_third : fareyRank 8 (1 / 3) = 6 := by
  rw [fareyRank_def, posFareyLtFinset_def, posFareyFinset_eight]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  norm_num

/-- In $F_4$, there are $2$ fractions strictly less than $1 / 2$ ($1 / 4$ and $1 / 3$), so
$I_4(1 / 2) = 2$. -/
theorem fareyRank_four_one_half : fareyRank 4 (1 / 2) = 2 := by
  have hQ := cast_fareyRank_one_div_of_lcm_dvd (k := 2) (n := 4)
    (by decide) (by decide) (by decide)
  have hIcc : Finset.Icc 1 (4 / 2) = {1, 2} := by decide
  have htot1 : Nat.totient 1 = 1 := by decide
  have htot2 : Nat.totient 2 = 1 := by decide
  have hphi : Nat.totientPartialSum (4 / 2) = 2 := by
    rw [show 4 / 2 = 2 by decide, Nat.totientPartialSum_succ, Nat.totientPartialSum_one, htot2]
  rw [hIcc, Finset.sum_pair (by decide), htot1, htot2, hphi] at hQ
  norm_num at hQ
  exact_mod_cast hQ

end Rat

end Papers.arxiv_2404_08283
