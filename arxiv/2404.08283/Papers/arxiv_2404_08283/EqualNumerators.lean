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

public import Papers.arxiv_2404_08283.Defs

/-!
# Farey Fractions with Equal Numerators

This module formalizes all analytical formulas and identities for equal-numerator counts
$\mathcal{N}_n(h)$ and unit-fraction truncated counts $\mathcal{N}_n^{1 / k}(h)$ in the positive
Farey sequence $F_n = \mathcal{F}(n) \setminus \{0\}$:

- **Reciprocal-shift bijection and interval numerator counts**: defines the reciprocal-shift map
  `Rat.fareyRecipShift` ($t / h \mapsto h / (h k - t) = 1 / (k - t / h)$), constructs the bundled
  bijection `Rat.fareyRecipShiftEquiv` between denominator-$h$ fractions in $F_n$ and numerator-$h$
  fractions in $F_n \cap (1 / k, 1 / (k - 1)]$ when $k h - 1 \le n$, and proves both the full
  unit-interval count $\varphi(h)$ and the midpoint $2 / (2 k - 1)$ lower-half and upper-half
  counts $\varphi(h) / 2$ for $h > 2$.
- **Exact Möbius--fractional-part formula for $\mathcal{N}_n(h)$**: proves
  `Rat.cast_fareyNumCount` and its sharp $h \le n$ extension `Rat.cast_fareyNumCount_of_le`:
  $\mathcal{N}_n(h) = n \frac{\varphi(h)}{h} - \varphi(h) - \sum_{d \mid h} \mu(d)\{n / d\} +
  \delta_{1, h}$.
- **Prime-power, shift, and doubling formulas**: derives the prime-power ceiling formula
  $\mathcal{N}_n(p^m) = \lceil (n - p^m)(1 - 1 / p) \rceil$ (`Rat.intCast_fareyNumCount_prime_pow`)
  together with its fractional-part and floor decompositions, the shift identity
  $\mathcal{N}_{n + p h}(h) = \mathcal{N}_n(h) + p \varphi(h)$ (`Rat.fareyNumCount_add_mul`), and
  the even/odd doubling recurrence for $\mathcal{N}_n(2 h)$ (`Rat.cast_fareyNumCount_two_mul`) with
  worked $F_5$ and $F_8$ evaluations.
- **Cumulative, unit-truncated, and full summatory identities**: proves the cumulative formula for
  $\sum_{h=1}^m \mathcal{N}_n(h)$ (`Rat.sum_Icc_cast_fareyNumCount`), the truncated unit-fraction
  formula for $\mathcal{N}_n^{1 / k}(h)$ (`Rat.cast_fareyLtNumCount_one_div` and its sharp
  $h k \le n$ form `Rat.cast_fareyLtNumCount_one_div_of_mul_le`), and the total count and
  weighted numerator-sum identities $\sum_{h=1}^n \mathcal{N}_n(h) = \sum_{i=1}^n \varphi(i)$ and
  $\sum_{h=1}^n h \mathcal{N}_n(h) = \frac{1}{2}(1 + \sum_{i=1}^n i \varphi(i))$.

## Main declarations

- `Rat.fareyRecipShift`, `Rat.fareyRecipShift_div`, `Rat.fareyRecipShift_one_half`,
  `Rat.fareyRecipShiftEquiv`, `Rat.val_fareyRecipShiftEquiv_apply`,
  `Rat.val_fareyRecipShiftEquiv_symm_apply`, `Rat.card_posFareyFinset_filter_den_eq`
- `Rat.card_posFareyFinset_Ioc_unit_filter_num_eq`,
  `Rat.card_posFareyFinset_Ioo_unit_filter_num_eq`
- `Rat.cast_card_posFareyFinset_Ioc_two_div_filter_num_eq`,
  `Rat.card_posFareyFinset_Ioc_two_div_filter_num_eq`,
  `Rat.cast_card_posFareyFinset_Ioo_two_div_filter_num_eq`,
  `Rat.card_posFareyFinset_Ioo_two_div_filter_num_eq`
- `Rat.cast_card_posFareyFinset_Icc_two_div_unit_filter_num_eq`,
  `Rat.card_posFareyFinset_Icc_two_div_unit_filter_num_eq`,
  `Rat.cast_card_posFareyFinset_Ioc_two_div_unit_filter_num_eq`,
  `Rat.card_posFareyFinset_Ioc_two_div_unit_filter_num_eq`,
  `Rat.cast_card_posFareyFinset_Ico_two_div_unit_filter_num_eq`,
  `Rat.card_posFareyFinset_Ico_two_div_unit_filter_num_eq`
- `Rat.cast_fareyNumCount_of_le`, `Rat.cast_fareyNumCount`
- `Rat.cast_fareyNumCount_prime_pow`, `Rat.intCast_fareyNumCount_prime_pow_eq_sub_floor`,
  `Rat.intCast_fareyNumCount_prime_pow`
- `Rat.fareyNumCount_add_mul`
- `Rat.cast_fareyNumCount_two_mul_of_even`, `Rat.fareyNumCount_two_mul_add_totient_of_even`,
  `Rat.cast_fareyNumCount_two_mul_of_odd`, `Rat.cast_fareyNumCount_two_mul`
- `Rat.cast_fareyNumCount_five_three_eq`, `Rat.fareyNumCount_five_add_mul_three`,
  `Rat.cast_fareyNumCount_eight_two_mul_two`, `Rat.floorModTwo_eight`,
  `Rat.floorModTwo_eight_div_three`, `Rat.cast_fareyNumCount_eight_two_mul_three`
- `Rat.sum_Icc_cast_fareyNumCount_of_le`, `Rat.sum_Icc_cast_fareyNumCount`
- `Rat.intCast_fareyLtNumCount_one_div_eq_sub`,
  `Rat.cast_fareyLtNumCount_one_div_of_mul_le`, `Rat.cast_fareyLtNumCount_one_div`
- `Rat.sum_Icc_fareyNumCount_eq_sum_totient`, `Rat.two_mul_sum_Icc_mul_fareyNumCount`,
  `Rat.sum_Icc_mul_fareyNumCount_eq_half`

## Source correspondence

- `main.tex` (Section 2, `\label{sec1}`, lines 65–279):
  - `\label{lema1}` and `\label{map}` (lines 67–82): `Rat.fareyRecipShift`,
    `Rat.fareyRecipShift_div`, `Rat.fareyRecipShift_one_half`, `Rat.fareyRecipShiftEquiv`,
    `Rat.val_fareyRecipShiftEquiv_apply`, `Rat.val_fareyRecipShiftEquiv_symm_apply`,
    `Rat.card_posFareyFinset_filter_den_eq`,
    `Rat.card_posFareyFinset_Ioc_unit_filter_num_eq`,
    `Rat.card_posFareyFinset_Ioo_unit_filter_num_eq`,
    `Rat.cast_card_posFareyFinset_Ioc_two_div_filter_num_eq`,
    `Rat.card_posFareyFinset_Ioc_two_div_filter_num_eq`,
    `Rat.cast_card_posFareyFinset_Ioo_two_div_filter_num_eq`,
    `Rat.card_posFareyFinset_Ioo_two_div_filter_num_eq`,
    `Rat.cast_card_posFareyFinset_Icc_two_div_unit_filter_num_eq`,
    `Rat.card_posFareyFinset_Icc_two_div_unit_filter_num_eq`,
    `Rat.cast_card_posFareyFinset_Ioc_two_div_unit_filter_num_eq`,
    `Rat.card_posFareyFinset_Ioc_two_div_unit_filter_num_eq`,
    `Rat.cast_card_posFareyFinset_Ico_two_div_unit_filter_num_eq`,
    `Rat.card_posFareyFinset_Ico_two_div_unit_filter_num_eq`.
  - `\label{N_n(h)}` (lines 84–109): `Rat.cast_fareyNumCount_of_le`, `Rat.cast_fareyNumCount`.
  - `\label{primepower}` (lines 111–139): `Rat.cast_fareyNumCount_prime_pow`,
    `Rat.intCast_fareyNumCount_prime_pow_eq_sub_floor`, `Rat.intCast_fareyNumCount_prime_pow`.
  - `\label{corN}` (lines 141–153): `Rat.fareyNumCount_add_mul`.
  - `\label{corheven}` (lines 157–188): `Rat.cast_fareyNumCount_two_mul_of_even`,
    `Rat.fareyNumCount_two_mul_add_totient_of_even`, `Rat.cast_fareyNumCount_two_mul_of_odd`,
    `Rat.cast_fareyNumCount_two_mul`.
  - Worked $F_5$ and $F_8$ illustrations (lines 229–244): `Rat.cast_fareyNumCount_five_three_eq`,
    `Rat.fareyNumCount_five_add_mul_three`, `Rat.cast_fareyNumCount_eight_two_mul_two`,
    `Rat.floorModTwo_eight`, `Rat.floorModTwo_eight_div_three`,
    `Rat.cast_fareyNumCount_eight_two_mul_three`.
  - `\label{sumN}` (lines 247–257): `Rat.sum_Icc_cast_fareyNumCount_of_le`,
    `Rat.sum_Icc_cast_fareyNumCount`.
  - `\label{corN1k}` (lines 259–271): `Rat.intCast_fareyLtNumCount_one_div_eq_sub`,
    `Rat.cast_fareyLtNumCount_one_div_of_mul_le`, `Rat.cast_fareyLtNumCount_one_div`.
  - Total and numerator-weighted summatory identities (lines 273–277):
    `Rat.sum_Icc_fareyNumCount_eq_sum_totient`, `Rat.two_mul_sum_Icc_mul_fareyNumCount`,
    `Rat.sum_Icc_mul_fareyNumCount_eq_half`.

-/

public section

namespace Papers.arxiv_2404_08283

namespace Rat

/-! ### Reciprocal-Shift Map and Unit-Interval Numerator Counts -/

/-- The reciprocal-shift transformation $r \mapsto 1 / (k - r)$ on $\mathbb{Q}$, sending a reduced
fraction $t / h \in (0, 1]$ to $h / (h k - t) \in (1 / k, 1 / (k - 1)]$ for $k > 1$. -/
def fareyRecipShift (k : ℕ) (r : ℚ) : ℚ :=
  1 / ((k : ℚ) - r)

/-- Definitional unfolding of `Rat.fareyRecipShift`. -/
theorem fareyRecipShift_def (k : ℕ) (r : ℚ) : fareyRecipShift k r = 1 / ((k : ℚ) - r) := by
  rfl

@[simp, grind =]
theorem fareyRecipShift_zero (k : ℕ) : fareyRecipShift k 0 = (k : ℚ)⁻¹ := by
  simp [fareyRecipShift_def]

/-- On a ratio $t / h$ with $h > 0$, `Rat.fareyRecipShift k (t / h)` equals $h / (h k - t)$. -/
theorem fareyRecipShift_div (k t : ℕ) {h : ℕ} (hh : 0 < h) :
    fareyRecipShift k ((t : ℚ) / (h : ℚ)) = (h : ℚ) / ((h : ℚ) * (k : ℚ) - (t : ℚ)) := by
  have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  rw [fareyRecipShift_def]
  have hsub : (k : ℚ) - (t : ℚ) / (h : ℚ) = ((h : ℚ) * (k : ℚ) - (t : ℚ)) / (h : ℚ) := by
    field_simp [hh0]
  rw [hsub, one_div_div]

/-- For $k \ge 1$, `Rat.fareyRecipShift k` maps the midpoint $1 / 2$ to $2 / (2 k - 1)$. -/
theorem fareyRecipShift_one_half {k : ℕ} (hk : 1 ≤ k) :
    fareyRecipShift k (1 / 2) = 2 / ((2 * k - 1 : ℕ) : ℚ) := by
  have hcast : ((2 * k - 1 : ℕ) : ℚ) = 2 * (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  rw [fareyRecipShift_def, hcast]
  have hne : (2 : ℚ) * (k : ℚ) - 1 ≠ 0 := by
    have hkQ : (1 : ℚ) ≤ (k : ℚ) := Nat.one_le_cast.mpr hk
    linarith
  field_simp [hne]

private lemma fareyRecipShift_le_iff {k : ℕ} {r₁ r₂ : ℚ} (hr₁ : r₁ < (k : ℚ))
    (hr₂ : r₂ < (k : ℚ)) :
    fareyRecipShift k r₁ ≤ fareyRecipShift k r₂ ↔ r₁ ≤ r₂ := by
  rw [fareyRecipShift_def, fareyRecipShift_def,
    one_div_le_one_div (sub_pos.mpr hr₁) (sub_pos.mpr hr₂)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma coprime_mul_sub_of_coprime {h k t : ℕ} (ht : t ≤ k * h) (hcop : t.Coprime h) :
    h.Coprime (k * h - t) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd h (k * h - t)
  have hg_h : g ∣ h := Nat.gcd_dvd_left h (k * h - t)
  have hg_sub : g ∣ k * h - t := Nat.gcd_dvd_right h (k * h - t)
  have hg_add : g ∣ (k * h - t) + t := by
    rw [Nat.sub_add_cancel ht]
    exact dvd_mul_of_dvd_right hg_h k
  have hg_t : g ∣ t := (Nat.dvd_add_right hg_sub).mp hg_add
  exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hg_t hg_h)

private lemma fareyRecipShift_mem_filter {k n h : ℕ} (hk : 1 < k) (hh : 0 < h)
    (hn : k * h - 1 ≤ n) {r : ℚ} (hr : r ∈ (posFareyFinset n).filter fun r ↦ r.den = h) :
    fareyRecipShift k r ∈ (posFareyFinset n).filter fun s ↦
      1 / (k : ℚ) < s ∧ s ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ s.num = (h : ℤ) := by
  rcases Finset.mem_filter.mp hr with ⟨hrF, hr_den⟩
  rcases mem_posFareyFinset.mp hrF with ⟨⟨hr0, hr1⟩, _⟩
  set t := r.num.natAbs
  have hnum_pos : 0 < r.num := num_pos_of_mem_posFareyFinset hrF
  have ht_cast : (t : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
  have ht_pos : 0 < t := by omega
  have ht_le_h : t ≤ h := by
    have hle := num_le_den_of_mem_posFareyFinset hrF
    rw [hr_den, ← ht_cast] at hle
    exact Int.ofNat_le.mp hle
  have hcop_th : t.Coprime h := by
    have hred := r.reduced
    rwa [hr_den] at hred
  have hr_eq : r = (t : ℚ) / (h : ℚ) := by
    have hQ : (t : ℚ) = (r.num : ℚ) := by exact_mod_cast ht_cast
    rw [hQ, ← hr_den, r.num_div_den]
  have ht_le_kh : t ≤ k * h := ht_le_h.trans (Nat.le_mul_of_pos_left h (by omega))
  set m := k * h - t
  have hm_ge_h : h ≤ m := by
    have h2 : 2 * h ≤ k * h := Nat.mul_le_mul_right h hk
    omega
  have hm_pos : 0 < m := lt_of_lt_of_le hh hm_ge_h
  have hm_le_n : m ≤ n := by omega
  have hcop_hm : h.Coprime m := coprime_mul_sub_of_coprime ht_le_kh hcop_th
  have hshift_eq : fareyRecipShift k r = (h : ℚ) / (m : ℚ) := by
    rw [hr_eq, fareyRecipShift_div k t hh]
    congr 1
    rw [Nat.cast_sub ht_le_kh, Nat.cast_mul, mul_comm]
  have hmemF : fareyRecipShift k r ∈ posFareyFinset n := by
    rw [hshift_eq]
    exact (div_mem_posFareyFinset_iff hh hm_pos hcop_hm).mpr ⟨hm_ge_h, hm_le_n⟩
  have hnum_eq : (fareyRecipShift k r).num = (h : ℤ) := by
    rw [hshift_eq]
    exact num_natCast_div_natCast_of_coprime hm_pos hcop_hm
  have hk1_cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk.le, Nat.cast_one]
  have hk1_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hkr_pos : (0 : ℚ) < (k : ℚ) - r := by
    have hkQ : (1 : ℚ) < (k : ℚ) := Nat.one_lt_cast.mpr hk
    linarith
  have hgt : 1 / (k : ℚ) < fareyRecipShift k r := by
    rw [fareyRecipShift_def]
    exact one_div_lt_one_div_of_lt hkr_pos (by linarith)
  have hle : fareyRecipShift k r ≤ 1 / ((k - 1 : ℕ) : ℚ) := by
    rw [fareyRecipShift_def]
    exact one_div_le_one_div_of_le hk1_pos (by rw [hk1_cast]; linarith)
  exact Finset.mem_filter.mpr ⟨hmemF, hgt, hle, hnum_eq⟩

private lemma fareyRecipShiftInv_mem_filter {k n h : ℕ} (hk : 1 < k) (hh : 0 < h)
    (hn : k * h - 1 ≤ n) {s : ℚ}
    (hs : s ∈ (posFareyFinset n).filter fun s ↦
      1 / (k : ℚ) < s ∧ s ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ s.num = (h : ℤ)) :
    (k : ℚ) - 1 / s ∈ (posFareyFinset n).filter fun r ↦ r.den = h := by
  rcases Finset.mem_filter.mp hs with ⟨hsF, hs_gt, hs_le, hs_num⟩
  set m := s.den
  have hm_pos : 0 < m := s.den_pos
  have hcop_hm : h.Coprime m := by
    have hred := s.reduced
    rwa [hs_num, Int.natAbs_natCast] at hred
  have hs_eq : s = (h : ℚ) / (m : ℚ) := by
    have hQ : (s.num : ℚ) = (h : ℚ) := by exact_mod_cast hs_num
    rw [← hQ, s.num_div_den]
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have hk1Q : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hm_lt_kh : m < k * h := by
    rw [hs_eq, div_lt_div_iff₀ hkQ hmQ] at hs_gt
    have hQ : (m : ℚ) < (k : ℚ) * (h : ℚ) := by linarith
    exact_mod_cast hQ
  have hm_ge_k1h : (k - 1) * h ≤ m := by
    rw [hs_eq, div_le_div_iff₀ hmQ hk1Q] at hs_le
    have hQ : ((k - 1 : ℕ) : ℚ) * (h : ℚ) ≤ (m : ℚ) := by linarith
    exact_mod_cast hQ
  set t := k * h - m
  have ht_pos : 0 < t := by omega
  have ht_le_h : t ≤ h := by
    have hk_sub : (k - 1) * h + h = k * h := by
      calc
        (k - 1) * h + h = (k - 1 + 1) * h := by ring
        _ = k * h := by rw [Nat.sub_add_cancel hk.le]
    omega
  have hcop_th : t.Coprime h := (coprime_mul_sub_of_coprime hm_lt_kh.le hcop_hm.symm).symm
  have hinv_eq : (k : ℚ) - 1 / s = (t : ℚ) / (h : ℚ) := by
    have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
    rw [hs_eq, one_div_div]
    have htQ : (t : ℚ) = (k : ℚ) * (h : ℚ) - (m : ℚ) := by
      rw [Nat.cast_sub hm_lt_kh.le, Nat.cast_mul]
    rw [htQ]
    field_simp [hh0]
  have hh_le_n : h ≤ n := by
    have h2 : 2 * h ≤ k * h := Nat.mul_le_mul_right h hk
    omega
  rw [hinv_eq]
  exact Finset.mem_filter.mpr
    ⟨(div_mem_posFareyFinset_iff ht_pos hh hcop_th).mpr ⟨ht_le_h, hh_le_n⟩,
      den_natCast_div_natCast_of_coprime hh hcop_th⟩

/-- For $k > 1$, $h > 0$, and $k h - 1 \le n$, `Rat.fareyRecipShift k` restricts to a bijection
between the fractions in $F_n$ with denominator $h$ and the fractions in
$F_n \cap (1 / k, 1 / (k - 1)]$ with numerator $h$. -/
def fareyRecipShiftEquiv {k n h : ℕ} (hk : 1 < k) (hh : 0 < h) (hn : k * h - 1 ≤ n) :
    {r // r ∈ (posFareyFinset n).filter fun r ↦ r.den = h} ≃
      {s // s ∈ (posFareyFinset n).filter fun s ↦
        1 / (k : ℚ) < s ∧ s ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ s.num = (h : ℤ)} where
  toFun r := ⟨fareyRecipShift k r.1, fareyRecipShift_mem_filter hk hh hn r.2⟩
  invFun s := ⟨(k : ℚ) - 1 / s.1, fareyRecipShiftInv_mem_filter hk hh hn s.2⟩
  left_inv r := by
    ext
    dsimp only
    rw [fareyRecipShift_def, one_div_one_div]
    ring
  right_inv s := by
    ext
    dsimp only
    have hs0 : s.1 ≠ 0 := (mem_posFareyFinset.mp (Finset.mem_filter.mp s.2).1).1.1.ne'
    rw [fareyRecipShift_def]
    field_simp [hs0]
    ring

/-- Forward evaluation of `Rat.fareyRecipShiftEquiv`. -/
theorem val_fareyRecipShiftEquiv_apply {k n h : ℕ} (hk : 1 < k) (hh : 0 < h)
    (hn : k * h - 1 ≤ n) (r : {r // r ∈ (posFareyFinset n).filter fun r ↦ r.den = h}) :
    (fareyRecipShiftEquiv hk hh hn r).1 = fareyRecipShift k r.1 := by
  rfl

/-- Inverse evaluation of `Rat.fareyRecipShiftEquiv`. -/
theorem val_fareyRecipShiftEquiv_symm_apply {k n h : ℕ} (hk : 1 < k) (hh : 0 < h)
    (hn : k * h - 1 ≤ n)
    (s : {s // s ∈ (posFareyFinset n).filter fun s ↦
      1 / (k : ℚ) < s ∧ s ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ s.num = (h : ℤ)}) :
    ((fareyRecipShiftEquiv hk hh hn).symm s).1 = (k : ℚ) - 1 / s.1 := by
  rfl

/-- For $h \le n$, the number of fractions in `Rat.posFareyFinset n` with reduced denominator $h$
equals $\varphi(h)$. -/
theorem card_posFareyFinset_filter_den_eq {n h : ℕ} (hh : h ≤ n) :
    ((posFareyFinset n).filter fun r ↦ r.den = h).card = h.totient := by
  rw [posFareyFinset_eq_sdiff, Rat.card_fareyFinset_sdiff_zero_filter_den_eq hh]

/-- For integers $k > 1$, $h > 0$, and $n \ge k h - 1$, the number of fractions in $F_n$ lying in
$(1 / k, 1 / (k - 1)]$ with reduced numerator $h$ equals $\varphi(h)$. -/
theorem card_posFareyFinset_Ioc_unit_filter_num_eq {k n h : ℕ} (hk : 1 < k) (hh : 0 < h)
    (hn : k * h - 1 ≤ n) :
    ((posFareyFinset n).filter fun r ↦
      1 / (k : ℚ) < r ∧ r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card = h.totient := by
  have hh_le_n : h ≤ n := by
    have h2 : 2 * h ≤ k * h := Nat.mul_le_mul_right h hk
    omega
  rw [← card_posFareyFinset_filter_den_eq hh_le_n]
  simpa only [Fintype.card_coe] using Fintype.card_congr (fareyRecipShiftEquiv hk hh hn).symm

private lemma num_one_div_natCast {m : ℕ} (hm : 0 < m) : (1 / (m : ℚ)).num = 1 := by
  simpa using num_natCast_div_natCast_of_coprime hm (Nat.coprime_one_left m)

private lemma num_two_div_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    (2 / ((2 * k - 1 : ℕ) : ℚ)).num = 2 := by
  have hpos : 0 < 2 * k - 1 := by omega
  have hodd : ¬ 2 ∣ 2 * k - 1 := by omega
  have hcop : Nat.Coprime 2 (2 * k - 1) := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  simpa using num_natCast_div_natCast_of_coprime hpos hcop

/-- For integers $k > 1$, $h > 1$, and $n \ge k h - 1$, the number of fractions in $F_n$ strictly
between $1 / k$ and $1 / (k - 1)$ with reduced numerator $h$ equals $\varphi(h)$. -/
theorem card_posFareyFinset_Ioo_unit_filter_num_eq {k n h : ℕ} (hk : 1 < k) (hh : 1 < h)
    (hn : k * h - 1 ≤ n) :
    ((posFareyFinset n).filter fun r ↦
      1 / (k : ℚ) < r ∧ r < 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card = h.totient := by
  rw [← card_posFareyFinset_Ioc_unit_filter_num_eq hk (by omega) hn]
  congr 1
  ext r
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hrF, h1, h2, hnum⟩ ↦ ⟨hrF, h1, h2.le, hnum⟩,
    fun ⟨hrF, h1, h2, hnum⟩ ↦ ⟨hrF, h1, lt_of_le_of_ne h2 fun heq ↦ ?_, hnum⟩⟩
  rw [heq, num_one_div_natCast (by omega)] at hnum
  omega

private lemma den_one_sub_eq (r : ℚ) : (1 - r).den = r.den := by
  have heq : (1 : ℚ) - r = -r + (1 : ℤ) := by push_cast; ring
  rw [heq, Rat.add_intCast_den, Rat.neg_den]

private lemma card_posFareyFinset_den_eq_le_one_half_and_ge {n h : ℕ} (hh : 2 < h)
    (hhn : h ≤ n) :
    2 * ((posFareyFinset n).filter fun r ↦ r.den = h ∧ r ≤ 1 / 2).card = h.totient ∧
      2 * ((posFareyFinset n).filter fun r ↦ r.den = h ∧ 1 / 2 ≤ r).card = h.totient := by
  set D := (posFareyFinset n).filter fun r ↦ r.den = h
  set L := (posFareyFinset n).filter fun r ↦ r.den = h ∧ r ≤ 1 / 2
  set U := (posFareyFinset n).filter fun r ↦ r.den = h ∧ 1 / 2 ≤ r
  have hD_card : D.card = h.totient := card_posFareyFinset_filter_den_eq hhn
  have hne_half : ∀ r ∈ D, r ≠ 1 / 2 := by
    intro r hr heq
    have hden : r.den = h := (Finset.mem_filter.mp hr).2
    have hhalf_den : (1 / 2 : ℚ).den = 2 := by simp
    rw [heq, hhalf_den] at hden
    omega
  have hpart : L.card + U.card = D.card := by
    have hsplit := D.card_filter_add_card_filter_not (· ≤ (1 / 2 : ℚ))
    have hL_eq : D.filter (· ≤ (1 / 2 : ℚ)) = L := by
      ext r; simp only [D, L, Finset.mem_filter]; tauto
    have hU_eq : D.filter (fun r ↦ ¬ r ≤ (1 / 2 : ℚ)) = U := by
      ext r
      simp only [D, U, Finset.mem_filter, not_le]
      refine ⟨fun ⟨⟨hrF, hden⟩, hgt⟩ ↦ ⟨hrF, hden, hgt.le⟩,
        fun ⟨hrF, hden, hge⟩ ↦ ⟨⟨hrF, hden⟩, lt_of_le_of_ne hge (hne_half r
          (Finset.mem_filter.mpr ⟨hrF, hden⟩)).symm⟩⟩
    rwa [← hL_eq, ← hU_eq]
  have hmem_sub : ∀ {r : ℚ}, r ∈ posFareyFinset n → r.den = h →
      1 - r ∈ posFareyFinset n ∧ (1 - r).den = h := by
    intro r hrF hden
    rcases mem_posFareyFinset.mp hrF with ⟨⟨hr0, hr1⟩, hden_n⟩
    have hr_lt1 : r < 1 := lt_of_le_of_ne hr1 fun h1 ↦ by rw [h1, Rat.den_one] at hden; omega
    exact ⟨mem_posFareyFinset.mpr ⟨⟨by linarith, by linarith⟩, (den_one_sub_eq r).trans_le hden_n⟩,
      (den_one_sub_eq r).trans hden⟩
  have hbij : L.card = U.card := by
    refine Finset.card_bij (fun r _ ↦ 1 - r) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ by linarith)
      (fun s hs ↦ ⟨1 - s, ?_, by ring⟩)
    · rcases Finset.mem_filter.mp hr with ⟨hrF, hden, hle⟩
      exact Finset.mem_filter.mpr ⟨(hmem_sub hrF hden).1, (hmem_sub hrF hden).2, by linarith⟩
    · rcases Finset.mem_filter.mp hs with ⟨hsF, hden, hge⟩
      exact Finset.mem_filter.mpr ⟨(hmem_sub hsF hden).1, (hmem_sub hsF hden).2, by linarith⟩
  exact ⟨by omega, by omega⟩

private lemma two_mul_card_Ioc_two_div_filter_num_eq {k n h : ℕ} (hk : 1 < k) (hh : 2 < h)
    (hn : k * h - 1 ≤ n) :
    2 * ((posFareyFinset n).filter fun r ↦
        1 / (k : ℚ) < r ∧ r ≤ 2 / ((2 * k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card =
      h.totient := by
  have hh_le_n : h ≤ n := by
    have h2 : 2 * h ≤ k * h := Nat.mul_le_mul_right h hk
    omega
  rw [← (card_posFareyFinset_den_eq_le_one_half_and_ge hh hh_le_n).1]
  congr 1
  symm
  refine Finset.card_bij (fun r _ ↦ fareyRecipShift k r)
    (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun s hs ↦ ?_)
  · rcases Finset.mem_filter.mp hr with ⟨hrF, hden, hle_half⟩
    have himg := fareyRecipShift_mem_filter hk (by omega) hn (Finset.mem_filter.mpr ⟨hrF, hden⟩)
    rcases Finset.mem_filter.mp himg with ⟨hF', hgt, _, hnum⟩
    have hr_lt_k : r < (k : ℚ) :=
      (mem_posFareyFinset.mp hrF).1.2.trans_lt (Nat.one_lt_cast.mpr hk)
    have hhalf_lt_k : (1 / 2 : ℚ) < (k : ℚ) := by
      have hkQ : (1 : ℚ) < (k : ℚ) := Nat.one_lt_cast.mpr hk
      linarith
    have hle_mid : fareyRecipShift k r ≤ 2 / ((2 * k - 1 : ℕ) : ℚ) := by
      rw [← fareyRecipShift_one_half hk.le]
      exact (fareyRecipShift_le_iff hr_lt_k hhalf_lt_k).mpr hle_half
    exact Finset.mem_filter.mpr ⟨hF', hgt, hle_mid, hnum⟩
  · have h1 := congrArg (fun x : ℚ ↦ (k : ℚ) - 1 / x) heq
    rw [fareyRecipShift_def, fareyRecipShift_def, one_div_one_div, one_div_one_div] at h1
    linarith
  · rcases Finset.mem_filter.mp hs with ⟨hsF, hgt, hle_mid, hnum⟩
    have hmid_le_unit : 2 / ((2 * k - 1 : ℕ) : ℚ) ≤ 1 / ((k - 1 : ℕ) : ℚ) := by
      have hk1_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      have h2k_pos : (0 : ℚ) < ((2 * k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ h2k_pos hk1_pos]
      have hN : 2 * (k - 1) ≤ 2 * k - 1 := by omega
      have hQ : (2 : ℚ) * ((k - 1 : ℕ) : ℚ) ≤ ((2 * k - 1 : ℕ) : ℚ) := by exact_mod_cast hN
      linarith
    have hpre := fareyRecipShiftInv_mem_filter hk (by omega) hn
      (Finset.mem_filter.mpr ⟨hsF, hgt, hle_mid.trans hmid_le_unit, hnum⟩)
    rcases Finset.mem_filter.mp hpre with ⟨hpreF, hpre_den⟩
    have hs0 : s ≠ 0 := (mem_posFareyFinset.mp hsF).1.1.ne'
    have hshift_inv : fareyRecipShift k ((k : ℚ) - 1 / s) = s := by
      rw [fareyRecipShift_def]
      field_simp [hs0]
      ring
    have hpre_lt_k : (k : ℚ) - 1 / s < (k : ℚ) :=
      (mem_posFareyFinset.mp hpreF).1.2.trans_lt (Nat.one_lt_cast.mpr hk)
    have hhalf_lt_k : (1 / 2 : ℚ) < (k : ℚ) := by
      have hkQ : (1 : ℚ) < (k : ℚ) := Nat.one_lt_cast.mpr hk
      linarith
    have hle_half : (k : ℚ) - 1 / s ≤ 1 / 2 := by
      refine (fareyRecipShift_le_iff hpre_lt_k hhalf_lt_k).mp ?_
      rwa [hshift_inv, fareyRecipShift_one_half hk.le]
    exact ⟨(k : ℚ) - 1 / s, Finset.mem_filter.mpr ⟨hpreF, hpre_den, hle_half⟩, hshift_inv⟩

/-- For integers $k > 1$, $h > 2$, and $n \ge k h - 1$, the number of fractions in $F_n$ lying in
$(1 / k, 2 / (2 k - 1)]$ with reduced numerator $h$ equals $\varphi(h) / 2$ over $\mathbb{Q}$. -/
theorem cast_card_posFareyFinset_Ioc_two_div_filter_num_eq {k n h : ℕ} (hk : 1 < k)
    (hh : 2 < h) (hn : k * h - 1 ≤ n) :
    ((((posFareyFinset n).filter fun r ↦
      1 / (k : ℚ) < r ∧ r ≤ 2 / ((2 * k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card : ℕ) : ℚ) =
      (h.totient : ℚ) / 2 := by
  have hQ := congrArg (Nat.cast : ℕ → ℚ) (two_mul_card_Ioc_two_div_filter_num_eq hk hh hn)
  push_cast at hQ
  linarith

/-- Natural-number form of `Rat.cast_card_posFareyFinset_Ioc_two_div_filter_num_eq`: for $k > 1$,
$h > 2$, and $n \ge k h - 1$, the number of fractions in $F_n \cap (1 / k, 2 / (2 k - 1)]$ with
reduced numerator $h$ equals `h.totient / 2`. -/
theorem card_posFareyFinset_Ioc_two_div_filter_num_eq {k n h : ℕ} (hk : 1 < k) (hh : 2 < h)
    (hn : k * h - 1 ≤ n) :
    ((posFareyFinset n).filter fun r ↦
      1 / (k : ℚ) < r ∧ r ≤ 2 / ((2 * k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card =
      h.totient / 2 := by
  have h2 := two_mul_card_Ioc_two_div_filter_num_eq hk hh hn
  omega

/-- Open-interval rational form of the midpoint numerator count: for $k > 1$, $h > 2$, and
$n \ge k h - 1$, the number of fractions in $F_n$ strictly between $1 / k$ and $2 / (2 k - 1)$
with reduced numerator $h$ equals $\varphi(h) / 2$ over $\mathbb{Q}$. -/
theorem cast_card_posFareyFinset_Ioo_two_div_filter_num_eq {k n h : ℕ} (hk : 1 < k)
    (hh : 2 < h) (hn : k * h - 1 ≤ n) :
    ((((posFareyFinset n).filter fun r ↦
      1 / (k : ℚ) < r ∧ r < 2 / ((2 * k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card : ℕ) : ℚ) =
      (h.totient : ℚ) / 2 := by
  rw [← cast_card_posFareyFinset_Ioc_two_div_filter_num_eq hk hh hn]
  congr 2
  ext r
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hrF, h1, h2, hnum⟩ ↦ ⟨hrF, h1, h2.le, hnum⟩,
    fun ⟨hrF, h1, h2, hnum⟩ ↦ ⟨hrF, h1, lt_of_le_of_ne h2 fun heq ↦ ?_, hnum⟩⟩
  rw [heq, num_two_div_two_mul_sub_one hk.le] at hnum
  omega

private lemma eq_div_two_of_cast_eq_half {c t : ℕ} (h : (c : ℚ) = (t : ℚ) / 2) : c = t / 2 := by
  have hQ : 2 * (c : ℚ) = (t : ℚ) := by linarith
  have hN : 2 * c = t := by exact_mod_cast hQ
  omega

/-- Natural-number form of `Rat.cast_card_posFareyFinset_Ioo_two_div_filter_num_eq` for $k > 1$,
$h > 2$, and $n \ge k h - 1$. -/
theorem card_posFareyFinset_Ioo_two_div_filter_num_eq {k n h : ℕ} (hk : 1 < k) (hh : 2 < h)
    (hn : k * h - 1 ≤ n) :
    ((posFareyFinset n).filter fun r ↦
      1 / (k : ℚ) < r ∧ r < 2 / ((2 * k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card =
      h.totient / 2 :=
  eq_div_two_of_cast_eq_half (cast_card_posFareyFinset_Ioo_two_div_filter_num_eq hk hh hn)

private lemma two_mul_card_Ioc_two_div_unit_filter_num_eq {k n h : ℕ} (hk : 1 < k) (hh : 2 < h)
    (hn : k * h - 1 ≤ n) :
    2 * ((posFareyFinset n).filter fun r ↦
        2 / ((2 * k - 1 : ℕ) : ℚ) < r ∧
          r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card =
      h.totient := by
  set A := (posFareyFinset n).filter fun r ↦
    1 / (k : ℚ) < r ∧ r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)
  set L := (posFareyFinset n).filter fun r ↦
    1 / (k : ℚ) < r ∧ r ≤ 2 / ((2 * k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)
  set U := (posFareyFinset n).filter fun r ↦
    2 / ((2 * k - 1 : ℕ) : ℚ) < r ∧ r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)
  have hmid_gt : 1 / (k : ℚ) < 2 / ((2 * k - 1 : ℕ) : ℚ) := by
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
    have hQ : ((2 * k - 1 : ℕ) : ℚ) < (2 : ℚ) * (k : ℚ) := by
      exact_mod_cast (by omega : 2 * k - 1 < 2 * k)
    linarith
  have hmid_le : 2 / ((2 * k - 1 : ℕ) : ℚ) ≤ 1 / ((k - 1 : ℕ) : ℚ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
    have hQ : (2 : ℚ) * ((k - 1 : ℕ) : ℚ) ≤ ((2 * k - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 2 * (k - 1) ≤ 2 * k - 1)
    linarith
  have hsplit := A.card_filter_add_card_filter_not (· ≤ 2 / ((2 * k - 1 : ℕ) : ℚ))
  have hL_eq : A.filter (· ≤ 2 / ((2 * k - 1 : ℕ) : ℚ)) = L := by
    ext r
    simp only [A, L, Finset.mem_filter]
    exact ⟨fun ⟨⟨hrF, h1, _, hnum⟩, hle⟩ ↦ ⟨hrF, h1, hle, hnum⟩,
      fun ⟨hrF, h1, hle, hnum⟩ ↦ ⟨⟨hrF, h1, hle.trans hmid_le, hnum⟩, hle⟩⟩
  have hU_eq : A.filter (fun r ↦ ¬ r ≤ 2 / ((2 * k - 1 : ℕ) : ℚ)) = U := by
    ext r
    simp only [A, U, Finset.mem_filter, not_le]
    exact ⟨fun ⟨⟨hrF, _, h2, hnum⟩, hgt⟩ ↦ ⟨hrF, hgt, h2, hnum⟩,
      fun ⟨hrF, hgt, h2, hnum⟩ ↦ ⟨⟨hrF, hmid_gt.trans hgt, h2, hnum⟩, hgt⟩⟩
  rw [hL_eq, hU_eq, card_posFareyFinset_Ioc_unit_filter_num_eq hk (by omega) hn] at hsplit
  have h2L : 2 * L.card = h.totient := two_mul_card_Ioc_two_div_filter_num_eq hk hh hn
  omega

/-- Complementary upper-half rational numerator count on $[2 / (2 k - 1), 1 / (k - 1)]$: for
$k > 1$, $h > 2$, and $n \ge k h - 1$, the number of fractions in
$F_n \cap [2 / (2 k - 1), 1 / (k - 1)]$ with reduced numerator $h$ equals $\varphi(h) / 2$ over
$\mathbb{Q}$. -/
theorem cast_card_posFareyFinset_Icc_two_div_unit_filter_num_eq {k n h : ℕ} (hk : 1 < k)
    (hh : 2 < h) (hn : k * h - 1 ≤ n) :
    ((((posFareyFinset n).filter fun r ↦
      2 / ((2 * k - 1 : ℕ) : ℚ) ≤ r ∧
        r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card : ℕ) : ℚ) =
      (h.totient : ℚ) / 2 := by
  have heq : ((posFareyFinset n).filter fun r ↦
        2 / ((2 * k - 1 : ℕ) : ℚ) ≤ r ∧ r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)) =
      (posFareyFinset n).filter fun r ↦
        2 / ((2 * k - 1 : ℕ) : ℚ) < r ∧ r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ) := by
    ext r
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hrF, h1, h2, hnum⟩ ↦ ⟨hrF, lt_of_le_of_ne h1 fun heq ↦ ?_, h2, hnum⟩,
      fun ⟨hrF, h1, h2, hnum⟩ ↦ ⟨hrF, h1.le, h2, hnum⟩⟩
    rw [← heq, num_two_div_two_mul_sub_one hk.le] at hnum
    omega
  rw [heq]
  have hQ := congrArg (Nat.cast : ℕ → ℚ) (two_mul_card_Ioc_two_div_unit_filter_num_eq hk hh hn)
  push_cast at hQ
  linarith

/-- Natural-number form of `Rat.cast_card_posFareyFinset_Icc_two_div_unit_filter_num_eq` for
$k > 1$, $h > 2$, and $n \ge k h - 1$. -/
theorem card_posFareyFinset_Icc_two_div_unit_filter_num_eq {k n h : ℕ} (hk : 1 < k) (hh : 2 < h)
    (hn : k * h - 1 ≤ n) :
    ((posFareyFinset n).filter fun r ↦
      2 / ((2 * k - 1 : ℕ) : ℚ) ≤ r ∧
        r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card =
      h.totient / 2 :=
  eq_div_two_of_cast_eq_half (cast_card_posFareyFinset_Icc_two_div_unit_filter_num_eq hk hh hn)

/-- Complementary upper-half rational numerator count on $(2 / (2 k - 1), 1 / (k - 1)]$: for
$k > 1$, $h > 2$, and $n \ge k h - 1$, the number of fractions in
$F_n \cap (2 / (2 k - 1), 1 / (k - 1)]$ with reduced numerator $h$ equals $\varphi(h) / 2$ over
$\mathbb{Q}$. -/
theorem cast_card_posFareyFinset_Ioc_two_div_unit_filter_num_eq {k n h : ℕ} (hk : 1 < k)
    (hh : 2 < h) (hn : k * h - 1 ≤ n) :
    ((((posFareyFinset n).filter fun r ↦
      2 / ((2 * k - 1 : ℕ) : ℚ) < r ∧
        r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card : ℕ) : ℚ) =
      (h.totient : ℚ) / 2 := by
  have hQ := congrArg (Nat.cast : ℕ → ℚ) (two_mul_card_Ioc_two_div_unit_filter_num_eq hk hh hn)
  push_cast at hQ
  linarith

/-- Natural-number form of `Rat.cast_card_posFareyFinset_Ioc_two_div_unit_filter_num_eq` for
$k > 1$, $h > 2$, and $n \ge k h - 1$. -/
theorem card_posFareyFinset_Ioc_two_div_unit_filter_num_eq {k n h : ℕ} (hk : 1 < k) (hh : 2 < h)
    (hn : k * h - 1 ≤ n) :
    ((posFareyFinset n).filter fun r ↦
      2 / ((2 * k - 1 : ℕ) : ℚ) < r ∧
        r ≤ 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card =
      h.totient / 2 := by
  have h2 := two_mul_card_Ioc_two_div_unit_filter_num_eq hk hh hn
  omega

/-- Half-open $[2 / (2 k - 1), 1 / (k - 1))$ rational numerator count for $k > 1$, $h > 2$, and
$n \ge k h - 1$. -/
theorem cast_card_posFareyFinset_Ico_two_div_unit_filter_num_eq {k n h : ℕ} (hk : 1 < k)
    (hh : 2 < h) (hn : k * h - 1 ≤ n) :
    ((((posFareyFinset n).filter fun r ↦
      2 / ((2 * k - 1 : ℕ) : ℚ) ≤ r ∧
        r < 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card : ℕ) : ℚ) =
      (h.totient : ℚ) / 2 := by
  rw [← cast_card_posFareyFinset_Icc_two_div_unit_filter_num_eq hk hh hn]
  congr 2
  ext r
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hrF, h1, h2, hnum⟩ ↦ ⟨hrF, h1, h2.le, hnum⟩,
    fun ⟨hrF, h1, h2, hnum⟩ ↦ ⟨hrF, h1, lt_of_le_of_ne h2 fun heq ↦ ?_, hnum⟩⟩
  rw [heq, num_one_div_natCast (by omega)] at hnum
  omega

/-- Natural-number form of `Rat.cast_card_posFareyFinset_Ico_two_div_unit_filter_num_eq` for
$k > 1$, $h > 2$, and $n \ge k h - 1$. -/
theorem card_posFareyFinset_Ico_two_div_unit_filter_num_eq {k n h : ℕ} (hk : 1 < k) (hh : 2 < h)
    (hn : k * h - 1 ≤ n) :
    ((posFareyFinset n).filter fun r ↦
      2 / ((2 * k - 1 : ℕ) : ℚ) ≤ r ∧
        r < 1 / ((k - 1 : ℕ) : ℚ) ∧ r.num = (h : ℤ)).card =
      h.totient / 2 :=
  eq_div_two_of_cast_eq_half (cast_card_posFareyFinset_Ico_two_div_unit_filter_num_eq hk hh hn)

/-! ### Exact Möbius--Fractional-Part Formula for $\mathcal{N}_n(h)$ -/

/-- Exact analytical formula for the equal-numerator count $\mathcal{N}_n(h)$ over $\mathbb{Q}$ for
all $0 < h \le n$:
$\mathcal{N}_n(h) = n \frac{\varphi(h)}{h} - \varphi(h) - \sum_{d \mid h} \mu(d)\{n / d\} +
\delta_{1, h}$. -/
theorem cast_fareyNumCount_of_le {n h : ℕ} (hh : 0 < h) (hn : h ≤ n) :
    (fareyNumCount n h : ℚ) =
      (n : ℚ) * ((h.totient : ℚ) / (h : ℚ)) - (h.totient : ℚ) -
        ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) +
        if 1 = h then 1 else 0 := by
  rw [fareyNumCount_eq_card_coprime_Ioc hh hn, Nat.cast_add]
  have hZ := Nat.card_coprime_Ioc_eq_sum_divisors_moebius hh hn
  have hQ : ((((Finset.Ioc h n).filter (h.Coprime ·)).card : ℕ) : ℚ) =
      ∑ d ∈ h.divisors,
        ((ArithmeticFunction.moebius d : ℚ) * ((n / d : ℕ) : ℚ) -
          (ArithmeticFunction.moebius d : ℚ) * ((h / d : ℕ) : ℚ)) := by
    have hcast := congrArg (Int.cast : ℤ → ℚ) hZ
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, mul_sub] using hcast
  rw [hQ, Finset.sum_sub_distrib, Nat.sum_divisors_moebius_mul_natDiv_eq hh n,
    Nat.sum_divisors_moebius_mul_natDiv_eq hh h]
  have hfract_h :
      ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((h : ℚ) / (d : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    obtain ⟨q, hq⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hdiv : (h : ℚ) / (d : ℚ) = ((q : ℤ) : ℚ) := by
      rw [hq]
      push_cast
      field_simp [hd0]
    rw [hdiv, Int.fract_intCast, mul_zero]
  have hmul_h : (h : ℚ) * ((h.totient : ℚ) / (h : ℚ)) = (h.totient : ℚ) :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hh.ne')
  have hite : ((if 1 = h then (1 : ℕ) else 0 : ℕ) : ℚ) = if 1 = h then 1 else 0 := by
    split_ifs <;> simp
  rw [hfract_h, hmul_h, hite]
  ring

/-- Analytical formula for the equal-numerator count $\mathcal{N}_n(h)$ over $\mathbb{Q}$ for
integers $0 < h < n$:
$\mathcal{N}_n(h) = n \frac{\varphi(h)}{h} - \varphi(h) - \sum_{d \mid h} \mu(d)\{n / d\} +
\delta_{1, h}$. -/
theorem cast_fareyNumCount {n h : ℕ} (hh : 0 < h) (hn : h < n) :
    (fareyNumCount n h : ℚ) =
      (n : ℚ) * ((h.totient : ℚ) / (h : ℚ)) - (h.totient : ℚ) -
        ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) +
        if 1 = h then 1 else 0 :=
  cast_fareyNumCount_of_le hh hn.le

/-! ### Prime-Power, Shift, and Doubling Formulas -/

private lemma sum_divisors_prime_pow_moebius_fract {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (n : ℕ) :
    ∑ d ∈ (p ^ m).divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) =
      -Int.fract ((n : ℚ) / (p : ℚ)) := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  have h1mem : 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 1 (fun k hk hne ↦ ?_) (fun hnot ↦ absurd h1mem hnot)]
  · simp [ArithmeticFunction.moebius_apply_prime hp]
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.cast_one, div_one]
      have hnZ : (n : ℚ) = ((n : ℤ) : ℚ) := by simp
      rw [hnZ, Int.fract_intCast, mul_zero]
    · have hk2 : 2 ≤ k := by omega
      have hnsq : ¬ Squarefree (p ^ k) := by
        intro hsq
        have hp2 : p * p ∣ p ^ k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
          rw [pow_add, sq]
          exact dvd_mul_right _ _
        exact hp.not_isUnit (hsq p hp2)
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]

/-- Fractional-part formula for $\mathcal{N}_n(p^m)$ over $\mathbb{Q}$ when $p$ is prime, $m > 0$,
and $p^m < n$:
$\mathcal{N}_n(p^m) = (n - p^m)(1 - 1 / p) + \{n / p\}$. -/
theorem cast_fareyNumCount_prime_pow {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : p ^ m < n) :
    (fareyNumCount n (p ^ m) : ℚ) =
      ((n : ℚ) - (p : ℚ) ^ m) * (1 - 1 / (p : ℚ)) + Int.fract ((n : ℚ) / (p : ℚ)) := by
  have hpm_gt1 : 1 < p ^ m := one_lt_pow₀ hp.one_lt hm.ne'
  have hpm_pos : 0 < p ^ m := by omega
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hite : (if 1 = p ^ m then (1 : ℚ) else 0) = 0 := by simp [hpm_gt1.ne]
  rw [cast_fareyNumCount hpm_pos hn, sum_divisors_prime_pow_moebius_fract hp hm n, hite]
  have htot : ((p ^ m).totient : ℚ) = (p : ℚ) ^ m * (1 - 1 / (p : ℚ)) := by
    rw [Nat.totient_prime_pow hp hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le,
      Nat.cast_one]
    have hpow : (p : ℚ) ^ m = (p : ℚ) ^ (m - 1) * (p : ℚ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hpow]
    field_simp [hp0]
  have hdiv : ((p ^ m).totient : ℚ) / ((p ^ m : ℕ) : ℚ) = 1 - 1 / (p : ℚ) := by
    rw [htot, Nat.cast_pow, mul_div_cancel_left₀ _ (pow_ne_zero m hp0)]
  rw [hdiv, htot]
  ring

/-- Integer floor formula for $\mathcal{N}_n(p^m)$ when $p$ is prime, $m > 0$, and $p^m < n$:
$\mathcal{N}_n(p^m) = n - p^m + p^{m - 1} - \lfloor n / p \rfloor$. -/
theorem intCast_fareyNumCount_prime_pow_eq_sub_floor {p m n : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hn : p ^ m < n) :
    (fareyNumCount n (p ^ m) : ℤ) =
      (n : ℤ) - (p : ℤ) ^ m + (p : ℤ) ^ (m - 1) - ⌊(n : ℚ) / (p : ℚ)⌋ := by
  have hQ := cast_fareyNumCount_prime_pow hp hm hn
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow : (p : ℚ) ^ m / (p : ℚ) = (p : ℚ) ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    field_simp [hp0]
  have hfract : Int.fract ((n : ℚ) / (p : ℚ)) = (n : ℚ) / (p : ℚ) - (⌊(n : ℚ) / (p : ℚ)⌋ : ℚ) :=
    rfl
  have hQ' : ((fareyNumCount n (p ^ m) : ℤ) : ℚ) =
      (((n : ℤ) - (p : ℤ) ^ m + (p : ℤ) ^ (m - 1) - ⌊(n : ℚ) / (p : ℚ)⌋ : ℤ) : ℚ) := by
    push_cast
    rw [hQ, hfract, ← hpow]
    ring
  exact Int.cast_injective hQ'

/-- Ceiling formula for $\mathcal{N}_n(p^m)$ when $p$ is prime, $m > 0$, and $p^m < n$:
$\mathcal{N}_n(p^m) = \lceil (n - p^m)(1 - 1 / p) \rceil$. -/
theorem intCast_fareyNumCount_prime_pow {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hn : p ^ m < n) :
    (fareyNumCount n (p ^ m) : ℤ) = ⌈((n : ℚ) - (p : ℚ) ^ m) * (1 - 1 / (p : ℚ))⌉ := by
  symm
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  have hQ := cast_fareyNumCount_prime_pow hp hm hn
  have hf0 : 0 ≤ Int.fract ((n : ℚ) / (p : ℚ)) := Int.fract_nonneg _
  have hf1 : Int.fract ((n : ℚ) / (p : ℚ)) < 1 := Int.fract_lt_one _
  exact ⟨by linarith, by linarith⟩

/-- Shift periodicity of equal-numerator counts: for $0 < h < n$ and any $p \in \mathbb{N}$,
$\mathcal{N}_{n + p h}(h) = \mathcal{N}_n(h) + p \varphi(h)$. -/
theorem fareyNumCount_add_mul {h n : ℕ} (hh : 0 < h) (hn : h < n) (p : ℕ) :
    fareyNumCount (n + p * h) h = fareyNumCount n h + p * h.totient := by
  have hn' : h < n + p * h := lt_of_lt_of_le hn (Nat.le_add_right n (p * h))
  have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hQ : (fareyNumCount (n + p * h) h : ℚ) =
      ((fareyNumCount n h + p * h.totient : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_mul, cast_fareyNumCount hh hn', cast_fareyNumCount hh hn,
      Nat.sum_divisors_moebius_fract_add_mul h n p, Nat.cast_add, Nat.cast_mul]
    field_simp [hh0]
    ring
  exact Nat.cast_injective hQ

/-- For even $h > 0$ with $h < n / 2$, the equal-numerator count at $2 h$ satisfies
$\mathcal{N}_n(2 h) = \mathcal{N}_n(h) - \varphi(h)$ over $\mathbb{Q}$. -/
theorem cast_fareyNumCount_two_mul_of_even {h n : ℕ} (hh : 0 < h) (hn : (h : ℚ) < (n : ℚ) / 2)
    (hEven : Even h) :
    (fareyNumCount n (2 * h) : ℚ) = (fareyNumCount n h : ℚ) - (h.totient : ℚ) := by
  have h2h_lt : 2 * h < n := by
    have hQ : (2 : ℚ) * (h : ℚ) < (n : ℚ) := by linarith
    exact_mod_cast hQ
  have hh_lt : h < n := by omega
  have h2_dvd : 2 ∣ h := even_iff_two_dvd.mp hEven
  have hh_ge2 : 2 ≤ h := Nat.le_of_dvd hh h2_dvd
  have h2h_pos : 0 < 2 * h := by omega
  have htot : (2 * h).totient = 2 * h.totient :=
    Nat.totient_mul_of_dvd h2_dvd
  have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hratio : ((2 * h).totient : ℚ) / ((2 * h : ℕ) : ℚ) = (h.totient : ℚ) / (h : ℚ) := by
    rw [htot, Nat.cast_mul, Nat.cast_mul]
    field_simp [hh0]
  have hdiv_sum : ∑ d ∈ (2 * h).divisors,
        (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) =
      ∑ d ∈ h.divisors,
        (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
    symm
    refine Finset.sum_subset (Nat.divisors_subset_of_dvd h2h_pos.ne' (dvd_mul_left h 2))
      fun d hd2 hd_not ↦ ?_
    have hd_dvd_2h : d ∣ 2 * h := Nat.dvd_of_mem_divisors hd2
    have hd_not_dvd_h : ¬ d ∣ h := fun hdh ↦ hd_not (Nat.mem_divisors.mpr ⟨hdh, hh.ne'⟩)
    have h2_dvd_d : 2 ∣ d := by
      by_contra h2d
      have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm
      exact hd_not_dvd_h (hcop.dvd_of_dvd_mul_left hd_dvd_2h)
    obtain ⟨c, rfl⟩ := h2_dvd_d
    have hc_dvd_h : c ∣ h := (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hd_dvd_2h
    have h2_dvd_c : 2 ∣ c := by
      by_contra h2c
      have hcop : Nat.Coprime 2 c := Nat.prime_two.coprime_iff_not_dvd.mpr h2c
      exact hd_not_dvd_h (hcop.mul_dvd_of_dvd_of_dvd h2_dvd hc_dvd_h)
    obtain ⟨u, rfl⟩ := h2_dvd_c
    have hnsq : ¬ Squarefree (2 * (2 * u)) := by
      intro hsq
      exact Nat.prime_two.not_isUnit (hsq 2 ⟨u, by ring⟩)
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  have hite1 : (if 1 = 2 * h then (1 : ℚ) else 0) = 0 := by simp [show 1 ≠ 2 * h by omega]
  have hite2 : (if 1 = h then (1 : ℚ) else 0) = 0 := by simp [show 1 ≠ h by omega]
  rw [cast_fareyNumCount h2h_pos h2h_lt, cast_fareyNumCount hh hh_lt, hratio, htot,
    Nat.cast_mul, hdiv_sum, hite1, hite2]
  push_cast
  ring

/-- Natural-number form of `Rat.cast_fareyNumCount_two_mul_of_even`: for even $h > 0$ with
$h < n / 2$, $\mathcal{N}_n(2 h) + \varphi(h) = \mathcal{N}_n(h)$. -/
theorem fareyNumCount_two_mul_add_totient_of_even {h n : ℕ} (hh : 0 < h)
    (hn : (h : ℚ) < (n : ℚ) / 2) (hEven : Even h) :
    fareyNumCount n (2 * h) + h.totient = fareyNumCount n h := by
  have hQ := cast_fareyNumCount_two_mul_of_even hh hn hEven
  have hadd : ((fareyNumCount n (2 * h) + h.totient : ℕ) : ℚ) = (fareyNumCount n h : ℚ) := by
    push_cast
    linarith
  exact Nat.cast_injective hadd

/-- For odd $h > 0$ with $h < n / 2$, the equal-numerator count at $2 h$ satisfies
$\mathcal{N}_n(2 h) = \frac{1}{2}\bigl(\mathcal{N}_n(h) - \varphi(h) - \delta_{1, h} +
\sum_{d \mid h} \mu(d) w(n / d)\bigr)$, where $w(x) = \lfloor x \rfloor \bmod 2$. -/
theorem cast_fareyNumCount_two_mul_of_odd {h n : ℕ} (hh : 0 < h) (hn : (h : ℚ) < (n : ℚ) / 2)
    (hOdd : Odd h) :
    (fareyNumCount n (2 * h) : ℚ) =
      (1 / 2 : ℚ) *
        ((fareyNumCount n h : ℚ) - (h.totient : ℚ) - (if 1 = h then 1 else 0) +
          ∑ d ∈ h.divisors,
            (ArithmeticFunction.moebius d : ℚ) * (floorModTwo ((n : ℚ) / (d : ℚ)) : ℚ)) := by
  have h2h_lt : 2 * h < n := by
    have hQ : (2 : ℚ) * (h : ℚ) < (n : ℚ) := by linarith
    exact_mod_cast hQ
  have hh_lt : h < n := by omega
  have h2h_pos : 0 < 2 * h := by omega
  have h2_not_dvd_h : ¬ 2 ∣ h := fun h2 ↦ (Nat.not_even_iff_odd.mpr hOdd) (even_iff_two_dvd.mpr h2)
  have hcop2h : Nat.Coprime 2 h := Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_dvd_h
  have htot : (2 * h).totient = h.totient := by
    rw [Nat.totient_mul hcop2h, Nat.totient_two, one_mul]
  have hdiv_eq : (2 * h).divisors =
      h.divisors ∪ h.divisors.image (2 * ·) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hm2h, _⟩
      by_cases h2m : 2 ∣ m
      · obtain ⟨d, rfl⟩ := h2m
        exact Or.inr ⟨d, ⟨(mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hm2h, hh.ne'⟩, rfl⟩
      · have hcop2m : Nat.Coprime m 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2m).symm
        exact Or.inl ⟨hcop2m.dvd_of_dvd_mul_left hm2h, hh.ne'⟩
    · rintro (⟨hmh, _⟩ | ⟨d, ⟨hdh, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hmh 2, h2h_pos.ne'⟩
      · exact ⟨mul_dvd_mul_left 2 hdh, h2h_pos.ne'⟩
  have hdisj : Disjoint h.divisors (h.divisors.image (2 * ·)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_image.mp hm2 with ⟨d, _, rfl⟩
    exact h2_not_dvd_h (dvd_trans (dvd_mul_right 2 d) (Nat.dvd_of_mem_divisors hm1))
  have hsum_2h : ∑ m ∈ (2 * h).divisors,
        (ArithmeticFunction.moebius m : ℚ) * Int.fract ((n : ℚ) / (m : ℚ)) =
      ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) -
        ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / ((2 * d : ℕ) : ℚ)) := by
    rw [hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ hab ↦ mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0) hab),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have h2_not_dvd_d : ¬ 2 ∣ d := fun h2d ↦
      h2_not_dvd_h (dvd_trans h2d (Nat.dvd_of_mem_divisors hd))
    have hcop2d : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_dvd_d
    have hmu : ArithmeticFunction.moebius (2 * d) = -ArithmeticFunction.moebius d := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop2d,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two, neg_one_mul]
    rw [hmu, Int.cast_neg, neg_mul]
  have hw_sum : ∑ d ∈ h.divisors,
        (ArithmeticFunction.moebius d : ℚ) * (floorModTwo ((n : ℚ) / (d : ℚ)) : ℚ) =
      2 * ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / ((2 * d : ℕ) : ℚ)) -
        ∑ d ∈ h.divisors,
          (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [cast_floorModTwo_eq_two_mul_fract_sub_fract]
    have hdiv2 : ((n : ℚ) / (d : ℚ)) / 2 = (n : ℚ) / ((2 * d : ℕ) : ℚ) := by
      rw [div_div, Nat.cast_mul, mul_comm (d : ℚ)]
      norm_num
    rw [hdiv2]
    ring
  have hite1 : (if 1 = 2 * h then (1 : ℚ) else 0) = 0 := by simp [show 1 ≠ 2 * h by omega]
  rw [cast_fareyNumCount h2h_pos h2h_lt, cast_fareyNumCount hh hh_lt, htot, hsum_2h, hw_sum,
    hite1, Nat.cast_mul]
  have hh0 : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  field_simp [hh0]
  ring

/-- Piecewise doubling formula for $\mathcal{N}_n(2 h)$ over $\mathbb{Q}$ when $0 < h < n / 2$. -/
theorem cast_fareyNumCount_two_mul {h n : ℕ} (hh : 0 < h) (hn : (h : ℚ) < (n : ℚ) / 2) :
    (fareyNumCount n (2 * h) : ℚ) =
      if Even h then (fareyNumCount n h : ℚ) - (h.totient : ℚ)
      else
        (1 / 2 : ℚ) *
          ((fareyNumCount n h : ℚ) - (h.totient : ℚ) - (if 1 = h then 1 else 0) +
            ∑ d ∈ h.divisors,
              (ArithmeticFunction.moebius d : ℚ) * (floorModTwo ((n : ℚ) / (d : ℚ)) : ℚ)) := by
  by_cases hEven : Even h
  · simp only [hEven, ↓reduceIte]
    exact cast_fareyNumCount_two_mul_of_even hh hn hEven
  · simp only [hEven, ↓reduceIte]
    exact cast_fareyNumCount_two_mul_of_odd hh hn (Nat.not_even_iff_odd.mp hEven)

/-! ### Worked $F_5$ and $F_8$ Illustrations -/

/-- Worked evaluation of $\mathcal{N}_5(3) = 5 \frac{\varphi(3)}{3} - \varphi(3) -
\mu(3)\{5 / 3\} = 2$. -/
theorem cast_fareyNumCount_five_three_eq :
    (fareyNumCount 5 3 : ℚ) =
      5 * ((Nat.totient 3 : ℚ) / 3) - (Nat.totient 3 : ℚ) -
        (ArithmeticFunction.moebius 3 : ℚ) * Int.fract (5 / 3 : ℚ) := by
  rw [cast_fareyNumCount (by decide : 0 < 3) (by decide : 3 < 5)]
  have hdiv : Nat.divisors 3 = {1, 3} := by decide
  rw [hdiv, Finset.sum_pair (by decide)]
  simp

/-- Worked shift illustration $\mathcal{N}_{5 + 1 \cdot 3}(3) = \mathcal{N}_5(3) +
1 \cdot \varphi(3) = 4$. -/
theorem fareyNumCount_five_add_mul_three :
    fareyNumCount (5 + 1 * 3) 3 = fareyNumCount 5 3 + 1 * Nat.totient 3 :=
  fareyNumCount_add_mul (by decide) (by decide) 1

/-- Worked even-doubling illustration $\mathcal{N}_8(2 \cdot 2) = \mathcal{N}_8(2) - \varphi(2)$
over $\mathbb{Q}$. -/
theorem cast_fareyNumCount_eight_two_mul_two :
    (fareyNumCount 8 (2 * 2) : ℚ) = (fareyNumCount 8 2 : ℚ) - (Nat.totient 2 : ℚ) :=
  cast_fareyNumCount_two_mul_of_even (by decide) (by norm_num) (by decide)

/-- Explicit evaluation $w(8) = 0$ for `Rat.floorModTwo`. -/
theorem floorModTwo_eight : floorModTwo 8 = 0 := by
  rw [floorModTwo_def]
  norm_num

/-- Explicit evaluation $w(8 / 3) = 0$ for `Rat.floorModTwo`. -/
theorem floorModTwo_eight_div_three : floorModTwo (8 / 3 : ℚ) = 0 := by
  rw [floorModTwo_def]
  have hfl : ⌊(8 / 3 : ℚ)⌋ = 2 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [hfl]
  decide

/-- Worked odd-doubling illustration
$\mathcal{N}_8(2 \cdot 3) = \frac{1}{2}(\mathcal{N}_8(3) - \varphi(3) + \mu(1) w(8) +
\mu(3) w(8 / 3))$. -/
theorem cast_fareyNumCount_eight_two_mul_three :
    (fareyNumCount 8 (2 * 3) : ℚ) =
      (1 / 2 : ℚ) *
        ((fareyNumCount 8 3 : ℚ) - (Nat.totient 3 : ℚ) +
          (ArithmeticFunction.moebius 1 : ℚ) * (floorModTwo 8 : ℚ) +
          (ArithmeticFunction.moebius 3 : ℚ) * (floorModTwo (8 / 3 : ℚ) : ℚ)) := by
  rw [cast_fareyNumCount_two_mul_of_odd (by decide) (by norm_num) (by decide)]
  have hdiv : Nat.divisors 3 = {1, 3} := by decide
  rw [hdiv, Finset.sum_pair (by decide)]
  norm_num
  ring

/-! ### Cumulative Equal-Numerator Formula and Truncated Unit-Fraction Counts -/

/-- Cumulative equal-numerator formula over $\mathbb{Q}$ for $0 < m \le n$:
$\sum_{h=1}^m \mathcal{N}_n(h) = 1 + n \sum_{h=1}^m \frac{\varphi(h)}{h} - \Phi(m) -
\sum_{h=1}^m \sum_{d \mid h} \mu(d)\{n / d\}$. -/
theorem sum_Icc_cast_fareyNumCount_of_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (∑ h ∈ Finset.Icc 1 m, (fareyNumCount n h : ℚ)) =
      1 + (n : ℚ) * ∑ h ∈ Finset.Icc 1 m, (h.totient : ℚ) / (h : ℚ) -
        (Nat.totientPartialSum m : ℚ) -
        ∑ h ∈ Finset.Icc 1 m,
          ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  have hcongr : ∑ h ∈ Finset.Icc 1 m, (fareyNumCount n h : ℚ) =
      ∑ h ∈ Finset.Icc 1 m,
        ((n : ℚ) * ((h.totient : ℚ) / (h : ℚ)) - (h.totient : ℚ) -
          ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) +
          if 1 = h then 1 else 0) := by
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhm⟩
    exact cast_fareyNumCount_of_le hh1 (hhm.trans hmn)
  have hdelta : (∑ h ∈ Finset.Icc 1 m, if 1 = h then (1 : ℚ) else 0) = 1 := by
    have h1mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    rw [Finset.sum_eq_single 1 (fun h _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd h1mem hnot)]
    simp
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hdelta, Nat.totientPartialSum_def, Nat.cast_sum]
  ring

/-- Cumulative equal-numerator formula over $\mathbb{Q}$ for $0 < m < n$:
$\sum_{h=1}^m \mathcal{N}_n(h) = 1 + n \sum_{h=1}^m \frac{\varphi(h)}{h} - \Phi(m) -
\sum_{h=1}^m \sum_{d \mid h} \mu(d)\{n / d\}$. -/
theorem sum_Icc_cast_fareyNumCount {m n : ℕ} (hm : 0 < m) (hmn : m < n) :
    (∑ h ∈ Finset.Icc 1 m, (fareyNumCount n h : ℚ)) =
      1 + (n : ℚ) * ∑ h ∈ Finset.Icc 1 m, (h.totient : ℚ) / (h : ℚ) -
        (Nat.totientPartialSum m : ℚ) -
        ∑ h ∈ Finset.Icc 1 m,
          ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) :=
  sum_Icc_cast_fareyNumCount_of_le hm hmn.le

private lemma card_posFareyFinset_Ico_unit_filter_num_eq {k n h : ℕ} (hk : 0 < k) (hh : 0 < h)
    (hkn : h * (k + 1) ≤ n) :
    ((posFareyFinset n).filter fun r ↦
      1 / ((k + 1 : ℕ) : ℚ) ≤ r ∧ r < 1 / (k : ℚ) ∧ r.num = (h : ℤ)).card = h.totient := by
  have hn_le : (k + 1) * h - 1 ≤ n := by
    rw [mul_comm]
    omega
  rw [← card_posFareyFinset_Ioc_unit_filter_num_eq (k := k + 1) (by omega) hh hn_le]
  have hk_sub : k + 1 - 1 = k := by omega
  rw [hk_sub]
  have hh1 : 1 ≤ h := hh
  rcases eq_or_lt_of_le hh1 with rfl | hh_gt1
  · have h1_mem : 1 / ((k + 1 : ℕ) : ℚ) ∈ posFareyFinset n := by
      simpa using (div_mem_posFareyFinset_iff (a := 1) (b := k + 1) (by decide) (by omega)
        (Nat.coprime_one_left _)).mpr ⟨by omega, by omega⟩
    have h2_mem : 1 / (k : ℚ) ∈ posFareyFinset n := by
      simpa using (div_mem_posFareyFinset_iff (a := 1) (b := k) (by decide) hk
        (Nat.coprime_one_left _)).mpr ⟨hk, by omega⟩
    have hlt_unit : 1 / ((k + 1 : ℕ) : ℚ) < 1 / (k : ℚ) :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hk) (Nat.cast_lt.mpr (by omega))
    have hno_between : ∀ r ∈ posFareyFinset n, r.num = 1 →
        ¬ (1 / ((k + 1 : ℕ) : ℚ) < r ∧ r < 1 / (k : ℚ)) := by
      intro r _ hnum ⟨hgt, hlt⟩
      have hr_eq : r = 1 / (r.den : ℚ) := by
        conv_lhs => rw [← r.num_div_den]
        rw [hnum, Int.cast_one]
      rw [hr_eq] at hgt hlt
      have hdenQ : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
      have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
      have hlt_den : (k : ℚ) < (r.den : ℚ) := (one_div_lt_one_div hdenQ hkQ).mp hlt
      have hgt_den : (r.den : ℚ) < ((k + 1 : ℕ) : ℚ) :=
        (one_div_lt_one_div (Nat.cast_pos.mpr (by omega)) hdenQ).mp hgt
      have h1 : k < r.den := Nat.cast_lt.mp hlt_den
      have h2 : r.den < k + 1 := Nat.cast_lt.mp hgt_den
      omega
    have hleft : ((posFareyFinset n).filter fun r ↦
          1 / ((k + 1 : ℕ) : ℚ) ≤ r ∧ r < 1 / (k : ℚ) ∧ r.num = (1 : ℕ)) =
        {1 / ((k + 1 : ℕ) : ℚ)} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.cast_one]
      refine ⟨fun ⟨hrF, hge, hlt, hnum⟩ ↦ ?_, fun hr ↦ ?_⟩
      · exact eq_of_le_of_not_lt' hge fun hgt ↦ hno_between r hrF hnum ⟨hgt, hlt⟩
      · rw [hr]
        exact ⟨h1_mem, le_rfl, hlt_unit, num_one_div_natCast (by omega)⟩
    have hright : ((posFareyFinset n).filter fun r ↦
          1 / ((k + 1 : ℕ) : ℚ) < r ∧ r ≤ 1 / (k : ℚ) ∧ r.num = (1 : ℕ)) =
        {1 / (k : ℚ)} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_singleton, Nat.cast_one]
      refine ⟨fun ⟨hrF, hgt, hle, hnum⟩ ↦ ?_, fun hr ↦ ?_⟩
      · exact eq_of_le_of_not_lt hle fun hlt ↦ hno_between r hrF hnum ⟨hgt, hlt⟩
      · rw [hr]
        exact ⟨h2_mem, hlt_unit, le_rfl, num_one_div_natCast hk⟩
    rw [hleft, hright, Finset.card_singleton, Finset.card_singleton]
  · congr 1
    ext r
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hrF, hge, hlt, hnum⟩ ↦ ⟨hrF, lt_of_le_of_ne hge fun heq ↦ ?_, hlt.le, hnum⟩,
      fun ⟨hrF, hgt, hle, hnum⟩ ↦ ⟨hrF, hgt.le, lt_of_le_of_ne hle fun heq ↦ ?_, hnum⟩⟩
    · rw [← heq, num_one_div_natCast (by omega)] at hnum
      omega
    · rw [heq, num_one_div_natCast hk] at hnum
      omega

private lemma fareyLtNumCount_one_div_add {h n k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hkn : h * k ≤ n) :
    fareyLtNumCount n (1 / (k : ℚ)) h + (if 1 = h then 1 else 0) + (k - 1) * h.totient =
      fareyNumCount n h := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.zero_add, Nat.sub_self, zero_mul, add_zero, Nat.cast_one, div_one]
      rw [← fareyLtNumCount_add_card_ge n 1 h]
      congr 1
      have hh_le_n : h ≤ n := by simpa using hkn
      have h1_mem : (1 : ℚ) ∈ posFareyFinset n := one_mem_posFareyFinset (hh.trans_le hh_le_n)
      split_ifs with h1h
      · subst h1h
        have hsing : ((posFareyFinset n).filter fun r ↦ 1 ≤ r ∧ r.num = ((1 : ℕ) : ℤ)) = {1} := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_singleton, Nat.cast_one]
          refine ⟨fun ⟨hrF, hge1, _⟩ ↦ le_antisymm (mem_posFareyFinset.mp hrF).1.2 hge1, ?_⟩
          rintro rfl
          exact ⟨h1_mem, le_rfl, Rat.num_one⟩
        rw [hsing, Finset.card_singleton]
      · symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r hrF ⟨hge1, hnum⟩
        have hr1 : r = 1 := le_antisymm (mem_posFareyFinset.mp hrF).1.2 hge1
        rw [hr1, Rat.num_one] at hnum
        omega
    · have hkn_m : h * m ≤ n := (Nat.mul_le_mul_left h (Nat.le_succ m)).trans hkn
      have hstep_le : 1 / ((m + 1 : ℕ) : ℚ) ≤ 1 / (m : ℚ) :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr hm_pos) (Nat.cast_le.mpr (Nat.le_succ m))
      have hsplit := fareyLtNumCount_add_card_Ico (n := n) hstep_le h
      rw [card_posFareyFinset_Ico_unit_filter_num_eq hm_pos hh hkn] at hsplit
      have hih := ih hm_pos hkn_m
      have hm_mul : (m + 1 - 1) * h.totient = (m - 1) * h.totient + h.totient := by
        have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [hsub, add_one_mul]
      omega

/-- Difference identity relating $\mathcal{N}_n^{1 / k}(h)$ to $\mathcal{N}_n(h)$ over
$\mathbb{Z}$ for $h > 0$, $k > 0$, and $h k \le n$:
$\mathcal{N}_n^{1 / k}(h) = \mathcal{N}_n(h) - \delta_{1, h} - (k - 1)\varphi(h)$. -/
theorem intCast_fareyLtNumCount_one_div_eq_sub {h n k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hkn : h * k ≤ n) :
    (fareyLtNumCount n (1 / (k : ℚ)) h : ℤ) =
      (fareyNumCount n h : ℤ) - (if 1 = h then 1 else 0) - ((k : ℤ) - 1) * (h.totient : ℤ) := by
  have hZ := congrArg (Nat.cast : ℕ → ℤ) (fareyLtNumCount_one_div_add hh hk hkn)
  push_cast [Nat.cast_sub hk] at hZ
  linarith

/-- Sharp $h k \le n$ analytical formula for $\mathcal{N}_n^{1 / k}(h)$ over $\mathbb{Q}$ when
$h > 0$ and $k > 0$:
$\mathcal{N}_n^{1 / k}(h) = n \frac{\varphi(h)}{h} - k \varphi(h) -
\sum_{d \mid h} \mu(d)\{n / d\}$. -/
theorem cast_fareyLtNumCount_one_div_of_mul_le {h n k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hkn : h * k ≤ n) :
    (fareyLtNumCount n (1 / (k : ℚ)) h : ℚ) =
      (n : ℚ) * ((h.totient : ℚ) / (h : ℚ)) - (k : ℚ) * (h.totient : ℚ) -
        ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  have hh_le_n : h ≤ n := (Nat.le_mul_of_pos_right h hk).trans hkn
  have hdiff := congrArg (Int.cast : ℤ → ℚ) (intCast_fareyLtNumCount_one_div_eq_sub hh hk hkn)
  push_cast at hdiff
  rw [cast_fareyNumCount_of_le hh hh_le_n] at hdiff
  linarith

/-- Analytical formula for the unit-truncated equal-numerator count $\mathcal{N}_n^{1 / k}(h)$
over $\mathbb{Q}$ when $0 < h < n$, $0 < k$, and $k < n / h$:
$\mathcal{N}_n^{1 / k}(h) = n \frac{\varphi(h)}{h} - k \varphi(h) -
\sum_{d \mid h} \mu(d)\{n / d\}$. -/
theorem cast_fareyLtNumCount_one_div {h n k : ℕ} (hh : 0 < h) (hn : h < n) (hk : 0 < k)
    (hkn : (k : ℚ) < (n : ℚ) / (h : ℚ)) :
    (fareyLtNumCount n (1 / (k : ℚ)) h : ℚ) =
      (n : ℚ) * ((h.totient : ℚ) / (h : ℚ)) - (k : ℚ) * (h.totient : ℚ) -
        ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  have hhQ : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr hh
  have hmulQ : (h : ℚ) * (k : ℚ) < (n : ℚ) := by
    linarith [(lt_div_iff₀ hhQ).mp hkn]
  have hmul_lt : h * k < n := by exact_mod_cast hmulQ
  have hdiff :=
    congrArg (Int.cast : ℤ → ℚ) (intCast_fareyLtNumCount_one_div_eq_sub hh hk hmul_lt.le)
  push_cast at hdiff
  rw [cast_fareyNumCount hh hn] at hdiff
  linarith

/-! ### Total and Numerator-Weighted Summatory Identities -/

private lemma natAbs_num_mem_Icc_of_mem_posFareyFinset {n : ℕ} {r : ℚ}
    (hr : r ∈ posFareyFinset n) : r.num.natAbs ∈ Finset.Icc 1 n := by
  have hpos : 0 < r.num := num_pos_of_mem_posFareyFinset hr
  have habs : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hpos.le
  have hle : r.num ≤ (n : ℤ) :=
    (num_le_den_of_mem_posFareyFinset hr).trans (Int.ofNat_le.mpr (mem_posFareyFinset.mp hr).2)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma filter_natAbs_num_eq_filter_num_eq (n h : ℕ) :
    ((posFareyFinset n).filter fun r ↦ r.num.natAbs = h) =
      (posFareyFinset n).filter fun r ↦ r.num = (h : ℤ) := by
  ext r
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hr, hnat⟩ ↦ ⟨hr, ?_⟩, fun ⟨hr, hnum⟩ ↦ ⟨hr, ?_⟩⟩
  · have habs : (r.num.natAbs : ℤ) = r.num :=
      Int.natAbs_of_nonneg (num_pos_of_mem_posFareyFinset hr).le
    omega
  · rw [hnum, Int.natAbs_natCast]

/-- Summing $\mathcal{N}_n(h)$ over all numerators $1 \le h \le n$ recovers the cardinality
$\sum_{i=1}^n \varphi(i)$ of $F_n$. -/
theorem sum_Icc_fareyNumCount_eq_sum_totient (n : ℕ) :
    ∑ h ∈ Finset.Icc 1 n, fareyNumCount n h = ∑ i ∈ Finset.Icc 1 n, i.totient := by
  rw [← card_posFareyFinset_eq_sum_totient, Finset.card_eq_sum_card_fiberwise
    (f := fun r : ℚ ↦ r.num.natAbs) (t := Finset.Icc 1 n)
    (fun r hr ↦ Finset.mem_coe.mpr (natAbs_num_mem_Icc_of_mem_posFareyFinset
      (Finset.mem_coe.mp hr)))]
  symm
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [fareyNumCount_def, filter_natAbs_num_eq_filter_num_eq]

private lemma cast_num_one_sub (r : ℚ) : ((1 - r).num : ℚ) = (r.den : ℚ) - (r.num : ℚ) := by
  have hmul : ∀ q : ℚ, (q.num : ℚ) = q * (q.den : ℚ) := fun q ↦
    (div_eq_iff (Nat.cast_ne_zero.mpr q.den_pos.ne')).mp q.num_div_den
  rw [hmul (1 - r), den_one_sub_eq, hmul r]
  ring

private lemma sum_posFareyFinset_cast_num (n : ℕ) :
    ∑ r ∈ posFareyFinset n, (r.num : ℚ) =
      ∑ h ∈ Finset.Icc 1 n, ((h * fareyNumCount n h : ℕ) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : ℚ ↦ r.num.natAbs) (t := Finset.Icc 1 n)
    (fun _ hr ↦ natAbs_num_mem_Icc_of_mem_posFareyFinset hr)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [filter_natAbs_num_eq_filter_num_eq]
  have hcongr : ∑ r ∈ (posFareyFinset n).filter (fun r ↦ r.num = (h : ℤ)), (r.num : ℚ) =
      ∑ _r ∈ (posFareyFinset n).filter (fun r ↦ r.num = (h : ℤ)), (h : ℚ) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2, Int.cast_natCast]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← fareyNumCount_def, Nat.cast_mul, mul_comm]

private lemma sum_posFareyFinset_cast_den (n : ℕ) :
    ∑ r ∈ posFareyFinset n, (r.den : ℚ) =
      ∑ i ∈ Finset.Icc 1 n, ((i * i.totient : ℕ) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : ℚ ↦ r.den) (t := Finset.Icc 1 n)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨r.den_pos, (mem_posFareyFinset.mp hr).2⟩)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcongr : ∑ r ∈ (posFareyFinset n).filter (fun r ↦ r.den = i), (r.den : ℚ) =
      ∑ _r ∈ (posFareyFinset n).filter (fun r ↦ r.den = i), (i : ℚ) :=
    Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul,
    card_posFareyFinset_filter_den_eq (Finset.mem_Icc.mp hi).2, Nat.cast_mul, mul_comm]

/-- For $n > 0$, twice the numerator-weighted sum $\sum_{h=1}^n h \mathcal{N}_n(h)$ equals
$1 + \sum_{i=1}^n i \varphi(i)$. -/
theorem two_mul_sum_Icc_mul_fareyNumCount {n : ℕ} (hn : 0 < n) :
    2 * ∑ h ∈ Finset.Icc 1 n, h * fareyNumCount n h =
      1 + ∑ i ∈ Finset.Icc 1 n, i * i.totient := by
  have huniv : ∑ r : Rat.fareyFinset n, ((r : ℚ).num : ℚ) =
      ∑ r : Rat.fareyFinset n, (((1 : ℚ) - (r : ℚ)).num : ℚ) := by
    conv_lhs =>
      rw [← Equiv.sum_comp (Rat.fareyReflectEquiv n)
        (fun x : Rat.fareyFinset n ↦ ((x : ℚ).num : ℚ))]
    simp only [Rat.coe_fareyReflectEquiv_apply]
  have hrefl : ∑ r ∈ Rat.fareyFinset n, (r.num : ℚ) =
      ∑ r ∈ Rat.fareyFinset n, ((1 - r).num : ℚ) := by
    rw [Finset.univ_eq_attach] at huniv
    simpa only [Finset.sum_attach (Rat.fareyFinset n) (fun x : ℚ ↦ (x.num : ℚ)),
      Finset.sum_attach (Rat.fareyFinset n) (fun x : ℚ ↦ ((1 - x).num : ℚ))] using huniv
  have h2F : 2 * ∑ r ∈ Rat.fareyFinset n, (r.num : ℚ) = ∑ r ∈ Rat.fareyFinset n, (r.den : ℚ) := by
    have hcongr : ∑ r ∈ Rat.fareyFinset n, ((1 - r).num : ℚ) =
        ∑ r ∈ Rat.fareyFinset n, ((r.den : ℚ) - (r.num : ℚ)) :=
      Finset.sum_congr rfl fun r _ ↦ cast_num_one_sub r
    rw [hcongr, Finset.sum_sub_distrib] at hrefl
    linarith
  have h0_mem : (0 : ℚ) ∈ Rat.fareyFinset n := Rat.zero_mem_fareyFinset hn
  have hnum_erase :
      ∑ r ∈ posFareyFinset n, (r.num : ℚ) = ∑ r ∈ Rat.fareyFinset n, (r.num : ℚ) := by
    rw [posFareyFinset_def, Finset.sum_erase_eq_sub h0_mem]
    simp
  have hden_erase : (1 : ℚ) + ∑ r ∈ posFareyFinset n, (r.den : ℚ) =
      ∑ r ∈ Rat.fareyFinset n, (r.den : ℚ) := by
    rw [posFareyFinset_def, Finset.sum_erase_eq_sub h0_mem]
    simp
  have hQ : ((2 * ∑ h ∈ Finset.Icc 1 n, h * fareyNumCount n h : ℕ) : ℚ) =
      ((1 + ∑ i ∈ Finset.Icc 1 n, i * i.totient : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_ofNat]
    rw [← sum_posFareyFinset_cast_num, ← sum_posFareyFinset_cast_den, hnum_erase, hden_erase]
    exact h2F
  exact Nat.cast_injective hQ

/-- Numerator-weighted summatory identity over $\mathbb{Q}$ for $n > 0$:
$\sum_{h=1}^n h \mathcal{N}_n(h) = \frac{1}{2}\bigl(1 + \sum_{i=1}^n i \varphi(i)\bigr)$. -/
theorem sum_Icc_mul_fareyNumCount_eq_half {n : ℕ} (hn : 0 < n) :
    (∑ h ∈ Finset.Icc 1 n, ((h * fareyNumCount n h : ℕ) : ℚ)) =
      ((1 : ℚ) + ∑ i ∈ Finset.Icc 1 n, ((i * i.totient : ℕ) : ℚ)) / 2 := by
  have hQ := congrArg (Nat.cast : ℕ → ℚ) (two_mul_sum_Icc_mul_fareyNumCount hn)
  push_cast at hQ
  have hQ' : 2 * ∑ h ∈ Finset.Icc 1 n, ((h * fareyNumCount n h : ℕ) : ℚ) =
      (1 : ℚ) + ∑ i ∈ Finset.Icc 1 n, ((i * i.totient : ℕ) : ℚ) := by
    simpa [Nat.cast_mul] using hQ
  linarith

end Rat

end Papers.arxiv_2404_08283
