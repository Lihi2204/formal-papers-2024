module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.HuaPrimeBound

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Prime-Power Stationary-Phase Bounds, Hooley's Estimate, and Hua's Sum Bound

This module establishes the prime-power stationary-phase bounds for Hua's complete cubic exponential
sum $U(p^r, c, b)$ when $p \nmid c$, Hooley's coprime estimate
$\|U(q, c, b)\| \le 9^{\omega(q)} q^{1/2} \gcd(q, |b|)^{1/4}$, the cube-scaled $\omega(q)$ estimate
$\|U(q, a d^3, b)\| \le 6^{\omega(q)} q^{1/2} \gcd(q, |b|)^{1/2}$ for squarefree $d$, and the
divisor-bound $\varepsilon$-estimate $\|U(q, a d^3, b)\| \le C_\varepsilon q^{1/2+\varepsilon}
\gcd(q, |b|)^{1/2}$ from Section 4 of Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates
for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».norm_huaCubicSum_prime_pow_le`: prime-power bound
  $\|U(p^r, c, b)\| \le 6 p^{r/2} \gcd(p^r, |b|)^{1/2}$ for $p \nmid c$.
- `Papers.«arxiv-2409.16795».norm_huaCubicSum_prime_pow_le_quarter`,
  `Papers.«arxiv-2409.16795».norm_huaCubicSum_coprime_le_pow_primeFactors`: Hooley's coprime bound
  $\|U(q, c, b)\| \le 9^{\omega(q)} q^{1/2} \gcd(q, |b|)^{1/4}$ for $\gcd(|c|, q) = 1$.
- `Papers.«arxiv-2409.16795».norm_huaCubicSum_cube_mul_le_pow_primeFactors`: cube-scaled bound
  $\|U(q, a d^3, b)\| \le 6^{\omega(q)} q^{1/2} \gcd(q, |b|)^{1/2}$ for $\gcd(|a|, q) = 1$ and
  squarefree $d$.
- `Papers.«arxiv-2409.16795».norm_huaCubicSum_cube_mul_le`,
  `Papers.«arxiv-2409.16795».norm_huaCubicSum_cube_mul_le_nat`: Hua's cube-scaled exponential sum
  bound $\|U(q, a d^3, b)\| \le C q^{1/2+\varepsilon} \gcd(q, |b|)^{1/2}$ for integer and natural
  arguments.

## Source correspondence

- `expander-accepted-arxiv.tex` (Lemma 4.2, `\label{Huasum}`,
  `\eqref{H1}`, `\eqref{H4}`, lines 552–589): `norm_huaCubicSum_prime_pow_le`,
  `norm_huaCubicSum_prime_pow_le_quarter`, `norm_huaCubicSum_coprime_le_pow_primeFactors`,
  `norm_huaCubicSum_cube_mul_le_pow_primeFactors`, `norm_huaCubicSum_cube_mul_le`,
  `norm_huaCubicSum_cube_mul_le_nat`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset

/-! ### Prime-power stationary-phase estimates -/

private lemma rpow_half_step {p r : ℕ} (hp : p.Prime) (hr : 4 ≤ r) {b b' : ℤ}
    (hgcd : p * Nat.gcd (p ^ (r - 3)) b'.natAbs ≤ Nat.gcd (p ^ r) b.natAbs) :
    (p : ℝ) ^ 2 * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
        (Nat.gcd (p ^ (r - 3)) b'.natAbs : ℝ) ^ (1 / 2 : ℝ) ≤
      (p : ℝ) ^ ((r : ℝ) / 2) * (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpsplit : (p : ℝ) ^ ((r : ℝ) / 2) =
      (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add hp_pos]; congr 1
    have : (r : ℝ) = ((r - 3 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : r = (r - 3) + 3)
    linarith
  have hp2_split : (p : ℝ) ^ 2 = (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hp_pos, show (3 / 2 : ℝ) + (1 / 2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hpg : (p : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd (p ^ (r - 3)) b'.natAbs : ℝ) ^ (1 / 2 : ℝ) ≤
      (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hgcd) (by norm_num)
  rw [hpsplit, hp2_split]
  calc (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
        (Nat.gcd (p ^ (r - 3)) b'.natAbs : ℝ) ^ (1 / 2 : ℝ)
      = (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
          ((p : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd (p ^ (r - 3)) b'.natAbs : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
          (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by gcongr

private lemma rpow_quarter_step {p r : ℕ} (hp : p.Prime) (hr : 4 ≤ r) {b b' : ℤ}
    (hgcd : p ^ 2 * Nat.gcd (p ^ (r - 3)) b'.natAbs ≤ Nat.gcd (p ^ r) b.natAbs) :
    (p : ℝ) ^ 2 * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
        (Nat.gcd (p ^ (r - 3)) b'.natAbs : ℝ) ^ (1 / 4 : ℝ) ≤
      (p : ℝ) ^ ((r : ℝ) / 2) * (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpsplit : (p : ℝ) ^ ((r : ℝ) / 2) =
      (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add hp_pos]; congr 1
    have : (r : ℝ) = ((r - 3 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : r = (r - 3) + 3)
    linarith
  have hp2_split : (p : ℝ) ^ 2 = (p : ℝ) ^ (3 / 2 : ℝ) * ((p : ℝ) ^ 2) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_add hp_pos,
      show (3 / 2 : ℝ) + ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hpg : ((p : ℝ) ^ 2) ^ (1 / 4 : ℝ) *
        (Nat.gcd (p ^ (r - 3)) b'.natAbs : ℝ) ^ (1 / 4 : ℝ) ≤
      (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Nat.cast_pow p 2, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hgcd) (by norm_num)
  rw [hpsplit, hp2_split]
  calc (p : ℝ) ^ (3 / 2 : ℝ) * ((p : ℝ) ^ 2) ^ (1 / 4 : ℝ) *
        (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
        (Nat.gcd (p ^ (r - 3)) b'.natAbs : ℝ) ^ (1 / 4 : ℝ)
      = (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
          (((p : ℝ) ^ 2) ^ (1 / 4 : ℝ) *
            (Nat.gcd (p ^ (r - 3)) b'.natAbs : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ ≤ (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
          (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by gcongr

private lemma norm_huaCubicSum_even_of_not_dvd {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hp2 : p = 2 → 2 ≤ k) {c b : ℤ} (h3c : ¬ ((p : ℤ) ∣ 3 * c)) (hpb : ¬ ((p : ℤ) ∣ b)) :
    ‖huaCubicSum (p ^ (k + k)) c b‖ ≤ 6 * (p : ℝ) ^ (((k + k : ℕ) : ℝ) / 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [huaCubicSum_def]
  conv_lhs => rw [pow_add, sum_Icc_mul_split (pow_pos hp.pos k)]
  have hinner : ∀ y ∈ Finset.Icc (1 : ℕ) (p ^ k),
      (∑ z ∈ Finset.range (p ^ k),
        stdExp (((c : ℝ) * ((y + p ^ k * z : ℕ) : ℝ) ^ 3 +
          (b : ℝ) * ((y + p ^ k * z : ℕ) : ℝ)) / ↑(p ^ k * p ^ k))) =
      stdExp (((c : ℝ) * (y : ℝ) ^ 3 + (b : ℝ) * (y : ℝ)) / ↑(p ^ k * p ^ k)) *
        (if ((p ^ k : ℕ) : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + b then ((p ^ k : ℕ) : ℂ) else 0) :=
    fun y _ ↦ by
      have hterm : ∀ z ∈ Finset.range (p ^ k),
          stdExp (((c : ℝ) * ((y + p ^ k * z : ℕ) : ℝ) ^ 3 +
            (b : ℝ) * ((y + p ^ k * z : ℕ) : ℝ)) / ↑(p ^ k * p ^ k)) =
          stdExp (((c : ℝ) * (y : ℝ) ^ 3 + (b : ℝ) * (y : ℝ)) / ↑(p ^ k * p ^ k)) *
            stdExp (((3 * c * (y : ℤ) ^ 2 + b : ℤ) : ℝ) * (z : ℝ) / ↑(p ^ k)) := fun z _ ↦ by
        have hpk0 : (p : ℝ) ^ k ≠ 0 := by positivity
        rw [huaCubicSum_mod_shift (Nat.mul_pos (pow_pos hp.pos k) (pow_pos hp.pos k)) c b y z
          ⟨c * (3 * (y : ℤ) * (z : ℤ) ^ 2 + ((p ^ k : ℕ) : ℤ) * (z : ℤ) ^ 3), by push_cast; ring⟩]
        congr 1; push_cast; field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range_stdExp_int_div (pow_pos hp.pos k)]
  rw [Finset.sum_congr rfl hinner]; simp only [mul_ite, mul_zero, ← Finset.sum_filter]
  have hcard : ((Finset.Icc (1 : ℕ) (p ^ k)).filter
      (fun y : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + b)).card ≤ 4 := by
    by_cases hp2' : p = 2
    · have hk2 := hp2 hp2'; subst hp2'; exact card_roots_quad_mod_two_pow h3c hpb hk2
    · exact (card_roots_quad_mod_prime_pow hp hp2' h3c hpb k hk).trans (by norm_num)
  calc ‖∑ y ∈ (Finset.Icc (1 : ℕ) (p ^ k)).filter
          (fun y : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + b),
          stdExp (((c : ℝ) * (y : ℝ) ^ 3 + (b : ℝ) * (y : ℝ)) / ↑(p ^ k * p ^ k)) *
            ((p ^ k : ℕ) : ℂ)‖
      ≤ ∑ _ ∈ (Finset.Icc (1 : ℕ) (p ^ k)).filter
          (fun y : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + b), ((p ^ k : ℕ) : ℝ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
          rw [norm_mul, norm_stdExp, one_mul, Complex.norm_natCast])
    _ ≤ 4 * ((p ^ k : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ 6 * (p : ℝ) ^ (((k + k : ℕ) : ℝ) / 2) := by
        rw [show (((k + k : ℕ) : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
        push_cast; nlinarith [show (0 : ℝ) < (p : ℝ) ^ k by positivity]

private lemma norm_huaCubicSum_odd_of_not_dvd {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hp2 : p = 2 → 2 ≤ k) {c b : ℤ} (h3c : ¬ ((p : ℤ) ∣ 3 * c)) (hpb : ¬ ((p : ℤ) ∣ b)) :
    ‖huaCubicSum (p ^ (2 * k + 1)) c b‖ ≤ 6 * (p : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [huaCubicSum_step_quad hp hk c b, ← Finset.sum_filter,
    show (((2 * k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) + (1 / 2 : ℝ) by push_cast; ring,
    Real.rpow_add hp_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  by_cases hp2' : p = 2
  · have hk2 := hp2 hp2'; subst hp2'
    have h8 : (8 : ℝ) ≤ 6 * Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    calc ‖∑ y₀ ∈ (Finset.Icc (1 : ℕ) (2 ^ k)).filter
            (fun y₀ : ℕ ↦ ((2 ^ k : ℕ) : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b),
            (2 : ℂ) ^ k * stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) /
              ↑((2 : ℕ) ^ (2 * k + 1))) * ∑ u ∈ Finset.range 2,
                stdExp (((3 * c * (y₀ : ℤ) * (u : ℤ) ^ 2 +
                  ((3 * c * (y₀ : ℤ) ^ 2 + b) / ((2 ^ k : ℕ) : ℤ)) * (u : ℤ) : ℤ) : ℝ) /
                    (2 : ℕ))‖
        ≤ ∑ _ ∈ (Finset.Icc (1 : ℕ) (2 ^ k)).filter
            (fun y₀ : ℕ ↦ ((2 ^ k : ℕ) : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b), ((2 : ℝ) ^ k * 2) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, norm_stdExp, mul_one]
            exact mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (by simp [norm_stdExp])) (by positivity))
      _ ≤ 4 * ((2 : ℝ) ^ k * 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_roots_quad_mod_two_pow h3c hpb hk2) (by positivity)
      _ ≤ 6 * ((2 : ℝ) ^ k * Real.sqrt 2) := by
          calc 4 * ((2 : ℝ) ^ k * 2) = (2 : ℝ) ^ k * 8 := by ring
            _ ≤ (2 : ℝ) ^ k * (6 * Real.sqrt 2) := by gcongr
            _ = 6 * ((2 : ℝ) ^ k * Real.sqrt 2) := by ring
  · have hpt : ∀ y₀ ∈ (Finset.Icc (1 : ℕ) (p ^ k)).filter
        (fun y₀ : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b),
        ‖(p : ℂ) ^ k * stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) /
          ↑(p ^ (2 * k + 1))) * ∑ u ∈ Finset.range p,
            stdExp (((3 * c * (y₀ : ℤ) * (u : ℤ) ^ 2 +
              ((3 * c * (y₀ : ℤ) ^ 2 + b) / ((p ^ k : ℕ) : ℤ)) * (u : ℤ) : ℤ) : ℝ) / p)‖ ≤
        (p : ℝ) ^ k * Real.sqrt p := by
      intro y₀ hy₀
      have hp_y₀ : ¬ ((p : ℤ) ∣ (y₀ : ℤ)) := fun hpy ↦ hpb
        ((dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hpy two_ne_zero) (3 * c))).mp
          (dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : k ≠ 0))
            (Finset.mem_filter.mp hy₀).2))
      have hA : ¬ ((p : ℤ) ∣ 3 * c * (y₀ : ℤ)) :=
        fun hdvd ↦ (hpZ.dvd_mul.mp hdvd).elim h3c hp_y₀
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_stdExp, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_sum_range_stdExp_quad_le hp hp2' hA _) (by positivity)
    calc ‖∑ y₀ ∈ (Finset.Icc (1 : ℕ) (p ^ k)).filter
            (fun y₀ : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b),
            (p : ℂ) ^ k * stdExp (((c : ℝ) * (y₀ : ℝ) ^ 3 + (b : ℝ) * (y₀ : ℝ)) /
              ↑(p ^ (2 * k + 1))) * ∑ u ∈ Finset.range p,
                stdExp (((3 * c * (y₀ : ℤ) * (u : ℤ) ^ 2 +
                  ((3 * c * (y₀ : ℤ) ^ 2 + b) / ((p ^ k : ℕ) : ℤ)) * (u : ℤ) : ℤ) : ℝ) / p)‖
        ≤ ∑ _ ∈ (Finset.Icc (1 : ℕ) (p ^ k)).filter
            (fun y₀ : ℕ ↦ ((p ^ k : ℕ) : ℤ) ∣ 3 * c * (y₀ : ℤ) ^ 2 + b),
            (p : ℝ) ^ k * Real.sqrt p :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ ≤ 2 * ((p : ℝ) ^ k * Real.sqrt p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_roots_quad_mod_prime_pow hp hp2' h3c hpb k hk)
            (by positivity)
      _ ≤ 6 * ((p : ℝ) ^ k * Real.sqrt p) := by
          nlinarith [show 0 < (p : ℝ) ^ k * Real.sqrt p by positivity]

private lemma norm_huaCubicSum_three_pow_single_dvd_le {r : ℕ} (hr5 : 5 ≤ r) {c b₁ : ℤ}
    (hc : ¬ ((3 : ℤ) ∣ c)) (hb1_3 : ¬ ((3 : ℤ) ∣ b₁)) :
    ‖huaCubicSum (3 ^ r) c (3 * b₁)‖ ≤ 6 * (3 : ℝ) ^ ((r : ℝ) / 2) := by
  set m := r / 2; set s := r - m
  have hm2 : 2 ≤ m := by omega
  have hs3 : 3 ≤ s := by omega
  have hms : m + s = r := by omega
  have h2m : r ≤ 2 * m + 1 := by omega
  have h3m : r ≤ 3 * m := by omega
  have hs1_le_m : s - 1 ≤ m := by omega
  have h2m_le_r : 2 * m ≤ r := by omega
  have hcast_ms : (3 : ℝ) ^ m * (3 : ℝ) ^ s = ((3 ^ m * 3 ^ s : ℕ) : ℝ) := by push_cast; rfl
  have hcast_s1 : (3 : ℝ) ^ (s - 1) = ((3 ^ (s - 1) : ℕ) : ℝ) := by push_cast; rfl
  rw [huaCubicSum_def, ← hms, pow_add, sum_Icc_mul_split (pow_pos (by norm_num) m)]
  have hinner : ∀ y ∈ Finset.Icc (1 : ℕ) (3 ^ m),
      ‖∑ z ∈ Finset.range (3 ^ s),
        stdExp (((c : ℝ) * ((y + 3 ^ m * z : ℕ) : ℝ) ^ 3 +
          ((3 * b₁ : ℤ) : ℝ) * ((y + 3 ^ m * z : ℕ) : ℝ)) / ↑(3 ^ m * 3 ^ s))‖ ≤
      if ((3 ^ (s - 1) : ℕ) : ℤ) ∣ c * (y : ℤ) ^ 2 + b₁
      then 3 * ((3 ^ (s - 1) : ℕ) : ℝ) else 0 := fun y _ ↦ by
    have hterm : ∀ z ∈ Finset.range (3 ^ s),
        stdExp (((c : ℝ) * ((y + 3 ^ m * z : ℕ) : ℝ) ^ 3 +
          ((3 * b₁ : ℤ) : ℝ) * ((y + 3 ^ m * z : ℕ) : ℝ)) / ↑(3 ^ m * 3 ^ s)) =
        stdExp (((c : ℝ) * (y : ℝ) ^ 3 + ((3 * b₁ : ℤ) : ℝ) * (y : ℝ)) / ↑(3 ^ m * 3 ^ s)) *
          stdExp (((c * (y : ℤ) ^ 2 + b₁ : ℤ) : ℝ) * (z : ℝ) / ↑(3 ^ (s - 1))) := fun z _ ↦ by
      rw [hcast_ms, huaCubicSum_mod_shift (M := 3 ^ m) (q := 3 ^ m * 3 ^ s)
        (Nat.mul_pos (pow_pos (by norm_num) m) (pow_pos (by norm_num) s)) c (3 * b₁) y z]
      · congr 1
        have h3m0 : (3 : ℝ) ^ m ≠ 0 := by positivity
        have h3s1 : (3 : ℝ) ^ (s - 1) ≠ 0 := by positivity
        have h3s_eq : (3 : ℝ) ^ s = (3 : ℝ) * (3 : ℝ) ^ (s - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ s)]
        push_cast; rw [h3s_eq]; field_simp [h3m0, h3s1]
      · obtain ⟨t₁, ht₁⟩ : 3 ^ (m + s) ∣ 3 * (3 ^ m) ^ 2 := by
          rw [← pow_mul, ← pow_succ']; exact pow_dvd_pow 3 (by omega)
        obtain ⟨t₂, ht₂⟩ : 3 ^ (m + s) ∣ (3 ^ m) ^ 3 := by
          rw [← pow_mul]; exact pow_dvd_pow 3 (by omega)
        have ht₁Z : ((3 ^ (m + s) : ℕ) : ℤ) * (t₁ : ℤ) = 3 * ((3 ^ m : ℕ) : ℤ) ^ 2 := by
          exact_mod_cast ht₁.symm
        have ht₂Z : ((3 ^ (m + s) : ℕ) : ℤ) * (t₂ : ℤ) = ((3 ^ m : ℕ) : ℤ) ^ 3 := by
          exact_mod_cast ht₂.symm
        refine ⟨c * (t₁ : ℤ) * (y : ℤ) * (z : ℤ) ^ 2 + c * (t₂ : ℤ) * (z : ℤ) ^ 3, ?_⟩
        rw [← pow_add]
        linear_combination -c * (y : ℤ) * (z : ℤ) ^ 2 * ht₁Z - c * (z : ℤ) ^ 3 * ht₂Z
    have hs_split : 3 ^ s = 3 ^ (s - 1) * 3 := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hs_split,
      sum_range_mul_split (M := 3 ^ (s - 1)) (N := 3) (pow_pos (by norm_num) (s - 1))]
    have hq3 : ∀ q ∈ Finset.range 3,
        (∑ v ∈ Finset.range (3 ^ (s - 1)),
          stdExp (((c * (y : ℤ) ^ 2 + b₁ : ℤ) : ℝ) *
            ((3 ^ (s - 1) * q + v : ℕ) : ℝ) / ↑(3 ^ (s - 1)))) =
        ∑ v ∈ Finset.range (3 ^ (s - 1)),
          stdExp (((c * (y : ℤ) ^ 2 + b₁ : ℤ) : ℝ) * (v : ℝ) / ↑(3 ^ (s - 1))) := fun q _ ↦
      Finset.sum_congr rfl fun v _ ↦
        stdExp_eq_of_sub_int ((c * (y : ℤ) ^ 2 + b₁) * (q : ℤ)) (by
          have h3s1 : (3 : ℝ) ^ (s - 1) ≠ 0 := by positivity
          push_cast; field_simp [h3s1]; ring)
    rw [Finset.sum_congr rfl hq3, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hcast_s1,
      sum_range_stdExp_int_div (pow_pos (by norm_num) (s - 1))]
    by_cases hd_s1 : ((3 ^ (s - 1) : ℕ) : ℤ) ∣ c * (y : ℤ) ^ 2 + b₁
    · simp only [hd_s1, ↓reduceIte, norm_mul, norm_stdExp, Complex.norm_natCast]
      push_cast; exact le_of_eq (by ring)
    · simp only [hd_s1, ↓reduceIte, mul_zero, norm_zero, le_refl]
  set M₀ : ℕ := 3 ^ (s - 1)
  set N₀ : ℕ := 3 ^ (m - (s - 1))
  have hM₀_pos : 0 < M₀ := pow_pos (by norm_num) (s - 1)
  have hMN : M₀ * N₀ = 3 ^ m := by
    dsimp only [M₀, N₀]; rw [← pow_add, Nat.add_sub_cancel' hs1_le_m]
  have hcard_S : ((Finset.Icc (1 : ℕ) (3 ^ m)).filter
      (fun y : ℕ ↦ (M₀ : ℤ) ∣ c * (y : ℤ) ^ 2 + b₁)).card ≤ 2 * N₀ := by
    let T := ((Finset.Icc (1 : ℕ) M₀).filter
        (fun y₀ : ℕ ↦ (M₀ : ℤ) ∣ c * (y₀ : ℤ) ^ 2 + b₁)) ×ˢ Finset.range N₀
    calc ((Finset.Icc (1 : ℕ) (3 ^ m)).filter
            (fun y : ℕ ↦ (M₀ : ℤ) ∣ c * (y : ℤ) ^ 2 + b₁)).card
        ≤ T.card := by
          refine Finset.card_le_card_of_injOn
            (fun y ↦ ((y - 1) % M₀ + 1, (y - 1) / M₀)) ?_ ?_
          · intro y hy
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy
            have hy_lt : y - 1 < M₀ * N₀ := by omega
            have hrem_lt : (y - 1) % M₀ < M₀ := Nat.mod_lt (y - 1) hM₀_pos
            have hdiv_lt : (y - 1) / M₀ < N₀ := Nat.div_lt_of_lt_mul hy_lt
            have hy_eq : (y : ℤ) =
                (M₀ : ℤ) * (((y - 1) / M₀ : ℕ) : ℤ) + (((y - 1) % M₀ + 1 : ℕ) : ℤ) := by
              have h1 : M₀ * ((y - 1) / M₀) + (y - 1) % M₀ = y - 1 := Nat.div_add_mod (y - 1) M₀
              have h2 : y = M₀ * ((y - 1) / M₀) + ((y - 1) % M₀ + 1) := by omega
              exact_mod_cast h2
            have hy₀_mod : (((y - 1) % M₀ + 1 : ℕ) : ℤ) ≡ (y : ℤ) [ZMOD M₀] :=
              Int.modEq_iff_dvd.mpr ⟨((y - 1) / M₀ : ℕ), by linear_combination hy_eq⟩
            have hy₀_dvd : (M₀ : ℤ) ∣ c * (((y - 1) % M₀ + 1 : ℕ) : ℤ) ^ 2 + b₁ :=
              (Int.ModEq.dvd_iff
                (Int.ModEq.add (Int.ModEq.mul_left c (hy₀_mod.pow 2)) Int.ModEq.rfl)).mpr hy.2
            dsimp only [T]
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
              Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, hy₀_dvd⟩, hdiv_lt⟩
          · intro y₁ hy₁ y₂ hy₂ heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hy₁ hy₂
            have h1 : (y₁ - 1) % M₀ = (y₂ - 1) % M₀ := by
              have := (Prod.mk.inj heq).1; omega
            have h2 : (y₁ - 1) / M₀ = (y₂ - 1) / M₀ := (Prod.mk.inj heq).2
            have hsub : y₁ - 1 = y₂ - 1 := by
              rw [← Nat.div_add_mod (y₁ - 1) M₀, ← Nat.div_add_mod (y₂ - 1) M₀, h1, h2]
            omega
      _ = ((Finset.Icc (1 : ℕ) M₀).filter
            (fun y₀ : ℕ ↦ (M₀ : ℤ) ∣ c * (y₀ : ℤ) ^ 2 + b₁)).card * N₀ := by
          dsimp only [T]; rw [Finset.card_product, Finset.card_range]
      _ ≤ 2 * N₀ := Nat.mul_le_mul_right N₀
            (card_roots_quad_mod_prime_pow Nat.prime_three (by norm_num) hc hb1_3 (s - 1)
              (by omega))
  calc ‖∑ y ∈ Finset.Icc (1 : ℕ) (3 ^ m), ∑ z ∈ Finset.range (3 ^ s),
          stdExp (((c : ℝ) * ((y + 3 ^ m * z : ℕ) : ℝ) ^ 3 +
            ((3 * b₁ : ℤ) : ℝ) * ((y + 3 ^ m * z : ℕ) : ℝ)) / ↑((3 : ℕ) ^ m * (3 : ℕ) ^ s))‖
      ≤ ∑ y ∈ Finset.Icc (1 : ℕ) (3 ^ m),
          (if (M₀ : ℤ) ∣ c * (y : ℤ) ^ 2 + b₁ then 3 * (M₀ : ℝ) else 0) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy ↦ by
          simpa only [hcast_ms] using hinner y hy)
    _ ≤ ((2 * N₀ : ℕ) : ℝ) * (3 * (M₀ : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_S) (by positivity)
    _ = 6 * ((3 ^ m : ℕ) : ℝ) := by
        have hMN_R : (M₀ : ℝ) * (N₀ : ℝ) = ((3 ^ m : ℕ) : ℝ) := by exact_mod_cast hMN
        push_cast at hMN_R ⊢; linear_combination 6 * hMN_R
    _ ≤ 6 * (3 : ℝ) ^ (((m + s : ℕ) : ℝ) / 2) := by
        have hpow_le : ((3 ^ m : ℕ) : ℝ) ≤ (3 : ℝ) ^ (((m + s : ℕ) : ℝ) / 2) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : (2 : ℝ) * (m : ℝ) ≤ ((m + s : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * m ≤ m + s)
          linarith
        gcongr

/-- Prime-power bound: for $p$ prime, $r \ge 1$, and $p \nmid c$,
$\|U(p^r, c, b)\| \le 6 p^{r/2} \gcd(p^r, |b|)^{1/2}$. -/
theorem norm_huaCubicSum_prime_pow_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) (b : ℤ) :
    ‖huaCubicSum (p ^ r) c b‖ ≤
      6 * (p : ℝ) ^ ((r : ℝ) / 2) * (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  induction r using Nat.strong_induction_on generalizing b with
  | ind r ih =>
    have hg1 : (1 : ℝ) ≤ (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast Nat.gcd_pos_of_pos_left b.natAbs (pow_pos hp.pos r))
        (by norm_num)
    rcases eq_or_ne r 1 with rfl | hr1
    · simp only [pow_one, Nat.cast_one]
      have h1 := norm_huaCubicSum_prime_le hp hc b
      rw [Real.sqrt_eq_rpow] at h1
      nlinarith [show 0 < (p : ℝ) ^ ((1 : ℝ) / 2) by positivity,
        show (1 : ℝ) ≤ (Nat.gcd p b.natAbs : ℝ) ^ (1 / 2 : ℝ) by simpa only [pow_one] using hg1]
    · by_cases hp3 : p = 3
      · subst hp3
        rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | hr4
        · calc ‖huaCubicSum (3 ^ 2) c b‖ ≤ ((3 ^ 2 : ℕ) : ℝ) := norm_huaCubicSum_le _ _ _
            _ ≤ 6 * (3 : ℝ) ^ ((2 : ℝ) / 2) * (Nat.gcd (3 ^ 2) b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
                rw [show ((2 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]; push_cast; nlinarith
        · calc ‖huaCubicSum (3 ^ 3) c b‖ ≤ ((3 ^ 3 : ℕ) : ℝ) := norm_huaCubicSum_le _ _ _
            _ ≤ 6 * (3 : ℝ) ^ ((3 : ℝ) / 2) * (Nat.gcd (3 ^ 3) b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
                rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
                  Real.rpow_one, ← Real.sqrt_eq_rpow]
                have h27 : (9 : ℝ) ≤ 6 * Real.sqrt 3 := by
                  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
                push_cast; nlinarith
        · by_cases hb3 : (3 : ℤ) ∣ b
          · obtain ⟨b₁, rfl⟩ := hb3
            by_cases hb1_3 : (3 : ℤ) ∣ b₁
            · obtain ⟨b₂, rfl⟩ := hb1_3
              rw [show 3 * (3 * b₂) = 9 * b₂ by ring,
                huaCubicSum_three_pow_shift_three hr4 hc b₂, norm_mul, Complex.norm_ofNat]
              have hih := ih (r - 3) (by omega) (by omega) b₂
              have hgcd_le : 3 * Nat.gcd (3 ^ (r - 3)) b₂.natAbs ≤
                  Nat.gcd (3 ^ r) (9 * b₂).natAbs := by
                refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos (by norm_num) r))
                  (Nat.dvd_gcd ?_ ?_)
                · conv_rhs => rw [show r = 3 + (r - 3) by omega, pow_add,
                    show 3 ^ 3 = 3 * 3 ^ 2 by norm_num, mul_assoc]
                  exact mul_dvd_mul_left 3
                    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left (3 ^ (r - 3)) b₂.natAbs) (3 ^ 2))
                · rw [show (9 : ℤ) * b₂ = (3 : ℤ) * ((3 : ℤ) * b₂) by ring, Int.natAbs_mul,
                    Int.natAbs_mul, show ((3 : ℤ).natAbs) = 3 by decide]
                  exact mul_dvd_mul_left 3
                    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (3 ^ (r - 3)) b₂.natAbs) 3)
              have hstep := rpow_half_step Nat.prime_three hr4 hgcd_le
              norm_num at hstep ⊢
              linarith [mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 9)]
            · rcases (by omega : r = 4 ∨ 5 ≤ r) with rfl | hr5
              · have hgcd3_nat : 3 ≤ Nat.gcd (3 ^ 4) (3 * b₁).natAbs :=
                  Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity))
                    (Nat.dvd_gcd (by decide) ⟨b₁.natAbs, by rw [Int.natAbs_mul]; norm_num⟩)
                have hgcd3 : (3 : ℝ) ^ (1 / 2 : ℝ) ≤
                    (Nat.gcd (3 ^ 4) (3 * b₁).natAbs : ℝ) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hgcd3_nat) (by norm_num)
                have h3_lt : (3 : ℝ) ≤ 2 * (3 : ℝ) ^ (1 / 2 : ℝ) := by
                  rw [← Real.sqrt_eq_rpow]
                  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
                calc ‖huaCubicSum (3 ^ 4) c (3 * b₁)‖ ≤ ((3 ^ 4 : ℕ) : ℝ) :=
                      norm_huaCubicSum_le _ _ _
                  _ ≤ 6 * (3 : ℝ) ^ ((4 : ℝ) / 2) *
                        (Nat.gcd (3 ^ 4) (3 * b₁).natAbs : ℝ) ^ (1 / 2 : ℝ) := by
                      rw [show ((4 : ℝ) / 2) = 2 by norm_num, Real.rpow_two]; push_cast; nlinarith
              · exact (norm_huaCubicSum_three_pow_single_dvd_le hr5 hc hb1_3).trans
                  (le_mul_of_one_le_right (by positivity) hg1)
          · conv_lhs => rw [show r = (r - 1) + 1 by omega,
              huaCubicSum_step_linear Nat.prime_three (by omega : 1 ≤ r - 1) c b]
            have hndvd : ∀ y : ℕ, ¬ ((3 : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + b) := fun y hdvd ↦
              hb3 ((dvd_add_right ⟨c * (y : ℤ) ^ 2, by ring⟩).mp hdvd)
            simp only [Nat.cast_ofNat, hndvd, ↓reduceIte, mul_zero, Finset.sum_const_zero,
              norm_zero]; positivity
      · have h3c : ¬ ((p : ℤ) ∣ 3 * c) := fun hdvd ↦ (hpZ.dvd_mul.mp hdvd).elim
          (fun h3 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
            (Int.ofNat_dvd.mp h3))) hc
        by_cases hpb : (p : ℤ) ∣ b
        · obtain ⟨b₁, rfl⟩ := hpb
          rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | hr4
          · rw [huaCubicSum_prime_pow_step_one_dvd hp hp3 le_rfl hc b₁]
            simp only [Nat.sub_self, pow_zero, huaCubicSum_def, Finset.Icc_self,
              Finset.sum_singleton, Nat.cast_one, norm_mul, Complex.norm_natCast, norm_stdExp,
              mul_one, show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
            nlinarith
          · rw [huaCubicSum_prime_pow_step_one_dvd hp hp3 (by omega) hc b₁,
              show 3 - 2 = 1 by decide, pow_one, norm_mul, Complex.norm_natCast]
            have hp_dvd_g : p ≤ Nat.gcd (p ^ 3) ((p : ℤ) * b₁).natAbs :=
              Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos 3))
                (Nat.dvd_gcd (dvd_pow_self p (by norm_num))
                  (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right p _))
            have hp_le_g : (p : ℝ) ^ (1 / 2 : ℝ) ≤
                (Nat.gcd (p ^ 3) ((p : ℤ) * b₁).natAbs : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp_dvd_g) (by norm_num)
            have hp2_eq : (p : ℝ) * (p : ℝ) =
                (p : ℝ) ^ (((3 : ℕ) : ℝ) / 2) * (p : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hp_pos,
                show (((3 : ℕ) : ℝ) / 2 + 1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
            calc (p : ℝ) * ‖huaCubicSum p (c * (p : ℤ)) b₁‖
                ≤ (p : ℝ) * (p : ℝ) :=
                  mul_le_mul_of_nonneg_left (norm_huaCubicSum_le p _ _) (by positivity)
              _ ≤ 6 * (p : ℝ) ^ (((3 : ℕ) : ℝ) / 2) *
                    (Nat.gcd (p ^ 3) ((p : ℤ) * b₁).natAbs : ℝ) ^ (1 / 2 : ℝ) := by
                  rw [hp2_eq]; nlinarith [show 0 < (p : ℝ) ^ (((3 : ℕ) : ℝ) / 2) by positivity]
          · by_cases hpb1 : (p : ℤ) ∣ b₁
            · obtain ⟨b₂, rfl⟩ := hpb1
              rw [show (p : ℤ) * ((p : ℤ) * b₂) = (p : ℤ) ^ 2 * b₂ by ring,
                huaCubicSum_prime_pow_shift_three hp hp3 hr4 hc b₂,
                norm_mul, norm_pow, Complex.norm_natCast]
              have hih := ih (r - 3) (by omega) (by omega) b₂
              have hgcd_le : p * Nat.gcd (p ^ (r - 3)) b₂.natAbs ≤
                  Nat.gcd (p ^ r) ((p : ℤ) ^ 2 * b₂).natAbs := by
                refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos r))
                  (Nat.dvd_gcd ?_ ?_)
                · conv_rhs => rw [show r = (r - 3) + 3 by omega, pow_add,
                    show p ^ 3 = p * p ^ 2 by ring, ← mul_assoc]
                  exact dvd_mul_of_dvd_left
                    (mul_comm _ p ▸ mul_dvd_mul_right (Nat.gcd_dvd_left (p ^ (r - 3)) b₂.natAbs) p)
                    (p ^ 2)
                · rw [show (p : ℤ) ^ 2 * b₂ = (p : ℤ) * ((p : ℤ) * b₂) by ring,
                    Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
                  exact mul_dvd_mul_left p
                    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (p ^ (r - 3)) b₂.natAbs) p)
              have hstep := rpow_half_step hp hr4 hgcd_le
              calc (p : ℝ) ^ 2 * ‖huaCubicSum (p ^ (r - 3)) c b₂‖
                  ≤ (p : ℝ) ^ 2 * (6 * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
                      (Nat.gcd (p ^ (r - 3)) b₂.natAbs : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
                _ ≤ 6 * (p : ℝ) ^ ((r : ℝ) / 2) *
                      (Nat.gcd (p ^ r) ((p : ℤ) ^ 2 * b₂).natAbs : ℝ) ^ (1 / 2 : ℝ) := by linarith
            · have hvanish : huaCubicSum (p ^ r) c ((p : ℤ) * b₁) = 0 := by
                rw [huaCubicSum_prime_pow_step_one_dvd hp hp3 (by omega) hc b₁,
                  show r - 2 = (r - 3) + 1 by omega,
                  huaCubicSum_step_linear hp (by omega : 1 ≤ r - 3)]
                have hndvd : ∀ w : ℕ, ¬ ((p : ℤ) ∣ 3 * (c * (p : ℤ)) * (w : ℤ) ^ 2 + b₁) :=
                  fun w hdvd ↦ hpb1 ((dvd_add_right ⟨3 * c * (w : ℤ) ^ 2, by ring⟩).mp hdvd)
                simp [hndvd]
              rw [hvanish, norm_zero]; positivity
        · by_cases h2small : p = 2 ∧ (r = 2 ∨ r = 3)
          · obtain ⟨rfl, rfl | rfl⟩ := h2small
            · calc ‖huaCubicSum (2 ^ 2) c b‖ ≤ ((2 ^ 2 : ℕ) : ℝ) := norm_huaCubicSum_le _ _ _
                _ ≤ 6 * (2 : ℝ) ^ ((2 : ℝ) / 2) * (Nat.gcd (2 ^ 2) b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
                    rw [show ((2 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]; push_cast; nlinarith
            · calc ‖huaCubicSum (2 ^ 3) c b‖ ≤ ((2 ^ 3 : ℕ) : ℝ) := norm_huaCubicSum_le _ _ _
                _ ≤ 6 * (2 : ℝ) ^ ((3 : ℝ) / 2) * (Nat.gcd (2 ^ 3) b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
                    have h23 : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
                      conv_lhs => rw [← Real.rpow_one 2]
                      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    push_cast; nlinarith
          · rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · exact (norm_huaCubicSum_even_of_not_dvd hp (by omega) (fun hp2 ↦ by omega)
                h3c hpb).trans (le_mul_of_one_le_right (by positivity) hg1)
            · exact (norm_huaCubicSum_odd_of_not_dvd hp (by omega) (fun hp2 ↦ by omega)
                h3c hpb).trans (le_mul_of_one_le_right (by positivity) hg1)

/-- Sharpened prime-power bound with $\gcd(p^r, |b|)^{1/4}$: for $p$ prime, $r \ge 1$, and
$p \nmid c$, $\|U(p^r, c, b)\| \le 9 p^{r/2} \gcd(p^r, |b|)^{1/4}$. -/
theorem norm_huaCubicSum_prime_pow_le_quarter {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {c : ℤ} (hc : ¬ ((p : ℤ) ∣ c)) (b : ℤ) :
    ‖huaCubicSum (p ^ r) c b‖ ≤
      9 * (p : ℝ) ^ ((r : ℝ) / 2) * (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  induction r using Nat.strong_induction_on generalizing b with
  | ind r ih =>
    have hg1 : (1 : ℝ) ≤ (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast Nat.gcd_pos_of_pos_left b.natAbs (pow_pos hp.pos r))
        (by norm_num)
    rcases eq_or_ne r 1 with rfl | hr1
    · simp only [pow_one, Nat.cast_one]
      have h1 := norm_huaCubicSum_prime_le hp hc b
      rw [Real.sqrt_eq_rpow] at h1
      nlinarith [show 0 < (p : ℝ) ^ ((1 : ℝ) / 2) by positivity,
        show (1 : ℝ) ≤ (Nat.gcd p b.natAbs : ℝ) ^ (1 / 4 : ℝ) by simpa only [pow_one] using hg1]
    · by_cases hp3 : p = 3
      · subst hp3
        rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | hr4
        · calc ‖huaCubicSum (3 ^ 2) c b‖ ≤ ((3 ^ 2 : ℕ) : ℝ) := norm_huaCubicSum_le _ _ _
            _ ≤ 9 * (3 : ℝ) ^ ((2 : ℝ) / 2) * (Nat.gcd (3 ^ 2) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                rw [show ((2 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]; push_cast; nlinarith
        · calc ‖huaCubicSum (3 ^ 3) c b‖ ≤ ((3 ^ 3 : ℕ) : ℝ) := norm_huaCubicSum_le _ _ _
            _ ≤ 9 * (3 : ℝ) ^ ((3 : ℝ) / 2) * (Nat.gcd (3 ^ 3) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num),
                  Real.rpow_one, ← Real.sqrt_eq_rpow]
                have h27 : (9 : ℝ) ≤ 9 * Real.sqrt 3 := by
                  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
                push_cast; nlinarith
        · by_cases hb3 : (3 : ℤ) ∣ b
          · obtain ⟨b₁, rfl⟩ := hb3
            by_cases hb1_3 : (3 : ℤ) ∣ b₁
            · obtain ⟨b₂, rfl⟩ := hb1_3
              rw [show 3 * (3 * b₂) = 9 * b₂ by ring,
                huaCubicSum_three_pow_shift_three hr4 hc b₂, norm_mul, Complex.norm_ofNat]
              have hih := ih (r - 3) (by omega) (by omega) b₂
              have hgcd_le : 3 ^ 2 * Nat.gcd (3 ^ (r - 3)) b₂.natAbs ≤
                  Nat.gcd (3 ^ r) (9 * b₂).natAbs := by
                refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos (by norm_num) r))
                  (Nat.dvd_gcd ?_ ?_)
                · conv_rhs => rw [show r = 2 + (r - 3) + 1 by omega, pow_add, pow_add]
                  exact dvd_mul_of_dvd_left
                    (mul_dvd_mul_left (3 ^ 2) (Nat.gcd_dvd_left (3 ^ (r - 3)) b₂.natAbs)) (3 ^ 1)
                · rw [Int.natAbs_mul, show ((9 : ℤ).natAbs) = 3 ^ 2 by decide]
                  exact mul_dvd_mul_left (3 ^ 2) (Nat.gcd_dvd_right (3 ^ (r - 3)) b₂.natAbs)
              have hstep := rpow_quarter_step Nat.prime_three hr4 hgcd_le
              norm_num at hstep ⊢
              linarith [mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 9)]
            · rcases (by omega : r = 4 ∨ 5 ≤ r) with rfl | hr5
              · calc ‖huaCubicSum (3 ^ 4) c (3 * b₁)‖ ≤ ((3 ^ 4 : ℕ) : ℝ) :=
                      norm_huaCubicSum_le _ _ _
                  _ ≤ 9 * (3 : ℝ) ^ ((4 : ℝ) / 2) *
                        (Nat.gcd (3 ^ 4) (3 * b₁).natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                      rw [show ((4 : ℝ) / 2) = 2 by norm_num, Real.rpow_two]; push_cast; nlinarith
              · calc ‖huaCubicSum (3 ^ r) c (3 * b₁)‖
                    ≤ 6 * (3 : ℝ) ^ ((r : ℝ) / 2) :=
                      norm_huaCubicSum_three_pow_single_dvd_le hr5 hc hb1_3
                  _ ≤ 9 * (3 : ℝ) ^ ((r : ℝ) / 2) *
                        (Nat.gcd (3 ^ r) (3 * b₁).natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                      nlinarith [show (0 : ℝ) < (3 : ℝ) ^ ((r : ℝ) / 2) by positivity]
          · conv_lhs => rw [show r = (r - 1) + 1 by omega,
              huaCubicSum_step_linear Nat.prime_three (by omega : 1 ≤ r - 1) c b]
            have hndvd : ∀ y : ℕ, ¬ ((3 : ℤ) ∣ 3 * c * (y : ℤ) ^ 2 + b) := fun y hdvd ↦
              hb3 ((dvd_add_right ⟨c * (y : ℤ) ^ 2, by ring⟩).mp hdvd)
            simp only [Nat.cast_ofNat, hndvd, ↓reduceIte, mul_zero, Finset.sum_const_zero,
              norm_zero]; positivity
      · have h3c : ¬ ((p : ℤ) ∣ 3 * c) := fun hdvd ↦ (hpZ.dvd_mul.mp hdvd).elim
          (fun h3 ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
            (Int.ofNat_dvd.mp h3))) hc
        by_cases hpb : (p : ℤ) ∣ b
        · obtain ⟨b₁, rfl⟩ := hpb
          rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | hr4
          · rw [huaCubicSum_prime_pow_step_one_dvd hp hp3 le_rfl hc b₁]
            simp only [Nat.sub_self, pow_zero, huaCubicSum_def, Finset.Icc_self,
              Finset.sum_singleton, Nat.cast_one, norm_mul, Complex.norm_natCast, norm_stdExp,
              mul_one, show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
            nlinarith
          · rw [huaCubicSum_prime_pow_step_one_dvd hp hp3 (by omega) hc b₁,
              show 3 - 2 = 1 by decide, pow_one]
            by_cases hpb1 : (p : ℤ) ∣ b₁
            · obtain ⟨b₂, rfl⟩ := hpb1
              rw [norm_mul, Complex.norm_natCast]
              have hp2_dvd_g : p ^ 2 ≤ Nat.gcd (p ^ 3) ((p : ℤ) * ((p : ℤ) * b₂)).natAbs :=
                Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos 3))
                  (Nat.dvd_gcd (pow_dvd_pow p (by decide))
                    (by rw [show (p : ℤ) * ((p : ℤ) * b₂) = ((p ^ 2 : ℕ) : ℤ) * b₂ by
                          push_cast; ring, Int.natAbs_mul, Int.natAbs_natCast]
                        exact dvd_mul_right _ _))
              have hp_le_g : (p : ℝ) ^ (1 / 2 : ℝ) ≤
                  (Nat.gcd (p ^ 3) ((p : ℤ) * ((p : ℤ) * b₂)).natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                have h1 : (p : ℝ) ^ (1 / 2 : ℝ) = (((p ^ 2 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
                  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
                rw [h1]
                exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp2_dvd_g) (by norm_num)
              have hp2_eq : (p : ℝ) * (p : ℝ) =
                  (p : ℝ) ^ (((3 : ℕ) : ℝ) / 2) * (p : ℝ) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add hp_pos,
                  show (((3 : ℕ) : ℝ) / 2 + 1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
              calc (p : ℝ) * ‖huaCubicSum p (c * (p : ℤ)) ((p : ℤ) * b₂)‖
                  ≤ (p : ℝ) * (p : ℝ) :=
                    mul_le_mul_of_nonneg_left (norm_huaCubicSum_le p _ _) (by positivity)
                _ ≤ 9 * (p : ℝ) ^ (((3 : ℕ) : ℝ) / 2) *
                      (Nat.gcd (p ^ 3) ((p : ℤ) * ((p : ℤ) * b₂)).natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                    rw [hp2_eq]; nlinarith [show 0 < (p : ℝ) ^ (((3 : ℕ) : ℝ) / 2) by positivity]
            · have hzero : huaCubicSum p (c * (p : ℤ)) b₁ = 0 := by
                have hp0 : (p : ℝ) ≠ 0 := by positivity
                have hterm : ∀ z ∈ Finset.Icc (1 : ℕ) p,
                    stdExp ((((c * (p : ℤ) : ℤ) : ℝ) * (z : ℝ) ^ 3 + (b₁ : ℝ) * (z : ℝ)) / p) =
                      stdExp ((b₁ : ℝ) * (z : ℝ) / p) := fun z _ ↦
                  stdExp_eq_of_sub_int (c * (z : ℤ) ^ 3) (by push_cast; field_simp; ring)
                rw [huaCubicSum_def, Finset.sum_congr rfl hterm, sum_Icc_stdExp_int_div hp.pos b₁,
                  ite_eq_right_iff.mpr (fun h ↦ (hpb1 h).elim)]
              rw [hzero, mul_zero, norm_zero]; positivity
          · by_cases hpb1 : (p : ℤ) ∣ b₁
            · obtain ⟨b₂, rfl⟩ := hpb1
              rw [show (p : ℤ) * ((p : ℤ) * b₂) = (p : ℤ) ^ 2 * b₂ by ring,
                huaCubicSum_prime_pow_shift_three hp hp3 hr4 hc b₂,
                norm_mul, norm_pow, Complex.norm_natCast]
              have hih := ih (r - 3) (by omega) (by omega) b₂
              have hgcd_le : p ^ 2 * Nat.gcd (p ^ (r - 3)) b₂.natAbs ≤
                  Nat.gcd (p ^ r) ((p : ℤ) ^ 2 * b₂).natAbs := by
                refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos r))
                  (Nat.dvd_gcd ?_ ?_)
                · conv_rhs => rw [show r = 2 + (r - 3) + 1 by omega, pow_add, pow_add]
                  exact dvd_mul_of_dvd_left
                    (mul_dvd_mul_left (p ^ 2) (Nat.gcd_dvd_left (p ^ (r - 3)) b₂.natAbs)) (p ^ 1)
                · rw [show (p : ℤ) ^ 2 * b₂ = ((p ^ 2 : ℕ) : ℤ) * b₂ by push_cast; ring,
                    Int.natAbs_mul, Int.natAbs_natCast]
                  exact mul_dvd_mul_left (p ^ 2) (Nat.gcd_dvd_right (p ^ (r - 3)) b₂.natAbs)
              have hstep := rpow_quarter_step hp hr4 hgcd_le
              calc (p : ℝ) ^ 2 * ‖huaCubicSum (p ^ (r - 3)) c b₂‖
                  ≤ (p : ℝ) ^ 2 * (9 * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) *
                      (Nat.gcd (p ^ (r - 3)) b₂.natAbs : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
                _ ≤ 9 * (p : ℝ) ^ ((r : ℝ) / 2) *
                      (Nat.gcd (p ^ r) ((p : ℤ) ^ 2 * b₂).natAbs : ℝ) ^ (1 / 4 : ℝ) := by linarith
            · have hvanish : huaCubicSum (p ^ r) c ((p : ℤ) * b₁) = 0 := by
                rw [huaCubicSum_prime_pow_step_one_dvd hp hp3 (by omega) hc b₁,
                  show r - 2 = (r - 3) + 1 by omega,
                  huaCubicSum_step_linear hp (by omega : 1 ≤ r - 3)]
                have hndvd : ∀ w : ℕ, ¬ ((p : ℤ) ∣ 3 * (c * (p : ℤ)) * (w : ℤ) ^ 2 + b₁) :=
                  fun w hdvd ↦ hpb1 ((dvd_add_right ⟨3 * c * (w : ℤ) ^ 2, by ring⟩).mp hdvd)
                simp [hndvd]
              rw [hvanish, norm_zero]; positivity
        · by_cases h2small : p = 2 ∧ (r = 2 ∨ r = 3)
          · obtain ⟨rfl, rfl | rfl⟩ := h2small
            · calc ‖huaCubicSum (2 ^ 2) c b‖ ≤ ((2 ^ 2 : ℕ) : ℝ) := norm_huaCubicSum_le _ _ _
                _ ≤ 9 * (2 : ℝ) ^ ((2 : ℝ) / 2) * (Nat.gcd (2 ^ 2) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                    rw [show ((2 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]; push_cast; nlinarith
            · calc ‖huaCubicSum (2 ^ 3) c b‖ ≤ ((2 ^ 3 : ℕ) : ℝ) := norm_huaCubicSum_le _ _ _
                _ ≤ 9 * (2 : ℝ) ^ ((3 : ℝ) / 2) * (Nat.gcd (2 ^ 3) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                    have h23 : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
                      conv_lhs => rw [← Real.rpow_one 2]
                      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                    push_cast; nlinarith
          · rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · calc ‖huaCubicSum (p ^ (k + k)) c b‖
                  ≤ 6 * (p : ℝ) ^ (((k + k : ℕ) : ℝ) / 2) :=
                    norm_huaCubicSum_even_of_not_dvd hp (by omega) (fun hp2 ↦ by omega) h3c hpb
                _ ≤ 9 * (p : ℝ) ^ (((k + k : ℕ) : ℝ) / 2) *
                      (Nat.gcd (p ^ (k + k)) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                    nlinarith [show 0 < (p : ℝ) ^ (((k + k : ℕ) : ℝ) / 2) by positivity]
            · calc ‖huaCubicSum (p ^ (2 * k + 1)) c b‖
                  ≤ 6 * (p : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) :=
                    norm_huaCubicSum_odd_of_not_dvd hp (by omega) (fun hp2 ↦ by omega) h3c hpb
                _ ≤ 9 * (p : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) *
                      (Nat.gcd (p ^ (2 * k + 1)) b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
                    nlinarith [show 0 < (p : ℝ) ^ (((2 * k + 1 : ℕ) : ℝ) / 2) by positivity]

/-! ### Hooley's estimate, cube-scaled prime-power reduction, and Hua's sum bound -/

/-- Hooley's coprime estimate: for $q \ge 1$ and $c, b \in \mathbb{Z}$ with $\gcd(|c|, q) = 1$,
$\|U(q, c, b)\| \le 9^{\omega(q)} q^{1/2} \gcd(q, |b|)^{1/4}$. -/
theorem norm_huaCubicSum_coprime_le_pow_primeFactors {q : ℕ} (hq : 1 ≤ q) {c : ℤ}
    (hc : Nat.Coprime c.natAbs q) (b : ℤ) :
    ‖huaCubicSum q c b‖ ≤
      (9 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 2 : ℝ) *
        (Nat.gcd q b.natAbs : ℝ) ^ (1 / 4 : ℝ) := by
  have hpr_bound : ∀ (p r : ℕ) (c₀ b₀ : ℤ), p.Prime → 1 ≤ r →
      Nat.Coprime c₀.natAbs (p ^ r) →
      ‖huaCubicSum (p ^ r) c₀ b₀‖ ≤
        (9 : ℝ) ^ (p ^ r).primeFactors.card * ((p ^ r : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          (Nat.gcd (p ^ r) b₀.natAbs : ℝ) ^ (1 / 4 : ℝ) := fun p r c₀ b₀ hp hr hcop1 ↦ by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hc_ndvd : ¬ ((p : ℤ) ∣ c₀) := fun hdvd ↦ hp.not_dvd_one
      ((hcop1.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))).gcd_eq_one ▸
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hdvd) dvd_rfl)
    rw [Nat.primeFactors_prime_pow (by omega : r ≠ 0) hp, Finset.card_singleton, pow_one,
      show ((p ^ r : ℕ) : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ ((r : ℝ) / 2) by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; ring]
    exact norm_huaCubicSum_prime_pow_le_quarter hp hr hc_ndvd b₀
  have h := prod_prime_pow_le_of_mul
    (f := fun q (p : ℤ × ℤ) ↦
      if Nat.Coprime p.1.natAbs q then ‖huaCubicSum q p.1 p.2‖ else 0)
    (g := fun q (p : ℤ × ℤ) ↦ (9 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 2 : ℝ) *
      (Nat.gcd q p.2.natAbs : ℝ) ^ (1 / 4 : ℝ))
    (fun _ _ ↦ by split_ifs <;> positivity) (fun _ ↦ by simp [huaCubicSum_def])
    (fun p r x hp hr ↦ by
      rcases x with ⟨c₀, b₀⟩; dsimp only
      by_cases hcop1 : Nat.Coprime c₀.natAbs (p ^ r)
      · split_ifs; exact hpr_bound p r c₀ b₀ hp hr hcop1
      · split_ifs; positivity)
    (fun p r q₂ x hp hr hq₂ hcop ↦ by
      rcases x with ⟨c₀, b₀⟩
      refine ⟨(c₀ * (q₂ : ℤ) ^ 2, b₀), (c₀ * ((p ^ r : ℕ) : ℤ) ^ 2, b₀), ?_, ?_⟩
      · dsimp only
        by_cases hcop_all : Nat.Coprime c₀.natAbs (p ^ r * q₂)
        · have hcop1 := coprime_mul_sq_of_coprime hcop_all hcop
          have hcop2 := coprime_mul_sq_of_coprime (mul_comm (p ^ r) q₂ ▸ hcop_all) hcop.symm
          split_ifs
          rw [huaCubicSum_mul_of_coprime hcop, norm_mul]
          exact mul_le_mul_of_nonneg_right (hpr_bound p r _ b₀ hp hr hcop1) (norm_nonneg _)
        · split_ifs <;> positivity
      · rw [Nat.primeFactors_mul (pow_ne_zero r hp.ne_zero) (by omega),
          Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add,
          nat_gcd_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        exact le_of_eq (by ring))
    q.primeFactors.card q (c, b) hq le_rfl
  dsimp only at h; split_ifs at h
  exact h

private lemma norm_huaCubicSum_prime_pow_cube_mul_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {a d : ℤ} (ha : Nat.Coprime a.natAbs p) (hd : Squarefree d) (b : ℤ) :
    ‖huaCubicSum (p ^ r) (a * d ^ 3) b‖ ≤
      6 * (p : ℝ) ^ ((r : ℝ) / 2) * (Nat.gcd (p ^ r) b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have ha_ndvd : ¬ ((p : ℤ) ∣ a) := fun hpa ↦
    hp.not_dvd_one (ha.gcd_eq_one ▸ Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpa) dvd_rfl)
  by_cases hpd : (p : ℤ) ∣ d
  · obtain ⟨d₁, rfl⟩ := hpd
    have hpd₁ : ¬ ((p : ℤ) ∣ d₁) := fun hpd₁ ↦ hpZ.not_isUnit
      (hd (p : ℤ) (by rcases hpd₁ with ⟨k, rfl⟩; exact ⟨k, by ring⟩))
    have hcoeff : a * ((p : ℤ) * d₁) ^ 3 = ((p ^ 3 : ℕ) : ℤ) * (a * d₁ ^ 3) := by push_cast; ring
    rcases (by omega : r ≤ 3 ∨ 4 ≤ r) with hr3 | hr4
    · have hconst : ∀ z ∈ Finset.Icc (1 : ℕ) (p ^ r),
          stdExp ((((a * ((p : ℤ) * d₁) ^ 3 : ℤ) : ℝ) * (z : ℝ) ^ 3 + (b : ℝ) * (z : ℝ)) /
            ↑(p ^ r)) = stdExp ((b : ℝ) * (z : ℝ) / ↑(p ^ r)) := fun z _ ↦ by
        obtain ⟨t, ht⟩ : p ^ r ∣ p ^ 3 := pow_dvd_pow p hr3
        have htZ : ((p ^ r : ℕ) : ℤ) * (t : ℤ) = ((p ^ 3 : ℕ) : ℤ) := by exact_mod_cast ht.symm
        rw [show (((a * ((p : ℤ) * d₁) ^ 3 : ℤ) : ℝ) * (z : ℝ) ^ 3 + (b : ℝ) * (z : ℝ)) =
            ((a * ((p : ℤ) * d₁) ^ 3 * (z : ℤ) ^ 3 + b * (z : ℤ) : ℤ) : ℝ) by push_cast; ring,
          show (b : ℝ) * (z : ℝ) = ((b * (z : ℤ) : ℤ) : ℝ) by push_cast; ring]
        refine stdExp_int_div_eq_of_modeq (pow_pos hp.pos r)
          (x := a * ((p : ℤ) * d₁) ^ 3 * (z : ℤ) ^ 3 + b * (z : ℤ)) (y := b * (z : ℤ))
          (Int.modEq_iff_dvd.mpr ⟨-(t : ℤ) * (a * d₁ ^ 3) * (z : ℤ) ^ 3, by
            rw [hcoeff]; linear_combination (a * d₁ ^ 3) * (z : ℤ) ^ 3 * htZ⟩)
      rw [huaCubicSum_def, Finset.sum_congr rfl hconst, sum_Icc_stdExp_int_div (pow_pos hp.pos r)]
      by_cases hdvd_b : ((p ^ r : ℕ) : ℤ) ∣ b
      · simp only [hdvd_b, ↓reduceIte, Complex.norm_natCast]
        rw [Nat.gcd_eq_left (Int.ofNat_dvd_left.mp hdvd_b), Nat.cast_pow,
          ← Real.rpow_natCast (p : ℝ) r, ← Real.rpow_mul hp_pos.le (r : ℝ) (1 / 2 : ℝ),
          mul_assoc (6 : ℝ), ← Real.rpow_add hp_pos,
          show (r : ℝ) / 2 + (r : ℝ) * (1 / 2 : ℝ) = (r : ℝ) by ring]
        nlinarith [show (0 : ℝ) < (p : ℝ) ^ (r : ℝ) by positivity]
      · simp only [hdvd_b, ↓reduceIte, norm_zero]; positivity
    · by_cases hp3b : ((p ^ 3 : ℕ) : ℤ) ∣ b
      · obtain ⟨b₃, rfl⟩ := hp3b
        have hred : huaCubicSum (p ^ r) (a * ((p : ℤ) * d₁) ^ 3) (((p ^ 3 : ℕ) : ℤ) * b₃) =
            (p : ℂ) ^ 3 * huaCubicSum (p ^ (r - 3)) (a * d₁ ^ 3) b₃ := by
          rw [huaCubicSum_def, huaCubicSum_def, show r = (r - 3) + 3 by omega, pow_add,
            sum_Icc_mul_split (pow_pos hp.pos (r - 3)), Finset.sum_comm]
          have hk_eq : ∀ k ∈ Finset.range (p ^ 3),
              (∑ y ∈ Finset.Icc (1 : ℕ) (p ^ (r - 3)),
                stdExp ((((a * ((p : ℤ) * d₁) ^ 3 : ℤ) : ℝ) * ((y + p ^ (r - 3) * k : ℕ) : ℝ) ^ 3 +
                  ((((p ^ 3 : ℕ) : ℤ) * b₃ : ℤ) : ℝ) * ((y + p ^ (r - 3) * k : ℕ) : ℝ)) /
                    ↑(p ^ (r - 3) * p ^ 3))) =
              ∑ y ∈ Finset.Icc (1 : ℕ) (p ^ (r - 3)),
                stdExp ((((a * d₁ ^ 3 : ℤ) : ℝ) * (y : ℝ) ^ 3 + (b₃ : ℝ) * (y : ℝ)) /
                  ↑(p ^ (r - 3))) :=
            fun k _ ↦ Finset.sum_congr rfl fun y _ ↦ by
              have hp30 : (p : ℝ) ^ 3 ≠ 0 := by positivity
              have hpr3 : (p : ℝ) ^ (r - 3) ≠ 0 := by positivity
              refine stdExp_eq_of_sub_int (a * d₁ ^ 3 * (3 * (y : ℤ) ^ 2 * (k : ℤ) +
                3 * (y : ℤ) * ((p ^ (r - 3) : ℕ) : ℤ) * (k : ℤ) ^ 2 +
                ((p ^ (r - 3) : ℕ) : ℤ) ^ 2 * (k : ℤ) ^ 3) + b₃ * (k : ℤ)) ?_
              push_cast; field_simp; ring
          rw [Finset.sum_congr rfl hk_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; rfl
        have hndvd_ad₁ : ¬ ((p : ℤ) ∣ a * d₁ ^ 3) := fun hdvd ↦
          (hpZ.dvd_mul.mp hdvd).elim ha_ndvd (fun h3 ↦ hpd₁ (hpZ.dvd_of_dvd_pow h3))
        rw [hred, norm_mul, norm_pow, Complex.norm_natCast]
        have hih := norm_huaCubicSum_prime_pow_le hp (by omega : 1 ≤ r - 3) hndvd_ad₁ b₃
        have hgcd_eq : p ^ 3 * Nat.gcd (p ^ (r - 3)) b₃.natAbs =
            Nat.gcd (p ^ r) (((p ^ 3 : ℕ) : ℤ) * b₃).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, show r = (r - 3) + 3 by omega, pow_add,
            mul_comm (p ^ (r - 3)) (p ^ 3), Nat.gcd_mul_left, Nat.add_sub_cancel]
        rw [← hgcd_eq, Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
          show ((p : ℝ) ^ 3) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (3 / 2 : ℝ) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num,
          show (p : ℝ) ^ ((r : ℝ) / 2) =
            (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (((r - 3 : ℕ) : ℝ) / 2) by
            rw [← Real.rpow_add hp_pos]; congr 1
            have : (r : ℝ) = ((r - 3 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : r = (r - 3) + 3)
            linarith,
          show (p : ℝ) ^ 3 = (p : ℝ) ^ (3 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) by
            rw [← Real.rpow_add hp_pos, show (3 / 2 : ℝ) + 3 / 2 = (3 : ℕ) by norm_num,
              Real.rpow_natCast]]
        nlinarith [show (0 : ℝ) < (p : ℝ) ^ (3 / 2 : ℝ) by positivity]
      · have hvanish : huaCubicSum (p ^ r) (a * ((p : ℤ) * d₁) ^ 3) b = 0 := by
          rw [huaCubicSum_def, show r = (r - 3) + 3 by omega, pow_add,
            sum_Icc_mul_split (pow_pos hp.pos (r - 3))]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          have hterm : ∀ k ∈ Finset.range (p ^ 3),
              stdExp ((((a * ((p : ℤ) * d₁) ^ 3 : ℤ) : ℝ) * ((y + p ^ (r - 3) * k : ℕ) : ℝ) ^ 3 +
                (b : ℝ) * ((y + p ^ (r - 3) * k : ℕ) : ℝ)) / ↑(p ^ (r - 3) * p ^ 3)) =
              stdExp ((((a * ((p : ℤ) * d₁) ^ 3 : ℤ) : ℝ) * (y : ℝ) ^ 3 + (b : ℝ) * (y : ℝ)) /
                ↑(p ^ (r - 3) * p ^ 3)) * stdExp ((b : ℝ) * (k : ℝ) / ↑(p ^ 3)) := fun k _ ↦ by
            have hp30 : (p : ℝ) ^ 3 ≠ 0 := by positivity
            have hpr3 : (p : ℝ) ^ (r - 3) ≠ 0 := by positivity
            rw [← stdExp_add]
            refine stdExp_eq_of_sub_int (a * d₁ ^ 3 * (3 * (y : ℤ) ^ 2 * (k : ℤ) +
              3 * (y : ℤ) * ((p ^ (r - 3) : ℕ) : ℤ) * (k : ℤ) ^ 2 +
              ((p ^ (r - 3) : ℕ) : ℤ) ^ 2 * (k : ℤ) ^ 3)) ?_
            rw [hcoeff]; push_cast; field_simp; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
            sum_range_stdExp_int_div (pow_pos hp.pos 3), ite_eq_right_iff.mpr (fun h ↦
              (hp3b h).elim), mul_zero]
        rw [hvanish, norm_zero]; positivity
  · exact norm_huaCubicSum_prime_pow_le hp hr (fun hdvd ↦
      (hpZ.dvd_mul.mp hdvd).elim ha_ndvd (fun h3 ↦ hpd (hpZ.dvd_of_dvd_pow h3))) b

/-- Cube-scaled prime-factor-count bound: for $q \ge 1$, squarefree $d \in \mathbb{Z}$, and
$a, b \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$,
$\|U(q, a d^3, b)\| \le 6^{\omega(q)} q^{1/2} \gcd(q, |b|)^{1/2}$. -/
theorem norm_huaCubicSum_cube_mul_le_pow_primeFactors {q : ℕ} (hq : 1 ≤ q) {a d : ℤ}
    (ha : Nat.Coprime a.natAbs q) (hd : Squarefree d) (b : ℤ) :
    ‖huaCubicSum q (a * d ^ 3) b‖ ≤
      (6 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 2 : ℝ) *
        (Nat.gcd q b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
  have hpr_bound : ∀ (p r : ℕ) (a₀ b₀ : ℤ), p.Prime → 1 ≤ r →
      Nat.Coprime a₀.natAbs (p ^ r) →
      ‖huaCubicSum (p ^ r) (a₀ * d ^ 3) b₀‖ ≤
        (6 : ℝ) ^ (p ^ r).primeFactors.card * ((p ^ r : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          (Nat.gcd (p ^ r) b₀.natAbs : ℝ) ^ (1 / 2 : ℝ) := fun p r a₀ b₀ hp hr hcop1 ↦ by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    rw [Nat.primeFactors_prime_pow (by omega : r ≠ 0) hp, Finset.card_singleton, pow_one,
      show ((p ^ r : ℕ) : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ ((r : ℝ) / 2) by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; congr 1; ring]
    exact norm_huaCubicSum_prime_pow_cube_mul_le hp hr
      (hcop1.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))) hd b₀
  have h := prod_prime_pow_le_of_mul
    (f := fun q (p : ℤ × ℤ) ↦
      if Nat.Coprime p.1.natAbs q then ‖huaCubicSum q (p.1 * d ^ 3) p.2‖ else 0)
    (g := fun q (p : ℤ × ℤ) ↦ (6 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 2 : ℝ) *
      (Nat.gcd q p.2.natAbs : ℝ) ^ (1 / 2 : ℝ))
    (fun _ _ ↦ by split_ifs <;> positivity) (fun _ ↦ by simp [huaCubicSum_def])
    (fun p r x hp hr ↦ by
      rcases x with ⟨a₀, b₀⟩; dsimp only
      by_cases hcop1 : Nat.Coprime a₀.natAbs (p ^ r)
      · split_ifs; exact hpr_bound p r a₀ b₀ hp hr hcop1
      · split_ifs; positivity)
    (fun p r q₂ x hp hr hq₂ hcop ↦ by
      rcases x with ⟨a₀, b₀⟩
      refine ⟨(a₀ * (q₂ : ℤ) ^ 2, b₀), (a₀ * ((p ^ r : ℕ) : ℤ) ^ 2, b₀), ?_, ?_⟩
      · dsimp only
        by_cases hcop_all : Nat.Coprime a₀.natAbs (p ^ r * q₂)
        · have hcop1 := coprime_mul_sq_of_coprime hcop_all hcop
          have hcop2 := coprime_mul_sq_of_coprime (mul_comm (p ^ r) q₂ ▸ hcop_all) hcop.symm
          split_ifs
          rw [huaCubicSum_mul_of_coprime hcop, norm_mul,
            show a₀ * d ^ 3 * (q₂ : ℤ) ^ 2 = (a₀ * (q₂ : ℤ) ^ 2) * d ^ 3 by ring,
            show a₀ * d ^ 3 * ((p ^ r : ℕ) : ℤ) ^ 2 =
              (a₀ * ((p ^ r : ℕ) : ℤ) ^ 2) * d ^ 3 by ring]
          exact mul_le_mul_of_nonneg_right (hpr_bound p r _ b₀ hp hr hcop1) (norm_nonneg _)
        · split_ifs <;> positivity
      · rw [Nat.primeFactors_mul (pow_ne_zero r hp.ne_zero) (by omega),
          Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add,
          nat_gcd_mul_of_coprime hcop, Nat.cast_mul, Nat.cast_mul,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
        exact le_of_eq (by ring))
    q.primeFactors.card q (a, b) hq le_rfl
  dsimp only at h; split_ifs at h
  exact h

/-- For every $\varepsilon > 0$, there exists $C > 0$ such that for all $q \ge 1$, squarefree
$d \in \mathbb{Z}$, and $a, b \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$,
$\|U(q, a d^3, b)\| \le C q^{1/2 + \varepsilon} \gcd(q, |b|)^{1/2}$. -/
theorem norm_huaCubicSum_cube_mul_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (a b d : ℤ), 1 ≤ q → Nat.Coprime a.natAbs q →
      Squarefree d →
      ‖huaCubicSum q (a * d ^ 3) b‖ ≤
        C * (q : ℝ) ^ (1 / 2 + ε) * (Nat.gcd q b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by
  refine ⟨(Nat.divisorRpowBoundConst (ε / 3)) ^ 3,
    pow_pos (Nat.divisorRpowBoundConst_pos (by positivity)) 3, fun q a b d hq ha hd ↦ ?_⟩
  have h := norm_huaCubicSum_cube_mul_le_pow_primeFactors hq ha hd b
  have hω : (6 : ℝ) ^ q.primeFactors.card ≤
      (Nat.divisorRpowBoundConst (ε / 3)) ^ 3 * (q : ℝ) ^ ε := by
    have h2 : (2 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ) := by
      exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega : q ≠ 0)
    have hdiv := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
      (by positivity : 0 < ε / 3) q
    calc (6 : ℝ) ^ q.primeFactors.card
        ≤ ((2 : ℝ) ^ q.primeFactors.card) ^ 3 := by
          rw [← pow_mul, mul_comm, pow_mul]; gcongr; norm_num
      _ ≤ (q.divisors.card : ℝ) ^ 3 := by gcongr
      _ ≤ (Nat.divisorRpowBoundConst (ε / 3) * (q : ℝ) ^ (ε / 3)) ^ 3 := by gcongr
      _ = (Nat.divisorRpowBoundConst (ε / 3)) ^ 3 * (q : ℝ) ^ ε := by
          rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (ε / 3)) 3,
            ← Real.rpow_mul (by positivity)]; congr 2; ring
  rw [show (1 / 2 + ε : ℝ) = ε + 1 / 2 by ring, Real.rpow_add (by positivity)]
  calc ‖huaCubicSum q (a * d ^ 3) b‖
      ≤ (6 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (1 / 2 : ℝ) *
          (Nat.gcd q b.natAbs : ℝ) ^ (1 / 2 : ℝ) := h
    _ ≤ ((Nat.divisorRpowBoundConst (ε / 3)) ^ 3 * (q : ℝ) ^ ε) *
          (q : ℝ) ^ (1 / 2 : ℝ) * (Nat.gcd q b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by gcongr
    _ = (Nat.divisorRpowBoundConst (ε / 3)) ^ 3 * ((q : ℝ) ^ ε * (q : ℝ) ^ (1 / 2 : ℝ)) *
          (Nat.gcd q b.natAbs : ℝ) ^ (1 / 2 : ℝ) := by ring

/-- Natural-number specialization of `norm_huaCubicSum_cube_mul_le`: for every $\varepsilon > 0$,
there exists $C > 0$ such that for all $q, a, b, d \in \mathbb{N}$ with $q \ge 1$,
$\gcd(a, q) = 1$, and $d$ squarefree,
$\|U(q, a d^3, b)\| \le C q^{1/2 + \varepsilon} \gcd(q, b)^{1/2}$. -/
theorem norm_huaCubicSum_cube_mul_le_nat {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a b d : ℕ), 1 ≤ q → Nat.Coprime a q → Squarefree d →
      ‖huaCubicSum q ((a : ℤ) * (d : ℤ) ^ 3) (b : ℤ)‖ ≤
        C * (q : ℝ) ^ (1 / 2 + ε) * (Nat.gcd q b : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := norm_huaCubicSum_cube_mul_le hε
  refine ⟨C, hC_pos, fun q a b d hq ha hd ↦ ?_⟩
  simpa [Int.natAbs_natCast] using
    hC q (a : ℤ) (b : ℤ) (d : ℤ) hq (by simpa using ha) (Int.squarefree_natCast.mpr hd)

end Papers.arxiv_2409_16795
