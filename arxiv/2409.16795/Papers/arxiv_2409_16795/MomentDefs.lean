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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_16795.Dissection

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime-Cube Representation Moments and Enveloping Circle-Method Bounds

This module formalizes the finite representation counts $\rho(n, N)$, the moments $M_\nu(N)$,
the enveloping-sieve solution count $M^\dagger(N)$, the exponential sum $Z(\alpha)$ of a finite
subset $\mathscr{Z} \subseteq \mathbb{N}$, the distinct sumset count $\Theta(N)$, Chebyshev's
first-moment lower bound, the enveloping sieve upper bound on $M_2(N)$, and the circle-method
orthogonality relations from Section 8 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».primeCubeRepCount`, `Papers.«arxiv-2409.16795».primeCubeMoment`:
  representation count $\rho(n, N)$ and $\nu$-th moment $M_\nu(N)$.
- `Papers.«arxiv-2409.16795».envelopingCubeSolCount`: off-diagonal enveloping solution count
  $M^\dagger(N)$.
- `Papers.«arxiv-2409.16795».charPolySet`: exponential polynomial
  $Z(\alpha) = \sum_{z \in \mathscr{Z}} e(\alpha z)$.
- `Papers.«arxiv-2409.16795».distinctCubeSumCount`: distinct shifted-cube cardinality $\Theta(N)$.
- `Papers.«arxiv-2409.16795».primeCubeMoment_one_ge`: Chebyshev lower bound on $M_1(N)$.
- `Papers.«arxiv-2409.16795».primeCubeMoment_two_le`: enveloping sieve bound
  $M_2(N) \le P Z + 2 M^\dagger(N)$.
- `Papers.«arxiv-2409.16795».envelopingCubeSolCount_le_integral`,
  `Papers.«arxiv-2409.16795».integral_normSq_charPolySet`: circle-method orthogonality bounds.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\eqref{91}`, `\eqref{90}`,
  `\eqref{92}`, `\eqref{93}`, lines 1021–1054, 1064): `primeCubeRepCount`, `primeCubeMoment`,
  `envelopingCubeSolCount`, `charPolySet`, `distinctCubeSumCount`, `primeCubeMoment_one_ge`,
  `primeCubeMoment_two_le`, `envelopingCubeSolCount_le_integral`, `integral_normSq_charPolySet`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset Filter MeasureTheory

/-! ### Representation counts, moments, and distinct sumset cardinality -/

/-- Prime-cube representation count $\rho(n, N)$: the number of primes $p \in (P, 2P]$ such that
$p^3 + z = n$ for some $z \in Z$. -/
noncomputable def primeCubeRepCount (Z : Finset ℕ) (P : ℝ) (n : ℕ) : ℕ :=
  ((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun p ↦ p.Prime ∧ ∃ z ∈ Z, p ^ 3 + z = n)).card

/-- Definitional equality for `primeCubeRepCount`. -/
theorem primeCubeRepCount_def (Z : Finset ℕ) (P : ℝ) (n : ℕ) :
    primeCubeRepCount Z P n =
      ((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter (fun p ↦ p.Prime ∧ ∃ z ∈ Z, p ^ 3 + z = n)).card := rfl

/-- The $\nu$-th moment $M_\nu(N) = \sum_n \rho(n, N)^\nu$ of the prime-cube representation
counts. -/
noncomputable def primeCubeMoment (Z : Finset ℕ) (P : ℝ) (ν : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (⌊2 * P⌋₊ ^ 3 + Z.sup id), (primeCubeRepCount Z P n : ℝ) ^ ν

/-- Definitional equality for `primeCubeMoment`. -/
theorem primeCubeMoment_def (Z : Finset ℕ) (P : ℝ) (ν : ℕ) :
    primeCubeMoment Z P ν =
      ∑ n ∈ Finset.Icc 1 (⌊2 * P⌋₊ ^ 3 + Z.sup id), (primeCubeRepCount Z P n : ℝ) ^ ν := rfl

/-- Nonnegativity of `primeCubeMoment`. -/
theorem primeCubeMoment_nonneg (Z : Finset ℕ) (P : ℝ) (ν : ℕ) : 0 ≤ primeCubeMoment Z P ν :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Enveloping solution count $M^\dagger(N)$: the number of quadruples
$(x_1, x_2, z_1, z_2)$ with $P < x_1 < x_2 \le 2P$, $\gcd(x_1, x_2, \varpi) = 1$,
$z_1, z_2 \in Z$, and $x_1^3 + z_1 = x_2^3 + z_2$. -/
noncomputable def envelopingCubeSolCount (Z : Finset ℕ) (P : ℝ) : ℕ :=
  ((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ ×ˢ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ ×ˢ Z ×ˢ Z).filter
    (fun t ↦ t.1 < t.2.1 ∧ Nat.gcd (Nat.gcd t.1 t.2.1) (cubePrimorial P) = 1 ∧
      t.1 ^ 3 + t.2.2.1 = t.2.1 ^ 3 + t.2.2.2)).card

/-- Definitional equality for `envelopingCubeSolCount`. -/
theorem envelopingCubeSolCount_def (Z : Finset ℕ) (P : ℝ) :
    envelopingCubeSolCount Z P =
      ((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ ×ˢ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ ×ˢ Z ×ˢ Z).filter
        (fun t ↦ t.1 < t.2.1 ∧ Nat.gcd (Nat.gcd t.1 t.2.1) (cubePrimorial P) = 1 ∧
          t.1 ^ 3 + t.2.2.1 = t.2.1 ^ 3 + t.2.2.2)).card := rfl

/-- Exponential polynomial $Z(\alpha) = \sum_{z \in Z} e(\alpha z)$ associated to a finite subset
$Z \subseteq \mathbb{N}$. -/
noncomputable def charPolySet (Z : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ z ∈ Z, CircleMethod.stdExp (α * (z : ℝ))

/-- Definitional equality for `charPolySet`. -/
theorem charPolySet_def (Z : Finset ℕ) (α : ℝ) :
    charPolySet Z α = ∑ z ∈ Z, CircleMethod.stdExp (α * (z : ℝ)) := rfl

/-- Distinct shifted-cube cardinality $\Theta(N)$: the number of distinct values taken by
$x^3 + z$ as $x$ varies over $(P, 2P] \cap \mathbb{N}$ and $z$ varies over $Z$. -/
noncomputable def distinctCubeSumCount (Z : Finset ℕ) (P : ℝ) : ℕ :=
  ((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ ×ˢ Z).image (fun t ↦ t.1 ^ 3 + t.2)).card

/-- Definitional equality for `distinctCubeSumCount`. -/
theorem distinctCubeSumCount_def (Z : Finset ℕ) (P : ℝ) :
    distinctCubeSumCount Z P =
      ((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ ×ˢ Z).image (fun t ↦ t.1 ^ 3 + t.2)).card := rfl

/-- Product-filter characterization of `primeCubeRepCount`. -/
theorem primeCubeRepCount_eq_card_prod (Z : Finset ℕ) (P : ℝ) (n : ℕ) :
    primeCubeRepCount Z P n =
      (((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime ×ˢ Z).filter
        (fun t ↦ t.1 ^ 3 + t.2 = n)).card := by
  classical
  rw [primeCubeRepCount_def]
  refine Finset.card_bij (fun p _ ↦ (p, n - p ^ 3)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    rcases hp with ⟨hpI, hp_prime, z, hz, rfl⟩; rw [Nat.add_sub_cancel_left]
    exact ⟨⟨⟨hpI, hp_prime⟩, hz⟩, rfl⟩
  · rintro ⟨p, z⟩ ht; simp only [Finset.mem_filter, Finset.mem_product] at ht
    rcases ht with ⟨⟨⟨hpI, hp_prime⟩, hz⟩, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hpI, hp_prime, z, hz, rfl⟩, by simp⟩

/-- Exact evaluation $M_1(N) = \#((P, 2P] \cap \mathbb{P}) \cdot \# Z$. -/
theorem primeCubeMoment_one_eq_card_mul (Z : Finset ℕ) (P : ℝ) :
    primeCubeMoment Z P 1 =
      (((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime).card : ℝ) * (Z.card : ℝ) := by
  classical
  rw [primeCubeMoment_def]; simp_rw [pow_one, primeCubeRepCount_eq_card_prod]; norm_cast
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime ×ˢ Z)
    (t := Finset.Icc 1 (⌊2 * P⌋₊ ^ 3 + Z.sup id)) (f := fun t : ℕ × ℕ ↦ t.1 ^ 3 + t.2)
    (fun t ht ↦ by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc] at ht
      exact Finset.mem_Icc.mpr ⟨Nat.add_pos_left (Nat.one_le_pow 3 t.1 ht.1.2.pos) _,
        Nat.add_le_add (Nat.pow_le_pow_left ht.1.1.2 3) (Finset.le_sup (f := id) ht.2)⟩)
  rw [← hfib, Finset.card_product]

/-! ### Chebyshev lower bound on $M_1(N)$ -/

private lemma rpow_two_fifths_pow_five_halves {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) ^ (2 / 5 : ℝ)) ^ (5 / 2 : ℝ) = (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [← Real.rpow_mul hN_pos.le]; norm_num

private lemma exists_nat_le_rpow_two_fifths (B : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, B ≤ (N : ℝ) ^ (2 / 5 : ℝ) :=
  Filter.eventually_atTop.mp (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop B)

private lemma four_pow_le_centralBinom_bound {n : ℕ} (hn : 4 ≤ n) :
    4 ^ n ≤ n * (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have hn_pos : 0 < n := by omega
  have h2n_pos : 1 ≤ 2 * n := by omega
  let f : ℕ → ℕ := fun p ↦ p ^ n.centralBinom.factorization p
  have hsplit : Finset.range (2 * n + 1) =
      Finset.range (2 * n / 3 + 1) ∪ Finset.Ioc (2 * n / 3) (2 * n) := by
    ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.range (2 * n / 3 + 1)) (Finset.Ioc (2 * n / 3) (2 * n)) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rw [Finset.mem_range] at hp1; rw [Finset.mem_Ioc] at hp2; omega
  have hpart1 : ∏ p ∈ Finset.range (2 * n / 3 + 1), f p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
    rw [← Finset.prod_filter_of_ne (p := Nat.Prime) (fun p _ h ↦ by
        by_contra hp; dsimp [f] at h
        rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero] at h; exact h rfl),
      ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    refine Nat.mul_le_mul ((Finset.prod_le_prod fun p _ ↦
        Nat.pow_factorization_choose_le (mul_pos two_pos hn_pos)).trans ?_)
      (le_trans ?_ (primorial_le_four_pow (2 * n / 3)))
    · rw [Finset.prod_const]; refine Nat.pow_le_pow_right h2n_pos
        ((Finset.card_le_card fun p hp ↦ ?_).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
      simp only [Finset.mem_filter, S] at hp; exact Finset.mem_Icc.mpr ⟨hp.1.2.one_lt.le, hp.2⟩
    · refine (Finset.prod_le_prod fun p hp ↦ ?_).trans
        (Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) fun p hp _ ↦
          (Finset.mem_filter.mp hp).2.one_lt.le)
      simp only [Finset.mem_filter, S] at hp; exact (Nat.pow_le_pow_right hp.1.2.one_lt.le
        (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (by omega)))).trans (pow_one p).le
  have hpart2 : ∏ p ∈ Finset.Ioc (2 * n / 3) (2 * n), f p ≤
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    let T := (Finset.Ioc n (2 * n)).filter Nat.Prime
    rw [← Finset.prod_subset (s₁ := T) (fun p hp ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢; exact ⟨by omega, hp.1.2⟩)
      (fun p hp hpT ↦ by
        obtain ⟨hp1, hp2⟩ := Finset.mem_Ioc.mp hp
        simp only [T, Finset.mem_filter, Finset.mem_Ioc, not_and] at hpT; dsimp [f]
        by_cases hp_prime : p.Prime
        · have hpn : p ≤ n := by by_contra! hgt; exact hpT ⟨hgt, hp2⟩ hp_prime
          rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
            (by omega) hpn (by omega), pow_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp_prime, pow_zero])]
    exact (Finset.prod_le_prod fun p _ ↦
      Nat.pow_factorization_choose_le (mul_pos two_pos hn_pos)).trans (by rw [Finset.prod_const])
  have hcb := (Nat.four_pow_lt_mul_centralBinom n (by omega)).le.trans_eq
    (by rw [← Nat.prod_pow_factorization_centralBinom n, hsplit, Finset.prod_union hdisj])
  exact (hcb.trans (Nat.mul_le_mul_left n (Nat.mul_le_mul hpart1 hpart2))).trans_eq (by ring)

private lemma exists_dyadic_prime_card_ge :
    ∃ c > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * (n : ℝ) / Real.log (2 * (n : ℝ)) ≤
        (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  set K : ℕ := ⌈24 / (Real.log 2 / 3)⌉₊ + 1
  refine ⟨Real.log 2 / 3, by positivity, max 4 (K ^ 4), fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn; have hn4R : (4 : ℝ) ≤ n := Nat.cast_le.mpr hn4
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have h2_rpow : ∀ r : ℝ, r ≤ 1 → (2 * (n : ℝ)) ^ r ≤ 2 * (n : ℝ) ^ r := fun r hr1 ↦ by
    rw [Real.mul_rpow two_pos.le hn_pos.le]; exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le one_le_two hr1).trans_eq (Real.rpow_one 2)) (by positivity)
  have hlog_2n : Real.log (2 * (n : ℝ)) ≤ 8 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (2 * (n : ℝ)) ≤ 4 * (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := by
      simpa [div_eq_mul_inv, mul_comm] using
        Real.log_le_rpow_div (ε := 1 / 4) (by positivity) (by norm_num)
    linarith [h2_rpow (1 / 4) (by norm_num)]
  have hlog_n : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (3 / 4 : ℝ) :=
    (Real.log_le_log hn_pos (by linarith)).trans (hlog_2n.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)))
  have hprod_le : Real.sqrt (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) ≤
      16 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul (h2_rpow (1 / 2) (by norm_num)) hlog_2n hlog2n_pos.le
      (by positivity)).trans_eq (by
      rw [show (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (8 * (n : ℝ) ^ (1 / 4 : ℝ)) =
        16 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) by ring,
        ← Real.rpow_add hn_pos]; norm_num)
  have hK_le : 24 / (Real.log 2 / 3) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hK4R : ((K : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast (le_max_right 4 (K ^ 4)).trans hn)
        (by norm_num)
    rw [← Real.rpow_natCast (K : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg K)] at hK4R
    norm_num at hK4R; exact (Nat.le_ceil _).trans ((by dsimp [K]; push_cast; linarith :
      (⌈24 / (Real.log 2 / 3)⌉₊ : ℝ) ≤ (K : ℝ)).trans hK4R)
  have h24_le : 24 * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (Real.log 2 / 3) * (n : ℝ) :=
    ((by field_simp [hlog2_pos.ne'] : 24 * (n : ℝ) ^ (3 / 4 : ℝ) =
      (Real.log 2 / 3) * ((24 / (Real.log 2 / 3)) * (n : ℝ) ^ (3 / 4 : ℝ))).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_le (by positivity))
        (by positivity))).trans_eq (by rw [← Real.rpow_add hn_pos]; norm_num)
  rw [div_le_iff₀ hlog2n_pos]; have hlog_cb := Real.log_le_log (by positivity)
    (by exact_mod_cast four_pow_le_centralBinom_bound hn4 :
      (4 : ℝ) ^ n ≤ (n : ℝ) * (2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3) *
        (2 * (n : ℝ)) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card)
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, hlog4_eq] at hlog_cb
  have hdiv_le : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by exact_mod_cast Nat.cast_div_le
  have hterm_le := mul_le_mul_of_nonneg_right
    (by simpa [Nat.cast_mul] using (@Real.nat_sqrt_le_real_sqrt (2 * n)) :
      ((Nat.sqrt (2 * n) : ℕ) : ℝ) ≤ Real.sqrt (2 * (n : ℝ))) hlog2n_pos.le
  nlinarith

/-- Chebyshev lower bound on the first moment $M_1(N)$ at $P = N^{2/5}$: there exist $c > 0$
and $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$ and all finite sets $Z \subseteq \mathbb{N}$,
$c N^{2/5} (\# Z) (\log N)^{-1} \le M_1(N)$. -/
theorem primeCubeMoment_one_ge :
    ∃ c > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Z : Finset ℕ,
      c * ((N : ℝ) ^ (2 / 5 : ℝ) * (Z.card : ℝ) / Real.log N) ≤
        primeCubeMoment Z ((N : ℝ) ^ (2 / 5 : ℝ)) 1 := by
  obtain ⟨c₀, hc₀, n₀, hn₀⟩ := exists_dyadic_prime_card_ge
  obtain ⟨N₁, hN₁⟩ := exists_nat_le_rpow_two_fifths (n₀ + 2 : ℝ)
  refine ⟨c₀ / 2, by positivity, max 2 N₁, fun N hN Z ↦ ?_⟩
  have hPn₀ := hN₁ N ((le_max_right _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); set P : ℝ := (N : ℝ) ^ (2 / 5 : ℝ)
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have h2_le_P : (2 : ℝ) ≤ P := by dsimp [P] at hPn₀; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  set n : ℕ := ⌊P⌋₊; have hn1 : 1 ≤ n :=
    (Nat.le_floor_iff hP_pos.le).mpr (by exact_mod_cast (by linarith : (1 : ℝ) ≤ P))
  have hn_ge : n₀ ≤ n := by exact_mod_cast (by linarith [Nat.lt_floor_add_one P] : (n₀ : ℝ) ≤ n)
  have h2n_le : 2 * n ≤ ⌊2 * P⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]; push_cast; linarith [Nat.floor_le hP_pos.le]
  have hcard_ge : c₀ * (n : ℝ) / Real.log (2 * (n : ℝ)) ≤
      (((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime).card : ℝ) :=
    (hn₀ n hn_ge).trans (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right h2n_le))))
  have hn_half : P / 2 ≤ (n : ℝ) := by linarith [Nat.lt_floor_add_one P]
  have h2n_le_N : 2 * (n : ℝ) ≤ (N : ℝ) := by
    have h2_le_P32 : (2 : ℝ) ≤ P ^ (3 / 2 : ℝ) := h2_le_P.trans ((Real.rpow_one P).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
    have h2P_le : 2 * P ≤ (N : ℝ) := ((mul_le_mul_of_nonneg_right h2_le_P32 hP_pos.le).trans_eq
        (by rw [← Real.rpow_add_one hP_pos.ne']; congr 1; norm_num)).trans
        (rpow_two_fifths_pow_five_halves (by omega)).le; linarith [Nat.floor_le hP_pos.le]
  have hn1R : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hlog_le : Real.log (2 * (n : ℝ)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h2n_le_N
  have hcard_final : (c₀ / 2) * (P / Real.log (N : ℝ)) ≤
      (((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime).card : ℝ) :=
    ((by gcongr : (c₀ / 2) * (P / Real.log (N : ℝ)) ≤
      (c₀ / 2) * (P / Real.log (2 * (n : ℝ)))).trans_eq (by ring)).trans
      ((by gcongr : c₀ * (P / 2) / Real.log (2 * (n : ℝ)) ≤
        c₀ * (n : ℝ) / Real.log (2 * (n : ℝ))).trans hcard_ge)
  rw [primeCubeMoment_one_eq_card_mul]
  exact ((by ring : (c₀ / 2) * (P * (Z.card : ℝ) / Real.log (N : ℝ)) =
      ((c₀ / 2) * (P / Real.log (N : ℝ))) * (Z.card : ℝ)).trans_le
    (mul_le_mul_of_nonneg_right hcard_final (Nat.cast_nonneg _)))

/-! ### Enveloping sieve bound and circle-method orthogonality -/

private lemma card_primes_dyadic_le_self {P : ℝ} (hP : 2 ≤ P) :
    (((Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime).card : ℝ) ≤ P := by
  set n : ℕ := ⌊P⌋₊
  have hn2 : 2 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hP)
  have h2P : ⌊2 * P⌋₊ ≤ 2 * n + 1 := Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr
    (by push_cast; linarith [Nat.lt_floor_add_one P]))
  have hsub : (Finset.Ioc n ⌊2 * P⌋₊).filter Nat.Prime ⊆
      (Finset.Ioc n (2 * n + 1)).filter (fun k ↦ k % 2 = 1) := by
    intro p hp; simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    rcases hp.2.odd_of_ne_two (by omega) with ⟨k, hk⟩; exact ⟨⟨hp.1.1, hp.1.2.trans h2P⟩, by omega⟩
  have hodd_card : ((Finset.Ioc n (2 * n + 1)).filter (fun k ↦ k % 2 = 1)).card ≤ n := by
    have hinj : (Finset.Ioc n (2 * n + 1)).filter (fun k ↦ k % 2 = 1) ⊆
        (Finset.range n).image (fun j ↦ 2 * ((n + 1) / 2 + j) + 1) := by
      intro k hk; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image,
        Finset.mem_range] at hk ⊢; refine ⟨k / 2 - (n + 1) / 2, ?_, ?_⟩ <;> omega
    exact (Finset.card_le_card hinj).trans (Finset.card_image_le.trans (by simp))
  exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans hodd_card)).trans
    (Nat.floor_le (by linarith))

/-- Enveloping sieve bound on the second moment: for $P \ge 2$ and any finite set
$Z \subseteq \mathbb{N}$, $M_2(N) \le P (\# Z) + 2 M^\dagger(N)$. -/
theorem primeCubeMoment_two_le {P : ℝ} (hP : 2 ≤ P) (Z : Finset ℕ) :
    primeCubeMoment Z P 2 ≤ P * (Z.card : ℝ) + 2 * (envelopingCubeSolCount Z P : ℝ) := by
  classical
  set PI := (Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊).filter Nat.Prime
  set Q := ((PI ×ˢ PI) ×ˢ (Z ×ˢ Z)).filter (fun t ↦ t.1.1 ^ 3 + t.2.1 = t.1.2 ^ 3 + t.2.2)
  have hQ_mem : ∀ t : (ℕ × ℕ) × (ℕ × ℕ), t ∈ Q ↔
        (t.1.1 ∈ PI ∧ t.1.2 ∈ PI ∧ t.2.1 ∈ Z ∧ t.2.2 ∈ Z) ∧
        t.1.1 ^ 3 + t.2.1 = t.1.2 ^ 3 + t.2.2 := fun t ↦ by
    simp only [Q, Finset.mem_filter, Finset.mem_product]; tauto
  have hM2_eq : ∑ n ∈ Finset.Icc 1 (⌊2 * P⌋₊ ^ 3 + Z.sup id),
      (primeCubeRepCount Z P n) ^ 2 = Q.card := by
    simp_rw [sq, primeCubeRepCount_eq_card_prod]
    rw [Finset.card_eq_sum_card_fiberwise (s := Q) (t := Finset.Icc 1 (⌊2 * P⌋₊ ^ 3 + Z.sup id))
      (f := fun t : (ℕ × ℕ) × (ℕ × ℕ) ↦ t.1.1 ^ 3 + t.2.1) (fun t ht ↦ by
        rcases (hQ_mem t).mp (Finset.mem_coe.mp ht) with ⟨⟨hp1, _, hz1, _⟩, _⟩
        simp only [PI, Finset.mem_filter, Finset.mem_Ioc] at hp1
        exact Finset.mem_Icc.mpr ⟨Nat.add_pos_left (Nat.one_le_pow 3 _ hp1.2.pos) _,
          Nat.add_le_add (Nat.pow_le_pow_left hp1.1.2 3) (Finset.le_sup (f := id) hz1)⟩)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← Finset.card_product]
    refine Finset.card_bij (fun u _ ↦ ((u.1.1, u.2.1), (u.1.2, u.2.2))) (fun u hu ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hu; rcases Finset.mem_filter.mp h1 with ⟨h1', rfl⟩
        rcases Finset.mem_filter.mp h2 with ⟨h2', heq⟩
        rcases Finset.mem_product.mp h1' with ⟨hp1, hz1⟩
        rcases Finset.mem_product.mp h2' with ⟨hp2, hz2⟩
        exact Finset.mem_filter.mpr ⟨(hQ_mem _).mpr ⟨⟨hp1, hp2, hz1, hz2⟩, heq.symm⟩, rfl⟩)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl)
      (fun ⟨⟨p₁, p₂⟩, ⟨z₁, z₂⟩⟩ ht ↦ by
        rcases (hQ_mem _).mp (Finset.mem_filter.mp ht).1 with ⟨⟨hp1, hp2, hz1, hz2⟩, heq⟩
        have hfn : p₁ ^ 3 + z₁ = n := (Finset.mem_filter.mp ht).2
        exact ⟨((p₁, z₁), (p₂, z₂)), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hz1⟩, hfn⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hz2⟩, heq.symm.trans hfn⟩⟩, rfl⟩)
  have hdiag : (Q.filter (fun t ↦ t.1.1 = t.1.2)).card ≤ PI.card * Z.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun t ↦ (t.1.1, t.2.1)) (fun t ht ↦ by
        rcases (hQ_mem t).mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1 with
          ⟨⟨hp1, _, hz1, _⟩, _⟩; exact Finset.mem_product.mpr ⟨hp1, hz1⟩)
      (fun ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ ht₁ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ ht₂ h ↦ by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have ht₁' := Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)
        have ht₂' := Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)
        rcases (hQ_mem _).mp ht₁'.1 with ⟨_, heq1⟩; rcases (hQ_mem _).mp ht₂'.1 with ⟨_, heq2⟩
        have hb1 : b₁ = a₁ := ht₁'.2.symm; have hb2 : b₂ = a₁ := ht₂'.2.symm
        dsimp only at heq1 heq2; rw [hb1] at heq1; rw [hb2] at heq2
        have hc := Nat.add_left_cancel heq1; have hd := Nat.add_left_cancel heq2
        subst hb1 hb2 hc hd; rfl)
  have hlt_le : (Q.filter (fun t ↦ t.1.1 < t.1.2)).card ≤ envelopingCubeSolCount Z P := by
    rw [envelopingCubeSolCount_def]
    refine Finset.card_le_card_of_injOn (fun t ↦ (t.1.1, t.1.2, t.2.1, t.2.2)) (fun t ht ↦ by
        have ht' := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
        rcases (hQ_mem t).mp ht'.1 with ⟨⟨hp1, hp2, hz1, hz2⟩, heq⟩
        simp only [PI, Finset.mem_filter] at hp1 hp2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1.1, Finset.mem_product.mpr
            ⟨hp2.1, Finset.mem_product.mpr ⟨hz1, hz2⟩⟩⟩, ht'.2, ?_, heq⟩
        rw [((Nat.coprime_primes hp1.2 hp2.2).mpr ht'.2.ne).gcd_eq_one, Nat.gcd_one_left])
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl)
  have hgt_eq :
      (Q.filter (fun t ↦ t.1.2 < t.1.1)).card = (Q.filter (fun t ↦ t.1.1 < t.1.2)).card :=
    Finset.card_bij (fun t _ ↦ ((t.1.2, t.1.1), (t.2.2, t.2.1))) (fun t ht ↦ by
        have ht' := Finset.mem_filter.mp ht
        rcases (hQ_mem t).mp ht'.1 with ⟨⟨hp1, hp2, hz1, hz2⟩, heq⟩
        exact Finset.mem_filter.mpr ⟨(hQ_mem _).mpr ⟨⟨hp2, hp1, hz2, hz1⟩, heq.symm⟩, ht'.2⟩)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl)
      (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht ↦ by
        have ht' := Finset.mem_filter.mp ht
        rcases (hQ_mem _).mp ht'.1 with ⟨⟨hp1, hp2, hz1, hz2⟩, heq⟩; exact ⟨((b, a), (d, c)),
          Finset.mem_filter.mpr ⟨(hQ_mem _).mpr ⟨⟨hp2, hp1, hz2, hz1⟩, heq.symm⟩, ht'.2⟩, rfl⟩)
  have hQ_split : Q.card ≤ PI.card * Z.card + 2 * envelopingCubeSolCount Z P := by
    have hcard_union := (Finset.card_le_card fun t : (ℕ × ℕ) × (ℕ × ℕ) ↦ fun ht ↦ by
        simp only [Finset.mem_union]
        rcases lt_trichotomy t.1.1 t.1.2 with hlt | heq | hgt
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨ht, hlt⟩))
        · exact Or.inl (Finset.mem_filter.mpr ⟨ht, heq⟩)
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨ht, hgt⟩))).trans
        ((Finset.card_union_le (Q.filter (fun t ↦ t.1.1 = t.1.2)) _).trans
          (add_le_add_right (Finset.card_union_le _ _) _)); omega
  rw [primeCubeMoment_def]; have hQ_real : (Q.card : ℝ) ≤ (PI.card : ℝ) * (Z.card : ℝ) +
      2 * (envelopingCubeSolCount Z P : ℝ) := by exact_mod_cast hQ_split
  rw [show (∑ n ∈ Finset.Icc 1 (⌊2 * P⌋₊ ^ 3 + Z.sup id),
      (primeCubeRepCount Z P n : ℝ) ^ 2) = (Q.card : ℝ) by exact_mod_cast hM2_eq]
  exact hQ_real.trans (by gcongr; exact card_primes_dyadic_le_self hP)

private lemma continuous_re_stdExp_mul (c : ℝ) :
    Continuous (fun α : ℝ ↦ (CircleMethod.stdExp (c * α)).re) :=
  Complex.continuous_re.comp
    (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id))

private lemma intervalIntegrable_finset_sum_ab {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun α : ℝ ↦ ∑ i ∈ s, f i α) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]; exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_ab {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ α in a..b, ∑ i ∈ s, f i α) = ∑ i ∈ s, ∫ α in a..b, f i α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s))
        (intervalIntegrable_finset_sum_ab s f a b fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_re_stdExp_int_mul (m : ℤ) :
    ∫ α in (0 : ℝ)..1, (CircleMethod.stdExp ((m : ℝ) * α)).re =
      if m = 0 then (1 : ℝ) else 0 := by
  have hcos : ∀ α : ℝ,
      (CircleMethod.stdExp ((m : ℝ) * α)).re = Real.cos (2 * Real.pi * ((m : ℝ) * α)) := fun α ↦ by
    rw [CircleMethod.stdExp_def, show (2 : ℂ) * Real.pi * Complex.I * (((m : ℝ) * α : ℝ) : ℂ) =
      ((2 * Real.pi * ((m : ℝ) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hcos]; by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    have hmR : 2 * Real.pi * (m : ℝ) ≠ 0 := by simp [Real.pi_ne_zero, hm]
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * ((m : ℝ) * t)) / (2 * Real.pi * (m : ℝ)))
          (Real.cos (2 * Real.pi * ((m : ℝ) * α))) α := fun α _ ↦ by
      have hc : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * ((m : ℝ) * t)))
          (Real.cos (2 * Real.pi * ((m : ℝ) * α)) * (2 * Real.pi * (m : ℝ))) α :=
        (Real.hasDerivAt_sin _).comp α
          (by simpa using ((hasDerivAt_id α).const_mul (m : ℝ)).const_mul (2 * Real.pi))
      convert hc.div_const (2 * Real.pi * (m : ℝ)) using 1; field_simp [hmR]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.mul continuous_id))).intervalIntegrable 0 1)]
    have h1 : Real.sin (2 * Real.pi * ((m : ℝ) * 1)) = 0 := by
      rw [show 2 * Real.pi * ((m : ℝ) * 1) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
    rw [h1, mul_zero, mul_zero, Real.sin_zero, zero_div, sub_self]

/-- Double-sum expansion of $|Z(\alpha)|^2$ into additive characters $e(\alpha (z_1 - z_2))$. -/
theorem normSq_charPolySet_eq_sum (Z : Finset ℕ) (α : ℝ) :
    (Complex.normSq (charPolySet Z α) : ℂ) =
      ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, CircleMethod.stdExp (α * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ)) := by
  rw [← Complex.mul_conj, charPolySet_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
  rw [← Complex.star_def, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]
  congr 1; push_cast; ring

/-- Continuity of $\alpha \mapsto |Z(\alpha)|^2$ on $\mathbb{R}$. -/
theorem continuous_normSq_charPolySet (Z : Finset ℕ) :
    Continuous (fun α : ℝ ↦ Complex.normSq (charPolySet Z α)) := by
  simp_rw [charPolySet_def]
  fun_prop

private lemma sqrt_mul_sq_eq_rpow {P : ℝ} (hP : 0 < P) :
    Real.sqrt P * P ^ 2 = P ^ (5 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast P 2, ← Real.rpow_add hP]; congr 1; norm_num

/-- Circle-method integral upper bound on the enveloping solution count: for $N \ge 1$,
$Z \subseteq [1, N]$, and $P = N^{2/5}$,
$M^\dagger(N) \le \int_0^1 \mathrm{Re}(F_\varpi(\alpha) |Z(\alpha)|^2)\,d\alpha$. -/
theorem envelopingCubeSolCount_le_integral {N : ℕ} (hN : 1 ≤ N) (Z : Finset ℕ)
    (hZ : Z ⊆ Finset.Icc 1 N) :
    let P : ℝ := (N : ℝ) ^ (2 / 5 : ℝ)
    (envelopingCubeSolCount Z P : ℝ) ≤
      (∫ α in (0 : ℝ)..1,
        (cubicDiffWeylSum P (Real.sqrt P) (cubePrimorial P) α *
          (Complex.normSq (charPolySet Z α) : ℂ)).re) := by
  intro P; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hN_eq : (N : ℝ) = P ^ (5 / 2 : ℝ) := (rpow_two_fifths_pow_five_halves hN).symm
  set H : ℝ := Real.sqrt P; set w : ℕ := cubePrimorial P
  have hexp_eq : ∀ α : ℝ,
      (cubicDiffWeylSum P H w α * (Complex.normSq (charPolySet Z α) : ℂ)).re =
        ∑ h ∈ Finset.Icc 1 ⌊H⌋₊,
          ∑ x ∈ (dyadicNatInterval P).filter (fun x ↦ Nat.gcd (Nat.gcd x h) w = 1),
            ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, (CircleMethod.stdExp ((((h : ℤ) * (3 * (x : ℤ) ^ 2 +
              3 * (x : ℤ) * (h : ℤ) + (h : ℤ) ^ 2) + (z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) * α)).re := by
    intro α; rw [cubicDiffWeylSum_def, normSq_charPolySet_eq_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_; rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_; rw [← CircleMethod.stdExp_add]; congr 2; push_cast
    ring
  simp_rw [hexp_eq]; have hint_c : ∀ c : ℝ,
      IntervalIntegrable (fun α : ℝ ↦ (CircleMethod.stdExp (c * α)).re) volume 0 1 := fun c ↦
    (continuous_re_stdExp_mul c).intervalIntegrable 0 1
  rw [integral_finset_sum_ab _ _ 0 1 fun _ _ ↦ intervalIntegrable_finset_sum_ab _ _ 0 1 fun _ _ ↦
    intervalIntegrable_finset_sum_ab _ _ 0 1 fun _ _ ↦
      intervalIntegrable_finset_sum_ab _ _ 0 1 fun _ _ ↦ hint_c _]
  simp_rw [integral_finset_sum_ab _ _ 0 1 (fun _ _ ↦ intervalIntegrable_finset_sum_ab _ _ 0 1
      fun _ _ ↦ intervalIntegrable_finset_sum_ab _ _ 0 1 fun _ _ ↦ hint_c _),
    integral_finset_sum_ab _ _ 0 1 (fun _ _ ↦ intervalIntegrable_finset_sum_ab _ _ 0 1
      fun _ _ ↦ hint_c _),
    integral_finset_sum_ab _ _ 0 1 (fun _ _ ↦ hint_c _), integral_re_stdExp_int_mul]
  have hsum_eq : (∑ h ∈ Finset.Icc 1 ⌊H⌋₊,
        ∑ x ∈ (dyadicNatInterval P).filter (fun x ↦ Nat.gcd (Nat.gcd x h) w = 1),
          ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, if ((h : ℤ) * (3 * (x : ℤ) ^ 2 + 3 * (x : ℤ) * (h : ℤ) +
            (h : ℤ) ^ 2) + (z₁ : ℤ) - (z₂ : ℤ)) = 0 then (1 : ℝ) else 0) =
      (((Finset.Icc 1 ⌊H⌋₊).sigma fun h ↦
        ((dyadicNatInterval P).filter (fun x ↦ Nat.gcd (Nat.gcd x h) w = 1)) ×ˢ Z ×ˢ Z).filter
          (fun p ↦ (p.2.1 : ℤ) ^ 3 + (p.2.2.2 : ℤ) =
            ((p.2.1 + p.1 : ℕ) : ℤ) ^ 3 + (p.2.2.1 : ℤ))).card := by
    rw [Finset.card_filter, Finset.sum_sigma]; push_cast
    refine Finset.sum_congr rfl fun h _ ↦ ?_; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ ?_; dsimp only
    have hid : ((h : ℤ) * (3 * (x : ℤ) ^ 2 + 3 * (x : ℤ) * (h : ℤ) + (h : ℤ) ^ 2) +
        (z₁ : ℤ) - (z₂ : ℤ) = 0) ↔
        (x : ℤ) ^ 3 + (z₂ : ℤ) = ((x : ℤ) + (h : ℤ)) ^ 3 + (z₁ : ℤ) :=
      ⟨fun e ↦ by linarith, fun e ↦ by linarith⟩
    by_cases hcond : (h : ℤ) * (3 * (x : ℤ) ^ 2 + 3 * (x : ℤ) * (h : ℤ) + (h : ℤ) ^ 2) +
        (z₁ : ℤ) - (z₂ : ℤ) = 0
    · simp [hcond, hid.mp hcond]
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hcond,
        ite_eq_right_iff.mpr fun h0 ↦ absurd (hid.mpr h0) hcond]
  rw [envelopingCubeSolCount_def, hsum_eq]; norm_cast
  refine Finset.card_le_card_of_injOn (fun t ↦ ⟨t.2.1 - t.1, (t.1, t.2.2.2, t.2.2.1)⟩) ?_ ?_
  · intro t ht
    have ht1 := Finset.mem_filter.mp (Finset.mem_coe.mp ht); have ht2 := Finset.mem_product.mp ht1.1
    have ht3 := Finset.mem_product.mp ht2.2; have ht4 := Finset.mem_product.mp ht3.2
    rcases ht1.2 with ⟨hlt, hcop, heq⟩
    have hx1_gt : P < (t.1 : ℝ) := ((mem_dyadicNatInterval_iff hP_pos.le).mp ht2.1).1
    have := Finset.mem_Icc.mp (hZ ht4.1); have := Finset.mem_Icc.mp (hZ ht4.2)
    have hh_pos : 1 ≤ t.2.1 - t.1 := by omega
    have hx_add : t.1 + (t.2.1 - t.1) = t.2.1 := Nat.add_sub_cancel' hlt.le
    have hcop' : Nat.gcd (Nat.gcd t.1 (t.2.1 - t.1)) w = 1 := by
      have hg : Nat.gcd t.1 (t.2.1 - t.1) = Nat.gcd t.1 t.2.1 := by
        conv_rhs => rw [← hx_add, Nat.gcd_self_add_right]
      rw [hg]; exact hcop
    have hh_le_H : t.2.1 - t.1 ≤ ⌊H⌋₊ := by
      rw [Nat.le_floor_iff (by positivity)]; set h : ℕ := t.2.1 - t.1
      have hdiff_nat : h * (3 * t.1 ^ 2 + 3 * t.1 * h + h ^ 2) + t.2.2.2 = t.2.2.1 := by
        have : t.2.1 ^ 3 = t.1 ^ 3 + h * (3 * t.1 ^ 2 + 3 * t.1 * h + h ^ 2) := by
          rw [← hx_add]; ring
        omega
      have hdiff_real : (h : ℝ) * (3 * (t.1 : ℝ) ^ 2 + 3 * (t.1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2) ≤
          (N : ℝ) := by exact_mod_cast (show h * (3 * t.1 ^ 2 + 3 * t.1 * h + h ^ 2) ≤ N by omega)
      have hquad_gt : P ^ 2 < 3 * (t.1 : ℝ) ^ 2 + 3 * (t.1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2 := by
        have : P ^ 2 < (t.1 : ℝ) ^ 2 := by nlinarith
        linarith [show 0 < 2 * (t.1 : ℝ) ^ 2 + 3 * (t.1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2 by positivity]
      have hh_mul_lt : (h : ℝ) * P ^ 2 < H * P ^ 2 := by
        rw [sqrt_mul_sq_eq_rpow hP_pos]
        exact (mul_lt_mul_of_pos_left hquad_gt (Nat.cast_pos.mpr hh_pos)).trans_le
          (hdiff_real.trans hN_eq.le)
      exact le_of_lt (lt_of_mul_lt_mul_right hh_mul_lt (by positivity))
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc,
      Finset.mem_product]
    refine ⟨⟨⟨hh_pos, hh_le_H⟩, ⟨ht2.1, hcop'⟩, ht4.2, ht4.1⟩, ?_⟩; rw [hx_add]; exact_mod_cast heq
  · intro t₁ ht₁ t₂ ht₂ h
    have ht1_lt := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2.1
    have ht2_lt := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2.1
    have hh_eq : t₁.2.1 - t₁.1 = t₂.2.1 - t₂.1 := (Sigma.mk.inj_iff.mp h).1
    rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp h).2) with ⟨hx1_eq, hz_eq⟩
    rcases Prod.mk.inj hz_eq with ⟨hz2_eq, hz1_eq⟩; have hx2_eq : t₁.2.1 = t₂.2.1 := by omega
    rcases t₁ with ⟨a₁, b₁, c₁, d₁⟩; rcases t₂ with ⟨a₂, b₂, c₂, d₂⟩
    dsimp only at hx1_eq hx2_eq hz1_eq hz2_eq; subst hx1_eq hx2_eq hz1_eq hz2_eq; rfl

/-- Parseval orthogonality $\int_0^1 |Z(\alpha)|^2\,d\alpha = \# Z$. -/
theorem integral_normSq_charPolySet (Z : Finset ℕ) :
    ∫ α in (0 : ℝ)..1, Complex.normSq (charPolySet Z α) = (Z.card : ℝ) := by
  have hre : ∀ α : ℝ, Complex.normSq (charPolySet Z α) =
      ∑ z₁ ∈ Z, ∑ z₂ ∈ Z, (CircleMethod.stdExp ((((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) * α)).re := by
    intro α; have h1 := congrArg Complex.re (normSq_charPolySet_eq_sum Z α)
    rw [Complex.ofReal_re, Complex.re_sum] at h1; rw [h1]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun z₂ _ ↦ ?_; congr 2; ring
  simp_rw [hre]; have hint_c : ∀ c : ℝ,
      IntervalIntegrable (fun α : ℝ ↦ (CircleMethod.stdExp (c * α)).re) volume 0 1 := fun c ↦
    (continuous_re_stdExp_mul c).intervalIntegrable 0 1
  rw [integral_finset_sum_ab Z _ 0 1 fun _ _ ↦ intervalIntegrable_finset_sum_ab Z _ 0 1 fun _ _ ↦
    hint_c _]
  have hinner : ∀ z₁ ∈ Z, (∫ α in (0 : ℝ)..1, ∑ z₂ ∈ Z,
        (CircleMethod.stdExp ((((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) * α)).re) = 1 := by
    intro z₁ hz₁
    rw [integral_finset_sum_ab Z _ 0 1 fun _ _ ↦ hint_c _]
    simp_rw [integral_re_stdExp_int_mul]
    have hdiag : ∀ z₂ ∈ Z, (if ((z₁ : ℤ) - (z₂ : ℤ)) = 0 then (1 : ℝ) else 0) =
        if z₁ = z₂ then (1 : ℝ) else 0 := fun z₂ _ ↦ by
      have heq_iff : ((z₁ : ℤ) - (z₂ : ℤ) = 0) ↔ z₁ = z₂ := by omega
      by_cases h : z₁ = z₂ <;> simp [h, heq_iff]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq Z z₁,
      ite_eq_left_iff.mpr fun h ↦ absurd hz₁ h]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]

end Papers.arxiv_2409_16795
