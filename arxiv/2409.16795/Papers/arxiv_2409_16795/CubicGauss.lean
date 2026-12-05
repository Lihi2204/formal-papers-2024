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

public import Papers.arxiv_2409_16795.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Complete Cubic Exponential Sums, Twisted Multiplicativity, and Singular Series

This module defines the complete cubic exponential sums $U(q, a, b)$, $U(q, a)$, $U^*(q, a)$,
$T(q, a, b)$, $W(r, b)$, and the major-arc singular series $\mathscr{S}(a/q, w)$ from Sections 4
and 5 of Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"*
(`arXiv:2409.16795`), and establishes their periodicity, twisted Chinese remainder
multiplicativity, squared-modulus and second-moment orthogonality identities, Möbius divisor
expansions, and singular-series factorization.

## Main declarations

- `Papers.«arxiv-2409.16795».huaCubicSum`, `Papers.«arxiv-2409.16795».cubicGaussSum`,
  `Papers.«arxiv-2409.16795».coprimeCubicGaussSum`,
  `Papers.«arxiv-2409.16795».doubleCubicGaussSum`, `Papers.«arxiv-2409.16795».coprimeDiffCubeSum`,
  `Papers.«arxiv-2409.16795».majorArcSingularSeries`: complete cubic exponential sums and the
  major-arc singular series.
- `Papers.«arxiv-2409.16795».huaCubicSum_congr_right`,
  `Papers.«arxiv-2409.16795».huaCubicSum_add_mul_right`,
  `Papers.«arxiv-2409.16795».huaCubicSum_add_right`: periodicity of $U(q, a, b)$ modulo $q$.
- `Papers.«arxiv-2409.16795».huaCubicSum_mul_of_coprime`,
  `Papers.«arxiv-2409.16795».cubicGaussSum_mul_of_coprime`,
  `Papers.«arxiv-2409.16795».coprimeDiffCubeSum_mul_of_coprime`: twisted Chinese remainder
  multiplicativity identities.
- `Papers.«arxiv-2409.16795».doubleCubicGaussSum_eq_norm_sq`,
  `Papers.«arxiv-2409.16795».sum_Icc_norm_huaCubicSum_sq`: squared-modulus identity
  $T(q, a, b) = |U(q, a, b)|^2$ and second-moment orthogonality $\sum_{b=1}^q |U(q, a, b)|^2 = q^2$.
- `Papers.«arxiv-2409.16795».coprimeDiffCubeSum_eq_sum_divisors`,
  `Papers.«arxiv-2409.16795».majorArcSingularSeries_eq_div_sq_mul_coprimeDiffCubeSum`,
  `Papers.«arxiv-2409.16795».majorArcSingularSeries_factor`: Möbius expansion of $W(r, b)$ and
  coprime factorization of $\mathscr{S}(a/q, w)$.
- `Papers.«arxiv-2409.16795».stdExp_eq_of_sub_int`: periodicity of `stdExp` under integer shifts.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\eqref{322}`, `\eqref{H0}`,
  `\eqref{315}`, `\eqref{318}`, lines 542–558, 607–637): `huaCubicSum`, `cubicGaussSum`,
  `doubleCubicGaussSum`, `huaCubicSum_add_mul_right`, `huaCubicSum_mul_of_coprime`,
  `doubleCubicGaussSum_eq_norm_sq`, `sum_Icc_norm_huaCubicSum_sq`.
- `expander-accepted-arxiv.tex` (`\eqref{327}`, `\eqref{331}`,
  `\eqref{333}`, `\eqref{335}`–`\eqref{337}`, lines 707–775): `coprimeCubicGaussSum`,
  `coprimeDiffCubeSum`, `majorArcSingularSeries`, `cubicGaussSum_mul_of_coprime`,
  `cubicGaussSum_mul_cube_of_coprime`, `cubicGaussSum_div_eq`,
  `coprimeDiffCubeSum_eq_sum_divisors`, `coprimeDiffCubeSum_mul_of_coprime`,
  `majorArcSingularSeries_eq_div_sq_mul_coprimeDiffCubeSum`, `majorArcSingularSeries_factor`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset
open scoped ArithmeticFunction.Moebius

/-! ### Complete cubic exponential sums and singular series -/

/-- Hua's complete cubic exponential sum $U(q, a, b) = \sum_{z=1}^q e((a z^3 + b z)/q)$. -/
noncomputable def huaCubicSum (q : ℕ) (a b : ℤ) : ℂ :=
  ∑ z ∈ Finset.Icc 1 q, stdExp (((a : ℝ) * (z : ℝ) ^ 3 + (b : ℝ) * (z : ℝ)) / q)

/-- Definitional equality for `huaCubicSum`. -/
theorem huaCubicSum_def (q : ℕ) (a b : ℤ) :
    huaCubicSum q a b =
      ∑ z ∈ Finset.Icc 1 q, stdExp (((a : ℝ) * (z : ℝ) ^ 3 + (b : ℝ) * (z : ℝ)) / q) := rfl

/-- Complete cubic Gauss sum $U(q, a) = U(q, a, 0) = \sum_{z=1}^q e(a z^3 / q)$. -/
noncomputable def cubicGaussSum (q : ℕ) (a : ℤ) : ℂ := huaCubicSum q a 0

/-- Definitional equality for `cubicGaussSum`. -/
theorem cubicGaussSum_def (q : ℕ) (a : ℤ) : cubicGaussSum q a = huaCubicSum q a 0 := rfl

/-- Coprime cubic Gauss sum
$U^*(q, a) = \sum_{\substack{1 \le x \le q \\ \gcd(x, q) = 1}} e(a x^3 / q)$. -/
noncomputable def coprimeCubicGaussSum (q : ℕ) (a : ℤ) : ℂ :=
  ∑ x ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), stdExp ((a : ℝ) * (x : ℝ) ^ 3 / q)

/-- Definitional equality for `coprimeCubicGaussSum`. -/
theorem coprimeCubicGaussSum_def (q : ℕ) (a : ℤ) :
    coprimeCubicGaussSum q a =
      ∑ x ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), stdExp ((a : ℝ) * (x : ℝ) ^ 3 / q) := rfl

/-- Double differenced cubic Gauss sum
$T(q, a, b) = \sum_{k=1}^q \sum_{z=1}^q e((a(k^3 + 3 z k^2 + 3 z^2 k) + b k)/q)$. -/
noncomputable def doubleCubicGaussSum (q : ℕ) (a b : ℤ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 q, ∑ z ∈ Finset.Icc 1 q,
    stdExp
      (((a : ℝ) * ((k : ℝ) ^ 3 + 3 * (z : ℝ) * (k : ℝ) ^ 2 + 3 * (z : ℝ) ^ 2 * (k : ℝ)) +
        (b : ℝ) * (k : ℝ)) / q)

/-- Definitional equality for `doubleCubicGaussSum`. -/
theorem doubleCubicGaussSum_def (q : ℕ) (a b : ℤ) :
    doubleCubicGaussSum q a b =
      ∑ k ∈ Finset.Icc 1 q, ∑ z ∈ Finset.Icc 1 q,
        stdExp
          (((a : ℝ) * ((k : ℝ) ^ 3 + 3 * (z : ℝ) * (k : ℝ) ^ 2 + 3 * (z : ℝ) ^ 2 * (k : ℝ)) +
            (b : ℝ) * (k : ℝ)) / q) := rfl

/-- Coprime difference-of-cubes exponential sum
$W(r, b) = \sum_{\substack{1 \le x, y \le r \\ \gcd(x, y, r) = 1}} e(b(x^3 - y^3)/r)$. -/
noncomputable def coprimeDiffCubeSum (r : ℕ) (b : ℤ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 r, ∑ y ∈ (Finset.Icc 1 r).filter (fun y ↦ Nat.gcd (Nat.gcd x y) r = 1),
    stdExp ((b : ℝ) * ((x : ℝ) ^ 3 - (y : ℝ) ^ 3) / r)

/-- Definitional equality for `coprimeDiffCubeSum`. -/
theorem coprimeDiffCubeSum_def (r : ℕ) (b : ℤ) :
    coprimeDiffCubeSum r b =
      ∑ x ∈ Finset.Icc 1 r, ∑ y ∈ (Finset.Icc 1 r).filter (fun y ↦ Nat.gcd (Nat.gcd x y) r = 1),
        stdExp ((b : ℝ) * ((x : ℝ) ^ 3 - (y : ℝ) ^ 3) / r) := rfl

/-- Major-arc singular series
$\mathscr{S}(a/q, w) = \sum_{d \mid w} \frac{\mu(d)}{q^2 d^2} |U(q, a d^3)|^2$. -/
noncomputable def majorArcSingularSeries (q : ℕ) (a : ℤ) (w : ℕ) : ℂ :=
  ∑ d ∈ w.divisors,
    (μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ) ^ 2) * (‖cubicGaussSum q (a * (d : ℤ) ^ 3)‖ ^ 2 : ℂ)

/-- Definitional equality for `majorArcSingularSeries`. -/
theorem majorArcSingularSeries_def (q : ℕ) (a : ℤ) (w : ℕ) :
    majorArcSingularSeries q a w =
      ∑ d ∈ w.divisors,
        (μ d : ℂ) / ((q : ℂ) ^ 2 * (d : ℂ) ^ 2) *
          (‖cubicGaussSum q (a * (d : ℤ) ^ 3)‖ ^ 2 : ℂ) := rfl

/-! ### Additive character helpers, periodicity, CRT multiplicativity, and orthogonality -/

private def cubicPoly (c b x : ℤ) : ℤ := c * x ^ 3 + b * x

/-- Periodicity of `stdExp` under integer shifts $\alpha = \beta + k$. -/
theorem stdExp_eq_of_sub_int (k : ℤ) {α β : ℝ} (h : α = β + (k : ℝ)) :
    stdExp α = stdExp β := by rw [h, stdExp_add_intCast]

/-- Squared Euclidean norm of a complex number as $z \overline{z}$. -/
theorem norm_sq_eq_mul_star (z : ℂ) : (‖z‖ ^ 2 : ℂ) = z * star z := by
  change (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- If $|a|$ is coprime to $q_1 q_2$ and $\gcd(q_1, q_2) = 1$, then $|a q_2^2|$ is coprime to
$q_1$. -/
theorem coprime_mul_sq_of_coprime {a : ℤ} {q₁ q₂ : ℕ}
    (ha : Nat.Coprime a.natAbs (q₁ * q₂)) (hcop : Nat.Coprime q₁ q₂) :
    Nat.Coprime (a * (q₂ : ℤ) ^ 2).natAbs q₁ := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact (ha.coprime_dvd_right (dvd_mul_right _ _)).mul_left (hcop.symm.pow_left 2)

/-- Congruence $x \equiv y \pmod{q}$ for $q > 0$ implies $e(x/q) = e(y/q)$. -/
theorem stdExp_int_div_eq_of_modeq {q : ℕ} (hq : 0 < q) {x y : ℤ} (h : x ≡ y [ZMOD q]) :
    stdExp ((x : ℝ) / q) = stdExp ((y : ℝ) / q) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hkR : (y : ℝ) - (x : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
  refine stdExp_eq_of_sub_int (-k) ?_; push_cast; field_simp; linarith

/-- Taylor linearization of $e((c(y + M z)^3 + b(y + M z))/q)$ when $q$ divides the quadratic and
cubic remainder in $M z$. -/
theorem huaCubicSum_mod_shift {q M : ℕ} (hq : 0 < q) (c b : ℤ) (y z : ℕ)
    (hM2 : (q : ℤ) ∣ 3 * c * (y : ℤ) * ((M : ℤ) ^ 2) * (z : ℤ) ^ 2 +
      c * ((M : ℤ) ^ 3) * (z : ℤ) ^ 3) :
    stdExp (((c : ℝ) * ((y + M * z : ℕ) : ℝ) ^ 3 + (b : ℝ) * ((y + M * z : ℕ) : ℝ)) / q) =
    stdExp (((c : ℝ) * (y : ℝ) ^ 3 + (b : ℝ) * (y : ℝ)) / q) *
      stdExp (((3 * c * (y : ℤ) ^ 2 + b) * (M : ℤ) * (z : ℤ) : ℝ) / q) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  obtain ⟨t, ht⟩ := hM2
  have hmod : c * ((y + M * z : ℕ) : ℤ) ^ 3 + b * ((y + M * z : ℕ) : ℤ) ≡
      c * (y : ℤ) ^ 3 + b * (y : ℤ) + (3 * c * (y : ℤ) ^ 2 + b) * (M : ℤ) * (z : ℤ) [ZMOD q] :=
    Int.modEq_iff_dvd.mpr ⟨-t, by push_cast; linear_combination -ht⟩
  rw [show (((c : ℝ) * ((y + M * z : ℕ) : ℝ) ^ 3 + (b : ℝ) * ((y + M * z : ℕ) : ℝ)) / q) =
      ((c * ((y + M * z : ℕ) : ℤ) ^ 3 + b * ((y + M * z : ℕ) : ℤ) : ℤ) : ℝ) / q by push_cast; ring,
    stdExp_int_div_eq_of_modeq hq
      (x := c * ((y + M * z : ℕ) : ℤ) ^ 3 + b * ((y + M * z : ℕ) : ℤ))
      (y := c * (y : ℤ) ^ 3 + b * (y : ℤ) + (3 * c * (y : ℤ) ^ 2 + b) * (M : ℤ) * (z : ℤ)) hmod,
    ← stdExp_add]
  congr 1; push_cast; field_simp

/-- Decomposition of a sum over $[1, M N] \cap \mathbb{N}$ into residue classes $y + M z$ with
$1 \le y \le M$ and $0 \le z < N$ for $M > 0$. -/
theorem sum_Icc_mul_split {M N : ℕ} (hM : 0 < M) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.Icc (1 : ℕ) (M * N), f x =
      ∑ y ∈ Finset.Icc (1 : ℕ) M, ∑ z ∈ Finset.range N, f (y + M * z) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x ↦ ((x - 1) % M + 1, (x - 1) / M)) (fun q ↦ q.1 + M * q.2)
    (fun x hx ↦ by
      rw [Finset.mem_Icc] at hx; rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      have := Nat.mod_lt (x - 1) hM; exact ⟨⟨by omega, by omega⟩, Nat.div_lt_of_lt_mul (by omega)⟩)
    (fun q hq ↦ by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq
      rw [Finset.mem_Icc]; have : q.2 + 1 ≤ N := hq.2; exact ⟨by omega, by nlinarith⟩)
    (fun x hx ↦ by rw [Finset.mem_Icc] at hx; dsimp only; have := Nat.div_add_mod (x - 1) M; omega)
    (fun q hq ↦ by
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq
      have heq : q.1 + M * q.2 - 1 = q.1 - 1 + M * q.2 := by omega
      ext <;> dsimp only <;>
        [rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)];
         rw [heq, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt (by omega)]] <;> omega)
    (fun x hx ↦ by
      congr 1; rw [Finset.mem_Icc] at hx; dsimp only; have := Nat.div_add_mod (x - 1) M; omega)

/-- Euclidean division decomposition of a sum over `Finset.range (M * N)` for $M > 0$. -/
theorem sum_range_mul_split {M N : ℕ} (hM : 0 < M) (f : ℕ → ℂ) :
    ∑ x ∈ Finset.range (M * N), f x =
      ∑ q ∈ Finset.range N, ∑ r ∈ Finset.range M, f (M * q + r) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x ↦ (x / M, x % M)) (fun p ↦ M * p.1 + p.2)
    (fun x hx ↦ Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_range.mp hx)),
       Finset.mem_range.mpr (Nat.mod_lt x hM)⟩)
    (fun p hp ↦ by
      rcases Finset.mem_product.mp hp with ⟨hq, hr⟩
      rw [Finset.mem_range] at hq hr ⊢; have : p.1 + 1 ≤ N := hq; nlinarith)
    (fun x _ ↦ Nat.div_add_mod x M)
    (fun p hp ↦ by
      have hr : p.2 < M := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      ext <;> dsimp only <;>
        [rw [Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero];
         rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]])
    (fun x _ ↦ by congr 1; dsimp only; exact (Nat.div_add_mod x M).symm)

/-- Complete additive character orthogonality over `Finset.range q` for $q > 0$. -/
theorem sum_range_stdExp_int_div {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ z ∈ Finset.range q, stdExp ((a : ℝ) * (z : ℝ) / q) = if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  by_cases hdvd : (q : ℤ) ∣ a
  · simp only [hdvd, ↓reduceIte]; rcases hdvd with ⟨k, rfl⟩
    have h1 : ∀ z ∈ Finset.range q, stdExp (((q * k : ℤ) : ℝ) * (z : ℝ) / q) = 1 := fun z _ ↦ by
      rw [show (((q * k : ℤ) : ℝ) * (z : ℝ) / q) = ((k * (z : ℤ) : ℤ) : ℝ) by
        push_cast; field_simp]; exact stdExp_intCast _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]; set ζ : ℂ := stdExp ((a : ℝ) / q)
    have hpow : ∀ z : ℕ, stdExp ((a : ℝ) * (z : ℝ) / q) = ζ ^ z := fun z ↦ by
      dsimp only [ζ]; rw [stdExp_def, stdExp_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hζq : ζ ^ q = 1 := by
      rw [← hpow q, show (a : ℝ) * (q : ℝ) / q = (a : ℝ) by field_simp]; exact stdExp_intCast a
    have hζ1 : ζ ≠ 1 := fun h1 ↦ by
      dsimp only [ζ] at h1
      rw [show (1 : ℂ) = Complex.exp 0 by simp, stdExp_def, Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨n, hn⟩ := h1
      have hre : 2 * Real.pi * ((a : ℝ) / q) = (n : ℝ) * (2 * Real.pi) := by
        simpa using congrArg Complex.im hn
      have haq : (a : ℝ) = (q : ℝ) * (n : ℝ) := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have : (a : ℝ) / q = (n : ℝ) := mul_left_cancel₀ hpi (by linarith)
        field_simp at this; linarith
      exact hdvd ⟨n, by exact_mod_cast haq⟩
    have hg := geom_sum_mul ζ q; rw [hζq, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hζ1)

/-- Complete additive character orthogonality over `Finset.Icc 1 q` for $q > 0$. -/
theorem sum_Icc_stdExp_int_div {q : ℕ} (hq : 0 < q) (a : ℤ) :
    ∑ z ∈ Finset.Icc (1 : ℕ) q, stdExp ((a : ℝ) * (z : ℝ) / q) =
      if (q : ℤ) ∣ a then (q : ℂ) else 0 := by
  have hshift : ∑ z ∈ Finset.Icc (1 : ℕ) q, stdExp ((a : ℝ) * (z : ℝ) / q) =
      ∑ z ∈ Finset.range q, stdExp ((a : ℝ) * (z : ℝ) / q) := by
    refine Finset.sum_nbij' (fun z ↦ z % q) (fun z ↦ if z = 0 then q else z)
      (fun z _ ↦ Finset.mem_range.mpr (Nat.mod_lt z hq))
      (fun z hz ↦ by rw [Finset.mem_range] at hz; rw [Finset.mem_Icc]; split_ifs <;> omega)
      (fun z hz ↦ by
        rw [Finset.mem_Icc] at hz; by_cases hzq : z = q
        · subst hzq; simp
        · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)])
      (fun z hz ↦ by
        rw [Finset.mem_range] at hz; split_ifs with h0
        · subst h0; simp
        · exact Nat.mod_eq_of_lt hz)
      (fun z _ ↦ by
        have hmod : a * (z : ℤ) ≡ a * ((z % q : ℕ) : ℤ) [ZMOD q] :=
          Int.ModEq.mul_left a (Int.natCast_modEq_iff.mpr (Nat.mod_modEq z q).symm)
        have h := stdExp_int_div_eq_of_modeq hq hmod
        rwa [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast] at h)
  rw [hshift, sum_range_stdExp_int_div hq a]

/-- Congruence invariance of `huaCubicSum q a b` in the linear coefficient $b \pmod{q}$. -/
theorem huaCubicSum_congr_right (q : ℕ) (a : ℤ) {b₁ b₂ : ℤ} (h : b₁ ≡ b₂ [ZMOD q]) :
    huaCubicSum q a b₁ = huaCubicSum q a b₂ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [huaCubicSum_def]
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    rw [huaCubicSum_def, huaCubicSum_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hmod : a * (z : ℤ) ^ 3 + b₁ * (z : ℤ) ≡ a * (z : ℤ) ^ 3 + b₂ * (z : ℤ) [ZMOD q] :=
      Int.ModEq.add Int.ModEq.rfl (h.mul_right (z : ℤ))
    simpa using stdExp_int_div_eq_of_modeq hq hmod

/-- Congruence invariance of `huaCubicSum q a b` in the cubic coefficient $a \pmod{q}$. -/
theorem huaCubicSum_congr_left (q : ℕ) {a₁ a₂ : ℤ} (h : a₁ ≡ a₂ [ZMOD q]) (b : ℤ) :
    huaCubicSum q a₁ b = huaCubicSum q a₂ b := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [huaCubicSum_def]
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    rw [huaCubicSum_def, huaCubicSum_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hmod : a₁ * (z : ℤ) ^ 3 + b * (z : ℤ) ≡ a₂ * (z : ℤ) ^ 3 + b * (z : ℤ) [ZMOD q] :=
      Int.ModEq.add (h.mul_right ((z : ℤ) ^ 3)) Int.ModEq.rfl
    simpa using stdExp_int_div_eq_of_modeq hq hmod

/-- Periodicity of `huaCubicSum q a b` under integer multiples of $q$ in $b$. -/
@[simp]
theorem huaCubicSum_add_mul_right (q : ℕ) (a b k : ℤ) :
    huaCubicSum q a (b + k * (q : ℤ)) = huaCubicSum q a b :=
  huaCubicSum_congr_right q a (Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩)

/-- Periodicity $U(q, a, b + q) = U(q, a, b)$ in the linear coefficient. -/
@[simp]
theorem huaCubicSum_add_right (q : ℕ) (a b : ℤ) :
    huaCubicSum q a (b + (q : ℤ)) = huaCubicSum q a b := by
  simpa using huaCubicSum_add_mul_right q a b 1

/-- Periodicity $U(q, a, b - q) = U(q, a, b)$ in the linear coefficient. -/
@[simp]
theorem huaCubicSum_sub_right (q : ℕ) (a b : ℤ) :
    huaCubicSum q a (b - (q : ℤ)) = huaCubicSum q a b := by
  simpa [sub_eq_add_neg] using huaCubicSum_add_mul_right q a b (-1)

private lemma sum_Icc_eq_sum_zmod {q : ℕ} [NeZero q] (f : ℕ → ℂ) :
    ∑ z ∈ Finset.Icc (1 : ℕ) q, f z = ∑ u : ZMod q, f (if u.val = 0 then q else u.val) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  refine Finset.sum_nbij' (fun z : ℕ ↦ (z : ZMod q))
    (fun u : ZMod q ↦ if u.val = 0 then q else u.val) (fun _ _ ↦ Finset.mem_univ _)
    (fun u _ ↦ by have := u.val_lt; rw [Finset.mem_Icc]; split_ifs <;> omega)
    (fun z hz ↦ by
      rw [Finset.mem_Icc] at hz; by_cases hzq : z = q
      · subst hzq; simp
      · simp [ZMod.val_natCast_of_lt (by omega : z < q), show z ≠ 0 by omega])
    (fun u _ ↦ by
      split_ifs with h0
      · rw [CharP.cast_eq_zero]; exact ((ZMod.val_eq_zero u).mp h0).symm
      · exact ZMod.natCast_zmod_val u)
    (fun z hz ↦ by
      congr 1; rw [Finset.mem_Icc] at hz; by_cases hzq : z = q
      · subst hzq; simp
      · simp [ZMod.val_natCast_of_lt (by omega : z < q), show z ≠ 0 by omega])

/-- Expression of `huaCubicSum q a b` as a sum over `ZMod q` when `NeZero q`. -/
theorem huaCubicSum_eq_sum_zmod {q : ℕ} [NeZero q] (a b : ℤ) :
    huaCubicSum q a b =
      ∑ z : ZMod q, stdExp (((a : ℝ) * (z.val : ℝ) ^ 3 + (b : ℝ) * (z.val : ℝ)) / q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [huaCubicSum_def, sum_Icc_eq_sum_zmod]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmod : (((if u.val = 0 then q else u.val : ℕ) : ℤ)) ≡ (u.val : ℤ) [ZMOD q] := by
    split_ifs with h0 <;> simp [h0]
  rw [show (((a : ℝ) * ((if u.val = 0 then q else u.val : ℕ) : ℝ) ^ 3 +
        (b : ℝ) * ((if u.val = 0 then q else u.val : ℕ) : ℝ)) / q) =
      ((cubicPoly a b ((if u.val = 0 then q else u.val : ℕ) : ℤ) : ℤ) : ℝ) / q by
        dsimp only [cubicPoly]; push_cast; rfl,
    show (((a : ℝ) * (u.val : ℝ) ^ 3 + (b : ℝ) * (u.val : ℝ)) / q) =
      ((cubicPoly a b (u.val : ℤ) : ℤ) : ℝ) / q by dsimp only [cubicPoly]; push_cast; rfl]
  exact stdExp_int_div_eq_of_modeq hq
    (Int.ModEq.add (Int.ModEq.mul_left a (hmod.pow 3)) (Int.ModEq.mul_left b hmod))

/-- Expression of `cubicGaussSum q a` as a sum over `ZMod q` when `NeZero q`. -/
theorem cubicGaussSum_eq_sum_zmod {q : ℕ} [NeZero q] (a : ℤ) :
    cubicGaussSum q a = ∑ z : ZMod q, stdExp ((a : ℝ) * (z.val : ℝ) ^ 3 / q) := by
  rw [cubicGaussSum_def, huaCubicSum_eq_sum_zmod]; simp

/-- Trivial upper bound $\|U(q, a, b)\| \le q$. -/
theorem norm_huaCubicSum_le (q : ℕ) (a b : ℤ) : ‖huaCubicSum q a b‖ ≤ (q : ℝ) := by
  rw [huaCubicSum_def]
  exact (norm_sum_le _ _).trans (by simp [norm_stdExp, Nat.card_Icc])

/-- Twisted Chinese remainder multiplicativity: for coprime $q_1, q_2 \in \mathbb{N}$ and any
$c, b \in \mathbb{Z}$, $U(q_1 q_2, c, b) = U(q_1, c q_2^2, b) U(q_2, c q_1^2, b)$. -/
theorem huaCubicSum_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (c b : ℤ) :
    huaCubicSum (q₁ * q₂) c b =
      huaCubicSum q₁ (c * (q₂ : ℤ) ^ 2) b * huaCubicSum q₂ (c * (q₁ : ℤ) ^ 2) b := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁; · simp [huaCubicSum_def]
  rcases eq_or_ne q₂ 0 with rfl | hq₂; · simp [huaCubicSum_def]
  have : NeZero q₁ := ⟨hq₁⟩; have : NeZero q₂ := ⟨hq₂⟩
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero hq₁ hq₂⟩
  rw [huaCubicSum_eq_sum_zmod, huaCubicSum_eq_sum_zmod, huaCubicSum_eq_sum_zmod,
    Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  let u₁ : (ZMod q₁)ˣ := ((ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm).unit
  let u₂ : (ZMod q₂)ˣ := ((ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop).unit
  let e : ZMod (q₁ * q₂) ≃ ZMod q₁ × ZMod q₂ :=
    (ZMod.chineseRemainder hcop).toEquiv.trans
      (Equiv.prodCongr (Units.mulLeft u₁).symm (Units.mulLeft u₂).symm)
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  have hx_eq : (z.val : ZMod q₁) = (q₂ : ZMod q₁) * (e z).1 := by
    have h1 : (e z).1 = (u₁⁻¹ : (ZMod q₁)ˣ) * ZMod.cast z := by simp [e, ZMod.chineseRemainder]
    rw [← ZMod.natCast_zmod_val z, ZMod.cast_natCast (dvd_mul_right q₁ q₂),
      ZMod.natCast_zmod_val] at h1
    rw [h1, ← mul_assoc, show (q₂ : ZMod q₁) * (u₁⁻¹ : (ZMod q₁)ˣ) = (u₁ * u₁⁻¹ : (ZMod q₁)ˣ) by
      simp [u₁], mul_inv_cancel, Units.val_one, one_mul]
  have hy_eq : (z.val : ZMod q₂) = (q₁ : ZMod q₂) * (e z).2 := by
    have h2 : (e z).2 = (u₂⁻¹ : (ZMod q₂)ˣ) * ZMod.cast z := by simp [e, ZMod.chineseRemainder]
    rw [← ZMod.natCast_zmod_val z, ZMod.cast_natCast (dvd_mul_left q₂ q₁),
      ZMod.natCast_zmod_val] at h2
    rw [h2, ← mul_assoc, show (q₁ : ZMod q₂) * (u₂⁻¹ : (ZMod q₂)ˣ) = (u₂ * u₂⁻¹ : (ZMod q₂)ˣ) by
      simp [u₂], mul_inv_cancel, Units.val_one, one_mul]
  set x : ZMod q₁ := (e z).1; set y : ZMod q₂ := (e z).2
  have hz₁ : (z.val : ℤ) ≡ (q₂ : ℤ) * (x.val : ℤ) [ZMOD q₁] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simpa using hx_eq
  have hz₂ : (z.val : ℤ) ≡ (q₁ : ℤ) * (y.val : ℤ) [ZMOD q₂] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simpa using hy_eq
  have hmod : c * (z.val : ℤ) ^ 3 + b * (z.val : ℤ) ≡
      (c * (q₂ : ℤ) ^ 2 * (x.val : ℤ) ^ 3 + b * (x.val : ℤ)) * (q₂ : ℤ) +
      (c * (q₁ : ℤ) ^ 2 * (y.val : ℤ) ^ 3 + b * (y.val : ℤ)) * (q₁ : ℤ) [ZMOD ↑(q₁ * q₂)] := by
    rw [Nat.cast_mul]
    refine Int.modEq_iff_dvd.mpr ((Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd ?_ ?_)
    · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp
        (Int.ModEq.add (Int.ModEq.mul_left c (hz₁.pow 3)) (Int.ModEq.mul_left b hz₁)).symm
      exact ⟨-k + (c * (q₁ : ℤ) ^ 2 * (y.val : ℤ) ^ 3 + b * (y.val : ℤ)), by linear_combination -hk⟩
    · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp
        (Int.ModEq.add (Int.ModEq.mul_left c (hz₂.pow 3)) (Int.ModEq.mul_left b hz₂)).symm
      exact ⟨-k + (c * (q₂ : ℤ) ^ 2 * (x.val : ℤ) ^ 3 + b * (x.val : ℤ)), by linear_combination -hk⟩
  rw [show (((c : ℝ) * (z.val : ℝ) ^ 3 + (b : ℝ) * (z.val : ℝ)) / ↑(q₁ * q₂)) =
      ((c * (z.val : ℤ) ^ 3 + b * (z.val : ℤ) : ℤ) : ℝ) / ↑(q₁ * q₂) by push_cast; ring,
    stdExp_int_div_eq_of_modeq (Nat.mul_pos (Nat.pos_of_ne_zero hq₁) (Nat.pos_of_ne_zero hq₂))
      (x := c * (z.val : ℤ) ^ 3 + b * (z.val : ℤ))
      (y := (c * (q₂ : ℤ) ^ 2 * (x.val : ℤ) ^ 3 + b * (x.val : ℤ)) * (q₂ : ℤ) +
        (c * (q₁ : ℤ) ^ 2 * (y.val : ℤ) ^ 3 + b * (y.val : ℤ)) * (q₁ : ℤ)) hmod, ← stdExp_add]
  have hq₁0 : (q₁ : ℝ) ≠ 0 := by positivity
  have hq₂0 : (q₂ : ℝ) ≠ 0 := by positivity
  congr 1; push_cast; field_simp

/-- Twisted Chinese remainder multiplicativity for `cubicGaussSum`: for coprime
$q_1, q_2 \in \mathbb{N}$ and any $c \in \mathbb{Z}$,
$U(q_1 q_2, c) = U(q_1, c q_2^2) U(q_2, c q_1^2)$. -/
theorem cubicGaussSum_mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (c : ℤ) :
    cubicGaussSum (q₁ * q₂) c =
      cubicGaussSum q₁ (c * (q₂ : ℤ) ^ 2) * cubicGaussSum q₂ (c * (q₁ : ℤ) ^ 2) :=
  huaCubicSum_mul_of_coprime hcop c 0

private lemma doubleCubicGaussSum_eq_sum_zmod {q : ℕ} [NeZero q] (a b : ℤ) :
    doubleCubicGaussSum q a b =
      ∑ k : ZMod q, ∑ z : ZMod q,
        stdExp (((a : ℝ) * ((k.val : ℝ) ^ 3 + 3 * (z.val : ℝ) * (k.val : ℝ) ^ 2 +
          3 * (z.val : ℝ) ^ 2 * (k.val : ℝ)) + (b : ℝ) * (k.val : ℝ)) / q) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [doubleCubicGaussSum_def, sum_Icc_eq_sum_zmod]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [sum_Icc_eq_sum_zmod]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hk_mod : (((if k.val = 0 then q else k.val : ℕ) : ℤ)) ≡ (k.val : ℤ) [ZMOD q] := by
    split_ifs with h0 <;> simp [h0]
  have hz_mod : (((if z.val = 0 then q else z.val : ℕ) : ℤ)) ≡ (z.val : ℤ) [ZMOD q] := by
    split_ifs with h0 <;> simp [h0]
  obtain ⟨t₁, ht₁⟩ := Int.modEq_iff_dvd.mp hk_mod; obtain ⟨t₂, ht₂⟩ := Int.modEq_iff_dvd.mp hz_mod
  set K₁ : ℤ := ((if k.val = 0 then q else k.val : ℕ) : ℤ)
  set Z₁ : ℤ := ((if z.val = 0 then q else z.val : ℕ) : ℤ)
  have hK₁ : K₁ = (k.val : ℤ) - (q : ℤ) * t₁ := by linear_combination -ht₁
  have hZ₁ : Z₁ = (z.val : ℤ) - (q : ℤ) * t₂ := by linear_combination -ht₂
  have hmod : a * (K₁ ^ 3 + 3 * Z₁ * K₁ ^ 2 + 3 * Z₁ ^ 2 * K₁) + b * K₁ ≡
      a * ((k.val : ℤ) ^ 3 + 3 * (z.val : ℤ) * (k.val : ℤ) ^ 2 +
        3 * (z.val : ℤ) ^ 2 * (k.val : ℤ)) + b * (k.val : ℤ) [ZMOD q] :=
    Int.modEq_iff_dvd.mpr ⟨a * (t₁ * (K₁ ^ 2 + K₁ * (k.val : ℤ) + (k.val : ℤ) ^ 2) +
      3 * (t₂ * K₁ ^ 2 + (z.val : ℤ) * t₁ * (K₁ + (k.val : ℤ))) +
      3 * (t₂ * (Z₁ + (z.val : ℤ)) * K₁ + (z.val : ℤ) ^ 2 * t₁)) + b * t₁,
      by rw [hK₁, hZ₁]; ring⟩
  simpa [K₁, Z₁] using stdExp_int_div_eq_of_modeq hq hmod

/-- Squared-modulus identity $T(q, a, b) = |U(q, a, b)|^2$. -/
theorem doubleCubicGaussSum_eq_norm_sq (q : ℕ) (a b : ℤ) :
    doubleCubicGaussSum q a b = (‖huaCubicSum q a b‖ ^ 2 : ℂ) := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp [doubleCubicGaussSum_def, huaCubicSum_def]
  have : NeZero q := ⟨hq0⟩; have hq : 0 < q := Nat.pos_of_ne_zero hq0
  rw [norm_sq_eq_mul_star, huaCubicSum_eq_sum_zmod, doubleCubicGaussSum_eq_sum_zmod, star_sum,
    Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  simp_rw [star_stdExp, ← stdExp_add]
  let σ : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
    { toFun := fun p ↦ (p.1 + p.2, p.2), invFun := fun p ↦ (p.1 - p.2, p.2),
      left_inv := fun ⟨k, z⟩ ↦ by ext <;> simp, right_inv := fun ⟨x, y⟩ ↦ by ext <;> simp }
  refine (Fintype.sum_equiv σ _ _ fun ⟨k, z⟩ ↦ ?_).trans
    (Fintype.sum_prod_type fun p : ZMod q × ZMod q ↦
      stdExp (((a : ℝ) * (p.1.val : ℝ) ^ 3 + (b : ℝ) * (p.1.val : ℝ)) / q +
        -(((a : ℝ) * (p.2.val : ℝ) ^ 3 + (b : ℝ) * (p.2.val : ℝ)) / q)))
  dsimp only [σ, Equiv.coe_fn_mk]
  have hkz : (((k + z).val : ℤ)) ≡ (k.val : ℤ) + (z.val : ℤ) [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simp
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp
    ((Int.ModEq.add (Int.ModEq.mul_left a (hkz.pow 3))
      (Int.ModEq.mul_left b hkz)).sub_right (cubicPoly a b (z.val : ℤ))).symm
  have hmod : a * ((k.val : ℤ) ^ 3 + 3 * (z.val : ℤ) * (k.val : ℤ) ^ 2 +
      3 * (z.val : ℤ) ^ 2 * (k.val : ℤ)) + b * (k.val : ℤ) ≡
      cubicPoly a b ((k + z).val : ℤ) - cubicPoly a b (z.val : ℤ) [ZMOD q] :=
    Int.modEq_iff_dvd.mpr ⟨t, by dsimp only [cubicPoly] at ht ⊢; linear_combination ht⟩
  rw [show (((a : ℝ) * ((k.val : ℝ) ^ 3 + 3 * (z.val : ℝ) * (k.val : ℝ) ^ 2 +
        3 * (z.val : ℝ) ^ 2 * (k.val : ℝ)) + (b : ℝ) * (k.val : ℝ)) / q) =
      ((a * ((k.val : ℤ) ^ 3 + 3 * (z.val : ℤ) * (k.val : ℤ) ^ 2 +
        3 * (z.val : ℤ) ^ 2 * (k.val : ℤ)) + b * (k.val : ℤ) : ℤ) : ℝ) / q by push_cast; ring,
    show (((a : ℝ) * ((k + z).val : ℝ) ^ 3 + (b : ℝ) * ((k + z).val : ℝ)) / q +
        -(((a : ℝ) * (z.val : ℝ) ^ 3 + (b : ℝ) * (z.val : ℝ)) / q)) =
      ((cubicPoly a b ((k + z).val : ℤ) - cubicPoly a b (z.val : ℤ) : ℤ) : ℝ) / q by
        dsimp only [cubicPoly]; push_cast; ring]
  exact stdExp_int_div_eq_of_modeq hq hmod

/-- Congruence invariance of `doubleCubicGaussSum q a b` in $b \pmod{q}$. -/
theorem doubleCubicGaussSum_congr_right (q : ℕ) (a : ℤ) {b₁ b₂ : ℤ} (h : b₁ ≡ b₂ [ZMOD q]) :
    doubleCubicGaussSum q a b₁ = doubleCubicGaussSum q a b₂ := by
  rw [doubleCubicGaussSum_eq_norm_sq, doubleCubicGaussSum_eq_norm_sq, huaCubicSum_congr_right q a h]

/-- Periodicity of `doubleCubicGaussSum q a b` under integer multiples of $q$ in $b$. -/
@[simp]
theorem doubleCubicGaussSum_add_mul_right (q : ℕ) (a b k : ℤ) :
    doubleCubicGaussSum q a (b + k * (q : ℤ)) = doubleCubicGaussSum q a b := by
  rw [doubleCubicGaussSum_eq_norm_sq, doubleCubicGaussSum_eq_norm_sq, huaCubicSum_add_mul_right]

/-- Periodicity $T(q, a, b + q) = T(q, a, b)$ in $b$. -/
@[simp]
theorem doubleCubicGaussSum_add_right (q : ℕ) (a b : ℤ) :
    doubleCubicGaussSum q a (b + (q : ℤ)) = doubleCubicGaussSum q a b := by
  simpa using doubleCubicGaussSum_add_mul_right q a b 1

/-- Second-moment orthogonality $\sum_{b=1}^q |U(q, a, b)|^2 = q^2$ for $q \ge 1$. -/
theorem sum_Icc_norm_huaCubicSum_sq {q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    ∑ b ∈ Finset.Icc (1 : ℕ) q, ‖huaCubicSum q a b‖ ^ 2 = (q : ℝ) ^ 2 := by
  have hq_pos : 0 < q := by omega
  apply Complex.ofReal_injective; push_cast
  simp_rw [← doubleCubicGaussSum_eq_norm_sq, doubleCubicGaussSum_def]; rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.Icc (1 : ℕ) q,
      (∑ b ∈ Finset.Icc (1 : ℕ) q, ∑ z ∈ Finset.Icc (1 : ℕ) q,
        stdExp (((a : ℝ) * ((k : ℝ) ^ 3 + 3 * (z : ℝ) * (k : ℝ) ^ 2 +
          3 * (z : ℝ) ^ 2 * (k : ℝ)) + (b : ℝ) * (k : ℝ)) / q)) =
      if q = k then (q : ℂ) ^ 2 else 0 := by
    intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.sum_comm]
    have hfac : ∀ z ∈ Finset.Icc (1 : ℕ) q,
        (∑ b ∈ Finset.Icc (1 : ℕ) q,
          stdExp (((a : ℝ) * ((k : ℝ) ^ 3 + 3 * (z : ℝ) * (k : ℝ) ^ 2 +
            3 * (z : ℝ) ^ 2 * (k : ℝ)) + (b : ℝ) * (k : ℝ)) / q)) =
        stdExp ((a : ℝ) * ((k : ℝ) ^ 3 + 3 * (z : ℝ) * (k : ℝ) ^ 2 +
          3 * (z : ℝ) ^ 2 * (k : ℝ)) / q) *
        ∑ b ∈ Finset.Icc (1 : ℕ) q, stdExp ((b : ℝ) * (k : ℝ) / q) := fun z _ ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [← stdExp_add]; congr 1; ring
    have hb : ∑ b ∈ Finset.Icc (1 : ℕ) q, stdExp ((b : ℝ) * (k : ℝ) / q) =
        if (q : ℤ) ∣ (k : ℤ) then (q : ℂ) else 0 := by
      simpa [mul_comm] using sum_Icc_stdExp_int_div hq_pos (k : ℤ)
    rw [Finset.sum_congr rfl hfac, hb]
    have hdvd_iff : (q : ℤ) ∣ (k : ℤ) ↔ q = k := by
      rw [Int.ofNat_dvd]
      exact ⟨fun h ↦ (Nat.le_antisymm hk.2 (Nat.le_of_dvd (by omega) h)).symm, fun h ↦ h ▸ dvd_rfl⟩
    by_cases hqk : q = k
    · subst hqk; simp only [hdvd_iff.mpr rfl, ↓reduceIte]; have hq0 : (q : ℝ) ≠ 0 := by positivity
      have hterm : ∀ z ∈ Finset.Icc (1 : ℕ) q,
          stdExp ((a : ℝ) * ((q : ℝ) ^ 3 + 3 * (z : ℝ) * (q : ℝ) ^ 2 +
            3 * (z : ℝ) ^ 2 * (q : ℝ)) / q) * (q : ℂ) = (q : ℂ) := fun z _ ↦ by
        rw [show ((a : ℝ) * ((q : ℝ) ^ 3 + 3 * (z : ℝ) * (q : ℝ) ^ 2 +
              3 * (z : ℝ) ^ 2 * (q : ℝ)) / q) =
            ((a * ((q : ℤ) ^ 2 + 3 * (z : ℤ) * (q : ℤ) + 3 * (z : ℤ) ^ 2) : ℤ) : ℝ) by
              push_cast; field_simp, stdExp_intCast, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
        show q + 1 - 1 = q by omega, nsmul_eq_mul, sq]
    · have hndvd : ¬ ((q : ℤ) ∣ (k : ℤ)) := fun h ↦ hqk (hdvd_iff.mp h)
      simp [hqk, hndvd]
  refine (Finset.sum_congr rfl fun k hk ↦ hinner k hk).trans ?_
  convert Finset.sum_ite_eq' (Finset.Icc (1 : ℕ) q) q (fun _ ↦ (q : ℂ) ^ 2) using 2
  · simp only [eq_comm]
  · simp [hq]

/-- Invariance $U(q, a d^3) = U(q, a)$ under coprime cube scaling $\gcd(q, d) = 1$. -/
theorem cubicGaussSum_mul_cube_of_coprime {q d : ℕ} (hcop : Nat.Coprime q d) (a : ℤ) :
    cubicGaussSum q (a * (d : ℤ) ^ 3) = cubicGaussSum q a := by
  rcases eq_or_ne q 0 with rfl | hq0; · simp [cubicGaussSum_def, huaCubicSum_def]
  have : NeZero q := ⟨hq0⟩; have hq : 0 < q := Nat.pos_of_ne_zero hq0
  rw [cubicGaussSum_eq_sum_zmod, cubicGaussSum_eq_sum_zmod]
  let u : (ZMod q)ˣ := ((ZMod.isUnit_iff_coprime d q).mpr hcop.symm).unit
  refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun z ↦ ?_
  have hmod : (((u * z).val : ℤ)) ≡ (d : ℤ) * (z.val : ℤ) [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff]; simp [u]
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (Int.ModEq.mul_left a (hmod.pow 3))
  have hmod' : a * ((u * z).val : ℤ) ^ 3 ≡ a * (d : ℤ) ^ 3 * (z.val : ℤ) ^ 3 [ZMOD q] :=
    Int.modEq_iff_dvd.mpr ⟨t, by linear_combination ht⟩
  have h := (stdExp_int_div_eq_of_modeq hq hmod').symm
  convert h using 2 <;> push_cast <;> rfl

/-- Divisor scaling identity
$U(r, c d^3) = d \sum_{\substack{1 \le x \le r \\ d \mid x}} e(c x^3 / r)$ for $d \mid r$ and
$r \ge 1$. -/
theorem cubicGaussSum_div_eq {r d : ℕ} (hr : 1 ≤ r) (hd : d ∣ r) (c : ℤ) :
    cubicGaussSum r (c * (d : ℤ) ^ 3) =
      (d : ℂ) * ∑ x ∈ (Finset.Icc (1 : ℕ) r).filter (d ∣ ·),
        stdExp ((c : ℝ) * (x : ℝ) ^ 3 / r) := by
  have hr_pos : 0 < r := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hr_pos
  obtain ⟨m, rfl⟩ := hd; have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hr_pos
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [cubicGaussSum_def, huaCubicSum_def]; simp only [Int.cast_zero, zero_mul, add_zero]
  rw [mul_comm d m, sum_Icc_mul_split hm_pos, Finset.sum_comm]
  have hconst : ∀ k ∈ Finset.range d,
      (∑ w ∈ Finset.Icc (1 : ℕ) m,
        stdExp (((c * (d : ℤ) ^ 3 : ℤ) : ℝ) * ((w + m * k : ℕ) : ℝ) ^ 3 / ↑(m * d))) =
      ∑ x ∈ (Finset.Icc (1 : ℕ) (m * d)).filter (d ∣ ·),
        stdExp ((c : ℝ) * (x : ℝ) ^ 3 / ↑(m * d)) := fun k _ ↦
    Finset.sum_nbij' (fun w ↦ d * w) (fun x ↦ x / d)
      (fun w hw ↦ by
        rw [Finset.mem_Icc] at hw; rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hd_pos hw.1, by nlinarith⟩, dvd_mul_right d w⟩)
      (fun x hx ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hx; rcases hx.2 with ⟨w, rfl⟩
        rw [Nat.mul_div_cancel_left w hd_pos, Finset.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩)
      (fun w _ ↦ Nat.mul_div_cancel_left w hd_pos)
      (fun x hx ↦ Nat.mul_div_cancel' (Finset.mem_filter.mp hx).2)
      (fun w _ ↦ by
        rw [show (((c * (d : ℤ) ^ 3 : ℤ) : ℝ) * ((w + m * k : ℕ) : ℝ) ^ 3 / ↑(m * d)) =
              ((c : ℝ) * ((d * w : ℕ) : ℝ) ^ 3 / ↑(m * d)) +
              ((c * (d : ℤ) ^ 2 * (k : ℤ) * ((k : ℤ) ^ 2 * (m : ℤ) ^ 2 +
                3 * (k : ℤ) * (m : ℤ) * (w : ℤ) + 3 * (w : ℤ) ^ 2) : ℤ) : ℝ) by
              push_cast; field_simp; ring, stdExp_add_intCast])
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Möbius expansion $W(r, b) = \sum_{d \mid r} \frac{\mu(d)}{d^2} |U(r, b d^3)|^2$ for
$r \ge 1$. -/
theorem coprimeDiffCubeSum_eq_sum_divisors {r : ℕ} (hr : 1 ≤ r) (b : ℤ) :
    coprimeDiffCubeSum r b =
      ∑ d ∈ r.divisors,
        (μ d : ℂ) / (d : ℂ) ^ 2 * (‖cubicGaussSum r (b * (d : ℤ) ^ 3)‖ ^ 2 : ℂ) := by
  have hr0 : r ≠ 0 := by omega
  have hmob : ∀ x y : ℕ, (if Nat.gcd (Nat.gcd x y) r = 1 then (1 : ℂ) else 0) =
      ∑ d ∈ r.divisors, if d ∣ x ∧ d ∣ y then (μ d : ℂ) else 0 := by
    intro x y; set g : ℕ := Nat.gcd (Nat.gcd x y) r; have hg0 : g ≠ 0 := Nat.gcd_ne_zero_right hr0
    have hsum_eq : (∑ d ∈ r.divisors, if d ∣ x ∧ d ∣ y then (μ d : ℂ) else 0) =
        ∑ d ∈ g.divisors, (μ d : ℂ) := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, g, Nat.dvd_gcd_iff]; tauto
    rw [hsum_eq]; by_cases hg1 : g = 1
    · simp only [hg1, Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
        Int.cast_one]; dsimp only [g] at hg1; simp [hg1]
    · have hpos : 0 < g := Nat.pos_of_ne_zero hg0
      have h0 : ∑ d ∈ g.divisors, μ d = 0 := by
        have h1 := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
          (R := ℤ) (f := fun n ↦ if n = 1 then (1 : ℤ) else 0)).mp
          (fun n _ ↦ by rw [Finset.sum_ite_eq']) g hpos
        rw [Nat.sum_divisorsAntidiagonal
          (fun a b ↦ μ a • if 1 ∈ b.divisors then (1 : ℤ) else 0)] at h1
        have h2 : ∀ d ∈ g.divisors,
            μ d • (if 1 ∈ (g / d).divisors then (1 : ℤ) else 0) = μ d := fun d hd ↦ by
          have hgd : g / d ≠ 0 := Nat.div_ne_zero_iff.mpr
            ⟨(Nat.pos_of_mem_divisors hd).ne', Nat.le_of_dvd hpos (Nat.mem_divisors.mp hd).1⟩
          simp [Nat.one_mem_divisors.mpr hgd]
        rw [Finset.sum_congr rfl h2] at h1; simpa [hg1] using h1
      dsimp only [g] at hg1; simp [hg1, ← Int.cast_sum, h0]
  rw [coprimeDiffCubeSum_def]
  calc ∑ x ∈ Finset.Icc (1 : ℕ) r,
        ∑ y ∈ (Finset.Icc (1 : ℕ) r).filter (fun y ↦ Nat.gcd (Nat.gcd x y) r = 1),
          stdExp ((b : ℝ) * ((x : ℝ) ^ 3 - (y : ℝ) ^ 3) / r)
      = ∑ x ∈ Finset.Icc (1 : ℕ) r, ∑ y ∈ Finset.Icc (1 : ℕ) r,
          (∑ d ∈ r.divisors, if d ∣ x ∧ d ∣ y then (μ d : ℂ) else 0) *
            stdExp ((b : ℝ) * ((x : ℝ) ^ 3 - (y : ℝ) ^ 3) / r) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [← hmob x y]; split_ifs <;> simp
    _ = ∑ d ∈ r.divisors, (μ d : ℂ) *
          ((∑ x ∈ (Finset.Icc (1 : ℕ) r).filter (d ∣ ·), stdExp ((b : ℝ) * (x : ℝ) ^ 3 / r)) *
          star (∑ y ∈ (Finset.Icc (1 : ℕ) r).filter (d ∣ ·),
            stdExp ((b : ℝ) * (y : ℝ) ^ 3 / r))) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hfac : ∀ x y : ℕ, (if d ∣ x ∧ d ∣ y then (μ d : ℂ) else 0) *
            stdExp ((b : ℝ) * ((x : ℝ) ^ 3 - (y : ℝ) ^ 3) / r) =
            (μ d : ℂ) * ((if d ∣ x ∧ d ∣ y then (1 : ℂ) else 0) *
              stdExp ((b : ℝ) * ((x : ℝ) ^ 3 - (y : ℝ) ^ 3) / r)) := fun x y ↦ by
          by_cases h : d ∣ x ∧ d ∣ y <;> simp [h]
        simp_rw [hfac, ← Finset.mul_sum]
        refine congrArg ((μ d : ℂ) * ·) ?_
        simp only [star_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hdx : d ∣ x
        · simp only [hdx, true_and, ↓reduceIte]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hdy : d ∣ y
          · simp only [hdy, ↓reduceIte, one_mul, star_stdExp, ← stdExp_add]
            congr 1; ring
          · simp [hdy]
        · simp [hdx]
    _ = ∑ d ∈ r.divisors,
          (μ d : ℂ) / (d : ℂ) ^ 2 * (‖cubicGaussSum r (b * (d : ℤ) ^ 3)‖ ^ 2 : ℂ) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
        rw [cubicGaussSum_div_eq hr (Nat.mem_divisors.mp hd).1 b, norm_mul, Complex.norm_natCast]
        simp only [mul_pow, Complex.ofReal_mul, Complex.ofReal_natCast]; rw [norm_sq_eq_mul_star]
        field_simp

/-- Multiplicativity $\gcd(a b, c) = \gcd(a, c) \gcd(b, c)$ for coprime $a, b \in \mathbb{N}$. -/
theorem nat_gcd_mul_of_coprime {a b c : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (a * b) c = Nat.gcd a c * Nat.gcd b c := by
  set g := Nat.gcd (a * b) c
  have h1 : g.gcd a = Nat.gcd a c := Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
      (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_left _ _))
  have h2 : g.gcd b = Nat.gcd b c := Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
    (Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
      (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_left _ _))
  rw [← h1, ← h2]
  have hdvd1 : g.gcd a * g.gcd b ∣ g :=
    ((hcop.coprime_dvd_left (Nat.gcd_dvd_right g a)).coprime_dvd_right
      (Nat.gcd_dvd_right g b)).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left g a) (Nat.gcd_dvd_left g b)
  have hgda : g ∣ a * g.gcd b := by
    have h := Nat.dvd_gcd (Nat.gcd_dvd_left (a * b) c) (dvd_mul_of_dvd_right (dvd_refl g) a)
    rwa [Nat.gcd_mul_left, Nat.gcd_comm b g] at h
  have hdvd2 : g ∣ g.gcd a * g.gcd b := by
    have h := Nat.dvd_gcd hgda (dvd_mul_of_dvd_left (dvd_refl g) (g.gcd b))
    rwa [Nat.gcd_mul_right, Nat.gcd_comm] at h
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Product decomposition of a sum over divisors of $a b$ when $a, b \ne 0$ are coprime. -/
theorem sum_divisors_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) (f : ℕ → ℂ) :
    ∑ d ∈ (a * b).divisors, f d = ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ b.divisors, f (d₁ * d₂) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun d ↦ (d.gcd a, d.gcd b)) (fun p ↦ p.1 * p.2)
    (fun d _ ↦ Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, ha⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hb⟩⟩)
    (fun p hp ↦ by
      rw [Finset.mem_product] at hp
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hp.1).1
        (Nat.mem_divisors.mp hp.2).1, mul_ne_zero ha hb⟩)
    (fun d hd ↦ by
      rw [Nat.gcd_comm d a, Nat.gcd_comm d b, ← nat_gcd_mul_of_coprime hcop]
      exact Nat.gcd_eq_right (Nat.mem_divisors.mp hd).1)
    (fun p hp ↦ by
      rw [Finset.mem_product] at hp; ext <;> dsimp only
      · rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_right_cancel_right p.1
          (hcop.symm.coprime_dvd_left (Nat.mem_divisors.mp hp.2).1),
          Nat.gcd_eq_right (Nat.mem_divisors.mp hp.1).1]
      · rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel_right p.2
          (hcop.coprime_dvd_left (Nat.mem_divisors.mp hp.1).1),
          Nat.gcd_eq_right (Nat.mem_divisors.mp hp.2).1])
    (fun d hd ↦ by
      congr 1; dsimp only; rw [Nat.gcd_comm d a, Nat.gcd_comm d b, ← nat_gcd_mul_of_coprime hcop]
      exact (Nat.gcd_eq_right (Nat.mem_divisors.mp hd).1).symm)

/-- Twisted Chinese remainder multiplicativity for `coprimeDiffCubeSum`: for coprime
$r_1, r_2 \in \mathbb{N}$ and any $b \in \mathbb{Z}$,
$W(r_1 r_2, b) = W(r_1, r_2^2 b) W(r_2, r_1^2 b)$. -/
theorem coprimeDiffCubeSum_mul_of_coprime {r₁ r₂ : ℕ} (hcop : Nat.Coprime r₁ r₂) (b : ℤ) :
    coprimeDiffCubeSum (r₁ * r₂) b =
      coprimeDiffCubeSum r₁ ((r₂ : ℤ) ^ 2 * b) * coprimeDiffCubeSum r₂ ((r₁ : ℤ) ^ 2 * b) := by
  rcases eq_or_ne r₁ 0 with rfl | hr₁; · simp [coprimeDiffCubeSum_def]
  rcases eq_or_ne r₂ 0 with rfl | hr₂; · simp [coprimeDiffCubeSum_def]
  have hr₁_pos : 1 ≤ r₁ := Nat.one_le_iff_ne_zero.mpr hr₁
  have hr₂_pos : 1 ≤ r₂ := Nat.one_le_iff_ne_zero.mpr hr₂
  rw [coprimeDiffCubeSum_eq_sum_divisors (Nat.mul_pos hr₁_pos hr₂_pos),
    coprimeDiffCubeSum_eq_sum_divisors hr₁_pos, coprimeDiffCubeSum_eq_sum_divisors hr₂_pos,
    sum_divisors_mul_of_coprime hr₁ hr₂ hcop, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  have hd₁_dvd := (Nat.mem_divisors.mp hd₁).1; have hd₂_dvd := (Nat.mem_divisors.mp hd₂).1
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hcop.coprime_dvd_left hd₁_dvd |>.coprime_dvd_right hd₂_dvd)]
  have hgauss : cubicGaussSum (r₁ * r₂) (b * ((d₁ * d₂ : ℕ) : ℤ) ^ 3) =
      cubicGaussSum r₁ (((r₂ : ℤ) ^ 2 * b) * (d₁ : ℤ) ^ 3 * (d₂ : ℤ) ^ 3) *
      cubicGaussSum r₂ (((r₁ : ℤ) ^ 2 * b) * (d₂ : ℤ) ^ 3 * (d₁ : ℤ) ^ 3) := by
    rw [cubicGaussSum_mul_of_coprime hcop]; congr 1 <;> congr 1 <;> push_cast <;> ring
  have hd₁_ne : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd₁).ne'
  have hd₂_ne : (d₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd₂).ne'
  rw [hgauss, cubicGaussSum_mul_cube_of_coprime (hcop.coprime_dvd_right hd₂_dvd),
    cubicGaussSum_mul_cube_of_coprime (hcop.symm.coprime_dvd_right hd₁_dvd), norm_mul]
  simp only [mul_pow, Complex.ofReal_mul]; push_cast; field_simp

private lemma prod_primes_dvd_of_dvd {N : ℕ} (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hdvd : ∀ p ∈ S, p ∣ N) : (∏ p ∈ S, p) ∣ N := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.prod_insert hp]
    refine (Nat.coprime_of_dvd fun r hr hrp hrS ↦ hp ?_).mul_dvd_of_dvd_of_dvd
      (hdvd p (Finset.mem_insert_self p S))
      (ih (fun q hq ↦ hprime q (Finset.mem_insert_of_mem hq))
        (fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq)))
    obtain rfl : r = p :=
      (Nat.prime_dvd_prime_iff_eq hr (hprime p (Finset.mem_insert_self p S))).mp hrp
    suffices ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) → r ∣ ∏ q ∈ T, q → r ∈ T from
      this S (fun q hq ↦ hprime q (Finset.mem_insert_of_mem hq)) hrS
    intro T; induction T using Finset.induction_on with
    | empty => intro _ h1; exact (hr.ne_one (Nat.dvd_one.mp h1)).elim
    | @insert a T ha ihT =>
      intro hpr hd; rw [Finset.prod_insert ha] at hd
      rcases hr.prime.dvd_mul.mp hd with hra | hrT
      · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr
          (hpr a (Finset.mem_insert_self a T))).mp hra))
      · exact Finset.mem_insert_of_mem (ihT (fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)) hrT)

/-- Singular-series reduction: when $q_0 \ge 1$ and $w_0 \ge 1$ have the same prime factors,
$\mathscr{S}(c/q_0, w_0) = W(q_0, c) / q_0^2$. -/
theorem majorArcSingularSeries_eq_div_sq_mul_coprimeDiffCubeSum {q₀ w₀ : ℕ}
    (hq₀ : 1 ≤ q₀) (hw₀ : 1 ≤ w₀)
    (hprimes : ∀ p : ℕ, p.Prime → (p ∣ q₀ ↔ p ∣ w₀)) (c : ℤ) :
    majorArcSingularSeries q₀ c w₀ = coprimeDiffCubeSum q₀ c / (q₀ : ℂ) ^ 2 := by
  have hq₀0 : q₀ ≠ 0 := by omega
  have hw₀0 : w₀ ≠ 0 := by omega
  have hq₀_ne : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀0
  rw [majorArcSingularSeries_def, coprimeDiffCubeSum_eq_sum_divisors hq₀, Finset.sum_div]
  have hsqf : ∀ {d : ℕ}, μ d ≠ 0 → Squarefree d := fun hμ ↦ by
    by_contra hnsq; exact hμ (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
  have hsame : ∀ d : ℕ, Squarefree d → (d ∣ q₀ ↔ d ∣ w₀) := fun d hsq ↦ by
    constructor <;> intro hd <;> rw [← Nat.prod_primeFactors_of_squarefree hsq] <;>
      refine prod_primes_dvd_of_dvd d.primeFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) fun p hp ↦ ?_
    · have hp' := Nat.mem_primeFactors.mp hp; exact (hprimes p hp'.1).mp (dvd_trans hp'.2.1 hd)
    · have hp' := Nat.mem_primeFactors.mp hp; exact (hprimes p hp'.1).mpr (dvd_trans hp'.2.1 hd)
  have hsub_w : (∑ d ∈ w₀.divisors,
      (μ d : ℂ) / ((q₀ : ℂ) ^ 2 * (d : ℂ) ^ 2) * (‖cubicGaussSum q₀ (c * (d : ℤ) ^ 3)‖ ^ 2 : ℂ)) =
      ∑ d ∈ w₀.divisors.filter (fun d ↦ μ d ≠ 0),
        (μ d : ℂ) / ((q₀ : ℂ) ^ 2 * (d : ℂ) ^ 2) *
          (‖cubicGaussSum q₀ (c * (d : ℤ) ^ 3)‖ ^ 2 : ℂ) :=
    (Finset.sum_subset (Finset.filter_subset _ _) (fun d hd hnot ↦ by
      have h0 : μ d = 0 := by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hd, hne⟩)
      simp [h0])).symm
  have hsub_q : (∑ d ∈ q₀.divisors,
      (μ d : ℂ) / (d : ℂ) ^ 2 * (‖cubicGaussSum q₀ (c * (d : ℤ) ^ 3)‖ ^ 2 : ℂ) / (q₀ : ℂ) ^ 2) =
      ∑ d ∈ q₀.divisors.filter (fun d ↦ μ d ≠ 0),
        (μ d : ℂ) / (d : ℂ) ^ 2 *
          (‖cubicGaussSum q₀ (c * (d : ℤ) ^ 3)‖ ^ 2 : ℂ) / (q₀ : ℂ) ^ 2 :=
    (Finset.sum_subset (Finset.filter_subset _ _) (fun d hd hnot ↦ by
      have h0 : μ d = 0 := by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hd, hne⟩)
      simp [h0])).symm
  have hfilt_eq : w₀.divisors.filter (fun d ↦ μ d ≠ 0) = q₀.divisors.filter (fun d ↦ μ d ≠ 0) := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ⟨⟨hdw, _⟩, hμ⟩ ↦ ⟨⟨(hsame d (hsqf hμ)).mpr hdw, hq₀0⟩, hμ⟩,
      fun ⟨⟨hdq, _⟩, hμ⟩ ↦ ⟨⟨(hsame d (hsqf hμ)).mp hdq, hw₀0⟩, hμ⟩⟩
  rw [hsub_w, hsub_q, hfilt_eq]; refine Finset.sum_congr rfl fun d _ ↦ by field_simp

/-- Factorization of the major-arc singular series across coprime splittings $q = q_0 q_1$ and
$w = w_0 w_1$ with $\gcd(q_1, w) = 1$ and $q_0, w_0$ sharing the same prime factors. -/
theorem majorArcSingularSeries_factor {q w q₀ q₁ w₀ w₁ : ℕ}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) (hw₀ : 1 ≤ w₀) (hw₁ : 1 ≤ w₁)
    (hq : q = q₀ * q₁) (hw : w = w₀ * w₁)
    (hcop_q : Nat.Coprime q₀ q₁) (hcop_w : Nat.Coprime w₀ w₁)
    (hcop_q₁w : Nat.Coprime q₁ w)
    (hprimes : ∀ p : ℕ, p.Prime → (p ∣ q₀ ↔ p ∣ w₀)) (a : ℤ) :
    majorArcSingularSeries q a w =
      (coprimeDiffCubeSum q₀ (a * (q₁ : ℤ) ^ 2) / (q₀ : ℂ) ^ 2) *
        ((‖cubicGaussSum q₁ (a * (q₀ : ℤ) ^ 2)‖ ^ 2 : ℂ) / (q₁ : ℂ) ^ 2) *
        ∑ d₁ ∈ w₁.divisors, (μ d₁ : ℂ) / (d₁ : ℂ) ^ 2 := by
  subst hq; subst hw
  have hq₀0 : q₀ ≠ 0 := by omega
  have hq₁0 : q₁ ≠ 0 := by omega
  have hw₀0 : w₀ ≠ 0 := by omega
  have hw₁0 : w₁ ≠ 0 := by omega
  have hq₀_ne : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀0
  have hq₁_ne : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁0
  rw [← majorArcSingularSeries_eq_div_sq_mul_coprimeDiffCubeSum hq₀ hw₀ hprimes,
    majorArcSingularSeries_def, majorArcSingularSeries_def,
    sum_divisors_mul_of_coprime hw₀0 hw₁0 hcop_w, Finset.sum_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d₀ hd₀ ↦ Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
  have hd₀_dvd := (Nat.mem_divisors.mp hd₀).1; have hd₁_dvd := (Nat.mem_divisors.mp hd₁).1
  have hcop_d : Nat.Coprime d₀ d₁ := hcop_w.coprime_dvd_left hd₀_dvd |>.coprime_dvd_right hd₁_dvd
  have hcop_q₁d : Nat.Coprime q₁ (d₀ * d₁) :=
    hcop_q₁w.coprime_dvd_right (Nat.mul_dvd_mul hd₀_dvd hd₁_dvd)
  have hcop_q₀d₁ : Nat.Coprime q₀ d₁ := Nat.coprime_of_dvd fun r hr hrq₀ hrd₁ ↦ hr.not_dvd_one
    (hcop_w.gcd_eq_one ▸ Nat.dvd_gcd ((hprimes r hr).mp hrq₀) (dvd_trans hrd₁ hd₁_dvd))
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_d]
  have hgauss : cubicGaussSum (q₀ * q₁) (a * ((d₀ * d₁ : ℕ) : ℤ) ^ 3) =
      cubicGaussSum q₀ ((a * (q₁ : ℤ) ^ 2 * (d₀ : ℤ) ^ 3) * (d₁ : ℤ) ^ 3) *
      cubicGaussSum q₁ ((a * (q₀ : ℤ) ^ 2) * ((d₀ * d₁ : ℕ) : ℤ) ^ 3) := by
    rw [cubicGaussSum_mul_of_coprime hcop_q]; congr 1 <;> congr 1 <;> push_cast <;> ring
  have hd₀_ne : (d₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd₀).ne'
  have hd₁_ne : (d₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd₁).ne'
  rw [hgauss, cubicGaussSum_mul_cube_of_coprime hcop_q₀d₁,
    cubicGaussSum_mul_cube_of_coprime hcop_q₁d, norm_mul]
  simp only [mul_pow, Complex.ofReal_mul]; push_cast; field_simp

end Papers.arxiv_2409_16795
