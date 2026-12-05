module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.Defs

/-!
# Spectral Denominator Zero Locus and Cardinality Characterization

Analysis of the characteristic squared-modulus denominator
$g(\nu_1, \nu_2) = |1 - a e^{2\pi \mathrm{i} \nu_1} - b e^{2\pi \mathrm{i} \nu_2} -
c e^{2\pi \mathrm{i} (\nu_1 + \nu_2)}|^2$ on the half-open fundamental frequency box
$(-1/2, 1/2]^2$, establishing the criterion $D \le 0$ for vanishing, strict positivity for
$D > 0$, the degenerate-curve counterexample on $D = 0$, and the exact characterization of when
the zero locus in $(-1/2, 1/2]^2$ contains at most two points.

## Main declarations

- `planarFreqBox`: half-open fundamental frequency box $(-1/2, 1/2]^2$.
- `exists_mem_planarFreqBox_planarDenom_eq_zero_iff`: $g$ attains zero on $(-1/2, 1/2]^2$ if and
  only if $D \le 0$.
- `planarDenom_pos_of_planarDiscriminant_pos`: strict positivity $g(\nu) > 0$ for all
  $\nu \in \mathbb{R}^2$ when $D > 0$.
- `infinite_planarDenom_zero_locus_counterexample`: at $(a, b, c) = (1, 0, 0)$, $D = 0 \le 0$ and
  the zero locus of $g$ in $(-1/2, 1/2]^2$ is infinite.
- `not_degenerate_planarFactors_iff_at_most_one_zero`: equivalence between absence of degenerate
  parameter lines and vanishing of at most one factor among $f_1, f_2, f_3, f_4$.
- `exists_finset_card_le_two_planarDenom_eq_zero_iff`: exact necessary and sufficient condition
  for the zero locus of $g$ in $(-1/2, 1/2]^2$ to have cardinality at most $2$.
- `exists_finset_card_le_two_planarDenom_eq_zero_of_planarDiscriminant_ne_zero`: whenever
  $D \ne 0$, $g$ vanishes at no more than $2$ points in $(-1/2, 1/2]^2$.

## Source correspondence

- `\label{lemma:denominator}`: `planarFreqBox`,
  `exists_mem_planarFreqBox_planarDenom_eq_zero_iff`,
  `planarDenom_pos_of_planarDiscriminant_pos`,
  `infinite_planarDenom_zero_locus_counterexample`,
  `not_degenerate_planarFactors_iff_at_most_one_zero`,
  `exists_finset_card_le_two_planarDenom_eq_zero_iff`,
  `exists_finset_card_le_two_planarDenom_eq_zero_of_planarDiscriminant_ne_zero`.

## Formalization Notes

- In `\label{lemma:denominator}` (`arXiv:2402.01563v1`, Section 2.1), the first assertion that
  $g(\nu_1, \nu_2)$ attains zero on $(-1/2, 1/2]^2$ if and only if $D \le 0$ holds unconditionally,
  whereas the second sentence stating that $g$ can attain zero at no more than $2$ points on
  $(-1/2, 1/2]^2$ omits degenerate boundary cases on $D = 0$ where at least two of the four linear
  factors $f_1, f_2, f_3, f_4$ vanish simultaneously. For instance, at $(a, b, c) = (1, 0, 0)$,
  $D = 0 \le 0$ and $g(0, \nu_2) = 0$ for every $\nu_2 \in (-1/2, 1/2]$
  (`infinite_planarDenom_zero_locus_counterexample`). The zero locus in $(-1/2, 1/2]^2$ has
  cardinality at most $2$ if and only if at most one of $f_1, f_2, f_3, f_4$ vanishes
  (`exists_finset_card_le_two_planarDenom_eq_zero_iff`); in particular, this holds whenever
  $D \ne 0$.
-/

@[expose] public section

namespace Papers.arxiv_2402_01563

open scoped ComplexConjugate Real

/-! ### Spectral denominator zero locus, counterexample, and sharp cardinality characterization -/

/-- Half-open fundamental frequency box $(-1/2, 1/2] \times (-1/2, 1/2]$. -/
noncomputable def planarFreqBox : Set (ℝ × ℝ) :=
  Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2)

lemma planarFreqBox_def :
    planarFreqBox = Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := rfl

@[simp, grind =]
lemma mem_planarFreqBox_iff {ν : ℝ × ℝ} :
    ν ∈ planarFreqBox ↔
      ν.1 ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ∧ ν.2 ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := Iff.rfl

private lemma norm_sq_one_sub_exp (a θ : ℝ) :
    ‖(1 : ℂ) - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)‖ ^ 2 =
      1 - 2 * a * Real.cos (2 * Real.pi * θ) + a ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.add_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im]
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  linear_combination a ^ 2 * h

private lemma norm_sq_add_exp (b c θ : ℝ) :
    ‖(b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * θ)‖ ^ 2 =
      b ^ 2 + 2 * b * c * Real.cos (2 * Real.pi * θ) + c ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  linear_combination c ^ 2 * h

private lemma planarCharPoly_eq_zero_iff_eq_mul_exp {a b c : ℝ} {ν : ℝ × ℝ} :
    planarCharPoly a b c ν = 0 ↔
      1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1) =
        Complex.exp (2 * Real.pi * Complex.I * ν.2) *
          ((b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.1)) := by
  rw [planarCharPoly_apply,
    show 2 * (Real.pi : ℂ) * Complex.I * ((ν.1 : ℂ) + (ν.2 : ℂ)) =
      2 * Real.pi * Complex.I * ν.1 + 2 * Real.pi * Complex.I * ν.2 by ring,
    Complex.exp_add]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

private lemma exists_unique_exp_eq_in_Ioc {z : ℂ} (hz : ‖z‖ = 1) :
    ∃! ν ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * ν) = z := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨Complex.arg z / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · constructor
    · rw [lt_div_iff₀ (by positivity)]
      linarith [(Complex.arg_mem_Ioc z).1]
    · rw [div_le_iff₀ (by positivity)]
      linarith [(Complex.arg_mem_Ioc z).2]
  · have harg :
        2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) =
          (Complex.arg z : ℂ) * Complex.I := by
      push_cast
      field_simp [h2pi]
    rw [harg]
    have hnorm := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at hnorm
  · rintro ν ⟨hνIoc, hνexp⟩
    have hexp_eq :
        Complex.exp (2 * Real.pi * Complex.I * ν) =
          Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
      have hnorm := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at hnorm
      exact hνexp.trans hnorm.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hn_re : 2 * Real.pi * ν = Complex.arg z + n * (2 * Real.pi) := by
      have h1 := congrArg Complex.im hn
      have hlhs : (2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ)).im = 2 * Real.pi * ν := by
        have : 2 * (Real.pi : ℂ) * Complex.I * (ν : ℂ) =
            ((2 * Real.pi * ν : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      have hrhs : ((Complex.arg z : ℂ) * Complex.I +
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
          Complex.arg z + n * (2 * Real.pi) := by
        have : (Complex.arg z : ℂ) * Complex.I + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            ((Complex.arg z + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.mul_I_im, Complex.ofReal_re]
      rw [hlhs, hrhs] at h1
      exact h1
    have hn_zero : n = 0 := by
      have harg_lo := (Complex.arg_mem_Ioc z).1
      have harg_hi := (Complex.arg_mem_Ioc z).2
      have hν_lo := hνIoc.1
      have hν_hi := hνIoc.2
      have hn_lt_one : (n : ℝ) < 1 := by nlinarith
      have hn_gt_neg_one : (-1 : ℝ) < (n : ℝ) := by nlinarith
      have hlt1 : n < 1 := by exact_mod_cast hn_lt_one
      have hgt1 : -1 < n := by exact_mod_cast hn_gt_neg_one
      omega
    subst hn_zero
    simp only [Int.cast_zero, zero_mul, add_zero] at hn_re
    rw [eq_div_iff h2pi]
    linarith

private lemma exists_nu2_mem_Ioc_planarCharPoly_eq_zero_iff {a b c ν₁ : ℝ} :
    (∃ ν₂ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), planarCharPoly a b c (ν₁, ν₂) = 0) ↔
      1 + a ^ 2 - b ^ 2 - c ^ 2 = 2 * (a + b * c) * Real.cos (2 * Real.pi * ν₁) := by
  have hrel :
      (1 - 2 * a * Real.cos (2 * Real.pi * ν₁) + a ^ 2 =
        b ^ 2 + 2 * b * c * Real.cos (2 * Real.pi * ν₁) + c ^ 2) ↔
        1 + a ^ 2 - b ^ 2 - c ^ 2 = 2 * (a + b * c) * Real.cos (2 * Real.pi * ν₁) := by
    constructor <;> intro h <;> linarith
  rw [← hrel, ← norm_sq_one_sub_exp a ν₁, ← norm_sq_add_exp b c ν₁,
    sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  set u : ℂ := 1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)
  set v : ℂ := (b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)
  constructor
  · rintro ⟨ν₂, _, hzero⟩
    have heq := planarCharPoly_eq_zero_iff_eq_mul_exp.mp hzero
    change u = Complex.exp (2 * Real.pi * Complex.I * ν₂) * v at heq
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ν₂)‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (ν₂ : ℂ) =
        ((2 * Real.pi * ν₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [heq, norm_mul, hexp_norm, one_mul]
  · intro hnorm
    by_cases hv : v = 0
    · have hu : u = 0 := norm_eq_zero.mp (by simpa [hv] using hnorm)
      refine ⟨0, ⟨by norm_num, by norm_num⟩,
        planarCharPoly_eq_zero_iff_eq_mul_exp.mpr ?_⟩
      change u = Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ)) * v
      simp [hu, hv]
    · have hquot_norm : ‖u / v‖ = 1 := by
        rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hv)]
      obtain ⟨ν₂, ⟨hν₂Ioc, hν₂exp⟩, _⟩ := exists_unique_exp_eq_in_Ioc hquot_norm
      refine ⟨ν₂, hν₂Ioc, planarCharPoly_eq_zero_iff_eq_mul_exp.mpr ?_⟩
      change u = Complex.exp (2 * Real.pi * Complex.I * ν₂) * v
      rw [hν₂exp, div_mul_cancel₀ _ hv]

private lemma exists_mem_Ioc_cos_two_pi_eq {y : ℝ} (hy : |y| ≤ 1) :
    ∃ ν₁ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), Real.cos (2 * Real.pi * ν₁) = y := by
  have hy_bounds := abs_le.mp hy
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨Real.arccos y / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith [Real.arccos_nonneg y]
  · rw [div_le_iff₀ (by positivity)]
    linarith [Real.arccos_le_pi y]
  · rw [mul_div_cancel₀ _ h2pi, Real.cos_arccos hy_bounds.1 hy_bounds.2]

/-- The spectral denominator $g(\nu_1, \nu_2)$ vanishes at some frequency in the half-open box
$(-1/2, 1/2]^2$ if and only if the planar discriminant satisfies $D \le 0$. -/
theorem exists_mem_planarFreqBox_planarDenom_eq_zero_iff {a b c : ℝ} :
    (∃ ν ∈ planarFreqBox, planarDenom a b c ν = 0) ↔ planarDiscriminant a b c ≤ 0 := by
  have hdisc := sq_sub_four_mul_sq_eq_planarDiscriminant_first a b c
  constructor
  · rintro ⟨⟨ν₁, ν₂⟩, ⟨_, hν₂⟩, hzero⟩
    rw [planarDenom_eq_zero_iff] at hzero
    have hcos := exists_nu2_mem_Ioc_planarCharPoly_eq_zero_iff.mp ⟨ν₂, hν₂, hzero⟩
    have habs_cos : |Real.cos (2 * Real.pi * ν₁)| ≤ 1 := Real.abs_cos_le_one _
    have hineq : |1 + a ^ 2 - b ^ 2 - c ^ 2| ≤ |2 * (a + b * c)| := by
      rw [hcos, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) habs_cos
    have hsq : (1 + a ^ 2 - b ^ 2 - c ^ 2) ^ 2 ≤ (2 * (a + b * c)) ^ 2 :=
      sq_le_sq.mpr hineq
    linarith
  · intro hD
    have hsq : (1 + a ^ 2 - b ^ 2 - c ^ 2) ^ 2 ≤ (2 * (a + b * c)) ^ 2 := by linarith
    have hineq : |1 + a ^ 2 - b ^ 2 - c ^ 2| ≤ 2 * |a + b * c| := by
      simpa [abs_mul] using sq_le_sq.mp hsq
    by_cases habc : a + b * c = 0
    · have hu : 1 + a ^ 2 - b ^ 2 - c ^ 2 = 0 := by
        have : |1 + a ^ 2 - b ^ 2 - c ^ 2| ≤ 0 := by simpa [habc] using hineq
        exact abs_nonpos_iff.mp this
      have hcos : 1 + a ^ 2 - b ^ 2 - c ^ 2 = 2 * (a + b * c) * Real.cos (2 * Real.pi * (0 : ℝ)) :=
        by simp [hu, habc]
      obtain ⟨ν₂, hν₂, hzero⟩ := exists_nu2_mem_Ioc_planarCharPoly_eq_zero_iff.mpr hcos
      exact ⟨(0, ν₂), ⟨⟨by norm_num, by norm_num⟩, hν₂⟩, planarDenom_eq_zero_iff.mpr hzero⟩
    · set y := (1 + a ^ 2 - b ^ 2 - c ^ 2) / (2 * (a + b * c))
      have hy : |y| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          div_le_one (by positivity)]
        exact hineq
      obtain ⟨ν₁, hν₁, hcos_eq⟩ := exists_mem_Ioc_cos_two_pi_eq hy
      have hcos : 1 + a ^ 2 - b ^ 2 - c ^ 2 = 2 * (a + b * c) * Real.cos (2 * Real.pi * ν₁) := by
        rw [hcos_eq]
        have hne : 2 * (a + b * c) ≠ 0 := mul_ne_zero two_ne_zero habc
        exact (mul_div_cancel₀ _ hne).symm
      obtain ⟨ν₂, hν₂, hzero⟩ := exists_nu2_mem_Ioc_planarCharPoly_eq_zero_iff.mpr hcos
      exact ⟨(ν₁, ν₂), ⟨hν₁, hν₂⟩, planarDenom_eq_zero_iff.mpr hzero⟩

private lemma exists_mem_Ioc_add_int (x : ℝ) :
    ∃ k : ℤ, x + k ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
  set k : ℤ := -⌈x - 1 / 2⌉
  refine ⟨k, ?_, ?_⟩
  · have hlt : (⌈x - 1 / 2⌉ : ℝ) < (x - 1 / 2) + 1 := Int.ceil_lt_add_one (x - 1 / 2)
    have hk : (k : ℝ) = -(⌈x - 1 / 2⌉ : ℝ) := by simp [k]
    linarith
  · have hle : x - 1 / 2 ≤ (⌈x - 1 / 2⌉ : ℝ) := Int.le_ceil (x - 1 / 2)
    have hk : (k : ℝ) = -(⌈x - 1 / 2⌉ : ℝ) := by simp [k]
    linarith

private lemma planarDenom_add_int (a b c : ℝ) (ν : ℝ × ℝ) (k₁ k₂ : ℤ) :
    planarDenom a b c (ν.1 + k₁, ν.2 + k₂) = planarDenom a b c ν := by
  have h1 : ∀ m : ℤ, ∀ x y : ℝ, planarDenom a b c (x + m, y) = planarDenom a b c (x, y) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      have hstep := planarDenom_add_one_fst a b c (x + ((n : ℤ) : ℝ), y)
      dsimp only at hstep
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hstep, ih]
    | pred n ih =>
      intro x y
      have hstep := planarDenom_add_one_fst a b c (x + (-n - 1 : ℝ), y)
      dsimp only at hstep
      rw [show x + (-n - 1 : ℝ) + 1 = x + (-n : ℝ) by ring] at hstep
      rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one,
        show x + (-(n : ℝ) - 1) = x + (-n - 1 : ℝ) by ring, ← hstep]
      simpa using ih x y
  have h2 : ∀ m : ℤ, ∀ x y : ℝ, planarDenom a b c (x, y + m) = planarDenom a b c (x, y) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      have hstep := planarDenom_add_one_snd a b c (x, y + ((n : ℤ) : ℝ))
      dsimp only at hstep
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hstep, ih]
    | pred n ih =>
      intro x y
      have hstep := planarDenom_add_one_snd a b c (x, y + (-n - 1 : ℝ))
      dsimp only at hstep
      rw [show y + (-n - 1 : ℝ) + 1 = y + (-n : ℝ) by ring] at hstep
      rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one,
        show y + (-(n : ℝ) - 1) = y + (-n - 1 : ℝ) by ring, ← hstep]
      simpa using ih x y
  rw [h1 k₁ ν.1 (ν.2 + k₂), h2 k₂ ν.1 ν.2]

/-- When $D > 0$, the spectral denominator $g(\nu_1, \nu_2)$ is strictly positive at every
frequency $\nu \in \mathbb{R}^2$. -/
theorem planarDenom_pos_of_planarDiscriminant_pos {a b c : ℝ}
    (hD : 0 < planarDiscriminant a b c) (ν : ℝ × ℝ) :
    0 < planarDenom a b c ν := by
  refine lt_of_le_of_ne (planarDenom_nonneg a b c ν) fun hzero ↦ ?_
  obtain ⟨k₁, hk₁⟩ := exists_mem_Ioc_add_int ν.1
  obtain ⟨k₂, hk₂⟩ := exists_mem_Ioc_add_int ν.2
  have hbox : (ν.1 + k₁, ν.2 + k₂) ∈ planarFreqBox := ⟨hk₁, hk₂⟩
  have hz_box : planarDenom a b c (ν.1 + k₁, ν.2 + k₂) = 0 := by
    rw [planarDenom_add_int, ← hzero]
  have hle := exists_mem_planarFreqBox_planarDenom_eq_zero_iff.mp ⟨_, hbox, hz_box⟩
  linarith

/-- Counterexample on the boundary $D = 0$: at $(a, b, c) = (1, 0, 0)$, the discriminant satisfies
$D \le 0$ and the zero locus $\{ \nu \in (-1/2, 1/2]^2 : g(\nu) = 0 \}$ is infinite (containing the
vertical segment $\{0\} \times (-1/2, 1/2]$). -/
theorem infinite_planarDenom_zero_locus_counterexample :
    planarDiscriminant 1 0 0 ≤ 0 ∧
      {ν ∈ planarFreqBox | planarDenom 1 0 0 ν = 0}.Infinite := by
  refine ⟨by simp [planarDiscriminant_apply], ?_⟩
  have hsub : (fun ν₂ : ℝ ↦ ((0 : ℝ), ν₂)) '' Set.Ioc (-1 / 2 : ℝ) (1 / 2) ⊆
      {ν ∈ planarFreqBox | planarDenom 1 0 0 ν = 0} := by
    rintro _ ⟨ν₂, hν₂, rfl⟩
    refine ⟨⟨⟨by norm_num, by norm_num⟩, hν₂⟩, ?_⟩
    rw [planarDenom_eq_zero_iff, planarCharPoly_apply]
    simp
  have hinj : Function.Injective (fun ν₂ : ℝ ↦ ((0 : ℝ), ν₂)) := fun _ _ h ↦
    congrArg Prod.snd h
  exact ((Set.Ioc_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).image hinj.injOn).mono hsub

private lemma cos_two_pi_mem_finset_two (y : ℝ) :
    ∃ s₁ : Finset ℝ, s₁.card ≤ 2 ∧
      {ν₁ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) | Real.cos (2 * Real.pi * ν₁) = y} ⊆ ↑s₁ := by
  classical
  by_cases hy : |y| ≤ 1
  · set θ := Real.arccos y / (2 * Real.pi)
    refine ⟨{θ, -θ}, Finset.card_le_two, ?_⟩
    intro ν₁ ⟨hν₁, hcos⟩
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_cases hnonneg : 0 ≤ ν₁
    · left
      have hlo : 0 ≤ 2 * Real.pi * ν₁ := by positivity
      have hhi : 2 * Real.pi * ν₁ ≤ Real.pi := by nlinarith [hν₁.2]
      have harc := Real.arccos_cos hlo hhi
      rw [hcos] at harc
      dsimp only [θ]
      rw [harc, mul_div_cancel_left₀ _ h2pi]
    · right
      have hneg : 0 ≤ -ν₁ := by linarith
      have hlo : 0 ≤ 2 * Real.pi * (-ν₁) := by positivity
      have hhi : 2 * Real.pi * (-ν₁) ≤ Real.pi := by nlinarith [hν₁.1]
      have harc := Real.arccos_cos hlo hhi
      rw [show 2 * Real.pi * (-ν₁) = -(2 * Real.pi * ν₁) by ring, Real.cos_neg, hcos] at harc
      dsimp only [θ]
      rw [harc]
      field_simp [h2pi]
  · refine ⟨∅, by simp, ?_⟩
    intro ν₁ ⟨_, hcos⟩
    exfalso
    apply hy
    rw [← hcos]
    exact Real.abs_cos_le_one _

private lemma infinite_zero_locus_of_abs_a_eq_one {a b c : ℝ}
    (ha : |a| = 1) (habc : a * b + c = 0) :
    {ν ∈ planarFreqBox | planarDenom a b c ν = 0}.Infinite := by
  rcases eq_or_eq_neg_of_abs_eq ha with rfl | hneg1
  · have hc : c = -b := by linarith
    subst hc
    have hsub : (fun ν₂ : ℝ ↦ ((0 : ℝ), ν₂)) '' Set.Ioc (-1 / 2 : ℝ) (1 / 2) ⊆
        {ν ∈ planarFreqBox | planarDenom 1 b (-b) ν = 0} := by
      rintro _ ⟨ν₂, hν₂, rfl⟩
      refine ⟨⟨⟨by norm_num, by norm_num⟩, hν₂⟩, ?_⟩
      rw [planarDenom_eq_zero_iff, planarCharPoly_apply]
      simp [Complex.ofReal_neg]
    have hinj : Function.Injective (fun ν₂ : ℝ ↦ ((0 : ℝ), ν₂)) := fun _ _ h ↦
      congrArg Prod.snd h
    exact ((Set.Ioc_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).image hinj.injOn).mono hsub
  · subst hneg1
    have hc : b = c := by linarith
    subst hc
    have hexp_half : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    have hsub : (fun ν₂ : ℝ ↦ ((1 / 2 : ℝ), ν₂)) '' Set.Ioc (-1 / 2 : ℝ) (1 / 2) ⊆
        {ν ∈ planarFreqBox | planarDenom (-1) b b ν = 0} := by
      rintro _ ⟨ν₂, hν₂, rfl⟩
      refine ⟨⟨⟨by norm_num, by norm_num⟩, hν₂⟩, ?_⟩
      rw [planarDenom_eq_zero_iff, planarCharPoly_apply]
      dsimp only
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ) + (ν₂ : ℂ)) =
          2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ν₂ by ring,
        Complex.exp_add, hexp_half]
      push_cast
      ring
    have hinj : Function.Injective (fun ν₂ : ℝ ↦ ((1 / 2 : ℝ), ν₂)) := fun _ _ h ↦
      congrArg Prod.snd h
    exact ((Set.Ioc_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).image hinj.injOn).mono hsub

private lemma infinite_zero_locus_of_abs_b_eq_one {a b c : ℝ}
    (hb : |b| = 1) (habc : a * b + c = 0) :
    {ν ∈ planarFreqBox | planarDenom a b c ν = 0}.Infinite := by
  have hba : b * a + c = 0 := by linarith
  have hinf := infinite_zero_locus_of_abs_a_eq_one hb hba
  have hswap : Prod.swap '' {ν ∈ planarFreqBox | planarDenom b a c ν = 0} ⊆
      {ν ∈ planarFreqBox | planarDenom a b c ν = 0} := by
    rintro _ ⟨⟨ν₁, ν₂⟩, ⟨⟨hν₁, hν₂⟩, hz⟩, rfl⟩
    refine ⟨⟨hν₂, hν₁⟩, ?_⟩
    rw [planarDenom_eq_zero_iff] at hz ⊢
    rw [planarCharPoly_apply] at hz ⊢
    dsimp only [Prod.swap] at hz ⊢
    rw [show (ν₂ : ℂ) + (ν₁ : ℂ) = (ν₁ : ℂ) + (ν₂ : ℂ) by ring]
    linear_combination hz
  exact (hinf.image Prod.swap_injective.injOn).mono hswap

private lemma infinite_zero_locus_of_abs_c_eq_one {a b c : ℝ}
    (hc : |c| = 1) (habc : a + b * c = 0) :
    {ν ∈ planarFreqBox | planarDenom a b c ν = 0}.Infinite := by
  have hcos : ∀ ν₁ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      ∃ ν₂ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2), planarDenom a b c (ν₁, ν₂) = 0 := by
    intro ν₁ _
    have hc2 : c ^ 2 = 1 := by
      have := (sq_eq_sq_iff_abs_eq_abs c 1).mpr (by simpa using hc)
      linarith
    have ha_eq : a = -b * c := by linarith
    have heq : 1 + a ^ 2 - b ^ 2 - c ^ 2 = 2 * (a + b * c) * Real.cos (2 * Real.pi * ν₁) := by
      rw [habc, ha_eq]
      linear_combination (b ^ 2 - 1) * hc2
    obtain ⟨ν₂, hν₂, hz⟩ := exists_nu2_mem_Ioc_planarCharPoly_eq_zero_iff.mpr heq
    exact ⟨ν₂, hν₂, planarDenom_eq_zero_iff.mpr hz⟩
  choose φ hφ_mem hφ_zero using hcos
  have hsub :
      (fun x : Set.Ioc (-1 / 2 : ℝ) (1 / 2) ↦ ((x : ℝ), φ x x.2)) '' Set.univ ⊆
        {ν ∈ planarFreqBox | planarDenom a b c ν = 0} := by
    rintro _ ⟨⟨ν₁, hν₁⟩, _, rfl⟩
    exact ⟨⟨hν₁, hφ_mem ν₁ hν₁⟩, hφ_zero ν₁ hν₁⟩
  have hinj :
      Function.Injective (fun x : Set.Ioc (-1 / 2 : ℝ) (1 / 2) ↦ ((x : ℝ), φ x x.2)) :=
    fun _ _ hxy ↦ Subtype.ext (congrArg Prod.fst hxy)
  have hinf_dom : (Set.univ : Set (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).Infinite := by
    rw [Set.infinite_univ_iff]
    exact (Set.Ioc_infinite (by norm_num : (-1 / 2 : ℝ) < 1 / 2)).to_subtype
  exact (hinf_dom.image hinj.injOn).mono hsub

/-- Algebraic equivalence between the non-degeneracy condition
$\neg((|a| = 1 \wedge a b + c = 0) \vee (|b| = 1 \wedge a b + c = 0) \vee
(|c| = 1 \wedge a + b c = 0))$ and the condition that at most one of the four linear factors
$f_1, f_2, f_3, f_4$ vanishes. -/
theorem not_degenerate_planarFactors_iff_at_most_one_zero {a b c : ℝ} :
    ¬((|a| = 1 ∧ a * b + c = 0) ∨ (|b| = 1 ∧ a * b + c = 0) ∨ (|c| = 1 ∧ a + b * c = 0)) ↔
      (planarFactor1 a b c = 0 →
        planarFactor2 a b c ≠ 0 ∧ planarFactor3 a b c ≠ 0 ∧ planarFactor4 a b c ≠ 0) ∧
      (planarFactor2 a b c = 0 →
        planarFactor3 a b c ≠ 0 ∧ planarFactor4 a b c ≠ 0) ∧
      (planarFactor3 a b c = 0 → planarFactor4 a b c ≠ 0) := by
  set P := (|a| = 1 ∧ a * b + c = 0) ∨ (|b| = 1 ∧ a * b + c = 0) ∨ (|c| = 1 ∧ a + b * c = 0)
  set f₁ := planarFactor1 a b c
  set f₂ := planarFactor2 a b c
  set f₃ := planarFactor3 a b c
  set f₄ := planarFactor4 a b c
  have hdeg :
      P ↔ (f₁ = 0 ∧ f₂ = 0) ∨ (f₁ = 0 ∧ f₃ = 0) ∨ (f₁ = 0 ∧ f₄ = 0) ∨
        (f₂ = 0 ∧ f₃ = 0) ∨ (f₂ = 0 ∧ f₄ = 0) ∨ (f₃ = 0 ∧ f₄ = 0) := by
    dsimp only [P, f₁, f₂, f₃, f₄, planarFactor1_apply, planarFactor2_apply,
      planarFactor3_apply, planarFactor4_apply]
    constructor
    · rintro (⟨ha, habc⟩ | ⟨hb, habc⟩ | ⟨hc, habc⟩)
      · rcases eq_or_eq_neg_of_abs_eq ha with rfl | hneg1
        · left; constructor <;> linarith
        · subst hneg1; right; right; right; right; right; constructor <;> linarith
      · rcases eq_or_eq_neg_of_abs_eq hb with rfl | hneg1
        · right; left; constructor <;> linarith
        · subst hneg1; right; right; right; right; left; constructor <;> linarith
      · rcases eq_or_eq_neg_of_abs_eq hc with rfl | hneg1
        · right; right; left; constructor <;> linarith
        · subst hneg1; right; right; right; left; constructor <;> linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h1, h4⟩ | ⟨h2, h3⟩ | ⟨h2, h4⟩ | ⟨h3, h4⟩)
      · left
        have ha : a = 1 := by linarith
        exact ⟨by rw [ha]; norm_num, by rw [ha]; linarith⟩
      · right; left
        have hb : b = 1 := by linarith
        exact ⟨by rw [hb]; norm_num, by rw [hb]; linarith⟩
      · right; right
        have hc : c = 1 := by linarith
        exact ⟨by rw [hc]; norm_num, by rw [hc]; linarith⟩
      · right; right
        have hc : c = -1 := by linarith
        exact ⟨by rw [hc]; norm_num, by rw [hc]; linarith⟩
      · right; left
        have hb : b = -1 := by linarith
        exact ⟨by rw [hb]; norm_num, by rw [hb]; linarith⟩
      · left
        have ha : a = -1 := by linarith
        exact ⟨by rw [ha]; norm_num, by rw [ha]; linarith⟩
  rw [hdeg]
  constructor
  · intro h
    refine ⟨fun h1 ↦ ⟨fun h2 ↦ h (Or.inl ⟨h1, h2⟩),
      fun h3 ↦ h (Or.inr (Or.inl ⟨h1, h3⟩)),
      fun h4 ↦ h (Or.inr (Or.inr (Or.inl ⟨h1, h4⟩)))⟩,
      fun h2 ↦ ⟨fun h3 ↦ h (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))),
      fun h4 ↦ h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h4⟩)))))⟩,
      fun h3 h4 ↦ h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h4⟩)))))⟩
  · rintro ⟨h1, h2, h3⟩ (⟨z1, z2⟩ | ⟨z1, z3⟩ | ⟨z1, z4⟩ | ⟨z2, z3⟩ | ⟨z2, z4⟩ | ⟨z3, z4⟩)
    · exact (h1 z1).1 z2
    · exact (h1 z1).2.1 z3
    · exact (h1 z1).2.2 z4
    · exact (h2 z2).1 z3
    · exact (h2 z2).2 z4
    · exact h3 z3 z4

private lemma arg_div_two_pi_eq_of_mem_Ioc {w : ℂ} {ν : ℝ}
    (hw : ‖w‖ = 1) (hν : ν ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2))
    (hexp : Complex.exp (2 * Real.pi * Complex.I * ν) = w) :
    Complex.arg w / (2 * Real.pi) = ν := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨θ₀, _, hθ₀_uniq⟩ := exists_unique_exp_eq_in_Ioc hw
  have h1 : ν = θ₀ := hθ₀_uniq ν ⟨hν, hexp⟩
  have harg_mem : Complex.arg w / (2 * Real.pi) ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)]; linarith [(Complex.arg_mem_Ioc w).1]
    · rw [div_le_iff₀ (by positivity)]; linarith [(Complex.arg_mem_Ioc w).2]
  have harg_exp :
      Complex.exp (2 * Real.pi * Complex.I * ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ)) = w := by
    have hmul :
        2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ) =
          (Complex.arg w : ℂ) * Complex.I := by
      push_cast; field_simp [h2pi]
    rw [hmul]
    have hnorm := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw, Complex.ofReal_one, one_mul] at hnorm
  have h2 : Complex.arg w / (2 * Real.pi) = θ₀ := hθ₀_uniq _ ⟨harg_mem, harg_exp⟩
  exact h2.trans h1.symm

/-- Sharp characterization of when the zero locus of `planarDenom a b c` in $(-1/2, 1/2]^2$ has at
most two points: this holds if and only if $(a, b, c)$ avoids the six degenerate lines where at
least two of the linear factors $f_1, f_2, f_3, f_4$ vanish simultaneously. -/
theorem exists_finset_card_le_two_planarDenom_eq_zero_iff {a b c : ℝ} :
    (∃ s : Finset (ℝ × ℝ), s.card ≤ 2 ∧ {ν ∈ planarFreqBox | planarDenom a b c ν = 0} ⊆ ↑s) ↔
      ¬((|a| = 1 ∧ a * b + c = 0) ∨ (|b| = 1 ∧ a * b + c = 0) ∨ (|c| = 1 ∧ a + b * c = 0)) := by
  classical
  constructor
  · rintro ⟨s, _, hsub⟩ hdeg
    have hfin : {ν ∈ planarFreqBox | planarDenom a b c ν = 0}.Finite := s.finite_toSet.subset hsub
    rcases hdeg with ⟨ha, habc⟩ | ⟨hb, habc⟩ | ⟨hc, habc⟩
    · exact infinite_zero_locus_of_abs_a_eq_one ha habc hfin
    · exact infinite_zero_locus_of_abs_b_eq_one hb habc hfin
    · exact infinite_zero_locus_of_abs_c_eq_one hc habc hfin
  · intro hndeg
    push Not at hndeg
    obtain ⟨hna, hnb, hnc⟩ := hndeg
    have hno_both_zero (ν₁ : ℝ)
        (hu : 1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁) = 0)
        (hv : (b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁) = 0) : False := by
      set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ν₁)
      have hz_norm : ‖z‖ = 1 := by
        dsimp only [z]
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (ν₁ : ℂ) =
          ((2 * Real.pi * ν₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have haz : (a : ℂ) * z = 1 := by linear_combination -hu
      have ha_abs : |a| = 1 := by
        have := congrArg norm haz
        simpa [norm_mul, hz_norm] using this
      have habc : ((a * b + c : ℝ) : ℂ) * z = 0 := by
        push_cast
        linear_combination (b : ℂ) * haz + hv
      have habc_real : a * b + c = 0 := by
        have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
        have h0 := (mul_eq_zero.mp habc).resolve_right hz_ne
        exact Complex.ofReal_eq_zero.mp h0
      exact hna ha_abs habc_real
    by_cases habc : a + b * c = 0
    · have hc_ne : |c| ≠ 1 := fun hc1 ↦ hnc hc1 habc
      have hfactor : 1 + a ^ 2 - b ^ 2 - c ^ 2 = (1 - b ^ 2) * (1 - c ^ 2) := by
        have ha_eq : a = -b * c := by linarith
        rw [ha_eq]; ring
      by_cases hnum : 1 + a ^ 2 - b ^ 2 - c ^ 2 = 0
      · -- Since `|c| ≠ 1`, `1 - c^2 ≠ 0`, whence `1 - b^2 = 0` and `|b| = 1`.
        have hc2 : 1 - c ^ 2 ≠ 0 := by
          intro h0
          have : c ^ 2 = 1 ^ 2 := by linarith
          exact hc_ne (by simpa using (sq_eq_sq_iff_abs_eq_abs c 1).mp this)
        have hb2 : 1 - b ^ 2 = 0 :=
          (mul_eq_zero.mp (hfactor.symm.trans hnum)).resolve_right hc2
        have hb_abs : |b| = 1 := by
          have : b ^ 2 = 1 ^ 2 := by linarith
          simpa using (sq_eq_sq_iff_abs_eq_abs b 1).mp this
        have hbac : b + a * c ≠ 0 := by
          have ha_eq : a = -b * c := by linarith
          have hbeq : b + a * c = b * (1 - c ^ 2) := by rw [ha_eq]; ring
          rw [hbeq]
          refine mul_ne_zero ?_ hc2
          intro hb0; rw [hb0, abs_zero] at hb_abs; norm_num at hb_abs
        set y := (1 + b ^ 2 - a ^ 2 - c ^ 2) / (2 * (b + a * c))
        obtain ⟨s₂, hs₂_card, hs₂_sub⟩ := cos_two_pi_mem_finset_two y
        let pickNu1 (ν₂ : ℝ) : ℝ :=
          Complex.arg
            ((1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)) /
              ((a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂))) / (2 * Real.pi)
        refine ⟨s₂.image (fun ν₂ ↦ (pickNu1 ν₂, ν₂)),
          Finset.card_image_le.trans hs₂_card, ?_⟩
        rintro ⟨ν₁, ν₂⟩ ⟨⟨hν₁, hν₂⟩, hzero⟩
        have hzero_swap : planarCharPoly b a c (ν₂, ν₁) = 0 := by
          rw [planarDenom_eq_zero_iff] at hzero
          rw [planarCharPoly_apply] at hzero ⊢
          dsimp only at hzero ⊢
          rw [show (ν₂ : ℂ) + (ν₁ : ℂ) = (ν₁ : ℂ) + (ν₂ : ℂ) by ring]
          linear_combination hzero
        have hcos2 := exists_nu2_mem_Ioc_planarCharPoly_eq_zero_iff.mp ⟨ν₁, hν₁, hzero_swap⟩
        have hν₂_mem : ν₂ ∈ s₂ := by
          have : ν₂ ∈ {t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) | Real.cos (2 * Real.pi * t) = y} := by
            refine ⟨hν₂, ?_⟩
            dsimp only [y]
            rw [eq_div_iff (mul_ne_zero two_ne_zero hbac)]
            linarith
          exact hs₂_sub this
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        refine ⟨ν₂, hν₂_mem, ?_⟩
        ext
        · dsimp only [pickNu1]
          set u : ℂ := 1 - (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)
          set v : ℂ := (a : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₂)
          have heq := planarCharPoly_eq_zero_iff_eq_mul_exp.mp hzero_swap
          change u = Complex.exp (2 * Real.pi * Complex.I * ν₁) * v at heq
          have hv_ne : v ≠ 0 := by
            intro hv0
            have hu0 : u = 0 := by rw [heq, hv0, mul_zero]
            set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ν₂)
            have hz_norm : ‖z‖ = 1 := by
              dsimp only [z]
              rw [show 2 * (Real.pi : ℂ) * Complex.I * (ν₂ : ℂ) =
                ((2 * Real.pi * ν₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I]
            have hbz : (b : ℂ) * z = 1 := by linear_combination -hu0
            have habc_z : ((a * b + c : ℝ) : ℂ) * z = 0 := by
              push_cast
              linear_combination (a : ℂ) * hbz + hv0
            have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; exact one_ne_zero)
            have habc0 : a * b + c = 0 :=
              Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp habc_z).resolve_right hz_ne)
            exact hnb hb_abs habc0
          have hquot_exp : Complex.exp (2 * Real.pi * Complex.I * ν₁) = u / v := by
            rw [heq, mul_div_cancel_right₀ _ hv_ne]
          have hquot_norm : ‖u / v‖ = 1 := by
            rw [← hquot_exp, show 2 * (Real.pi : ℂ) * Complex.I * (ν₁ : ℂ) =
              ((2 * Real.pi * ν₁ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          exact arg_div_two_pi_eq_of_mem_Ioc hquot_norm hν₁ hquot_exp
        · rfl
      · refine ⟨∅, by simp, ?_⟩
        rintro ⟨ν₁, ν₂⟩ ⟨⟨_, hν₂⟩, hzero⟩
        rw [planarDenom_eq_zero_iff] at hzero
        have hcos := exists_nu2_mem_Ioc_planarCharPoly_eq_zero_iff.mp ⟨ν₂, hν₂, hzero⟩
        rw [habc, mul_zero, zero_mul] at hcos
        exact (hnum hcos).elim
    · set y := (1 + a ^ 2 - b ^ 2 - c ^ 2) / (2 * (a + b * c))
      obtain ⟨s₁, hs₁_card, hs₁_sub⟩ := cos_two_pi_mem_finset_two y
      let pickNu2 (ν₁ : ℝ) : ℝ :=
        Complex.arg
          ((1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)) /
            ((b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁))) / (2 * Real.pi)
      refine ⟨s₁.image (fun ν₁ ↦ (ν₁, pickNu2 ν₁)),
        Finset.card_image_le.trans hs₁_card, ?_⟩
      rintro ⟨ν₁, ν₂⟩ ⟨⟨hν₁, hν₂⟩, hzero⟩
      rw [planarDenom_eq_zero_iff] at hzero
      have hcos := exists_nu2_mem_Ioc_planarCharPoly_eq_zero_iff.mp ⟨ν₂, hν₂, hzero⟩
      have hν₁_mem : ν₁ ∈ s₁ := by
        have : ν₁ ∈ {t ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) | Real.cos (2 * Real.pi * t) = y} := by
          refine ⟨hν₁, ?_⟩
          dsimp only [y]
          rw [eq_div_iff (mul_ne_zero two_ne_zero habc)]
          linarith
        exact hs₁_sub this
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      refine ⟨ν₁, hν₁_mem, ?_⟩
      ext
      · rfl
      · dsimp only [pickNu2]
        set u : ℂ := 1 - (a : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)
        set v : ℂ := (b : ℂ) + (c : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν₁)
        have heq := planarCharPoly_eq_zero_iff_eq_mul_exp.mp hzero
        change u = Complex.exp (2 * Real.pi * Complex.I * ν₂) * v at heq
        have hv_ne : v ≠ 0 := by
          intro hv0
          have hu0 : u = 0 := by rw [heq, hv0, mul_zero]
          exact hno_both_zero ν₁ hu0 hv0
        have hquot_exp : Complex.exp (2 * Real.pi * Complex.I * ν₂) = u / v := by
          rw [heq, mul_div_cancel_right₀ _ hv_ne]
        have hquot_norm : ‖u / v‖ = 1 := by
          rw [← hquot_exp, show 2 * (Real.pi : ℂ) * Complex.I * (ν₂ : ℂ) =
            ((2 * Real.pi * ν₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        exact arg_div_two_pi_eq_of_mem_Ioc hquot_norm hν₂ hquot_exp

/-- Whenever `planarDiscriminant a b c ≠ 0` (in particular whenever $D < 0$ or $D > 0$), the zero
locus of `planarDenom a b c` in $(-1/2, 1/2]^2$ has at most two points. -/
theorem exists_finset_card_le_two_planarDenom_eq_zero_of_planarDiscriminant_ne_zero
    {a b c : ℝ} (hD : planarDiscriminant a b c ≠ 0) :
    ∃ s : Finset (ℝ × ℝ), s.card ≤ 2 ∧
      {ν ∈ planarFreqBox | planarDenom a b c ν = 0} ⊆ ↑s := by
  rw [exists_finset_card_le_two_planarDenom_eq_zero_iff,
    not_degenerate_planarFactors_iff_at_most_one_zero]
  rw [planarDiscriminant_def] at hD
  have h123 : planarFactor1 a b c * planarFactor2 a b c * planarFactor3 a b c ≠ 0 :=
    left_ne_zero_of_mul hD
  have h12 : planarFactor1 a b c * planarFactor2 a b c ≠ 0 :=
    left_ne_zero_of_mul h123
  have h1 : planarFactor1 a b c ≠ 0 := left_ne_zero_of_mul h12
  have h2 : planarFactor2 a b c ≠ 0 := right_ne_zero_of_mul h12
  have h3 : planarFactor3 a b c ≠ 0 := right_ne_zero_of_mul h123
  exact ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim, fun h ↦ (h3 h).elim⟩

end Papers.arxiv_2402_01563
