module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Coefficient bounds for starlike functions associated with Gregory coefficients",
   arXiv:2412.09127v1, https://arxiv.org/abs/2412.09127. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09127.GregoryStarlike

import Papers.arxiv_2412_09127.CaratheodoryFunctionals
import PaperLib.Analysis.UnivalentFunctions.CaratheodoryCoeff
import PaperLib.Analysis.UnivalentFunctions.Subordination
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Fekete–Szegő and Zalcman Functional Bounds for $\mathcal{S}^*_G$

This module formalizes Sections 3 and 4 of M. B. Ahamed and S. Mandal, *Coefficient bounds for
starlike functions associated with Gregory coefficients* (`arXiv:2412.09127v1`,
`San-Aha-25-04-2024.tex`), using standard Lean axioms only:

- the Ma–Minda real-parameter Fekete–Szegő inequality on the normalized Carathéodory class
  $\mathcal{P}$ together with its exact equality characterizations for $v < 0$, $v > 1$, and
  $0 < v < 1$;
- the sharp Fekete–Szegő inequality for $|a_3 - \mu a_2^2|$ ($\mu \in \mathbb{R}$) on the
  Gregory starlike class $\mathcal{S}^*_G$, its sharpness via the extremal functions $f_2$ and
  $f_3$, and a counterexample witnessing the printed sign discrepancy for $\mu > 4/3$;
- the sharp second Hankel / Zalcman ($n = 2$) bound $|a_3 - a_2^2| \le 1/4$ on $\mathcal{S}^*_G$;
- the sharp Zalcman ($n = 3$) bound $|a_3^2 - a_5| \le 1/8$ on $\mathcal{S}^*_G$ via the
  Ravichandran–Verma fourth-order Carathéodory functional bound, sharp for $f_4$;
- the sharp generalized Zalcman bound $|a_2 a_3 - a_4| \le 1/6$ on $\mathcal{S}^*_G$ via Ali's
  cubic Carathéodory functional bound, sharp for $f_5$.

## Main declarations

- `Papers.arxiv_2412_09127.norm_caratheodory_feketeSzego_real_le`,
  `Papers.arxiv_2412_09127.norm_caratheodory_feketeSzego_eq_iff_of_lt_zero_or_gt_one`,
  `Papers.arxiv_2412_09127.norm_caratheodory_feketeSzego_eq_iff_of_pos_of_lt_one`:
  real-parameter Fekete–Szegő bound and equality characterizations on
  `Complex.IsNormalizedCaratheodory`.
- `Papers.arxiv_2412_09127.gregoryFeketeSzegoBound`,
  `Papers.arxiv_2412_09127.norm_feketeSzego_le`,
  `Papers.arxiv_2412_09127.norm_feketeSzego_gregoryExtremal_one`,
  `Papers.arxiv_2412_09127.norm_feketeSzego_gregoryExtremal_two`,
  `Papers.arxiv_2412_09127.exists_isGregoryStarlike_norm_feketeSzego_eq`: sharp Fekete–Szegő
  inequality on `IsGregoryStarlike`.
- `Papers.arxiv_2412_09127.exists_counterexample_printed_feketeSzego_gt_four_thirds`: genuine
  `IsGregoryStarlike` counterexample refuting the printed $\mu > 4/3$ branch.
- `Papers.arxiv_2412_09127.norm_taylorCoeffZero_three_sub_sq_two_le`,
  `Papers.arxiv_2412_09127.norm_taylorCoeffZero_three_sub_sq_two_gregoryExtremal_two`: sharp
  $|a_3 - a_2^2| \le 1/4$ bound on `IsGregoryStarlike`.
- `Papers.arxiv_2412_09127.norm_zalcman_three_le`,
  `Papers.arxiv_2412_09127.norm_zalcman_three_gregoryExtremal_four`,
  `Papers.arxiv_2412_09127.exists_isGregoryStarlike_norm_zalcman_three_eq`: sharp
  $|a_3^2 - a_5| \le 1/8$ bound on `IsGregoryStarlike`.
- `Papers.arxiv_2412_09127.norm_generalizedZalcman_two_three_le`,
  `Papers.arxiv_2412_09127.norm_generalizedZalcman_two_three_gregoryExtremal_three`,
  `Papers.arxiv_2412_09127.exists_isGregoryStarlike_norm_generalizedZalcman_two_three_eq`:
  sharp $|a_2 a_3 - a_4| \le 1/6$ bound on `IsGregoryStarlike`.

## Source correspondence

In `San-Aha-25-04-2024.tex` (`arXiv:2412.09127v1`):
- Section 3, `\label{lem-3.1}` (Ma–Minda 1994): `norm_caratheodory_feketeSzego_real_le`,
  `norm_caratheodory_feketeSzego_eq_iff_of_lt_zero_or_gt_one`,
  `norm_caratheodory_feketeSzego_eq_iff_of_pos_of_lt_one`.
- Section 3, `\label{Th-3.1}`: `gregoryFeketeSzegoBound`, `norm_feketeSzego_le`,
  `norm_feketeSzego_gregoryExtremal_one`, `norm_feketeSzego_gregoryExtremal_two`,
  `exists_isGregoryStarlike_norm_feketeSzego_eq`,
  `exists_counterexample_printed_feketeSzego_gt_four_thirds`.
- Section 3, unlabeled Corollary following `\label{Th-3.1}`:
  `norm_taylorCoeffZero_three_sub_sq_two_le`,
  `norm_taylorCoeffZero_three_sub_sq_two_gregoryExtremal_two`.
- Section 4, first unlabeled Theorem: `norm_zalcman_three_le`,
  `norm_zalcman_three_gregoryExtremal_four`, `exists_isGregoryStarlike_norm_zalcman_three_eq`.
- Section 4, second unlabeled Theorem: `norm_generalizedZalcman_two_three_le`,
  `norm_generalizedZalcman_two_three_gregoryExtremal_three`,
  `exists_isGregoryStarlike_norm_generalizedZalcman_two_three_eq`.

## Formalization Notes

In `San-Aha-25-04-2024.tex` (`arXiv:2412.09127v1`), the display
statement of Theorem `\label{Th-3.1}` (line 418) prints the third branch for $\mu > 4/3$ as
$\frac{1}{12}(1 - 3\mu)$ instead of $\frac{1}{12}(3\mu - 1)$ (which is strictly negative for all
$\mu > 4/3$ and disagrees with Case 3 of the paper's own proof on line 442). The theorem
`exists_counterexample_printed_feketeSzego_gt_four_thirds` refutes the printed inequality at
$\mu = 2$ on `gregoryExtremal 1 le_rfl`, while `norm_feketeSzego_le` formalizes the repaired
sharp bound `gregoryFeketeSzegoBound`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2412_09127

open Complex (taylorCoeffZero taylorCoeffZero_def taylorCoeffZero_zero taylorCoeffZero_one)

/-! ### Ma–Minda Fekete–Szegő inequality and equality cases on $\mathcal{P}$ -/

section CaratheodoryFeketeSzego

private lemma two_mul_max_one_norm_two_mul_sub_one (v : ℝ) :
    2 * max (1 : ℝ) ‖2 * (v : ℂ) - 1‖ =
      if v < 0 then -4 * v + 2 else if v ≤ 1 then 2 else 4 * v - 2 := by
  have hnorm : ‖2 * (v : ℂ) - 1‖ = |2 * v - 1| := by
    have hcast : 2 * (v : ℂ) - 1 = ((2 * v - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  split_ifs with hv0 hv1
  · have hneg : 2 * v - 1 < 0 := by linarith
    rw [abs_of_neg hneg, max_eq_right (by linarith)]
    ring
  · have habs : |2 * v - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [max_eq_left habs]
    ring
  · have hpos : 0 < 2 * v - 1 := by linarith
    rw [abs_of_pos hpos, max_eq_right (by linarith)]
    ring

/-- **Real-parameter Fekete–Szegő inequality on the normalized Carathéodory class.** For every
normalized Carathéodory function `p` and every real `v`, the Taylor coefficients `c₁ = deriv p 0`
and `c₂ = iteratedDeriv 2 p 0 / 2` satisfy
`‖c₂ - v c₁²‖ ≤ -4 v + 2` for `v < 0`, `‖c₂ - v c₁²‖ ≤ 2` for `0 ≤ v ≤ 1`, and
`‖c₂ - v c₁²‖ ≤ 4 v - 2` for `v > 1`. -/
theorem norm_caratheodory_feketeSzego_real_le {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) (v : ℝ) :
    ‖iteratedDeriv 2 p 0 / 2 - (v : ℂ) * (deriv p 0) ^ 2‖ ≤
      if v < 0 then -4 * v + 2 else if v ≤ 1 then 2 else 4 * v - 2 := by
  rw [← two_mul_max_one_norm_two_mul_sub_one v]
  exact hp.norm_feketeSzego_le (v : ℂ)

private lemma caratheodory_feketeSzego_repr_bound {v : ℝ} {t₁ t₂ : ℂ} (ht₁ : ‖t₁‖ ≤ 1) :
    ‖(2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) - (v : ℂ) * (2 * t₁) ^ 2‖ ≤
      2 * |2 * v - 1| * ‖t₁‖ ^ 2 + 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ := by
  have h1 : (2 * t₁ ^ 2 + 2 * ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂) - (v : ℂ) * (2 * t₁) ^ 2 =
      ((2 * (1 - 2 * v) : ℝ) : ℂ) * t₁ ^ 2 + ((2 * (1 - ‖t₁‖ ^ 2) : ℝ) : ℂ) * t₂ := by
    push_cast
    ring
  have h1_sub_nn : 0 ≤ 1 - ‖t₁‖ ^ 2 := by
    have hsq : ‖t₁‖ ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (norm_nonneg t₁) zero_le_one).mpr ht₁
    linarith
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (1 - ‖t₁‖ ^ 2)), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]

private lemma caratheodoryExtremalTwo_zero_sq (u : ℂ) :
    Complex.caratheodoryExtremalTwo 0 (u ^ 2) =
      fun z ↦ (1 + (u * z) ^ 2) / (1 - (u * z) ^ 2) := by
  funext z
  rw [Complex.caratheodoryExtremalTwo_apply]
  simp only [map_zero, zero_mul, add_zero, sub_zero, mul_pow]

/-- **Equality characterization in the real-parameter Carathéodory Fekete–Szegő inequality for
`v < 0` or `v > 1`.** For `v < 0 ∨ 1 < v`, a normalized Carathéodory function `p` attains the
sharp upper bound `if v < 0 then -4 * v + 2 else 4 * v - 2` on `‖c₂ - v c₁²‖` if and only if
`p` coincides on the open unit disc `Metric.ball 0 1` with a rotation
`z ↦ (1 + u * z) / (1 - u * z)` (`‖u‖ = 1`) of the Cayley kernel. -/
theorem norm_caratheodory_feketeSzego_eq_iff_of_lt_zero_or_gt_one {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {v : ℝ} (hv : v < 0 ∨ 1 < v) :
    ‖iteratedDeriv 2 p 0 / 2 - (v : ℂ) * (deriv p 0) ^ 2‖ =
      (if v < 0 then -4 * v + 2 else 4 * v - 2) ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧ Set.EqOn p (fun z ↦ (1 + u * z) / (1 - u * z)) (Metric.ball 0 1) := by
  have habs_gt : 1 < |2 * v - 1| := by
    rcases hv with hv0 | hv1
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have htarget : (if v < 0 then -4 * v + 2 else 4 * v - 2) = 2 * |2 * v - 1| := by
    split_ifs with hv0
    · rw [abs_of_neg (by linarith)]
      ring
    · have hv1 : 1 < v := hv.resolve_left hv0
      rw [abs_of_pos (by linarith)]
      ring
  constructor
  · intro heq
    obtain ⟨t₁, t₂, ht₁, ht₂, hc₁, hc₂⟩ := hp.exists_coeff_one_two_repr
    have h1_sub_nn : 0 ≤ 1 - ‖t₁‖ ^ 2 := by
      have hsq : ‖t₁‖ ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (norm_nonneg t₁) zero_le_one).mpr ht₁
      linarith
    have hbd := caratheodory_feketeSzego_repr_bound (v := v) ht₁ (t₂ := t₂)
    rw [← hc₁, ← hc₂, heq, htarget] at hbd
    have hstep : 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ ≤ 2 * (1 - ‖t₁‖ ^ 2) :=
      mul_le_of_le_one_right (by linarith) ht₂
    have hprod_le : 2 * (|2 * v - 1| - 1) * (1 - ‖t₁‖ ^ 2) ≤ 0 := by linarith
    have hgap_pos : 0 < 2 * (|2 * v - 1| - 1) := by linarith
    have h1_sub_le : 1 - ‖t₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod_le hgap_pos
    have hsq_eq : ‖t₁‖ ^ 2 = 1 ^ 2 := by linarith
    have ht₁_eq : ‖t₁‖ = 1 :=
      le_antisymm ht₁ ((sq_le_sq₀ zero_le_one (norm_nonneg t₁)).mp hsq_eq.ge)
    refine ⟨t₁, ht₁_eq, ?_⟩
    rw [← Complex.caratheodoryExtremalOne_def t₁]
    exact hp.eqOn_caratheodoryExtremalOne_of_deriv_zero ht₁_eq hc₁
  · rintro ⟨u, hu, heq⟩
    have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
    have hev : p =ᶠ[𝓝 (0 : ℂ)] Complex.caratheodoryExtremalOne u := by
      rw [Complex.caratheodoryExtremalOne_def u]
      exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1, h0, heq⟩
    have hd1 : deriv p 0 = 2 * u := by
      rw [hev.deriv_eq, Complex.deriv_caratheodoryExtremalOne_zero]
    have hd2 : iteratedDeriv 2 p 0 / 2 = 2 * u ^ 2 := by
      rw [hev.iteratedDeriv_eq 2, Complex.iteratedDeriv_two_caratheodoryExtremalOne_zero_div_two]
    have hcomb : 2 * u ^ 2 - (v : ℂ) * (2 * u) ^ 2 = ((2 * (1 - 2 * v) : ℝ) : ℂ) * u ^ 2 := by
      push_cast
      ring
    rw [hd1, hd2, hcomb, htarget, norm_mul, norm_pow, hu, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]

/-- **Equality characterization in the real-parameter Carathéodory Fekete–Szegő inequality for
`0 < v < 1`.** For `0 < v < 1`, a normalized Carathéodory function `p` attains the sharp upper
bound `2` on `‖c₂ - v c₁²‖` if and only if `p` coincides on the open unit disc `Metric.ball 0 1`
with a rotation `z ↦ (1 + (u * z) ^ 2) / (1 - (u * z) ^ 2)` (`‖u‖ = 1`) of
`z ↦ (1 + z ^ 2) / (1 - z ^ 2)`. -/
theorem norm_caratheodory_feketeSzego_eq_iff_of_pos_of_lt_one {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    ‖iteratedDeriv 2 p 0 / 2 - (v : ℂ) * (deriv p 0) ^ 2‖ = 2 ↔
      ∃ u : ℂ, ‖u‖ = 1 ∧
        Set.EqOn p (fun z ↦ (1 + (u * z) ^ 2) / (1 - (u * z) ^ 2)) (Metric.ball 0 1) := by
  have habs_lt : |2 * v - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  constructor
  · intro heq
    obtain ⟨t₁, t₂, ht₁, ht₂, hc₁, hc₂⟩ := hp.exists_coeff_one_two_repr
    have h1_sub_nn : 0 ≤ 1 - ‖t₁‖ ^ 2 := by
      have hsq : ‖t₁‖ ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (norm_nonneg t₁) zero_le_one).mpr ht₁
      linarith
    have hbd := caratheodory_feketeSzego_repr_bound (v := v) ht₁ (t₂ := t₂)
    rw [← hc₁, ← hc₂, heq] at hbd
    have hstep : 2 * (1 - ‖t₁‖ ^ 2) * ‖t₂‖ ≤ 2 * (1 - ‖t₁‖ ^ 2) :=
      mul_le_of_le_one_right (by linarith) ht₂
    have hprod_le : 2 * (1 - |2 * v - 1|) * ‖t₁‖ ^ 2 ≤ 0 := by linarith
    have hgap_pos : 0 < 2 * (1 - |2 * v - 1|) := by linarith
    have hsq_le : ‖t₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hprod_le hgap_pos
    have hnorm_t₁ : ‖t₁‖ = 0 := by
      have hsq0 : ‖t₁‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg ‖t₁‖)
      exact sq_eq_zero_iff.mp hsq0
    have ht₁_zero : t₁ = 0 := norm_eq_zero.mp hnorm_t₁
    have ht₂_eq : ‖t₂‖ = 1 := by
      rw [hnorm_t₁] at hbd
      have : 1 ≤ ‖t₂‖ := by linarith
      exact le_antisymm ht₂ this
    let u : ℂ := Complex.exp (((Complex.arg t₂ / 2 : ℝ) : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Complex.arg t₂ / 2)
    have hu_sq : u ^ 2 = t₂ := by
      have hpow : u ^ 2 = Complex.exp ((Complex.arg t₂ : ℂ) * Complex.I) := by
        dsimp only [u]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have harg := Complex.norm_mul_exp_arg_mul_I t₂
      rw [ht₂_eq, Complex.ofReal_one, one_mul] at harg
      exact hpow.trans harg
    have h0_lt : ‖(0 : ℂ)‖ < 1 := by simp
    rw [ht₁_zero] at hc₁ hc₂
    have heq_ext := hp.eqOn_caratheodoryExtremalTwo_of_coeff h0_lt ht₂_eq hc₁ hc₂
    refine ⟨u, hu_norm, ?_⟩
    rw [← hu_sq, caratheodoryExtremalTwo_zero_sq u] at heq_ext
    exact heq_ext
  · rintro ⟨u, hu, heq⟩
    have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
    have hev : p =ᶠ[𝓝 (0 : ℂ)] Complex.caratheodoryExtremalTwo 0 (u ^ 2) := by
      rw [caratheodoryExtremalTwo_zero_sq u]
      exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 1, h0, heq⟩
    have hd1 : deriv p 0 = 0 := by
      rw [hev.deriv_eq, Complex.deriv_caratheodoryExtremalTwo_zero]
      ring
    have hd2 : iteratedDeriv 2 p 0 / 2 = 2 * u ^ 2 := by
      rw [hev.iteratedDeriv_eq 2, Complex.iteratedDeriv_two_caratheodoryExtremalTwo_zero_div_two]
      simp
    rw [hd1, hd2]
    simp [norm_pow, hu]

end CaratheodoryFeketeSzego

/-! ### Sharp Fekete–Szegő inequality on $\mathcal{S}^*_G$ and second Hankel corollary -/

section GregoryFeketeSzego


private lemma taylorCoeffZero_two (f : ℂ → ℂ) :
    taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  simp [taylorCoeffZero_def, Nat.factorial]

private lemma taylorCoeffZero_three (f : ℂ → ℂ) :
    taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  simp [taylorCoeffZero_def, Nat.factorial]

private lemma taylorCoeffZero_four (f : ℂ → ℂ) :
    taylorCoeffZero f 4 = iteratedDeriv 4 f 0 / 24 := by
  simp [taylorCoeffZero_def, Nat.factorial]

/-- The sharp piecewise-linear upper bound on `‖a₃ - μ a₂²‖` for `f ∈ IsGregoryStarlike`:
`(1 - 3 * μ) / 12` for `μ < -2 / 3`, `1 / 4` for `-2 / 3 ≤ μ ≤ 4 / 3`, and `(3 * μ - 1) / 12`
for `μ > 4 / 3`. -/
noncomputable def gregoryFeketeSzegoBound (μ : ℝ) : ℝ :=
  if μ < -2 / 3 then (1 - 3 * μ) / 12
  else if μ ≤ 4 / 3 then 1 / 4
  else (3 * μ - 1) / 12

/-- Definitional formula for `gregoryFeketeSzegoBound`. -/
theorem gregoryFeketeSzegoBound_def :
    gregoryFeketeSzegoBound = fun μ ↦
      if μ < -2 / 3 then (1 - 3 * μ) / 12
      else if μ ≤ 4 / 3 then 1 / 4
      else (3 * μ - 1) / 12 := by
  ext μ
  rw [gregoryFeketeSzegoBound]

/-- Pointwise evaluation formula for `gregoryFeketeSzegoBound`. -/
@[simp, grind =]
theorem gregoryFeketeSzegoBound_apply (μ : ℝ) :
    gregoryFeketeSzegoBound μ =
      if μ < -2 / 3 then (1 - 3 * μ) / 12
      else if μ ≤ 4 / 3 then 1 / 4
      else (3 * μ - 1) / 12 := by
  rw [gregoryFeketeSzegoBound]

/-- **Sharp Fekete–Szegő inequality for $\mathcal{S}^*_G$.** For every `f ∈ IsGregoryStarlike`
and every real parameter `μ`,
`‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ gregoryFeketeSzegoBound μ`. -/
theorem norm_feketeSzego_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) (μ : ℝ) :
    ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤ gregoryFeketeSzegoBound μ := by
  obtain ⟨p, hp, ha2, ha3, _, _⟩ := hf.exists_isNormalizedCaratheodory_taylorCoeffZero
  let v : ℝ := (2 + 3 * μ) / 6
  have hcomb : taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2 =
      (1 / 8 : ℂ) * (iteratedDeriv 2 p 0 / 2 - (v : ℂ) * (deriv p 0) ^ 2) := by
    rw [ha2, ha3, taylorCoeffZero_one, taylorCoeffZero_two]
    dsimp only [v]
    push_cast
    ring
  have hnorm_eq : ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ =
      (1 / 8 : ℝ) * ‖iteratedDeriv 2 p 0 / 2 - (v : ℂ) * (deriv p 0) ^ 2‖ := by
    rw [hcomb, norm_mul]
    norm_num
  have hbd := norm_caratheodory_feketeSzego_real_le hp v
  rw [hnorm_eq, gregoryFeketeSzegoBound_apply]
  split_ifs at hbd ⊢ <;> dsimp only [v] at * <;> linarith

/-- The extremal function `gregoryExtremal 1 le_rfl` attains `gregoryFeketeSzegoBound μ` for
every `μ < -2 / 3` and every `μ > 4 / 3`. -/
theorem norm_feketeSzego_gregoryExtremal_one {μ : ℝ} (hμ : μ < -2 / 3 ∨ 4 / 3 < μ) :
    ‖taylorCoeffZero (gregoryExtremal 1 le_rfl) 3 -
      (μ : ℂ) * taylorCoeffZero (gregoryExtremal 1 le_rfl) 2 ^ 2‖ = gregoryFeketeSzegoBound μ := by
  rw [taylorCoeffZero_gregoryExtremal_one_two, taylorCoeffZero_gregoryExtremal_one_three,
    gregoryFeketeSzegoBound_apply]
  have hcast : (1 / 12 : ℂ) - (μ : ℂ) * (1 / 2 : ℂ) ^ 2 = (((1 - 3 * μ) / 12 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rcases hμ with hlt | hgt
  · split_ifs
    exact abs_of_pos (by linarith)
  · split_ifs
    · linarith
    · linarith
    · rw [abs_of_neg (by linarith)]
      ring

/-- The extremal function `gregoryExtremal 2 (by decide)` attains `gregoryFeketeSzegoBound μ`
for every `-2 / 3 ≤ μ ≤ 4 / 3`. -/
theorem norm_feketeSzego_gregoryExtremal_two {μ : ℝ} (hμ₁ : -2 / 3 ≤ μ) (hμ₂ : μ ≤ 4 / 3) :
    ‖taylorCoeffZero (gregoryExtremal 2 (by decide)) 3 -
      (μ : ℂ) * taylorCoeffZero (gregoryExtremal 2 (by decide)) 2 ^ 2‖ =
      gregoryFeketeSzegoBound μ := by
  rw [taylorCoeffZero_gregoryExtremal_two_two, taylorCoeffZero_gregoryExtremal_two_three,
    gregoryFeketeSzegoBound_apply]
  split_ifs
  · linarith
  · norm_num

/-- Sharpness of the Fekete–Szegő bound `gregoryFeketeSzegoBound μ` on `IsGregoryStarlike` for
every real `μ`. -/
theorem exists_isGregoryStarlike_norm_feketeSzego_eq (μ : ℝ) :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ‖taylorCoeffZero f 3 - (μ : ℂ) * taylorCoeffZero f 2 ^ 2‖ = gregoryFeketeSzegoBound μ := by
  by_cases hμ1 : μ < -2 / 3
  · exact ⟨gregoryExtremal 1 le_rfl, isGregoryStarlike_gregoryExtremal 1 le_rfl,
      norm_feketeSzego_gregoryExtremal_one (Or.inl hμ1)⟩
  · by_cases hμ2 : μ ≤ 4 / 3
    · exact ⟨gregoryExtremal 2 (by decide), isGregoryStarlike_gregoryExtremal 2 (by decide),
        norm_feketeSzego_gregoryExtremal_two (not_lt.mp hμ1) hμ2⟩
    · exact ⟨gregoryExtremal 1 le_rfl, isGregoryStarlike_gregoryExtremal 1 le_rfl,
        norm_feketeSzego_gregoryExtremal_one (Or.inr (not_le.mp hμ2))⟩

/-- Counterexample in `IsGregoryStarlike` at `μ = 2 > 4 / 3` showing that the upper bound
`(1 - 3 * μ) / 12` fails for `μ > 4 / 3` (whereas `gregoryFeketeSzegoBound 2 = 5 / 12` is sharp
and attained by `gregoryExtremal 1 le_rfl`). -/
theorem exists_counterexample_printed_feketeSzego_gt_four_thirds :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ¬ (‖taylorCoeffZero f 3 - ((2 : ℝ) : ℂ) * taylorCoeffZero f 2 ^ 2‖ ≤
          (1 - 3 * (2 : ℝ)) / 12) := by
  refine ⟨gregoryExtremal 1 le_rfl, isGregoryStarlike_gregoryExtremal 1 le_rfl, ?_⟩
  have heq := norm_feketeSzego_gregoryExtremal_one (μ := 2) (Or.inr (by norm_num))
  rw [heq, gregoryFeketeSzegoBound_apply]
  norm_num

/-- **Sharp second Hankel / Zalcman ($n = 2$) bound for $\mathcal{S}^*_G$.** Every
`f ∈ IsGregoryStarlike` satisfies `‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ≤ 1 / 4`. -/
theorem norm_taylorCoeffZero_three_sub_sq_two_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ≤ 1 / 4 := by
  have h := norm_feketeSzego_le hf 1
  rw [gregoryFeketeSzegoBound_apply] at h
  norm_num at h
  exact h

/-- Sharpness of `‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ≤ 1 / 4` at
`gregoryExtremal 2 (by decide)`. -/
theorem norm_taylorCoeffZero_three_sub_sq_two_gregoryExtremal_two :
    ‖taylorCoeffZero (gregoryExtremal 2 (by decide)) 3 -
      taylorCoeffZero (gregoryExtremal 2 (by decide)) 2 ^ 2‖ = 1 / 4 := by
  have h := norm_feketeSzego_gregoryExtremal_two (μ := 1) (by norm_num) (by norm_num)
  rw [gregoryFeketeSzegoBound_apply] at h
  norm_num at h
  exact h

end GregoryFeketeSzego

/-! ### Sharp Zalcman and generalized Zalcman bounds for $\mathcal{S}^*_G$ -/

section GregoryZalcman

/-- **Sharp Zalcman ($n = 3$) bound for $\mathcal{S}^*_G$.** Every `f ∈ IsGregoryStarlike`
satisfies `‖taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 5‖ ≤ 1 / 8`. -/
theorem norm_zalcman_three_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 5‖ ≤ 1 / 8 := by
  obtain ⟨p, hp, _, ha3, _, ha5⟩ := hf.exists_isNormalizedCaratheodory_taylorCoeffZero
  have hid : taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 5 =
      (1 / 16 : ℂ) *
        (((91 / 720 : ℝ) : ℂ) * (deriv p 0) ^ 4 +
          ((17 / 24 : ℝ) : ℂ) * (iteratedDeriv 2 p 0 / 2) ^ 2 +
          2 * ((5 / 12 : ℝ) : ℂ) * deriv p 0 * (iteratedDeriv 3 p 0 / 6) -
          (3 / 2 : ℂ) * ((109 / 216 : ℝ) : ℂ) * (deriv p 0) ^ 2 * (iteratedDeriv 2 p 0 / 2) -
          iteratedDeriv 4 p 0 / 24) := by
    rw [ha3, ha5, taylorCoeffZero_one, taylorCoeffZero_two, taylorCoeffZero_three,
      taylorCoeffZero_four]
    push_cast
    ring
  have hgap :
      8 * (17 / 24 : ℝ) * (1 - 17 / 24) *
          (((5 / 12) * (109 / 216) - 2 * (91 / 720)) ^ 2 +
            ((5 / 12) * ((17 / 24) + (5 / 12)) - (109 / 216)) ^ 2) +
        (5 / 12) * (1 - 5 / 12) * ((109 / 216) - 2 * (17 / 24) * (5 / 12)) ^ 2 -
        4 * (17 / 24) * (5 / 12) ^ 2 * (1 - 17 / 24) * (1 - 5 / 12) ^ 2 =
      -253483853 / 6046617600 := by
    norm_num
  have hrv :
      ‖((91 / 720 : ℝ) : ℂ) * (deriv p 0) ^ 4 +
        ((17 / 24 : ℝ) : ℂ) * (iteratedDeriv 2 p 0 / 2) ^ 2 +
        2 * ((5 / 12 : ℝ) : ℂ) * deriv p 0 * (iteratedDeriv 3 p 0 / 6) -
        (3 / 2 : ℂ) * ((109 / 216 : ℝ) : ℂ) * (deriv p 0) ^ 2 * (iteratedDeriv 2 p 0 / 2) -
        iteratedDeriv 4 p 0 / 24‖ ≤ 2 :=
    norm_ravichandranVerma_functional_le hp (l := 91 / 720) (a := 17 / 24) (b := 5 / 12)
      (β := 109 / 216) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  rw [hid, norm_mul]
  have hnorm16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
  rw [hnorm16]
  linarith

/-- Sharpness of `‖taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 5‖ ≤ 1 / 8` at
`gregoryExtremal 4 (by decide)`. -/
theorem norm_zalcman_three_gregoryExtremal_four :
    ‖taylorCoeffZero (gregoryExtremal 4 (by decide)) 3 ^ 2 -
      taylorCoeffZero (gregoryExtremal 4 (by decide)) 5‖ = 1 / 8 := by
  rw [taylorCoeffZero_gregoryExtremal_four_three, taylorCoeffZero_gregoryExtremal_four_five]
  norm_num

/-- Existence of a function in `IsGregoryStarlike` attaining the Zalcman bound `1 / 8`. -/
theorem exists_isGregoryStarlike_norm_zalcman_three_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ‖taylorCoeffZero f 3 ^ 2 - taylorCoeffZero f 5‖ = 1 / 8 :=
  ⟨gregoryExtremal 4 (by decide), isGregoryStarlike_gregoryExtremal 4 (by decide),
    norm_zalcman_three_gregoryExtremal_four⟩

/-- **Sharp generalized Zalcman bound for $\mathcal{S}^*_G$.** Every `f ∈ IsGregoryStarlike`
satisfies `‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤ 1 / 6`. -/
theorem norm_generalizedZalcman_two_three_le {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤ 1 / 6 := by
  obtain ⟨p, hp, ha2, ha3, ha4, _⟩ := hf.exists_isNormalizedCaratheodory_taylorCoeffZero
  have hid : taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4 =
      -(1 / 12 : ℂ) *
        (iteratedDeriv 3 p 0 / 6 -
          2 * ((7 / 12 : ℝ) : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
          ((7 / 24 : ℝ) : ℂ) * (deriv p 0) ^ 3) := by
    rw [ha2, ha3, ha4, taylorCoeffZero_one, taylorCoeffZero_two, taylorCoeffZero_three]
    push_cast
    ring
  have hali :
      ‖iteratedDeriv 3 p 0 / 6 -
        2 * ((7 / 12 : ℝ) : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
        ((7 / 24 : ℝ) : ℂ) * (deriv p 0) ^ 3‖ ≤ 2 :=
    norm_ali_cubic_functional_le hp (B := 7 / 12) (D := 7 / 24)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hid, norm_mul]
  have hnorm12 : ‖-(1 / 12 : ℂ)‖ = 1 / 12 := by norm_num
  rw [hnorm12]
  linarith

/-- Sharpness of `‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ ≤ 1 / 6` at
`gregoryExtremal 3 (by decide)`. -/
theorem norm_generalizedZalcman_two_three_gregoryExtremal_three :
    ‖taylorCoeffZero (gregoryExtremal 3 (by decide)) 2 *
      taylorCoeffZero (gregoryExtremal 3 (by decide)) 3 -
      taylorCoeffZero (gregoryExtremal 3 (by decide)) 4‖ = 1 / 6 := by
  rw [taylorCoeffZero_gregoryExtremal_three_two, taylorCoeffZero_gregoryExtremal_three_three,
    taylorCoeffZero_gregoryExtremal_three_four]
  norm_num

/-- Existence of a function in `IsGregoryStarlike` attaining the generalized Zalcman bound
`1 / 6`. -/
theorem exists_isGregoryStarlike_norm_generalizedZalcman_two_three_eq :
    ∃ f : ℂ → ℂ, IsGregoryStarlike f ∧
      ‖taylorCoeffZero f 2 * taylorCoeffZero f 3 - taylorCoeffZero f 4‖ = 1 / 6 :=
  ⟨gregoryExtremal 3 (by decide), isGregoryStarlike_gregoryExtremal 3 (by decide),
    norm_generalizedZalcman_two_three_gregoryExtremal_three⟩

end GregoryZalcman

end Papers.arxiv_2412_09127
