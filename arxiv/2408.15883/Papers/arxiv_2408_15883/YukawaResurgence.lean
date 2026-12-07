module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Gerald V. Dunne, Karen
   Yeats, "Tree-tubings and the combinatorics of resurgent Dyson-Schwinger equations",
   arXiv:2408.15883, https://arxiv.org/abs/2408.15883, DOI: https://doi.org/10.4171/AIHPD/215.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15883.YukawaLagrange
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Unconditional Resurgent Asymptotics of the Yukawa Anomalous Dimension

Proves unconditionally under standard Lean axioms that the rescaled Yukawa anomalous dimension
`yukawaReal` ($m = 1, a_1 = 1$, OEIS A000699) belongs to Borinsky's space
$\mathbb{R}^2_{1/2}\llbracket x \rrbracket$ (`PowerSeries.IsFactoriallyDivergent 2 (1 / 2)`),
computes its exact Stokes constant $\frac{1}{e\sqrt{2\pi}} \ne 0$ and subleading asymptotic
derivation coefficient $-\frac{5}{2} \frac{1}{e\sqrt{2\pi}}$, derives the leading and
$-\frac{5/4}{n - 1/2}$ subleading asymptotic formula, and establishes non-degeneracy sharpness
witnesses at $(3, 0)$ and $(2, 3/2)$.

## Main declarations

- `Papers.arxiv_2408_15883.isFactoriallyDivergent_yukawaReal`: unconditional membership
  $\gamma_{\mathrm{Yukawa}} \in \mathbb{R}^2_{1/2}\llbracket x \rrbracket$.
- `Papers.arxiv_2408_15883.constantCoeff_asymptoticDeriv_yukawaReal`,
  `Papers.arxiv_2408_15883.constantCoeff_asymptoticDeriv_yukawaReal_ne_zero`: exact Stokes
  constant $[x^0] \mathcal{A}^2_{1/2} \gamma_{\mathrm{Yukawa}} = (e\sqrt{2\pi})^{-1} \ne 0$.
- `Papers.arxiv_2408_15883.coeff_one_asymptoticDeriv_yukawaReal`: subleading asymptotic
  derivation coefficient $[x^1] \mathcal{A}^2_{1/2} \gamma_{\mathrm{Yukawa}} =
  -\frac{5}{2} (e\sqrt{2\pi})^{-1}$.
- `Papers.arxiv_2408_15883.yukawaReal_subleading_asymptotics`,
  `Papers.arxiv_2408_15883.yukawaReal_poincare_expansion`: explicit $-\frac{5/4}{n - 1/2}$
  asymptotic formula and all-orders reciprocal-$n$ Poincaré expansion.
- `Papers.arxiv_2408_15883.isFactoriallyDivergent_three_zero_yukawaReal`,
  `Papers.arxiv_2408_15883.isFactoriallyDivergent_two_three_halves_yukawaReal`: sharpness
  witnesses for non-vanishing constant-term hypotheses on $\mathcal{A}^\alpha_\beta$.

## Source correspondence

- `resurgent_tubings.tex` (`arXiv:2408.15883v3`):
  - Example 3.9 (`\label{eg de}`, lines 431–469):
    `yukawaReal_subleading_asymptotics`, `yukawaReal_poincare_expansion`.
  - Section 4.1 (`\label{ring}`, lines 706, 810–820): `isFactoriallyDivergent_yukawaReal`,
    `constantCoeff_asymptoticDeriv_yukawaReal`, `coeff_one_asymptoticDeriv_yukawaReal`.

## Formalization Notes

- Section 4.1, `\label{thm fixed alpha beta}` and `\label{cor:asymp}`: documented in `README.md`
  (`## Formalization Notes`); `isFactoriallyDivergent_three_zero_yukawaReal` and
  `isFactoriallyDivergent_two_three_halves_yukawaReal` show on `yukawaReal` why non-vanishing
  asymptotic derivation hypotheses are needed to pin $(\alpha, \beta) = (2, 1/2)$.
-/

public section

namespace Papers.arxiv_2408_15883

open Filter Finset PowerSeries
open scoped Topology BigOperators Nat

section FactorialRapidPeeling

private theorem coeff_mul_eq_sum_range (n : ℕ) (f g : PowerSeries ℝ) :
    coeff n (f * g) = ∑ i ∈ range (n + 1), coeff i f * coeff (n - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ coeff i f * coeff j g]

private noncomputable abbrev yukawaPhi (k n : ℕ) : ℝ :=
  Asymptotics.factorialScale 2 (1 / 2) ((n : ℝ) - (k : ℝ))

private def IsFactRapid (w : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ B ≥ 1, ∀ j : ℕ, |w j| ≤ C * (B ^ j / (j.factorial : ℝ))

private noncomputable def convScaleSum (m : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n - m), w j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n

private def shiftSeq (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => w j

private noncomputable def peelSeq (m : ℕ) (w : ℕ → ℝ) (u : ℕ) : ℝ :=
  2 * ((m + u : ℕ) : ℝ) * ∑' d : ℕ, w (d + (u + 1))

private lemma tsum_pow_div_factorial_eq_exp (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma isFactRapid_altInvFact :
    IsFactRapid (fun j ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ)) :=
  ⟨1, zero_lt_one, 1, le_rfl, fun j ↦ by
    rw [abs_div, abs_pow, abs_neg, abs_one, abs_of_pos (Nat.cast_pos.mpr j.factorial_pos),
      one_mul]⟩

private lemma IsFactRapid.summable {w : ℕ → ℝ} (hw : IsFactRapid w) : Summable w := by
  obtain ⟨C, _, B, _, hb⟩ := hw
  exact Summable.of_norm_bounded ((Real.summable_pow_div_factorial B).mul_left C) fun j ↦ by
    simpa only [Real.norm_eq_abs] using hb j

private lemma IsFactRapid.tail_abs_le {w : ℕ → ℝ} {C B : ℝ}
    (hC : 0 < C) (hB : 1 ≤ B) (hb : ∀ j, |w j| ≤ C * (B ^ j / (j.factorial : ℝ))) (k : ℕ) :
    |∑' d : ℕ, w (d + k)| ≤ C * Real.exp B * (B ^ k / (k.factorial : ℝ)) := by
  have hB0 : 0 ≤ B := by linarith
  have hdom : ∀ d : ℕ, ‖w (d + k)‖ ≤
      (C * (B ^ k / (k.factorial : ℝ))) * (B ^ d / (d.factorial : ℝ)) := fun d ↦ by
    rw [Real.norm_eq_abs]
    have hfac : (k.factorial : ℝ) * (d.factorial : ℝ) ≤ ((d + k).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (by rw [add_comm d k]; exact Nat.factorial_mul_factorial_dvd_factorial_add k d)
    have hpos : 0 < (k.factorial : ℝ) * (d.factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr k.factorial_pos) (Nat.cast_pos.mpr d.factorial_pos)
    calc |w (d + k)| ≤ C * (B ^ (d + k) / ((d + k).factorial : ℝ)) := hb (d + k)
      _ ≤ C * (B ^ (d + k) / ((k.factorial : ℝ) * (d.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hpos hfac) hC.le
      _ = (C * (B ^ k / (k.factorial : ℝ))) * (B ^ d / (d.factorial : ℝ)) := by
          rw [pow_add]; ring
  have hsum_dom : Summable (fun d : ℕ ↦
      (C * (B ^ k / (k.factorial : ℝ))) * (B ^ d / (d.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial B).mul_left _
  have hsum_norm : Summable (fun d : ℕ ↦ ‖w (d + k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hsum_dom
  calc |∑' d : ℕ, w (d + k)| = ‖∑' d : ℕ, w (d + k)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' d : ℕ, ‖w (d + k)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' d : ℕ, (C * (B ^ k / (k.factorial : ℝ))) * (B ^ d / (d.factorial : ℝ)) :=
        hsum_norm.tsum_le_tsum hdom hsum_dom
    _ = C * Real.exp B * (B ^ k / (k.factorial : ℝ)) := by
        rw [tsum_mul_left, tsum_pow_div_factorial_eq_exp]; ring

private lemma IsFactRapid.shift {w : ℕ → ℝ} (hw : IsFactRapid w) :
    IsFactRapid (shiftSeq w) := by
  obtain ⟨C, hC, B, hB, hb⟩ := hw
  refine ⟨C, hC, 2 * B, by linarith, fun j ↦ ?_⟩
  rcases j with _ | j
  · simp [shiftSeq, hC.le]
  · dsimp [shiftSeq]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hB0 : 0 ≤ B := by linarith
    have hpowB : B ^ j ≤ B ^ (j + 1) := pow_le_pow_right₀ hB (Nat.le_succ j)
    calc |w j| ≤ C * (B ^ j / (j.factorial : ℝ)) := hb j
      _ = C * (((j + 1 : ℕ) : ℝ) * B ^ j / ((j + 1).factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          field_simp [(Nat.cast_pos.mpr (Nat.succ_pos j)).ne',
            (Nat.cast_pos.mpr j.factorial_pos).ne']
      _ ≤ C * (((2 : ℝ) ^ (j + 1) * B ^ (j + 1)) / ((j + 1).factorial : ℝ)) := by gcongr
      _ = C * ((2 * B) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by rw [mul_pow]

private lemma IsFactRapid.iterate_shift {w : ℕ → ℝ} (hw : IsFactRapid w) (s : ℕ) :
    IsFactRapid (shiftSeq^[s] w) := by
  induction s with
  | zero => exact hw
  | succ s ih => rw [Function.iterate_succ_apply']; exact ih.shift

private lemma IsFactRapid.peel {w : ℕ → ℝ} (hw : IsFactRapid w) (m : ℕ) :
    IsFactRapid (peelSeq m w) := by
  obtain ⟨C, hC, B, hB, hb⟩ := hw
  refine ⟨2 * ((m + 1 : ℕ) : ℝ) * C * B * Real.exp B, by positivity, 2 * B, by linarith,
    fun u ↦ ?_⟩
  dsimp [peelSeq]
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have ht := IsFactRapid.tail_abs_le hC hB hb (u + 1)
  have hmu : 2 * ((m + u : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ u := by
    have h2u : (u : ℝ) + 1 ≤ (2 : ℝ) ^ u := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := u)) : u + 1 ≤ 2 ^ u)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ u :=
      one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast; nlinarith
  have hfac : (u.factorial : ℝ) ≤ ((u + 1).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ u))
  have hB0 : 0 ≤ B := by linarith
  have hdiv : B ^ (u + 1) / ((u + 1).factorial : ℝ) ≤ B * (B ^ u / (u.factorial : ℝ)) := by
    rw [pow_succ', mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr u.factorial_pos) hfac) hB0
  calc 2 * ((m + u : ℕ) : ℝ) * |∑' d : ℕ, w (d + (u + 1))|
      ≤ (2 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ u) *
          (C * Real.exp B * (B * (B ^ u / (u.factorial : ℝ)))) :=
        mul_le_mul hmu (ht.trans (mul_le_mul_of_nonneg_left hdiv (by positivity)))
          (abs_nonneg _) (by positivity)
    _ = (2 * ((m + 1 : ℕ) : ℝ) * C * B * Real.exp B) * ((2 * B) ^ u / (u.factorial : ℝ)) := by
        rw [mul_pow]; ring

private lemma pow_mul_convScaleSum_eq {s m n : ℕ} (hsm : s ≤ m) (hn : m ≤ n) (w : ℕ → ℝ) :
    (2 * (n : ℝ) - 1) ^ s * convScaleSum m w n = convScaleSum (m - s) (shiftSeq^[s] w) n := by
  induction s generalizing m w with
  | zero => simp
  | succ s ih =>
    have hone : (2 * (n : ℝ) - 1) * convScaleSum m w n = convScaleSum (m - 1) (shiftSeq w) n := by
      dsimp [convScaleSum]
      rw [show n - (m - 1) = (n - m) + 1 by omega, sum_range_succ', shiftSeq, zero_mul, zero_mul,
        add_zero, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp [shiftSeq]; rw [show m - 1 + (j + 1) = m + j by omega, pow_succ]; ring
    calc (2 * (n : ℝ) - 1) ^ (s + 1) * convScaleSum m w n
        = (2 * (n : ℝ) - 1) ^ s * ((2 * (n : ℝ) - 1) * convScaleSum m w n) := by
          rw [pow_succ]; ring
      _ = convScaleSum (m - 1 - s) (shiftSeq^[s] (shiftSeq w)) n := by
          rw [hone]; exact ih (by omega) (by omega) (shiftSeq w)
      _ = convScaleSum (m - (s + 1)) (shiftSeq^[s + 1] w) n := by
          rw [Nat.sub_sub, add_comm 1 s, Function.iterate_succ_apply]

private lemma pow_mul_yukawaPhi_eq {m j n : ℕ} (hn : m + j < n) :
    (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n =
      yukawaPhi m n + ∑ u ∈ range j,
        (2 * ((m + u : ℕ) : ℝ)) * ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < (n : ℝ) - ((m + j + 1 : ℕ) : ℝ) + 1 / 2 := by
      have : ((m + j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m + j + 1 ≤ n)
      linarith
    have hstep : yukawaPhi (m + j) n =
        (2 * (n : ℝ) - 1 - 2 * ((m + j : ℕ) : ℝ)) * yukawaPhi (m + j + 1) n := by
      dsimp [yukawaPhi]
      rw [show (n : ℝ) - ((m + j : ℕ) : ℝ) = ((n : ℝ) - ((m + j + 1 : ℕ) : ℝ)) + 1 by
        push_cast; ring, Asymptotics.factorialScale_add_one (by norm_num) hpos]
      congr 1; push_cast; ring
    have hone : (2 * (n : ℝ) - 1) * yukawaPhi (m + (j + 1)) n =
        yukawaPhi (m + j) n + (2 * ((m + j : ℕ) : ℝ)) * yukawaPhi (m + 1 + j) n := by
      rw [show m + (j + 1) = m + j + 1 by omega, show m + 1 + j = m + j + 1 by omega, hstep]; ring
    calc (2 * (n : ℝ) - 1) ^ (j + 1) * yukawaPhi (m + (j + 1)) n
        = (2 * (n : ℝ) - 1) ^ j * ((2 * (n : ℝ) - 1) * yukawaPhi (m + (j + 1)) n) := by
          rw [pow_succ]; ring
      _ = (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n +
            (2 * ((m + j : ℕ) : ℝ)) * ((2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + 1 + j) n) := by
          rw [hone]; ring
      _ = yukawaPhi m n + ∑ u ∈ range (j + 1),
            (2 * ((m + u : ℕ) : ℝ)) * ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n) := by
          rw [ih (by omega), sum_range_succ, add_assoc]

private lemma IsFactRapid.convScaleSum_isBigO {w : ℕ → ℝ} (hw : IsFactRapid w) (m : ℕ) :
    convScaleSum m w =O[atTop] (yukawaPhi m) := by
  obtain ⟨C, hC, B, hB, hb⟩ := hw
  have hB0 : 0 ≤ B := by linarith
  rw [Asymptotics.isBigO_iff]; refine ⟨C * (Real.exp (4 * B) + 2), ?_⟩
  filter_upwards [eventually_ge_atTop (4 * m + 12),
    pow_div_half_factorial_eventually_le_one (Real.exp B) (Real.exp_pos B)] with n hn hexp_le
  have hphi_pos : 0 < yukawaPhi m n := Asymptotics.factorialScale_pos (by norm_num) (by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : m < n)
    linarith)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hphi_pos.le]
  let M : ℕ := n - m
  have hsub : range M ⊆ range (M + 1) :=
    fun _ hx ↦ mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hx))
  have h1 : |convScaleSum m w n| ≤
      C * (2 : ℝ) ^ ((M : ℝ) + 1 / 2) * ∑ j ∈ range (M + 1),
        ((B * (n : ℝ)) ^ j / (j.factorial : ℝ)) * Real.Gamma (((M - j : ℕ) : ℝ) + 1 / 2) := by
    dsimp [convScaleSum]
    calc |∑ j ∈ range M, w j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n|
        ≤ ∑ j ∈ range M, |w j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range M, C * (2 : ℝ) ^ ((M : ℝ) + 1 / 2) *
            (((B * (n : ℝ)) ^ j / (j.factorial : ℝ)) *
              Real.Gamma (((M - j : ℕ) : ℝ) + 1 / 2)) := by
          refine sum_le_sum fun j hj ↦ ?_
          have hjM : j < M := mem_range.mp hj
          have hphi_j : 0 < yukawaPhi (m + j) n := Asymptotics.factorialScale_pos (by norm_num) (by
            have : ((m + j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by dsimp [M] at hjM; omega)
            linarith)
          have h2n1_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            linarith
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg h2n1_nn, abs_of_pos hphi_j]
          have hy_le : (2 * (n : ℝ) - 1) ^ j ≤ (2 * (n : ℝ)) ^ j :=
            pow_le_pow_left₀ h2n1_nn (by linarith) j
          have hscale_eq : yukawaPhi (m + j) n =
              (2 : ℝ) ^ (((M : ℝ) + 1 / 2) - (j : ℝ)) *
                Real.Gamma (((M - j : ℕ) : ℝ) + 1 / 2) := by
            dsimp [yukawaPhi]
            rw [Asymptotics.factorialScale_apply]
            have hMj : (n : ℝ) - ((m + j : ℕ) : ℝ) = ((M - j : ℕ) : ℝ) := by
              dsimp [M]; rw [Nat.cast_sub hjM.le, Nat.cast_sub (by omega)]; push_cast; ring
            rw [hMj]; congr 2; rw [Nat.cast_sub hjM.le]; ring
          have hpow2 : (2 : ℝ) ^ j * (2 : ℝ) ^ (((M : ℝ) + 1 / 2) - (j : ℝ)) =
              (2 : ℝ) ^ ((M : ℝ) + 1 / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; ring
          calc |w j| * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n
              ≤ (C * (B ^ j / (j.factorial : ℝ))) * (2 * (n : ℝ)) ^ j * yukawaPhi (m + j) n :=
                mul_le_mul_of_nonneg_right (mul_le_mul (hb j) hy_le (by positivity) (by positivity))
                  hphi_j.le
            _ = C * (2 : ℝ) ^ ((M : ℝ) + 1 / 2) *
                  (((B * (n : ℝ)) ^ j / (j.factorial : ℝ)) *
                    Real.Gamma (((M - j : ℕ) : ℝ) + 1 / 2)) := by
                rw [hscale_eq, mul_pow, mul_pow, ← hpow2]; ring
      _ ≤ C * (2 : ℝ) ^ ((M : ℝ) + 1 / 2) * ∑ j ∈ range (M + 1),
            ((B * (n : ℝ)) ^ j / (j.factorial : ℝ)) *
              Real.Gamma (((M - j : ℕ) : ℝ) + 1 / 2) := by
          rw [mul_sum]; exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have h2 := sum_pow_div_factorial_mul_gamma_le (by norm_num : (0 : ℝ) < 1 / 2) hB0 m n M hn le_rfl
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [M]; omega : n ≤ 4 * M) h] at h2
  have hexp2 : (Real.exp B) ^ n / ((1 / 2 : ℝ) * ((n / 2).factorial : ℝ)) *
      Real.Gamma (((n - m : ℕ) : ℝ) + 1 / 2) ≤ 2 * Real.Gamma ((M : ℝ) + 1 / 2) := by
    have hle : (Real.exp B) ^ n / ((1 / 2 : ℝ) * ((n / 2).factorial : ℝ)) ≤ 2 := by
      calc (Real.exp B) ^ n / ((1 / 2 : ℝ) * ((n / 2).factorial : ℝ))
          = 2 * ((Real.exp B) ^ n / ((n / 2).factorial : ℝ)) := by ring
        _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hexp_le zero_le_two
        _ = 2 := mul_one 2
    exact mul_le_mul_of_nonneg_right hle (Real.Gamma_pos_of_pos (by positivity)).le
  have hphi_eq : (2 : ℝ) ^ ((M : ℝ) + 1 / 2) * Real.Gamma ((M : ℝ) + 1 / 2) = yukawaPhi m n := by
    dsimp [yukawaPhi, M]; rw [Asymptotics.factorialScale_apply, Nat.cast_sub (by omega : m ≤ n)]
  calc |convScaleSum m w n|
      ≤ C * (2 : ℝ) ^ ((M : ℝ) + 1 / 2) *
          (Real.exp (4 * B) * Real.Gamma ((M : ℝ) + 1 / 2) +
            2 * Real.Gamma ((M : ℝ) + 1 / 2)) := h1.trans (mul_le_mul_of_nonneg_left (h2.trans
          (add_le_add_right hexp2 (Real.exp (4 * B) * Real.Gamma ((M : ℝ) + 1 / 2))))
          (by positivity))
    _ = C * (Real.exp (4 * B) + 2) * yukawaPhi m n := by rw [← hphi_eq]; ring

private lemma gamma_sub_half_le_factorial {q : ℕ} (hq : 2 ≤ q) :
    Real.Gamma ((q : ℝ) - 1 / 2) ≤ (q.factorial : ℝ) := by
  rcases eq_or_lt_of_le hq with rfl | hgt
  · have h32 : ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 := by norm_num
    rw [h32]
    have hlog := Asymptotics.gamma_mul_gamma_le_of_le (a := 1) (b := 2) (x := 3 / 2)
      zero_lt_one (by norm_num) (by norm_num)
    rw [show (1 : ℝ) + 2 - 3 / 2 = 3 / 2 by norm_num, Real.Gamma_one,
      show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial_one, Nat.cast_one, mul_one] at hlog
    have hpos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    nlinarith [show (2 : ℕ).factorial = 2 from rfl]
  · have hge2 : 2 ≤ (q : ℝ) - 1 / 2 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hgt
      linarith
    calc Real.Gamma ((q : ℝ) - 1 / 2) ≤ Real.Gamma (((q : ℕ) : ℝ) + 1) :=
          Asymptotics.gamma_mono_of_two_le hge2 (by linarith)
      _ = (q.factorial : ℝ) := by rw [Real.Gamma_nat_eq_factorial]

private lemma IsFactRapid.convScaleSum_step {w : ℕ → ℝ} (hw : IsFactRapid w) (m R : ℕ) :
    (fun n : ℕ ↦ convScaleSum m w n -
        ((∑' j : ℕ, w j) * yukawaPhi m n + convScaleSum (m + 1) (peelSeq m w) n)) =O[atTop]
      (yukawaPhi R) := by
  obtain ⟨C, hC, B, hB, hb⟩ := hw
  have hB0 : 0 ≤ B := by linarith
  have hsum : Summable w := IsFactRapid.summable ⟨C, hC, B, hB, hb⟩
  let G : ℝ := 8 * B * Real.exp 2
  suffices hgeom : (fun n : ℕ ↦ convScaleSum m w n -
        ((∑' j : ℕ, w j) * yukawaPhi m n + convScaleSum (m + 1) (peelSeq m w) n)) =O[atTop]
      (fun n : ℕ ↦ G ^ n) from
    hgeom.trans ((Asymptotics.geom_isLittleO_factorialScale (by norm_num : (0 : ℝ) < 2)
      (by positivity : 0 < G) (1 / 2 - (R : ℝ))).isBigO.congr_right
        fun n ↦ Asymptotics.factorialScale_sub_nat_eq 2 (1 / 2) n R)
  rw [Asymptotics.isBigO_iff]; refine ⟨4 * C * Real.exp B, ?_⟩
  filter_upwards [eventually_ge_atTop (m + 3)] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  let M : ℕ := n - m
  have hM3 : 3 ≤ M := by dsimp [M]; omega
  have hexpand : convScaleSum m w n =
      (∑ j ∈ range M, w j) * yukawaPhi m n +
        ∑ u ∈ range (M - 1), (2 * ((m + u : ℕ) : ℝ) * ∑ j ∈ Ico (u + 1) M, w j) *
          ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n) := by
    dsimp [convScaleSum, M]
    have hterm : ∀ j ∈ range (n - m), w j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n =
        w j * yukawaPhi m n + ∑ u ∈ range j, w j * ((2 * ((m + u : ℕ) : ℝ)) *
          ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n)) := fun j hj ↦ by
      rw [mul_assoc, pow_mul_yukawaPhi_eq (by have := mem_range.mp hj; omega), mul_add, mul_sum]
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_mul]; congr 1
    have hswap : (∑ j ∈ range (n - m), ∑ u ∈ range j,
          w j * ((2 * ((m + u : ℕ) : ℝ)) * ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n))) =
        ∑ j ∈ range (n - m), ∑ u ∈ range (n - m - 1),
          if u < j then w j * ((2 * ((m + u : ℕ) : ℝ)) *
            ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n)) else 0 := by
      refine sum_congr rfl fun j hj ↦ ?_
      have := mem_range.mp hj
      rw [← sum_filter]; congr 1; ext u; simp only [mem_range, mem_filter]; omega
    rw [hswap, sum_comm]; refine sum_congr rfl fun u hu ↦ ?_
    have := mem_range.mp hu
    have hfil : (range (n - m)).filter (fun j ↦ u < j) = Ico (u + 1) (n - m) := by
      ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [← sum_filter, hfil, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  have hdiff_eq : convScaleSum m w n -
        ((∑' j : ℕ, w j) * yukawaPhi m n + convScaleSum (m + 1) (peelSeq m w) n) =
      -(∑' d : ℕ, w (d + M)) * yukawaPhi m n -
        ∑ u ∈ range (M - 1), (2 * ((m + u : ℕ) : ℝ) * (∑' d : ℕ, w (d + M))) *
          ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n) := by
    have ht1 : (∑ j ∈ range M, w j) - (∑' j : ℕ, w j) = -(∑' d : ℕ, w (d + M)) := by
      have := hsum.sum_add_tsum_nat_add M; linarith
    have ht2 : ∀ u ∈ range (M - 1),
        (∑ j ∈ Ico (u + 1) M, w j) - (∑' d : ℕ, w (d + (u + 1))) =
          -(∑' d : ℕ, w (d + M)) := fun u hu ↦ by
      have huM : u + 1 ≤ M := by have := mem_range.mp hu; omega
      have hg := (hsum.comp_injective (add_left_injective (u + 1))).sum_add_tsum_nat_add
        (M - (u + 1))
      simp only [Function.comp_apply] at hg
      have hIco : ∑ v ∈ range (M - (u + 1)), w (v + (u + 1)) = ∑ j ∈ Ico (u + 1) M, w j :=
        sum_bij (fun v _ ↦ v + (u + 1))
          (fun v hv ↦ mem_Ico.mpr ⟨by omega, by have := mem_range.mp hv; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - (u + 1), mem_range.mpr (by have := mem_Ico.mp hj; omega),
            by have := mem_Ico.mp hj; omega⟩) (fun _ _ ↦ rfl)
      have hts : (∑' i : ℕ, w (i + (M - (u + 1)) + (u + 1))) = ∑' d : ℕ, w (d + M) :=
        tsum_congr fun i ↦ congrArg w (by omega)
      rw [hIco, hts] at hg; linarith
    rw [hexpand]; dsimp [convScaleSum, peelSeq]; rw [show n - (m + 1) = M - 1 by dsimp [M]; omega]
    have hsub1 : (∑ j ∈ range M, w j) * yukawaPhi m n - (∑' j : ℕ, w j) * yukawaPhi m n =
        -(∑' d : ℕ, w (d + M)) * yukawaPhi m n := by rw [← sub_mul, ht1]
    have hsub2 : (∑ u ∈ range (M - 1), (2 * ((m + u : ℕ) : ℝ) * ∑ j ∈ Ico (u + 1) M, w j) *
          ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n)) -
        (∑ u ∈ range (M - 1), (2 * ((m + u : ℕ) : ℝ) * ∑' d : ℕ, w (d + (u + 1))) *
          (2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n) =
        -∑ u ∈ range (M - 1), (2 * ((m + u : ℕ) : ℝ) * (∑' d : ℕ, w (d + M))) *
          ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n) := by
      rw [← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun u hu ↦ ?_
      calc (2 * ((m + u : ℕ) : ℝ) * ∑ j ∈ Ico (u + 1) M, w j) *
              ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n) -
            (2 * ((m + u : ℕ) : ℝ) * ∑' d : ℕ, w (d + (u + 1))) *
              (2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n
          = 2 * ((m + u : ℕ) : ℝ) * ((∑ j ∈ Ico (u + 1) M, w j) -
              ∑' d : ℕ, w (d + (u + 1))) * ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n) := by
            ring
        _ = -((2 * ((m + u : ℕ) : ℝ) * ∑' d : ℕ, w (d + M)) *
              ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n)) := by rw [ht2 u hu]; ring
    linarith
  rw [hdiff_eq]
  have htailM := IsFactRapid.tail_abs_le hC hB hb M
  have herr1 : |-(∑' d : ℕ, w (d + M)) * yukawaPhi m n| ≤ 2 * C * Real.exp B * G ^ n := by
    have hphi_pos : 0 < yukawaPhi m n := Asymptotics.factorialScale_pos (by norm_num) (by
      have : (m : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : m < n)
      linarith)
    rw [abs_mul, abs_neg, abs_of_pos hphi_pos]
    have hg_le : yukawaPhi m n ≤ 2 * (2 : ℝ) ^ M * (M.factorial : ℝ) := by
      dsimp [yukawaPhi]
      rw [Asymptotics.factorialScale_apply,
        show (n : ℝ) - (m : ℝ) = (M : ℝ) by dsimp [M]; rw [Nat.cast_sub (by omega)],
        Real.rpow_add two_pos, Real.rpow_natCast]
      have hsqrt2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
      have hgM : Real.Gamma ((M : ℝ) + 1 / 2) ≤ (M.factorial : ℝ) := by
        have hM3r : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
        calc Real.Gamma ((M : ℝ) + 1 / 2) ≤ Real.Gamma ((M : ℝ) + 1) :=
              Asymptotics.gamma_mono_of_two_le (by linarith) (by linarith)
          _ = (M.factorial : ℝ) := Real.Gamma_nat_eq_factorial M
      calc (2 : ℝ) ^ M * (2 : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma ((M : ℝ) + 1 / 2)
          ≤ (2 : ℝ) ^ M * 2 * (M.factorial : ℝ) := by gcongr
        _ = 2 * (2 : ℝ) ^ M * (M.factorial : ℝ) := by ring
    have h2BG : (2 * B) ^ M ≤ G ^ n :=
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le n m)).trans (pow_le_pow_left₀ (by positivity)
        (by dsimp [G]; nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)]) n)
    calc |∑' d : ℕ, w (d + M)| * yukawaPhi m n
        ≤ (C * Real.exp B * (B ^ M / (M.factorial : ℝ))) *
            (2 * (2 : ℝ) ^ M * (M.factorial : ℝ)) :=
          mul_le_mul htailM hg_le hphi_pos.le (by positivity)
      _ = 2 * C * Real.exp B * (2 * B) ^ M := by
          rw [mul_pow]; field_simp [(Nat.cast_pos.mpr M.factorial_pos).ne']
      _ ≤ 2 * C * Real.exp B * G ^ n := by gcongr
  have herr2 : |∑ u ∈ range (M - 1), (2 * ((m + u : ℕ) : ℝ) * (∑' d : ℕ, w (d + M))) *
        ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n)| ≤ 2 * C * Real.exp B * G ^ n := by
    calc |∑ u ∈ range (M - 1), (2 * ((m + u : ℕ) : ℝ) * (∑' d : ℕ, w (d + M))) *
            ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n)|
        ≤ ∑ u ∈ range (M - 1), |(2 * ((m + u : ℕ) : ℝ) * (∑' d : ℕ, w (d + M))) *
            ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ range (M - 1),
            (2 * C * Real.exp B * (8 * B) ^ n) * ((2 * (n : ℝ)) ^ u / (u.factorial : ℝ)) := by
          refine sum_le_sum fun u hu ↦ ?_
          have huM : u < M - 1 := mem_range.mp hu
          let q : ℕ := M - u
          have hq2 : 2 ≤ q := by dsimp [q]; omega
          have hphi_u : 0 < yukawaPhi (m + 1 + u) n :=
            Asymptotics.factorialScale_pos (by norm_num) (by
              have : ((m + 1 + u : ℕ) : ℝ) < (n : ℝ) := by
                exact_mod_cast (by dsimp [M] at huM; omega)
              linarith)
          have h2n1_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            linarith
          rw [abs_mul, abs_mul (2 * ((m + u : ℕ) : ℝ)), abs_mul ((2 * (n : ℝ) - 1) ^ u), abs_pow,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((m + u : ℕ) : ℝ)),
            abs_of_nonneg h2n1_nn, abs_of_pos hphi_u]
          have hfac : (u.factorial : ℝ) * (q.factorial : ℝ) ≤ (M.factorial : ℝ) := by
            exact_mod_cast Nat.le_of_dvd M.factorial_pos
              (by rw [← show u + q = M by dsimp [q]; omega]
                  exact Nat.factorial_mul_factorial_dvd_factorial_add u q)
          have hphi_le : yukawaPhi (m + 1 + u) n ≤ (2 : ℝ) ^ q * (q.factorial : ℝ) := by
            dsimp [yukawaPhi]
            rw [Asymptotics.factorialScale_apply]
            have harg : (n : ℝ) - ((m + 1 + u : ℕ) : ℝ) + 1 / 2 = (q : ℝ) - 1 / 2 := by
              dsimp [q, M]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
            rw [harg]
            have h2q : (2 : ℝ) ^ ((q : ℝ) - 1 / 2) ≤ (2 : ℝ) ^ q := by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
            exact mul_le_mul h2q (gamma_sub_half_le_factorial hq2)
              (Real.Gamma_pos_of_pos (by linarith)).le (by positivity)
          have hmu_le : 2 * ((m + u : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
            have : ((m + u : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
              exact_mod_cast (by dsimp [M] at huM; omega : m + u ≤ n).trans
                (Nat.le_of_lt Nat.lt_two_pow_self)
            linarith
          have hy_le : (2 * (n : ℝ) - 1) ^ u ≤ (2 * (n : ℝ)) ^ u :=
            pow_le_pow_left₀ h2n1_nn (by linarith) u
          have hBM_le : B ^ M * (2 : ℝ) ^ q * (2 : ℝ) ^ n ≤ (8 * B) ^ n := by
            have hB_n : B ^ M ≤ B ^ n := pow_le_pow_right₀ hB (Nat.sub_le n m)
            have h2_n : (2 : ℝ) ^ q ≤ (4 : ℝ) ^ n :=
              (pow_le_pow_right₀ one_le_two (by dsimp [q, M]; omega)).trans
                (pow_le_pow_left₀ zero_le_two (by norm_num) n)
            calc B ^ M * (2 : ℝ) ^ q * (2 : ℝ) ^ n
                ≤ B ^ n * (4 : ℝ) ^ n * (2 : ℝ) ^ n := by gcongr
              _ = (8 * B) ^ n := by rw [← mul_pow, ← mul_pow]; ring
          have ht_div : |∑' d : ℕ, w (d + M)| ≤
              C * Real.exp B * (B ^ M / ((u.factorial : ℝ) * (q.factorial : ℝ))) :=
            htailM.trans (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (mul_pos (Nat.cast_pos.mpr u.factorial_pos)
                (Nat.cast_pos.mpr q.factorial_pos)) hfac) (by positivity))
          calc 2 * ((m + u : ℕ) : ℝ) * |∑' d : ℕ, w (d + M)| *
                  ((2 * (n : ℝ) - 1) ^ u * yukawaPhi (m + 1 + u) n)
              ≤ (2 * (2 : ℝ) ^ n *
                  (C * Real.exp B * (B ^ M / ((u.factorial : ℝ) * (q.factorial : ℝ))))) *
                  ((2 * (n : ℝ)) ^ u * ((2 : ℝ) ^ q * (q.factorial : ℝ))) :=
                mul_le_mul (mul_le_mul hmu_le ht_div (abs_nonneg _) (by positivity))
                  (mul_le_mul hy_le hphi_le hphi_u.le (by positivity))
                  (by positivity) (by positivity)
            _ = (2 * C * Real.exp B * (B ^ M * (2 : ℝ) ^ q * (2 : ℝ) ^ n)) *
                  ((2 * (n : ℝ)) ^ u / (u.factorial : ℝ)) := by
                field_simp [(Nat.cast_pos.mpr u.factorial_pos).ne',
                  (Nat.cast_pos.mpr q.factorial_pos).ne']
            _ ≤ (2 * C * Real.exp B * (8 * B) ^ n) * ((2 * (n : ℝ)) ^ u / (u.factorial : ℝ)) := by
                gcongr
      _ ≤ (2 * C * Real.exp B * (8 * B) ^ n) * Real.exp (2 * (n : ℝ)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
      _ = 2 * C * Real.exp B * G ^ n := by
          dsimp [G]; rw [mul_comm (2 : ℝ) (n : ℝ), Real.exp_nat_mul, mul_pow]; ring
  exact (abs_sub _ _).trans (by linarith)

private lemma IsFactRapid.exists_poincare (R : ℕ) :
    ∀ (m : ℕ) {w : ℕ → ℝ}, IsFactRapid w →
      ∃ c : ℕ → ℝ, (∀ k < m, c k = 0) ∧ c m = (∑' j : ℕ, w j) ∧
        Asymptotics.HasPoincareExpansion atTop yukawaPhi (convScaleSum m w) c R := by
  intro m₀ w₀ hw₀
  suffices hind : ∀ (d m : ℕ) {w : ℕ → ℝ}, R - m ≤ d → IsFactRapid w →
      ∃ c : ℕ → ℝ, (∀ k < m, c k = 0) ∧ c m = (∑' j : ℕ, w j) ∧
        Asymptotics.HasPoincareExpansion atTop yukawaPhi (convScaleSum m w) c R from
    hind (R - m₀) m₀ le_rfl hw₀
  intro d; induction d with
  | zero =>
    intro m w hd hw
    have hRm : R ≤ m := by omega
    refine ⟨fun k ↦ if k = m then ∑' j : ℕ, w j else 0, fun k hk ↦ by simp [hk.ne], by simp, ?_⟩
    rw [Asymptotics.hasPoincareExpansion_iff]
    have hsum0 : ∀ n : ℕ, ∑ k ∈ range R,
        yukawaPhi k n • (if k = m then ∑' j : ℕ, w j else 0) = 0 := fun n ↦
      sum_eq_zero fun k hk ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by have := mem_range.mp hk; omega), smul_zero]
    exact (hw.convScaleSum_isBigO m |>.trans
      ((Asymptotics.isAsymptoticScale_factorialScale (by norm_num) (1 / 2)).isBigO_of_le
        hRm)).congr_left fun n ↦ by rw [hsum0 n, sub_zero]
  | succ d ih =>
    intro m w hd hw
    by_cases hRm : R ≤ m
    · exact ih m (by omega) hw
    · obtain ⟨c', hc'_lt, _, hc'_exp⟩ := ih (m + 1) (by omega) (hw.peel m)
      let c : ℕ → ℝ := fun k ↦ if k = m then ∑' j : ℕ, w j else c' k
      refine ⟨c, fun k hk ↦ by simp [c, hk.ne, hc'_lt k (by omega)], by simp [c], ?_⟩
      rw [Asymptotics.hasPoincareExpansion_iff]
      refine ((hw.convScaleSum_step m R).add
        (Asymptotics.hasPoincareExpansion_iff.mp hc'_exp)).congr_left fun n ↦ ?_
      have hmem : m ∈ range R := mem_range.mpr (not_le.mp hRm)
      have hsum_eq : ∑ k ∈ range R, yukawaPhi k n • c k =
          (∑' j : ℕ, w j) * yukawaPhi m n + ∑ k ∈ range R, yukawaPhi k n • c' k := by
        rw [← add_sum_erase _ _ hmem, ← add_sum_erase (range R) (fun k ↦ yukawaPhi k n • c' k) hmem]
        simp only [c, ↓reduceIte, hc'_lt m (Nat.lt_succ_self m), smul_eq_mul,
          mul_comm (yukawaPhi m n)]
        have her : ∑ k ∈ (range R).erase m,
            yukawaPhi k n * (if k = m then ∑' j : ℕ, w j else c' k) =
            ∑ k ∈ (range R).erase m, yukawaPhi k n * c' k :=
          sum_congr rfl fun k hk ↦ by simp [(mem_erase.mp hk).1]
        rw [her]; ring
      rw [hsum_eq]; ring

private lemma hasPoincareExpansion_finset_sum {ι : Type*} (I : Finset ι)
    {f : ι → ℕ → ℝ} {c : ι → ℕ → ℝ} {R : ℕ}
    (h : ∀ i ∈ I, Asymptotics.HasPoincareExpansion atTop yukawaPhi (f i) (c i) R) :
    Asymptotics.HasPoincareExpansion atTop yukawaPhi
      (fun n ↦ ∑ i ∈ I, f i n) (fun k ↦ ∑ i ∈ I, c i k) R := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Asymptotics.HasPoincareExpansion.zero atTop yukawaPhi R
  | insert a s ha ih =>
    have h1 := (h a (mem_insert_self a s)).add
      (ih fun i hi ↦ h i (mem_insert_of_mem hi))
    refine (h1.congr_left (Eventually.of_forall fun n ↦ ?_)).congr_coeff fun k _ ↦ ?_
    · simp [sum_insert ha]
    · simp [sum_insert ha]

private lemma exists_prod_linear_coeffs (d : ℕ) (b : ℕ → ℝ) :
    ∃ p : ℕ → ℝ, (d = 0 → p 0 = 1) ∧
      ∀ y : ℝ, (∏ i ∈ range d, (y - b i)) = ∑ s ∈ range (d + 1), p s * y ^ s := by
  induction d with
  | zero => exact ⟨fun _ ↦ 1, fun _ ↦ rfl, fun _ ↦ by simp⟩
  | succ d ih =>
    obtain ⟨p, _, hp⟩ := ih
    let q : ℕ → ℝ := fun k ↦
      (if k = 0 then 0 else if k ≤ d + 1 then p (k - 1) else 0) -
        (if k ≤ d then b d * p k else 0)
    refine ⟨q, fun h ↦ absurd h (Nat.succ_ne_zero d), fun y ↦ ?_⟩
    rw [prod_range_succ, hp y]
    have hs1 : ∑ k ∈ range (d + 2),
          (if k = 0 then 0 else if k ≤ d + 1 then p (k - 1) else 0) * y ^ k =
        (∑ s ∈ range (d + 1), p s * y ^ s) * y := by
      rw [sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, sum_mul]
      refine sum_congr rfl fun s hs ↦ ?_
      have hsd : s + 1 ≤ d + 1 := mem_range.mp hs
      simp only [Nat.succ_ne_zero, ↓reduceIte, hsd, Nat.add_sub_cancel, pow_succ]; ring
    have hs2 : ∑ k ∈ range (d + 2), (if k ≤ d then b d * p k else 0) * y ^ k =
        (∑ s ∈ range (d + 1), p s * y ^ s) * b d := by
      rw [sum_range_succ, ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul, add_zero, sum_mul]
      refine sum_congr rfl fun s hs ↦ ?_
      simp only [(Nat.lt_succ_iff.mp (mem_range.mp hs) : s ≤ d), ↓reduceIte]; ring
    dsimp [q]; simp only [sub_mul, sum_sub_distrib, hs1, hs2]; ring

private lemma exists_yukawaHeadTerm_poincare {r : ℕ} (hr : 1 ≤ r) (R : ℕ) :
    ∃ c : ℕ → ℝ,
      (1 ≤ R → c 0 = if r = 1 then (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ else 0) ∧
      Asymptotics.HasPoincareExpansion atTop yukawaPhi (yukawaHeadTerm r) c R := by
  obtain ⟨p, hp0, hp_eq⟩ := exists_prod_linear_coeffs (r - 1) (fun i ↦ ((i + 1 : ℕ) : ℝ))
  let P_ev : ℕ → ℝ := fun n ↦ -((r.factorial : ℝ))⁻¹ * ∑ s ∈ range r, p s * (2 * (n : ℝ) - 1) ^ s
  have hbin_eq : ∀ n ≥ r, -(((2 * n - 1 : ℕ) : ℝ))⁻¹ * ((2 * n - 1).choose r : ℝ) = P_ev n := by
    intro n hnr
    have h2n1_pos : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdesc : (r.factorial : ℝ) * ((2 * n - 1).choose r : ℝ) =
        ((2 * n - 1 : ℕ) : ℝ) * ∏ i ∈ range (r - 1), ((2 * (n : ℝ) - 1) - ((i + 1 : ℕ) : ℝ)) := by
      have h1 : r.factorial * (2 * n - 1).choose r = (2 * n - 1).descFactorial r :=
        Nat.descFactorial_eq_factorial_mul_choose (2 * n - 1) r |>.symm
      rw [show r = (r - 1) + 1 by omega, Nat.descFactorial_eq_prod_range, prod_range_succ',
        Nat.sub_zero] at h1
      have hcast := congrArg (Nat.cast (R := ℝ)) h1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, mul_comm _ (((2 * n - 1 : ℕ) : ℝ)),
        show r - 1 + 1 = r by omega] at hcast
      rw [hcast]; congr 1
      refine prod_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_sub (by have := mem_range.mp hi; omega : i + 1 ≤ 2 * n - 1),
        show ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl]
    have hrfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
    have hp_eq' : ∀ y : ℝ,
        (∏ i ∈ range (r - 1), (y - ((i + 1 : ℕ) : ℝ))) = ∑ s ∈ range r, p s * y ^ s := fun y ↦ by
      simpa [Nat.sub_add_cancel hr] using hp_eq y
    dsimp [P_ev]
    rw [← hp_eq' (2 * (n : ℝ) - 1)]
    have h2n1_eq : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl
    rw [h2n1_eq] at hdesc h2n1_pos ⊢
    field_simp [h2n1_pos.ne', hrfac.ne']; linarith
  let M : ℕ := R + 2 * r + 2
  let a : ℕ → ℝ := fun m ↦ coeff m (asymptoticDeriv 2 (1 / 2) (yukawaW ^ r))
  have hWr_exp := hasFactorialExpansion_asymptoticDeriv (isFactoriallyDivergent_yukawaW.pow r)
  have hWr_M := Asymptotics.hasPoincareExpansion_iff.mp
    (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp (hasFactorialExpansion_iff.mp hWr_exp).2 M)
  obtain ⟨C_M, hCM_pos, N₀, hN₀_ge, hrem_b⟩ :
      ∃ C_M > 0, ∃ N₀ ≥ M + 2, ∀ q ≥ N₀,
        |coeff q (yukawaW ^ r) - ∑ m ∈ Ico (2 * (r - 1)) M, a m * yukawaPhi m q| ≤
          C_M * yukawaPhi M q := by
    obtain ⟨C₀, hC₀_ev⟩ := Asymptotics.isBigO_iff.mp hWr_M
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC₀_ev
    refine ⟨max C₀ 1, by positivity, max N₁ (M + 2), le_max_right _ _, fun q hq ↦ ?_⟩
    have h1 := hN₁ q (le_trans (le_max_left _ _) hq)
    have hpos : 0 < yukawaPhi M q := Asymptotics.factorialScale_pos (by norm_num) (by
      have : (M : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : M < q)
      linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos.le] at h1
    have hsum_eq : ∑ m ∈ range M, yukawaPhi m q • a m =
        ∑ m ∈ Ico (2 * (r - 1)) M, a m * yukawaPhi m q := by
      have hsp : range M = range (2 * (r - 1)) ∪ Ico (2 * (r - 1)) M := by
        ext m; simp only [mem_range, mem_union, mem_Ico]; dsimp [M]; omega
      have hdj : Disjoint (range (2 * (r - 1))) (Ico (2 * (r - 1)) M) :=
        disjoint_iff_ne.mpr fun x hx y hy _ ↦ by
          have := mem_range.mp hx; have := (mem_Ico.mp hy).1; omega
      rw [hsp, sum_union hdj, sum_eq_zero fun m hm ↦ by
        rw [show a m = 0 from coeff_asymptoticDeriv_yukawaW_pow_eq_zero (mem_range.mp hm),
          smul_zero], zero_add]
      exact sum_congr rfl fun m _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [← hsum_eq]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
  let w₀ : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ)
  have hw₀ : IsFactRapid w₀ := isFactRapid_altInvFact
  let mainSum : ℕ → ℝ := fun n ↦
    ∑ s ∈ range r, ∑ m ∈ Ico (2 * (r - 1)) M,
      (-((r.factorial : ℝ))⁻¹ * p s * a m) * convScaleSum (m - s) (shiftSeq^[s] w₀) n
  have hdiff_bigO : (fun n : ℕ ↦ yukawaHeadTerm r n - mainSum n) =O[atTop] (yukawaPhi R) := by
    let remSeq : ℕ → ℝ := fun q ↦
      coeff q (yukawaW ^ r) - ∑ m ∈ Ico (2 * (r - 1)) M, a m * yukawaPhi m q
    have hsplit_ev : (fun n : ℕ ↦ yukawaHeadTerm r n - mainSum n) =ᶠ[atTop]
        (fun n : ℕ ↦
          P_ev n * (∑ j ∈ range (n - N₀ + 1),
              w₀ j * (2 * (n : ℝ) - 1) ^ j * remSeq (n - j)) +
          P_ev n * (∑ j ∈ Ico (n - N₀ + 1) (n + 1),
              w₀ j * (2 * (n : ℝ) - 1) ^ j * coeff (n - j) (yukawaW ^ r)) -
          P_ev n * (∑ m ∈ Ico (2 * (r - 1)) M, a m *
              ∑ j ∈ Ico (n - N₀ + 1) (n - m),
                w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n)) := by
      filter_upwards [eventually_ge_atTop (N₀ + r + 2)] with n hn
      rw [yukawaHeadTerm_apply, hbin_eq n (by omega), coeff_mul_eq_sum_range]
      have hexp_rw : ∀ j, coeff j (expNeg ((2 * n - 1 : ℕ) : ℝ)) =
          w₀ j * (2 * (n : ℝ) - 1) ^ j := fun j ↦ by
        rw [coeff_expNeg, show ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl]
        dsimp [w₀]; rw [neg_eq_neg_one_mul, mul_pow]; ring
      simp_rw [hexp_rw]
      have hsp1 : range (n + 1) = range (n - N₀ + 1) ∪ Ico (n - N₀ + 1) (n + 1) := by
        ext j; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdj1 : Disjoint (range (n - N₀ + 1)) (Ico (n - N₀ + 1) (n + 1)) :=
        disjoint_iff_ne.mpr fun x hx y hy _ ↦ by
          have := mem_range.mp hx; have := (mem_Ico.mp hy).1; omega
      rw [hsp1, sum_union hdj1, mul_add]
      have hrem_split : ∑ j ∈ range (n - N₀ + 1),
            w₀ j * (2 * (n : ℝ) - 1) ^ j * coeff (n - j) (yukawaW ^ r) =
          (∑ j ∈ range (n - N₀ + 1), w₀ j * (2 * (n : ℝ) - 1) ^ j * remSeq (n - j)) +
            ∑ m ∈ Ico (2 * (r - 1)) M, a m * ∑ j ∈ range (n - N₀ + 1),
              w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n := by
        have h1 : ∀ j ∈ range (n - N₀ + 1),
            w₀ j * (2 * (n : ℝ) - 1) ^ j * coeff (n - j) (yukawaW ^ r) =
              w₀ j * (2 * (n : ℝ) - 1) ^ j * remSeq (n - j) +
                ∑ m ∈ Ico (2 * (r - 1)) M,
                  a m * (w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n) := fun j hj ↦ by
          have hphi_eq : ∀ m, yukawaPhi m (n - j) = yukawaPhi (m + j) n := fun m ↦ by
            dsimp [yukawaPhi]; congr 1
            rw [Nat.cast_sub (by have := mem_range.mp hj; omega : j ≤ n)]; push_cast; ring
          dsimp [remSeq]; simp_rw [hphi_eq]
          have hsum_dist : w₀ j * (2 * (n : ℝ) - 1) ^ j *
                ∑ m ∈ Ico (2 * (r - 1)) M, a m * yukawaPhi (m + j) n =
              ∑ m ∈ Ico (2 * (r - 1)) M,
                a m * (w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n) := by
            rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by ring
          linarith
        rw [sum_congr rfl h1, sum_add_distrib, sum_comm]
        exact congrArg (_ + ·) (sum_congr rfl fun m _ ↦ (mul_sum _ _ _).symm)
      have hconv_split : mainSum n = P_ev n * ∑ m ∈ Ico (2 * (r - 1)) M, a m *
          ((∑ j ∈ range (n - N₀ + 1), w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n) +
            ∑ j ∈ Ico (n - N₀ + 1) (n - m),
              w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n) := by
        have hinner : ∀ m ∈ Ico (2 * (r - 1)) M, convScaleSum m w₀ n =
            (∑ j ∈ range (n - N₀ + 1), w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n) +
              ∑ j ∈ Ico (n - N₀ + 1) (n - m),
                w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n := fun m hm ↦ by
          have hmM : m < M := (mem_Ico.mp hm).2
          have hsp2 : range (n - m) = range (n - N₀ + 1) ∪ Ico (n - N₀ + 1) (n - m) := by
            ext j; simp only [mem_range, mem_union, mem_Ico]; omega
          have hdj2 : Disjoint (range (n - N₀ + 1)) (Ico (n - N₀ + 1) (n - m)) :=
            disjoint_iff_ne.mpr fun x hx y hy _ ↦ by
              have := mem_range.mp hx; have := (mem_Ico.mp hy).1; omega
          dsimp [convScaleSum]; rw [hsp2, sum_union hdj2]
        calc mainSum n
            = ∑ m ∈ Ico (2 * (r - 1)) M, ∑ s ∈ range r,
                (-((r.factorial : ℝ))⁻¹ * p s * a m) *
                  ((2 * (n : ℝ) - 1) ^ s * convScaleSum m w₀ n) := by
              dsimp [mainSum]; rw [sum_comm]
              refine sum_congr rfl fun m hm ↦ sum_congr rfl fun s hs ↦ ?_
              have hsm : s ≤ m := by have := (mem_Ico.mp hm).1; have := mem_range.mp hs; omega
              have hmn : m ≤ n := by have := (mem_Ico.mp hm).2; omega
              rw [← pow_mul_convScaleSum_eq hsm hmn w₀]
          _ = P_ev n * ∑ m ∈ Ico (2 * (r - 1)) M, a m * convScaleSum m w₀ n := by
              dsimp [P_ev]; rw [mul_sum]
              refine sum_congr rfl fun m _ ↦ ?_
              rw [mul_assoc, sum_mul, mul_sum]
              exact sum_congr rfl fun s _ ↦ by ring
          _ = P_ev n * ∑ m ∈ Ico (2 * (r - 1)) M, a m *
                ((∑ j ∈ range (n - N₀ + 1), w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n) +
                  ∑ j ∈ Ico (n - N₀ + 1) (n - m),
                    w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n) :=
              congrArg (P_ev n * ·) (sum_congr rfl fun m hm ↦ congrArg (a m * ·) (hinner m hm))
      rw [hrem_split, hconv_split]
      simp only [mul_add, sum_add_distrib]
      ring
    let C_P : ℝ := ∑ s ∈ range r, |p s| + 1
    have hCP_pos : 0 < C_P := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ abs_nonneg _)
      zero_lt_one
    have hPb : ∀ (n : ℕ), 1 ≤ n → |P_ev n| ≤ C_P * (2 * (n : ℝ) - 1) ^ (r - 1) := fun n hn1 ↦ by
      dsimp [P_ev]
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr r.factorial_pos))]
      have hrf : ((r.factorial : ℝ))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast r.factorial_pos)
      have hy1 : 1 ≤ 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hy0 : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
      have hsum_le : |∑ s ∈ range r, p s * (2 * (n : ℝ) - 1) ^ s| ≤
          C_P * (2 * (n : ℝ) - 1) ^ (r - 1) := by
        calc |∑ s ∈ range r, p s * (2 * (n : ℝ) - 1) ^ s|
            ≤ ∑ s ∈ range r, |p s * (2 * (n : ℝ) - 1) ^ s| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ range r, |p s| * (2 * (n : ℝ) - 1) ^ (r - 1) := by
              refine sum_le_sum fun s hs ↦ ?_
              rw [abs_mul, abs_pow, abs_of_nonneg hy0]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hy1 (by have := mem_range.mp hs; omega)) (abs_nonneg _)
          _ = (∑ s ∈ range r, |p s|) * (2 * (n : ℝ) - 1) ^ (r - 1) := (sum_mul _ _ _).symm
          _ ≤ C_P * (2 * (n : ℝ) - 1) ^ (r - 1) :=
              mul_le_mul_of_nonneg_right (by dsimp [C_P]; linarith) (by positivity)
      calc ((r.factorial : ℝ))⁻¹ * |∑ s ∈ range r, p s * (2 * (n : ℝ) - 1) ^ s|
          ≤ 1 * (C_P * (2 * (n : ℝ) - 1) ^ (r - 1)) :=
            mul_le_mul hrf hsum_le (abs_nonneg _) zero_le_one
        _ = C_P * (2 * (n : ℝ) - 1) ^ (r - 1) := one_mul _
    let K_r : ℝ := (4 : ℝ) ^ (r - 1)
    have hpow_Kr : ∀ (n : ℕ), 1 ≤ n → (2 * (n : ℝ) - 1) ^ (r - 1) ≤ K_r ^ n := fun n hn1 ↦ by
      have h2n1_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hn_2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := n)) : n ≤ 2 ^ n)
      have h2_2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn1
      have h2n_4n : 2 * (n : ℝ) - 1 ≤ (4 : ℝ) ^ n := by
        have hprod : 2 * (n : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n :=
          mul_le_mul h2_2n hn_2n (Nat.cast_nonneg n) (by positivity)
        have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        linarith
      calc (2 * (n : ℝ) - 1) ^ (r - 1)
          ≤ ((4 : ℝ) ^ n) ^ (r - 1) := pow_le_pow_left₀ h2n1_nn h2n_4n (r - 1)
        _ = K_r ^ n := by dsimp [K_r]; rw [← pow_mul, mul_comm n, pow_mul]
    have hPb_Kr : ∀ (n : ℕ), 1 ≤ n → |P_ev n| ≤ C_P * K_r ^ n := fun n hn1 ↦
      (hPb n hn1).trans (mul_le_mul_of_nonneg_left (hpow_Kr n hn1) hCP_pos.le)
    have hwj_bound : ∀ {n j : ℕ}, 1 ≤ n → j ≤ n →
        |w₀ j| * (2 * (n : ℝ) - 1) ^ j ≤ (2 : ℝ) ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ)) := by
      intro n j hn1 hjn
      have h2n1_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      dsimp [w₀]
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Nat.cast_pos.mpr j.factorial_pos), one_div]
      have h2n : (2 * (n : ℝ) - 1) ^ j ≤ (2 * (n : ℝ)) ^ j :=
        pow_le_pow_left₀ h2n1_nn (by linarith) j
      have h2pow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hjn
      calc (j.factorial : ℝ)⁻¹ * (2 * (n : ℝ) - 1) ^ j
          ≤ (j.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ j * (n : ℝ) ^ j) := by
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h2n (by positivity)
        _ ≤ (j.factorial : ℝ)⁻¹ * ((2 : ℝ) ^ n * (n : ℝ) ^ j) := by gcongr
        _ = (2 : ℝ) ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ)) := by ring
    have hrem_bigO : (fun n : ℕ ↦ P_ev n * ∑ j ∈ range (n - N₀ + 1),
          w₀ j * (2 * (n : ℝ) - 1) ^ j * remSeq (n - j)) =O[atTop] (yukawaPhi R) := by
      have hw_abs : IsFactRapid (fun j ↦ |w₀ j|) := by
        obtain ⟨C, hC, B, hB, hb⟩ := hw₀
        exact ⟨C, hC, B, hB, fun j ↦ by rw [abs_abs]; exact hb j⟩
      have h1 : (fun n : ℕ ↦ P_ev n * ∑ j ∈ range (n - N₀ + 1),
            w₀ j * (2 * (n : ℝ) - 1) ^ j * remSeq (n - j)) =O[atTop]
          (fun n : ℕ ↦ (2 * (n : ℝ) - 1) ^ (r - 1) * convScaleSum M (fun j ↦ |w₀ j|) n) := by
        rw [Asymptotics.isBigO_iff]; refine ⟨C_P * C_M, ?_⟩
        filter_upwards [eventually_ge_atTop (N₀ + 2)] with n hn
        have h2n1_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith
        have hconv_nonneg : 0 ≤ convScaleSum M (fun j ↦ |w₀ j|) n :=
          sum_nonneg fun j hj ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg h2n1_nn j))
            (Asymptotics.factorialScale_pos (by norm_num) (by
              have : ((M + j : ℕ) : ℝ) < (n : ℝ) := by
                exact_mod_cast (by have := mem_range.mp hj; omega : M + j < n)
              linarith)).le
        rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg h2n1_nn _)
          hconv_nonneg)]
        have hsum_le : |∑ j ∈ range (n - N₀ + 1),
              w₀ j * (2 * (n : ℝ) - 1) ^ j * remSeq (n - j)| ≤
            C_M * convScaleSum M (fun j ↦ |w₀ j|) n := by
          dsimp [convScaleSum]; rw [mul_sum]
          have hsub : range (n - N₀ + 1) ⊆ range (n - M) := fun j hj ↦ by
            simp only [mem_range] at hj ⊢; omega
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj ↦ ?_).trans
            (sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ by
              have : ((M + j : ℕ) : ℝ) < (n : ℝ) := by
                exact_mod_cast (by have := mem_range.mp hj; omega : M + j < n)
              exact mul_nonneg hCM_pos.le (mul_nonneg (mul_nonneg (abs_nonneg _)
                (pow_nonneg h2n1_nn j))
                (Asymptotics.factorialScale_pos (by norm_num) (by linarith)).le)))
          have hj_le : j ≤ n - N₀ := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have hrem_j := hrem_b (n - j) (by omega)
          have hphi_eq : yukawaPhi M (n - j) = yukawaPhi (M + j) n := by
            dsimp [yukawaPhi]; congr 1; rw [Nat.cast_sub (by omega : j ≤ n)]; push_cast; ring
          rw [hphi_eq] at hrem_j
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg h2n1_nn]
          calc |w₀ j| * (2 * (n : ℝ) - 1) ^ j * |remSeq (n - j)|
              ≤ |w₀ j| * (2 * (n : ℝ) - 1) ^ j * (C_M * yukawaPhi (M + j) n) :=
                mul_le_mul_of_nonneg_left hrem_j (mul_nonneg (abs_nonneg _) (pow_nonneg h2n1_nn j))
            _ = C_M * (|w₀ j| * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (M + j) n) := by ring
        calc |P_ev n| * |∑ j ∈ range (n - N₀ + 1), w₀ j * (2 * (n : ℝ) - 1) ^ j * remSeq (n - j)|
            ≤ (C_P * (2 * (n : ℝ) - 1) ^ (r - 1)) * (C_M * convScaleSum M (fun j ↦ |w₀ j|) n) :=
              mul_le_mul (hPb n (by omega)) hsum_le (abs_nonneg _)
                (mul_nonneg hCP_pos.le (pow_nonneg h2n1_nn _))
          _ = C_P * C_M * ((2 * (n : ℝ) - 1) ^ (r - 1) * convScaleSum M (fun j ↦ |w₀ j|) n) := by
              ring
      have hcongr : (fun n : ℕ ↦ (2 * (n : ℝ) - 1) ^ (r - 1) * convScaleSum M (fun j ↦ |w₀ j|) n)
          =ᶠ[atTop] convScaleSum (M - (r - 1)) (shiftSeq^[r - 1] (fun j ↦ |w₀ j|)) := by
        filter_upwards [eventually_ge_atTop M] with n hn
        exact pow_mul_convScaleSum_eq (by dsimp [M]; omega) hn _
      exact (h1.trans (((hw_abs.iterate_shift (r - 1)).convScaleSum_isBigO
        (M - (r - 1))).congr' hcongr.symm EventuallyEq.rfl)).trans
        ((Asymptotics.isAsymptoticScale_factorialScale (by norm_num) (1 / 2)).isBigO_of_le
          (by dsimp [M]; omega))
    let Fmax : ℝ := ∑ q ∈ range (N₀ + 1), |coeff q (yukawaW ^ r)| + 1
    have hFmax_pos : 0 < Fmax :=
      add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
    let G₁ : ℝ := K_r * (2 * Real.exp 1)
    have hG₁_pos : 0 < G₁ := by dsimp [G₁, K_r]; positivity
    have hG₁_bigO : (fun n : ℕ ↦ G₁ ^ n) =O[atTop] (yukawaPhi R) :=
      (Asymptotics.geom_isLittleO_factorialScale (by norm_num : (0 : ℝ) < 2)
        hG₁_pos (1 / 2 - (R : ℝ))).isBigO.congr_right
        fun n ↦ Asymptotics.factorialScale_sub_nat_eq 2 (1 / 2) n R
    have htail1_bigO : (fun n : ℕ ↦ P_ev n * ∑ j ∈ Ico (n - N₀ + 1) (n + 1),
          w₀ j * (2 * (n : ℝ) - 1) ^ j * coeff (n - j) (yukawaW ^ r)) =O[atTop] (yukawaPhi R) := by
      refine (Asymptotics.isBigO_iff.mpr ⟨C_P * Fmax, ?_⟩).trans hG₁_bigO
      filter_upwards [eventually_ge_atTop (N₀ + r + 2)] with n hn
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (pow_nonneg hG₁_pos.le n)]
      have h2n1_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hsum_le : |∑ j ∈ Ico (n - N₀ + 1) (n + 1),
            w₀ j * (2 * (n : ℝ) - 1) ^ j * coeff (n - j) (yukawaW ^ r)| ≤
          Fmax * (2 * Real.exp 1) ^ n := by
        have hsub : Ico (n - N₀ + 1) (n + 1) ⊆ range (n + 1) :=
          fun _ hj ↦ mem_range.mpr (mem_Ico.mp hj).2
        have hterm : ∀ j ∈ Ico (n - N₀ + 1) (n + 1),
            |w₀ j * (2 * (n : ℝ) - 1) ^ j * coeff (n - j) (yukawaW ^ r)| ≤
              Fmax * 2 ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ)) := fun j hj ↦ by
          have hjI := mem_Ico.mp hj
          have hcf : |coeff (n - j) (yukawaW ^ r)| ≤ Fmax := by
            have hmem : n - j ∈ range (N₀ + 1) := mem_range.mpr (by omega)
            have h1 := Finset.single_le_sum (f := fun q ↦ |coeff q (yukawaW ^ r)|)
              (fun _ _ ↦ abs_nonneg _) hmem
            dsimp [Fmax]; linarith
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg h2n1_nn]
          calc |w₀ j| * (2 * (n : ℝ) - 1) ^ j * |coeff (n - j) (yukawaW ^ r)|
              ≤ (2 ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Fmax :=
                mul_le_mul (hwj_bound (by omega) (by omega)) hcf (abs_nonneg _) (by positivity)
            _ = Fmax * 2 ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ)) := by ring
        calc |∑ j ∈ Ico (n - N₀ + 1) (n + 1),
                w₀ j * (2 * (n : ℝ) - 1) ^ j * coeff (n - j) (yukawaW ^ r)|
            ≤ ∑ j ∈ Ico (n - N₀ + 1) (n + 1),
                Fmax * 2 ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ)) :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
          _ = Fmax * 2 ^ n * ∑ j ∈ Ico (n - N₀ + 1) (n + 1), (n : ℝ) ^ j / (j.factorial : ℝ) :=
              (mul_sum _ _ _).symm
          _ ≤ Fmax * 2 ^ n * Real.exp (n : ℝ) := by
              refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
                fun _ _ _ ↦ by positivity).trans (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg _) _))
                (mul_nonneg hFmax_pos.le (by positivity))
          _ = Fmax * (2 * Real.exp 1) ^ n := by
              rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul, mul_pow]; ring
      calc |P_ev n| * |∑ j ∈ Ico (n - N₀ + 1) (n + 1),
              w₀ j * (2 * (n : ℝ) - 1) ^ j * coeff (n - j) (yukawaW ^ r)|
          ≤ (C_P * K_r ^ n) * (Fmax * (2 * Real.exp 1) ^ n) :=
            mul_le_mul (hPb_Kr n (by omega)) hsum_le (abs_nonneg _)
              (mul_nonneg hCP_pos.le (by dsimp [K_r]; positivity))
        _ = C_P * Fmax * G₁ ^ n := by dsimp [G₁]; rw [mul_pow]; ring
    let Amax : ℝ := ∑ m ∈ range M, |a m| + 1
    have hAmax_pos : 0 < Amax :=
      add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
    let Φmax : ℝ := ∑ q ∈ range (N₀ + 1), |Asymptotics.factorialScale 2 (1 / 2) (q : ℝ)| + 1
    have hΦmax_pos : 0 < Φmax :=
      add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
    have htail2_bigO : (fun n : ℕ ↦ P_ev n * ∑ m ∈ Ico (2 * (r - 1)) M, a m *
          ∑ j ∈ Ico (n - N₀ + 1) (n - m),
            w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n) =O[atTop] (yukawaPhi R) := by
      refine (Asymptotics.isBigO_iff.mpr ⟨C_P * ((M : ℝ) * (Amax * Φmax)), ?_⟩).trans hG₁_bigO
      filter_upwards [eventually_ge_atTop (N₀ + r + 2)] with n hn
      rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (pow_nonneg hG₁_pos.le n)]
      have h2n1_nn : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hm_le : ∀ m ∈ Ico (2 * (r - 1)) M,
          |a m * ∑ j ∈ Ico (n - N₀ + 1) (n - m),
              w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n| ≤
            Amax * Φmax * (2 * Real.exp 1) ^ n := fun m hm ↦ by
        have hmM : m < M := (mem_Ico.mp hm).2
        have ha_le : |a m| ≤ Amax := by
          have h1 := Finset.single_le_sum (f := fun k ↦ |a k|) (fun _ _ ↦ abs_nonneg _)
            (mem_range.mpr hmM)
          dsimp [Amax]; linarith
        have hsub : Ico (n - N₀ + 1) (n - m) ⊆ range (n + 1) :=
          fun _ hj ↦ mem_range.mpr (by have := (mem_Ico.mp hj).2; omega)
        have hinner_le : |∑ j ∈ Ico (n - N₀ + 1) (n - m),
              w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n| ≤
            Φmax * (2 * Real.exp 1) ^ n := by
          have hterm : ∀ j ∈ Ico (n - N₀ + 1) (n - m),
              |w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n| ≤
                Φmax * 2 ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ)) := fun j hj ↦ by
            have hjI := mem_Ico.mp hj
            have hphi_eq : yukawaPhi (m + j) n =
                Asymptotics.factorialScale 2 (1 / 2) (((n - (m + j) : ℕ) : ℝ)) := by
              dsimp [yukawaPhi]; congr 1; rw [Nat.cast_sub (by omega)]
            have hphi_le : |yukawaPhi (m + j) n| ≤ Φmax := by
              rw [hphi_eq]
              have hmem : n - (m + j) ∈ range (N₀ + 1) := mem_range.mpr (by omega)
              have h1 := Finset.single_le_sum
                (f := fun (q : ℕ) ↦ |Asymptotics.factorialScale 2 (1 / 2) (q : ℝ)|)
                (fun _ _ ↦ abs_nonneg _) hmem
              dsimp [Φmax]; linarith
            rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg h2n1_nn]
            calc |w₀ j| * (2 * (n : ℝ) - 1) ^ j * |yukawaPhi (m + j) n|
                ≤ (2 ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ))) * Φmax :=
                  mul_le_mul (hwj_bound (by omega) (by omega)) hphi_le (abs_nonneg _)
                    (by positivity)
              _ = Φmax * 2 ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ)) := by ring
          calc |∑ j ∈ Ico (n - N₀ + 1) (n - m),
                  w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n|
              ≤ ∑ j ∈ Ico (n - N₀ + 1) (n - m),
                  Φmax * 2 ^ n * ((n : ℝ) ^ j / (j.factorial : ℝ)) :=
                (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
            _ = Φmax * 2 ^ n * ∑ j ∈ Ico (n - N₀ + 1) (n - m),
                  (n : ℝ) ^ j / (j.factorial : ℝ) := (mul_sum _ _ _).symm
            _ ≤ Φmax * 2 ^ n * Real.exp (n : ℝ) := by
                refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
                  fun _ _ _ ↦ by positivity).trans
                  (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg _) _))
                  (mul_nonneg hΦmax_pos.le (by positivity))
            _ = Φmax * (2 * Real.exp 1) ^ n := by
                rw [show (n : ℝ) = (n : ℝ) * 1 by ring, Real.exp_nat_mul, mul_pow]; ring
        rw [abs_mul]
        calc |a m| * |∑ j ∈ Ico (n - N₀ + 1) (n - m),
                w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n|
            ≤ Amax * (Φmax * (2 * Real.exp 1) ^ n) :=
              mul_le_mul ha_le hinner_le (abs_nonneg _) hAmax_pos.le
          _ = Amax * Φmax * (2 * Real.exp 1) ^ n := by ring
      have hcard_le : ((Ico (2 * (r - 1)) M).card : ℝ) ≤ (M : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le M _
      have hsum_m : |∑ m ∈ Ico (2 * (r - 1)) M, a m *
            ∑ j ∈ Ico (n - N₀ + 1) (n - m),
              w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n| ≤
          (M : ℝ) * (Amax * Φmax) * (2 * Real.exp 1) ^ n := by
        calc |∑ m ∈ Ico (2 * (r - 1)) M, a m *
                ∑ j ∈ Ico (n - N₀ + 1) (n - m),
                  w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n|
            ≤ ∑ _m ∈ Ico (2 * (r - 1)) M, (Amax * Φmax * (2 * Real.exp 1) ^ n) :=
              (abs_sum_le_sum_abs _ _).trans (sum_le_sum hm_le)
          _ = ((Ico (2 * (r - 1)) M).card : ℝ) * (Amax * Φmax * (2 * Real.exp 1) ^ n) := by
              simp [nsmul_eq_mul]
          _ ≤ (M : ℝ) * (Amax * Φmax * (2 * Real.exp 1) ^ n) :=
              mul_le_mul_of_nonneg_right hcard_le
                (mul_nonneg (mul_nonneg hAmax_pos.le hΦmax_pos.le) (by positivity))
          _ = (M : ℝ) * (Amax * Φmax) * (2 * Real.exp 1) ^ n := by ring
      calc |P_ev n| * |∑ m ∈ Ico (2 * (r - 1)) M, a m *
              ∑ j ∈ Ico (n - N₀ + 1) (n - m),
                w₀ j * (2 * (n : ℝ) - 1) ^ j * yukawaPhi (m + j) n|
          ≤ (C_P * K_r ^ n) * ((M : ℝ) * (Amax * Φmax) * (2 * Real.exp 1) ^ n) :=
            mul_le_mul (hPb_Kr n (by omega)) hsum_m (abs_nonneg _)
              (mul_nonneg hCP_pos.le (by dsimp [K_r]; positivity))
        _ = C_P * ((M : ℝ) * (Amax * Φmax)) * G₁ ^ n := by dsimp [G₁]; rw [mul_pow]; ring
    exact ((hrem_bigO.add htail1_bigO).sub htail2_bigO).congr' hsplit_ev.symm EventuallyEq.rfl
  choose c_sm hc_lt hc_diag hc_exp using fun (s m : ℕ) ↦
    IsFactRapid.exists_poincare R (m - s) (hw₀.iterate_shift s)
  let c : ℕ → ℝ := fun k ↦
    ∑ s ∈ range r, ∑ m ∈ Ico (2 * (r - 1)) M,
      (-((r.factorial : ℝ))⁻¹ * p s * a m) * c_sm s m k
  have hmain_exp : Asymptotics.HasPoincareExpansion atTop yukawaPhi mainSum c R := by
    refine hasPoincareExpansion_finset_sum (range r) fun s _ ↦
      hasPoincareExpansion_finset_sum (Ico (2 * (r - 1)) M) fun m _ ↦ ?_
    simpa [smul_eq_mul] using
      (hc_exp s m).const_smul (-((r.factorial : ℝ))⁻¹ * p s * a m)
  have hrem_exp : Asymptotics.HasPoincareExpansion atTop yukawaPhi
      (fun n ↦ yukawaHeadTerm r n - mainSum n) 0 R := by
    rw [Asymptotics.hasPoincareExpansion_iff]
    exact hdiff_bigO.congr_left fun n ↦ by simp
  have htot_exp : Asymptotics.HasPoincareExpansion atTop yukawaPhi (yukawaHeadTerm r) c R := by
    simpa using (hmain_exp.add hrem_exp).congr_left (Eventually.of_forall fun n ↦ by simp)
  refine ⟨c, fun _ ↦ ?_, htot_exp⟩
  by_cases hr1 : r = 1
  · subst hr1
    simp only [↓reduceIte]
    dsimp [c]
    rw [sum_singleton]
    have hIco : Ico (2 * (1 - 1)) M = insert 0 (Ico 1 M) := by
      ext m; simp only [mem_Ico, mem_insert]; dsimp [M]; omega
    rw [hIco, sum_insert (by simp), sum_eq_zero fun m hm ↦ by
      rw [hc_lt 0 m 0 (by have := (mem_Ico.mp hm).1; omega), mul_zero], add_zero]
    have hp_val : p 0 = 1 := hp0 rfl
    have ha_val : a 0 = -(Real.sqrt (2 * Real.pi))⁻¹ := by
      dsimp [a]
      rw [pow_one, coeff_zero_eq_constantCoeff, constantCoeff_asymptoticDeriv_yukawaW]
    have hc_val : c_sm 0 0 0 = (Real.exp 1)⁻¹ := by
      have h0 : c_sm 0 0 (0 - 0) = ∑' j : ℕ, (shiftSeq^[0] w₀) j := hc_diag 0 0
      simpa [w₀, tsum_pow_div_factorial_eq_exp, Real.exp_neg] using h0
    rw [hp_val, ha_val, hc_val, Nat.cast_one, inv_one, mul_inv_rev]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr1]
    dsimp [c]
    refine sum_eq_zero fun s hs ↦ sum_eq_zero fun m hm ↦ ?_
    rw [hc_lt s m 0 (by
      have := mem_range.mp hs; have := (mem_Ico.mp hm).1; omega), mul_zero]

private lemma exists_yukawaReal_poincare_at_order (R : ℕ) :
    ∃ c : ℕ → ℝ,
      (1 ≤ R → c 0 = (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹) ∧
      Asymptotics.HasPoincareExpansion atTop yukawaPhi (fun n ↦ coeff n yukawaReal) c R := by
  obtain ⟨S, hS2, htail⟩ := exists_tail_cutoff_isBigO R
  choose ch hch0 hch_exp using fun (r : ℕ) ↦
    exists_yukawaHeadTerm_poincare (r := max r 1) (le_max_right r 1) R
  let c : ℕ → ℝ := fun k ↦ ∑ r ∈ Ico 1 S, ch r k
  have hhead_exp : Asymptotics.HasPoincareExpansion atTop yukawaPhi
      (fun n ↦ ∑ r ∈ Ico 1 S, yukawaHeadTerm r n) c R := by
    refine hasPoincareExpansion_finset_sum (Ico 1 S) fun r hr ↦ ?_
    have hr1 : max r 1 = r := max_eq_left (mem_Ico.mp hr).1
    simpa only [hr1] using hch_exp r
  have hr0_exp : Asymptotics.HasPoincareExpansion atTop yukawaPhi yukawaR0Term 0 R := by
    rw [Asymptotics.hasPoincareExpansion_iff]
    exact (yukawaR0Term_isBigO R).congr_left fun n ↦ by simp
  have htail_exp : Asymptotics.HasPoincareExpansion atTop yukawaPhi (yukawaTailTerm S) 0 R := by
    rw [Asymptotics.hasPoincareExpansion_iff]
    exact htail.congr_left fun n ↦ by simp
  have hcomb : Asymptotics.HasPoincareExpansion atTop yukawaPhi
      (fun n ↦ yukawaR0Term n + (∑ r ∈ Ico 1 S, yukawaHeadTerm r n) + yukawaTailTerm S n) c R := by
    simpa [add_assoc] using (hr0_exp.add hhead_exp).add htail_exp
  have hev : (fun n ↦ yukawaR0Term n + (∑ r ∈ Ico 1 S, yukawaHeadTerm r n) + yukawaTailTerm S n)
      =ᶠ[atTop] (fun n ↦ coeff n yukawaReal) := by
    filter_upwards [eventually_ge_atTop (2 * S)] with n hn
    exact (coeff_yukawaReal_decomp (by omega) hn).symm
  refine ⟨c, fun hR1 ↦ ?_, hcomb.congr_left hev⟩
  dsimp [c]
  have h1_mem : (1 : ℕ) ∈ Ico 1 S := mem_Ico.mpr ⟨le_rfl, hS2⟩
  rw [← add_sum_erase (Ico 1 S) (fun r ↦ ch r 0) h1_mem]
  have hr₁_val : ch 1 0 = (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ := by
    simpa using hch0 1 hR1
  have hrest : ∑ r ∈ (Ico 1 S).erase 1, ch r 0 = 0 :=
    sum_eq_zero fun r hr ↦ by
      have hne : r ≠ 1 := (mem_erase.mp hr).1
      have hmax : max r 1 = r := max_eq_left (mem_Ico.mp (mem_erase.mp hr).2).1
      rw [hch0 r hR1, hmax, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  rw [hr₁_val, hrest, add_zero]

private lemma exists_hasFactorialExpansion_yukawaReal :
    ∃ c : ℕ → ℝ, c 0 = (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ ∧
      HasFactorialExpansion 2 (1 / 2) yukawaReal c := by
  choose C_R hCR0 hCR_exp using exists_yukawaReal_poincare_at_order
  let c : ℕ → ℝ := fun k ↦ C_R (k + 1) k
  have hscale : Asymptotics.IsAsymptoticScale atTop yukawaPhi :=
    Asymptotics.isAsymptoticScale_factorialScale (by norm_num) (1 / 2)
  have hne : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, yukawaPhi k n ≠ 0 := fun k ↦
    (Asymptotics.eventually_factorialScale_pos (by norm_num : (0 : ℝ) < 2) (1 / 2) k).mono
      fun _ hpos ↦ hpos.ne'
  refine ⟨c, hCR0 1 le_rfl, hasFactorialExpansion_iff.mpr
    ⟨by norm_num, Asymptotics.hasAllOrdersPoincareExpansion_iff.mpr fun R ↦ ?_⟩⟩
  refine (hCR_exp R).congr_coeff fun k hk ↦ ?_
  have hmono : Asymptotics.HasPoincareExpansion atTop yukawaPhi
      (fun n ↦ coeff n yukawaReal) (C_R R) (k + 1) :=
    (hCR_exp R).mono hscale (Nat.succ_le_of_lt hk)
  exact Asymptotics.HasPoincareExpansion.coeff_unique hscale (fun j _ ↦ hne j)
    hmono (hCR_exp (k + 1)) k le_rfl

end FactorialRapidPeeling

section YukawaMainTheorems

/-- Unconditional membership of the rescaled Yukawa anomalous dimension `yukawaReal` in
Borinsky's ring $\mathbb{R}^2_{1/2}\llbracket x \rrbracket$. -/
theorem isFactoriallyDivergent_yukawaReal :
    IsFactoriallyDivergent 2 (1 / 2) yukawaReal := by
  obtain ⟨c, _, hc⟩ := exists_hasFactorialExpansion_yukawaReal
  exact isFactoriallyDivergent_iff.mpr ⟨c, hc⟩

/-- Exact Stokes prefactor $[x^0] \mathcal{A}^2_{1/2} \gamma_{\mathrm{Yukawa}} =
(e\sqrt{2\pi})^{-1}$ of the Yukawa anomalous dimension. -/
theorem constantCoeff_asymptoticDeriv_yukawaReal :
    constantCoeff (asymptoticDeriv 2 (1 / 2) yukawaReal) =
      (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ := by
  obtain ⟨c, hc0, hc⟩ := exists_hasFactorialExpansion_yukawaReal
  rw [← coeff_zero_eq_constantCoeff, hc.coeff_asymptoticDeriv 0, hc0]

/-- Non-vanishing of the leading Stokes prefactor of `yukawaReal`. -/
theorem constantCoeff_asymptoticDeriv_yukawaReal_ne_zero :
    constantCoeff (asymptoticDeriv 2 (1 / 2) yukawaReal) ≠ 0 := by
  rw [constantCoeff_asymptoticDeriv_yukawaReal]
  exact inv_ne_zero (mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr (by positivity))).ne'

/-- Subleading asymptotic derivation coefficient
$[x^1] \mathcal{A}^2_{1/2} \gamma_{\mathrm{Yukawa}} = -\frac{5}{2} (e\sqrt{2\pi})^{-1}$, derived
from the Yukawa nonlinear differential equation via $\mathcal{A}^2_{1/2}$. -/
theorem coeff_one_asymptoticDeriv_yukawaReal :
    coeff 1 (asymptoticDeriv 2 (1 / 2) yukawaReal) =
      -(5 / 2 : ℝ) * (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ := by
  let γ : PowerSeries ℝ := yukawaReal
  let A : PowerSeries ℝ := asymptoticDeriv 2 (1 / 2) γ
  have hγ : IsFactoriallyDivergent 2 (1 / 2) γ := isFactoriallyDivergent_yukawaReal
  have h2C : (2 : PowerSeries ℝ) = C (2 : ℝ) := (map_ofNat C 2).symm
  have hXode : X * γ + X * γ ^ 2 - C (2 : ℝ) * (γ * (X ^ 2 * derivative γ)) = X ^ 2 := by
    have h := congrArg (X * ·) yukawaReal_add_sq_sub_eq_X
    dsimp [γ]
    calc X * yukawaReal + X * yukawaReal ^ 2 -
            C (2 : ℝ) * (yukawaReal * (X ^ 2 * derivative yukawaReal))
        = X * (yukawaReal + yukawaReal ^ 2 -
            2 * X * yukawaReal * derivative yukawaReal) := by rw [h2C]; ring
      _ = X * X := h
      _ = X ^ 2 := (pow_two X).symm
  have hf1 : IsFactoriallyDivergent 2 (1 / 2) (X * γ) := hγ.X_mul
  have hf2 : IsFactoriallyDivergent 2 (1 / 2) (X * γ ^ 2) := (hγ.pow 2).X_mul
  have hf3 : IsFactoriallyDivergent 2 (1 / 2) (γ * (X ^ 2 * derivative γ)) :=
    hγ.mul hγ.X_sq_mul_derivative
  have hf4 : IsFactoriallyDivergent 2 (1 / 2) (C (2 : ℝ) * (γ * (X ^ 2 * derivative γ))) :=
    (isFactoriallyDivergent_C (by norm_num) (1 / 2) 2).mul hf3
  have hder := congrArg (asymptoticDeriv 2 (1 / 2)) hXode
  have hX2_zero : asymptoticDeriv 2 (1 / 2) (X ^ 2) = 0 := by
    rw [pow_two, asymptoticDeriv_X_mul (isFactoriallyDivergent_X (by norm_num) (1 / 2)),
      asymptoticDeriv_X, mul_zero]
  rw [asymptoticDeriv_sub (hf1.add hf2) hf4, asymptoticDeriv_add hf1 hf2,
    asymptoticDeriv_X_mul hγ, asymptoticDeriv_X_mul (hγ.pow 2),
    asymptoticDeriv_pow hγ 2,
    asymptoticDeriv_mul (isFactoriallyDivergent_C (by norm_num) (1 / 2) 2) hf3,
    asymptoticDeriv_C, zero_mul, zero_add,
    asymptoticDeriv_mul hγ hγ.X_sq_mul_derivative,
    asymptoticDeriv_X_sq_mul_derivative hγ, hX2_zero] at hder
  change X * A + X * (((2 : ℕ) : ℝ) • (γ ^ (2 - 1) * A)) -
      C (2 : ℝ) * (A * (X ^ 2 * derivative γ) +
        γ * (C (2 : ℝ)⁻¹ * A - C (1 / 2 : ℝ) * X * A + X ^ 2 * derivative A)) = 0 at hder
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Algebra.smul_def,
    show (algebraMap ℝ (PowerSeries ℝ)) 2 = C (2 : ℝ) by rfl] at hder
  have hc3 := congrArg (coeff 3) hder
  obtain ⟨hg0, hg1, hg2, hg3, _⟩ := coeff_yukawaReal_low
  have ht1 : coeff 3 (X * A) = coeff 2 A := coeff_succ_X_mul 2 A
  have ht2 : coeff 3 (X * (C (2 : ℝ) * (γ * A))) = 2 * (coeff 1 A + coeff 0 A) := by
    rw [coeff_succ_X_mul, coeff_C_mul, coeff_mul_eq_sum_range, sum_range_succ, sum_range_succ,
      sum_range_one]
    dsimp [γ]
    rw [hg0, hg1, hg2]; ring
  have ht3 : coeff 3 (A * (X ^ 2 * derivative γ)) = coeff 1 A + 2 * coeff 0 A := by
    rw [show A * (X ^ 2 * derivative γ) = X ^ 2 * (derivative γ * A) by ring,
      show (3 : ℕ) = 1 + 2 by rfl, coeff_X_pow_mul, coeff_mul_eq_sum_range, sum_range_succ,
      sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, coeff_derivative]
    dsimp [γ]
    rw [hg1, hg2]; push_cast; ring
  let B : PowerSeries ℝ := C (2 : ℝ)⁻¹ * A - C (1 / 2 : ℝ) * X * A + X ^ 2 * derivative A
  have hB0 : coeff 0 B = (1 / 2 : ℝ) * coeff 0 A := by
    dsimp [B]
    simp [coeff_zero_eq_constantCoeff, pow_two]
  have hB1 : coeff 1 B = (1 / 2 : ℝ) * coeff 1 A - (1 / 2 : ℝ) * coeff 0 A := by
    dsimp [B]
    rw [map_add, map_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      show coeff 1 (X ^ 2 * derivative A) = 0 from by
        rw [coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ by omega]]
    ring
  have hB2 : coeff 2 B = (1 / 2 : ℝ) * coeff 2 A + (1 / 2 : ℝ) * coeff 1 A := by
    dsimp [B]
    rw [map_add, map_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
      show (2 : ℕ) = 0 + 2 by rfl, coeff_X_pow_mul, coeff_derivative]
    push_cast; ring
  have ht4 : coeff 3 (γ * B) =
      (1 / 2 : ℝ) * coeff 2 A + coeff 1 A + (3 / 2 : ℝ) * coeff 0 A := by
    rw [coeff_mul_eq_sum_range, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.sub_zero, Nat.reduceSub]
    dsimp [γ]
    rw [hg0, hg1, hg2, hg3, hB0, hB1, hB2]; ring
  simp only [map_sub, map_add, coeff_C_mul, map_zero] at hc3
  change coeff 3 (X * A) + coeff 3 (X * (C (2 : ℝ) * (γ * A))) -
    2 * (coeff 3 (A * (X ^ 2 * derivative γ)) + coeff 3 (γ * B)) = 0 at hc3
  rw [ht1, ht2, ht3, ht4] at hc3
  have hc0 : coeff 0 A = (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ := by
    dsimp [A, γ]
    rw [coeff_zero_eq_constantCoeff, constantCoeff_asymptoticDeriv_yukawaReal]
  dsimp [A, γ] at hc3 hc0 ⊢
  linarith

/-- Leading and $-\frac{5/4}{n - 1/2}$ subleading asymptotic formula for the Yukawa anomalous
dimension coefficients:
$g_n^{\mathrm{Yukawa}} = \frac{2^{n + 1/2} \Gamma(n + 1/2)}{e \sqrt{2\pi}}
\left(1 - \frac{5/4}{n - 1/2}\right) + O\bigl(2^{n - 3/2} \Gamma(n - 3/2)\bigr)$ as
$n \to \infty$. -/
theorem yukawaReal_subleading_asymptotics :
    (fun n : ℕ ↦ coeff n yukawaReal -
        ((Real.exp 1)⁻¹ * (2 : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) /
          Real.sqrt (2 * Real.pi)) * (1 - (5 / 4 : ℝ) / ((n : ℝ) - 1 / 2))) =O[atTop]
      (fun n : ℕ ↦ Asymptotics.factorialScale 2 (1 / 2) ((n : ℝ) - 2)) := by
  have hexp := hasFactorialExpansion_asymptoticDeriv isFactoriallyDivergent_yukawaReal
  have h2 := Asymptotics.hasPoincareExpansion_iff.mp
    (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp (hasFactorialExpansion_iff.mp hexp).2 2)
  have hev : (fun n : ℕ ↦ coeff n yukawaReal -
        ∑ k ∈ range 2, Asymptotics.factorialScale 2 (1 / 2) ((n : ℝ) - (k : ℝ)) •
          coeff k (asymptoticDeriv 2 (1 / 2) yukawaReal)) =ᶠ[atTop]
      (fun n : ℕ ↦ coeff n yukawaReal -
        ((Real.exp 1)⁻¹ * (2 : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) /
          Real.sqrt (2 * Real.pi)) * (1 - (5 / 4 : ℝ) / ((n : ℝ) - 1 / 2))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, smul_eq_mul, coeff_zero_eq_constantCoeff,
      constantCoeff_asymptoticDeriv_yukawaReal, coeff_one_asymptoticDeriv_yukawaReal]
    have hn_half : 0 < (n : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hstep : Asymptotics.factorialScale 2 (1 / 2) ((n : ℝ) - 1) =
        Asymptotics.factorialScale 2 (1 / 2) (n : ℝ) / (2 * ((n : ℝ) - 1 / 2)) := by
      have hpos : 0 < ((n : ℝ) - 1) + 1 / 2 := by linarith
      have h1 := Asymptotics.factorialScale_add_one (by norm_num : (0 : ℝ) < 2) hpos
      rw [show (n : ℝ) - 1 + 1 = (n : ℝ) by ring,
        show (n : ℝ) - 1 + 1 / 2 = (n : ℝ) - 1 / 2 by ring] at h1
      rw [eq_div_iff (mul_pos (by norm_num : (0 : ℝ) < 2) hn_half).ne']
      linarith
    rw [hstep, Asymptotics.factorialScale_apply 2 (1 / 2) (n : ℝ)]
    field_simp
    ring
  exact h2.congr' hev EventuallyEq.rfl

/-- All-orders reciprocal-$n$ Poincaré asymptotic expansion of
$g_n^{\mathrm{Yukawa}} / (2^{n + 1/2} \Gamma(n + 1/2))$ with leading Stokes constant
$(e\sqrt{2\pi})^{-1}$. -/
theorem yukawaReal_poincare_expansion :
    ∃ d : ℕ → ℝ, d 0 = (Real.exp 1 * Real.sqrt (2 * Real.pi))⁻¹ ∧
      Asymptotics.HasAllOrdersPoincareExpansion atTop (fun k (n : ℕ) ↦ ((n : ℝ) ^ k)⁻¹)
        (fun n : ℕ ↦ coeff n yukawaReal / Asymptotics.factorialScale 2 (1 / 2) n) d := by
  obtain ⟨d, hd0, hd⟩ := hasAllOrdersPoincareExpansion_div_factorialScale
    (hasFactorialExpansion_asymptoticDeriv isFactoriallyDivergent_yukawaReal)
  refine ⟨d, ?_, hd⟩
  rw [hd0, coeff_zero_eq_constantCoeff, constantCoeff_asymptoticDeriv_yukawaReal]

/-- Over-scaled membership witness $\gamma_{\mathrm{Yukawa}} \in \mathbb{R}^3_0\llbracket x
\rrbracket$ showing that $(\alpha, \beta)$ is not pinned when $\mathcal{A}^\alpha_\beta = 0$. -/
theorem isFactoriallyDivergent_three_zero_yukawaReal :
    IsFactoriallyDivergent 3 0 yukawaReal :=
  isFactoriallyDivergent_yukawaReal.of_lt (by norm_num : (2 : ℝ) < 3)

/-- Triviality $\mathcal{A}^3_0 \gamma_{\mathrm{Yukawa}} = 0$ at the over-scaled parameter pair
$(3, 0)$. -/
theorem asymptoticDeriv_three_zero_yukawaReal :
    asymptoticDeriv 3 0 yukawaReal = 0 :=
  isFactoriallyDivergent_yukawaReal.asymptoticDeriv_eq_zero_of_lt (by norm_num : (2 : ℝ) < 3)

/-- Shifted-$\beta$ membership witness
$\gamma_{\mathrm{Yukawa}} \in \mathbb{R}^2_{3/2}\llbracket x \rrbracket$. -/
theorem isFactoriallyDivergent_two_three_halves_yukawaReal :
    IsFactoriallyDivergent 2 (3 / 2) yukawaReal := by
  have h := isFactoriallyDivergent_yukawaReal.add_nat 1
  rwa [show (1 / 2 : ℝ) + ((1 : ℕ) : ℝ) = 3 / 2 by norm_num] at h

/-- At $(\alpha, \beta) = (2, 3/2)$, $\mathcal{A}^2_{3/2} \gamma_{\mathrm{Yukawa}} \ne 0$ yet its
constant term vanishes, demonstrating why non-vanishing constant term (not merely
$\mathcal{A}^\alpha_\beta \ne 0$) is required to pin $\beta = 1/2$. -/
theorem asymptoticDeriv_two_three_halves_yukawaReal_ne_zero_and_constantCoeff_eq_zero :
    asymptoticDeriv 2 (3 / 2) yukawaReal ≠ 0 ∧
      constantCoeff (asymptoticDeriv 2 (3 / 2) yukawaReal) = 0 := by
  have hshift : asymptoticDeriv 2 (3 / 2) yukawaReal =
      X * asymptoticDeriv 2 (1 / 2) yukawaReal := by
    have h := asymptoticDeriv_add_nat isFactoriallyDivergent_yukawaReal 1
    rw [show (1 / 2 : ℝ) + ((1 : ℕ) : ℝ) = 3 / 2 by norm_num, pow_one] at h
    exact h
  rw [hshift]
  refine ⟨fun hzero ↦ constantCoeff_asymptoticDeriv_yukawaReal_ne_zero ?_, by simp⟩
  have h1 := congrArg (coeff 1) hzero
  simpa [coeff_succ_X_mul, coeff_zero_eq_constantCoeff] using h1

end YukawaMainTheorems

end Papers.arxiv_2408_15883
