module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18480.GeneratingFunctions

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Minor-Arc Bounds and Near-Rationality for Hook-Length Ratios

This module establishes the minor-arc upper bounds and near-rationality structure for the
normalized hook-length generating-function ratios $K_t(q) = A_t^*(q) / \xi(q)$ and
$L_t(q) = B_t^*(q) / \xi(q)$:

1. **Minor-arc and local bounds for $K_t(\mathrm{e}^{-z})$**: local $O(\lVert z \rVert^{-1})$
   estimate as $z \to 0$ in the right half-plane `0 < z.re` (valid in all directions), exact
   $1 / (2 x)$ minor-arc bound for even `t`, and uniform $C / x^2$ minor-arc bound on
   `0 < z.re ≤ 1` for all `1 ≤ t`.
2. **Rationality and near-rationality of $L_t(q)$**: via the analytic $q$-binomial theorem
   (`QCalculus.tsum_qPochhammer_add_div_self_mul_pow`) and Fubini summation on the open unit disk
   `‖q‖ < 1`, $L_t(q)$ is a rational function of $q$ (with denominator nonvanishing on the open
   unit disk) when $3 \mid t$, and differs from such a rational function by
   $-q^{2 \alpha} \sum_{j = 0}^\infty (-q)^{3 j + \alpha} / (1 - q^{2 (j + \alpha)})$ with
   $\alpha = \lceil t / 3 \rceil = (t + 2) / 3$ when $3 \nmid t$.
3. **Minor-arc polynomial bound for $L_t(\mathrm{e}^{-z})$**: uniform $C / x^c$ bound on
   `0 < z.re ≤ 1` for every `1 ≤ t`.

## Main declarations

- **Bounds for $K_t(\mathrm{e}^{-z})$**: `scHookRatio_isBigO_inv_norm`,
  `scHookRatio_minor_arc_bound_even`, `scHookRatio_minor_arc_bound`.
- **Near-rationality of $L_t(q)$**: `oddDistinctHookRatio_rational_of_dvd`,
  `oddDistinctHookRatio_nearly_rational`.
- **Minor-arc bound for $L_t(\mathrm{e}^{-z})$**: `oddDistinctHookRatio_minor_arc_bound`.

## Source correspondence

Source file: `main.tex`:
- `\label{KH3}` (L610–612): `scHookRatio_isBigO_inv_norm` (local `z → 0` bound),
  `scHookRatio_minor_arc_bound_even` (`O(x⁻¹)` for even `t`), `scHookRatio_minor_arc_bound`
  (repaired `O(x⁻²)` minor-arc bound for all `1 ≤ t`).
- `\label{nearlyrational}` (L633–640, proof L642–692): `oddDistinctHookRatio_rational_of_dvd`,
  `oddDistinctHookRatio_nearly_rational`.
- `\label{LH3}` (L694–698, proof L700–718): `oddDistinctHookRatio_minor_arc_bound` (repaired
  `O(x⁻ᶜ)` minor-arc bound).

## Formalization Notes

Discrepancies in Section 4.2–4.3 of `main.tex` (companion disproofs
in `ErrataAnalytic.lean`):
1. In `\label{nearlyrational}` (L637, L682–692), the denominator of the non-rational tail was
   printed as $1 - q^{2 j + \alpha}$ instead of $1 - q^{2 (j + \alpha)}$ (inherited from dropping
   the factor of $2$ in the exponent between L670 and L682); with the corrected leading exponents
   from `GeneratingFunctions.lean`, the prefactor exponent $K$ equals $2 \alpha$ for all
   $3 \nmid t$, where $\alpha = \lceil t / 3 \rceil = (t + 2) / 3$.
2. In `\label{LH3}` (L694–698, L717), the proof invokes a reversed inequality
   $1 / |z|^2 \ge 1 / (\delta^2 x^2)$ outside $R_\Delta$, and $|L_t(\mathrm{e}^{-z})| \ll |z|^{-C}$
   fails in general outside $R_\Delta$; the valid minor-arc bound used by Wright's circle method
   is $|L_t(\mathrm{e}^{-z})| \le C / x^c$ for $0 < x \le 1$.
Note also that `\label{KH3}` (L610–612) holds locally as $z \to 0$ (`scHookRatio_isBigO_inv_norm`),
while on the full minor arc $\Delta x \le |y| \le \pi$ for odd $t$ near $y = \pi / t$, we prove the
uniform $O(x^{-2})$ bound `scHookRatio_minor_arc_bound` used by Wright's circle method.
-/

@[expose] public section

open scoped BigOperators Finset Topology

namespace Papers.arxiv_2406_18480

/-! ### Section 1: Elementary Real-Exponential and Complex-Norm Helpers -/

private theorem norm_exp_neg_lt_one {z : ℂ} (hz : 0 < z.re) : ‖Complex.exp (-z)‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_lt_one_iff.mpr (by linarith)

private theorem one_sub_exp_neg_ge_half_mul {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) h1
  have h3 : u / 2 ≤ 1 - 1 / (1 + u) := by
    rw [one_sub_div (by linarith : (1 : ℝ) + u ≠ 0), add_sub_cancel_left]
    exact div_le_div_of_nonneg_left hu0.le (by linarith) (by linarith)
  linarith

private theorem exp_neg_div_one_sub_le_inv {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ≤ 1 / u := by
  have h1 : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  rw [div_le_div_iff₀ h1 hu, one_mul, Real.exp_neg]
  have hepos : 0 < Real.exp u := Real.exp_pos u
  have hmul : (Real.exp u)⁻¹ * u ≤ 1 - (Real.exp u)⁻¹ := by
    have h := mul_le_mul_of_nonneg_left (by linarith : u ≤ Real.exp u - 1) (inv_nonneg.mpr hepos.le)
    rwa [mul_sub, mul_one, inv_mul_cancel₀ hepos.ne'] at h
  exact hmul

private theorem one_sub_pow_ne_zero_of_pos {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - q ^ k ≠ 0 := fun h ↦ by
  have hlt : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [← sub_eq_zero.mp h, norm_one] at hlt; exact lt_irrefl 1 hlt

private theorem one_add_pow_ne_zero_of_pos {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 + q ^ k ≠ 0 := fun h ↦ by
  have hlt : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt

private theorem norm_t_mul_pow_div_one_sub_le {t : ℕ} (ht : 1 ≤ t) {z : ℂ} (hz : 0 < z.re) :
    ‖(t : ℂ) * Complex.exp (-z) ^ (2 * t) / (1 - Complex.exp (-z) ^ (2 * t))‖ ≤ 1 / (2 * z.re) := by
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 0 < 2 * (t : ℝ) * z.re := by positivity
  have hq2t : ‖Complex.exp (-z) ^ (2 * t)‖ = Real.exp (-(2 * (t : ℝ) * z.re)) := by
    rw [norm_pow, Complex.norm_exp, Complex.neg_re, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hden_pos : 0 < 1 - Real.exp (-(2 * (t : ℝ) * z.re)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden_le : 1 - Real.exp (-(2 * (t : ℝ) * z.re)) ≤ ‖1 - Complex.exp (-z) ^ (2 * t)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (-z) ^ (2 * t))
    rw [norm_one, hq2t] at htri; linarith
  rw [norm_div, norm_mul, Complex.norm_natCast, hq2t]
  calc
    (t : ℝ) * Real.exp (-(2 * (t : ℝ) * z.re)) / ‖1 - Complex.exp (-z) ^ (2 * t)‖
        ≤ (t : ℝ) * (Real.exp (-(2 * (t : ℝ) * z.re)) /
            (1 - Real.exp (-(2 * (t : ℝ) * z.re)))) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ ≤ (t : ℝ) * (1 / (2 * (t : ℝ) * z.re)) :=
          mul_le_mul_of_nonneg_left (exp_neg_div_one_sub_le_inv hu) htpos.le
    _ = 1 / (2 * z.re) := by field_simp [htpos.ne', hz.ne']

private theorem scHookRatio_odd_split {t : ℕ} (hodd : Odd t) {q : ℂ} (hq : ‖q‖ < 1) :
    scHookRatio t q = (t : ℂ) * q ^ (2 * t) / (1 - q ^ (2 * t)) + q ^ t / (1 + q ^ t) ^ 2 := by
  have ht : 1 ≤ t := hodd.pos
  have hden1 : 1 - q ^ (2 * t) ≠ 0 := one_sub_pow_ne_zero_of_pos hq (by omega)
  have hden2 : 1 + q ^ t ≠ 0 := one_add_pow_ne_zero_of_pos hq (by omega)
  have hq2 : q ^ (2 * t) = q ^ t * q ^ t := by rw [← pow_add]; congr 1; omega
  have htcast : ((t - 1 : ℕ) : ℂ) = (t : ℂ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
  rw [scHookRatio_eq_odd hodd hq, htcast]
  field_simp [hden1, hden2]
  rw [hq2]; ring

/-! ### Section 2: Minor-Arc and Local Bounds for $K_t(\mathrm{e}^{-z})$ (Lemma `KH3`) -/

/-- For even `t ≥ 1` and every `z : ℂ` with `0 < z.re`,
`‖scHookRatio t (Complex.exp (-z))‖ ≤ 1 / (2 * z.re)`. -/
theorem scHookRatio_minor_arc_bound_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t)
    (z : ℂ) (hz : 0 < z.re) :
    ‖scHookRatio t (Complex.exp (-z))‖ ≤ 1 / (2 * z.re) := by
  rw [scHookRatio_eq_even ht heven (norm_exp_neg_lt_one hz)]
  exact norm_t_mul_pow_div_one_sub_le ht hz

/-- Uniform minor-arc upper bound for `scHookRatio t (Complex.exp (-z))`: for every `t ≥ 1`, there
exists `C > 0` such that `‖scHookRatio t (Complex.exp (-z))‖ ≤ C / z.re ^ 2` for all `z : ℂ` with
`0 < z.re ≤ 1`. -/
theorem scHookRatio_minor_arc_bound {t : ℕ} (ht : 1 ≤ t) :
    ∃ C > 0, ∀ z : ℂ, 0 < z.re → z.re ≤ 1 →
      ‖scHookRatio t (Complex.exp (-z))‖ ≤ C / z.re ^ 2 := by
  rcases Nat.even_or_odd t with heven | hodd
  · refine ⟨1 / 2, by positivity, fun z hz hz1 ↦ ?_⟩
    have h1 := scHookRatio_minor_arc_bound_even ht heven z hz
    have h2 : 1 / (2 * z.re) ≤ (1 / 2) / z.re ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hz)]; nlinarith
    exact h1.trans h2
  · refine ⟨1 / 2 + 1 / ((t : ℝ) ^ 2) + 1 / (t : ℝ), by positivity, fun z hz hz1 ↦ ?_⟩
    set q : ℂ := Complex.exp (-z)
    have hq : ‖q‖ < 1 := norm_exp_neg_lt_one hz
    have hqt : ‖q ^ t‖ = Real.exp (-((t : ℝ) * z.re)) := by
      rw [norm_pow, Complex.norm_exp, Complex.neg_re, ← Real.exp_nat_mul]; ring_nf
    have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm1 : ‖(t : ℂ) * q ^ (2 * t) / (1 - q ^ (2 * t))‖ ≤ (1 / 2) / z.re ^ 2 := by
      refine (norm_t_mul_pow_div_one_sub_le ht hz).trans ?_
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hz)]; nlinarith
    have hterm2 : ‖q ^ t / (1 + q ^ t) ^ 2‖ ≤ (1 / (t : ℝ) ^ 2 + 1 / (t : ℝ)) / z.re ^ 2 := by
      rw [norm_div, hqt, norm_pow]
      set u : ℝ := (t : ℝ) * z.re
      have hu : 0 < u := by positivity
      have hpos : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have htri : 1 - Real.exp (-u) ≤ ‖1 + q ^ t‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (-(q ^ t))
        rw [sub_neg_eq_add, norm_one, norm_neg, hqt] at h; linarith
      have hfrac : Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 ≤ 1 / u ^ 2 + 1 / u := by
        have h1 : Real.exp (-u) / (1 - Real.exp (-u)) ≤ 1 / u := exp_neg_div_one_sub_le_inv hu
        have h2 : 1 / (1 - Real.exp (-u)) = 1 + Real.exp (-u) / (1 - Real.exp (-u)) := by
          field_simp [hpos.ne']; ring
        calc
          Real.exp (-u) / (1 - Real.exp (-u)) ^ 2
              = (Real.exp (-u) / (1 - Real.exp (-u))) * (1 / (1 - Real.exp (-u))) := by
                field_simp [hpos.ne']
          _ = (Real.exp (-u) / (1 - Real.exp (-u))) *
                (1 + Real.exp (-u) / (1 - Real.exp (-u))) := by rw [h2]
          _ ≤ (1 / u) * (1 + 1 / u) :=
                mul_le_mul h1 (by linarith) (by positivity) (by positivity)
          _ = 1 / u ^ 2 + 1 / u := by ring
      have hdom : 1 / u ^ 2 + 1 / u ≤ (1 / (t : ℝ) ^ 2 + 1 / (t : ℝ)) / z.re ^ 2 := by
        have h1 : 1 / ((t : ℝ) * z.re) ≤ (1 / (t : ℝ)) / z.re ^ 2 := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have h2 : 1 / ((t : ℝ) * z.re) ^ 2 = (1 / (t : ℝ) ^ 2) / z.re ^ 2 := by
          field_simp [htpos.ne', hz.ne']
        dsimp only [u]; rw [add_div]; linarith
      calc
        Real.exp (-u) / ‖1 + q ^ t‖ ^ 2
            ≤ Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hpos)
                (pow_le_pow_left₀ hpos.le htri 2)
        _ ≤ 1 / u ^ 2 + 1 / u := hfrac
        _ ≤ (1 / (t : ℝ) ^ 2 + 1 / (t : ℝ)) / z.re ^ 2 := hdom
    rw [scHookRatio_odd_split hodd hq]
    have htri := norm_add_le ((t : ℂ) * q ^ (2 * t) / (1 - q ^ (2 * t))) (q ^ t / (1 + q ^ t) ^ 2)
    have hadd : (1 / 2) / z.re ^ 2 + (1 / (t : ℝ) ^ 2 + 1 / (t : ℝ)) / z.re ^ 2 =
        (1 / 2 + 1 / (t : ℝ) ^ 2 + 1 / (t : ℝ)) / z.re ^ 2 := by ring
    linarith

private theorem tendsto_mul_scHookRatio_exp_neg {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto (fun z : ℂ ↦ z * scHookRatio t (Complex.exp (-z)))
      (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 (1 / 2 : ℂ)) := by
  have ht0 : (2 * t : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * t ≠ 0)
  have hexp_lim : Filter.Tendsto (fun z : ℂ ↦ (1 - Complex.exp (-(2 * t : ℂ) * z)) / z)
      (𝓝[≠] (0 : ℂ)) (𝓝 (2 * t : ℂ)) := by
    have hderiv : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (-(2 * t : ℂ) * z)) (2 * t : ℂ) 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ -(2 * t : ℂ) * z) (-(2 * t : ℂ)) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-(2 * t : ℂ))
      simpa using h1.cexp.const_sub (1 : ℂ)
    refine hderiv.tendsto_slope_zero.congr' (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hsub : 𝓝[{z : ℂ | 0 < z.re}] (0 : ℂ) ≤ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_mono 0 fun z hz h0 ↦ by
      subst h0; simp only [Set.mem_ofPred_eq, Complex.zero_re, lt_self_iff_false] at hz
  have hq2t_eq : ∀ z : ℂ, Complex.exp (-z) ^ (2 * t) = Complex.exp (-(2 * t : ℂ) * z) := fun z ↦ by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq2t_lim : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-(2 * t : ℂ) * z))
      (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 (1 : ℂ)) := by
    have hc : Continuous (fun z : ℂ ↦ Complex.exp (-(2 * t : ℂ) * z)) :=
      Complex.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hmain : Filter.Tendsto
      (fun z : ℂ ↦ (t : ℂ) * Complex.exp (-(2 * t : ℂ) * z) /
        ((1 - Complex.exp (-(2 * t : ℂ) * z)) / z))
      (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 (1 / 2 : ℂ)) := by
    have hdiv := ((tendsto_const_nhds (x := (t : ℂ))).mul hq2t_lim).div
      (hexp_lim.mono_left hsub) ht0
    have hval : (t : ℂ) * 1 / (2 * (t : ℂ)) = 1 / 2 := by
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      field_simp [ht']
    rwa [hval] at hdiv
  rcases Nat.even_or_odd t with heven | hodd
  · refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by subst h; simp at hz
    rw [scHookRatio_eq_even ht heven (norm_exp_neg_lt_one hz), hq2t_eq]
    field_simp [hz0]
  · have hqt_lim : Filter.Tendsto (fun z : ℂ ↦ Complex.exp (-z) ^ t)
        (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 (1 : ℂ)) := by
      have hc : Continuous (fun z : ℂ ↦ Complex.exp (-z) ^ t) :=
        (Complex.continuous_exp.comp continuous_neg).pow t
      simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    have hrem : Filter.Tendsto
        (fun z : ℂ ↦ z * (Complex.exp (-z) ^ t / (1 + Complex.exp (-z) ^ t) ^ 2))
        (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 (0 : ℂ)) := by
      have hid : Filter.Tendsto (fun z : ℂ ↦ z) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 (0 : ℂ)) :=
        (continuous_id.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      have hden : Filter.Tendsto (fun z : ℂ ↦ (1 + Complex.exp (-z) ^ t) ^ 2)
          (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 ((1 + 1 : ℂ) ^ 2)) :=
        (tendsto_const_nhds.add hqt_lim).pow 2
      simpa using hid.mul (hqt_lim.div hden (by norm_num))
    have hsum := hmain.add hrem
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by subst h; simp at hz
    rw [scHookRatio_odd_split hodd (norm_exp_neg_lt_one hz), mul_add, hq2t_eq]
    congr 1; field_simp [hz0]

/-- Local `O(‖z‖⁻¹)` bound for `scHookRatio t (Complex.exp (-z))` as `z → 0` in the right
half-plane `0 < z.re` (valid in all directions, including outside any Stolz sector `R_Δ`). -/
theorem scHookRatio_isBigO_inv_norm {t : ℕ} (ht : 1 ≤ t) :
    (fun z : ℂ ↦ scHookRatio t (Complex.exp (-z))) =O[𝓝[{z : ℂ | 0 < z.re}] 0]
      fun z : ℂ ↦ ‖z‖⁻¹ := by
  have hlim := tendsto_mul_scHookRatio_exp_neg ht
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  have hball := hlim.eventually (Metric.ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hball, self_mem_nhdsWithin] with z hzball hzpos
  change dist (z * scHookRatio t (Complex.exp (-z))) (1 / 2 : ℂ) < 1 / 2 at hzball
  rw [dist_eq_norm] at hzball
  have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hprod : ‖z * scHookRatio t (Complex.exp (-z))‖ ≤ 1 := by
    have htri := norm_le_norm_sub_add (z * scHookRatio t (Complex.exp (-z))) (1 / 2 : ℂ)
    rw [hnorm_half] at htri; linarith
  have hz0 : 0 < ‖z‖ := norm_pos_iff.mpr fun h ↦ by subst h; simp at hzpos
  rw [norm_mul] at hprod
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hz0.le), one_mul, ← one_div, le_div_iff₀ hz0]
  linarith

/-! ### Section 3: Minor-Arc Polynomial Bound for $L_t(\mathrm{e}^{-z})$ (Repaired Lemma `LH3`) -/

private theorem norm_Fabc_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (c : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖Fabc a b c q‖ ≤ 1 / (1 - ‖q‖) ^ (c + 1) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hqa : ‖q‖ ^ a < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hdom : Summable fun m : ℕ ↦ (‖q‖ ^ a) ^ m * ((1 - ‖q‖) ^ c)⁻¹ :=
    (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) a) hqa).mul_right _
  have hle : ∀ m : ℕ,
      ‖q ^ (a * m) / TauCeti.qPochhammer (-q ^ (2 * m + b)) (q ^ 2) c‖ ≤
        (‖q‖ ^ a) ^ m * ((1 - ‖q‖) ^ c)⁻¹ := fun m ↦ by
    rw [norm_div, norm_pow, pow_mul, div_eq_mul_inv]
    have hpos : 0 < (1 - ‖q‖) ^ c := pow_pos h1q c
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (lt_of_lt_of_le hpos (norm_qPochhammer_neg_pow_ge hb m c hq)) hpos).mpr
        (norm_qPochhammer_neg_pow_ge hb m c hq))
      (pow_nonneg (pow_nonneg (norm_nonneg q) a) m)
  have hnorm_sum : Summable fun m : ℕ ↦
      ‖q ^ (a * m) / TauCeti.qPochhammer (-q ^ (2 * m + b)) (q ^ 2) c‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hdom
  calc
    ‖Fabc a b c q‖
        ≤ ∑' m : ℕ, ‖q ^ (a * m) / TauCeti.qPochhammer (-q ^ (2 * m + b)) (q ^ 2) c‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (‖q‖ ^ a) ^ m * ((1 - ‖q‖) ^ c)⁻¹ := hnorm_sum.tsum_le_tsum hle hdom
    _ = (1 - ‖q‖ ^ a)⁻¹ * ((1 - ‖q‖) ^ c)⁻¹ := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) a) hqa]
    _ ≤ (1 - ‖q‖)⁻¹ * ((1 - ‖q‖) ^ c)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg h1q.le c))
          have hpow : ‖q‖ ^ a ≤ ‖q‖ :=
            (pow_le_pow_of_le_one (norm_nonneg q) hq.le ha).trans_eq (pow_one _)
          exact inv_anti₀ h1q (by linarith)
    _ = 1 / (1 - ‖q‖) ^ (c + 1) := by field_simp [h1q.ne']; ring

private theorem norm_qBinom_le_choose {q : ℂ} (hq : ‖q‖ ≤ 1) (n k : ℕ) :
    ‖QAnalogue.qBinom q n k‖ ≤ (n.choose k : ℝ) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ', Nat.choose_succ_succ, Nat.cast_add]
      calc
        ‖QAnalogue.qBinom q n (k + 1) + q ^ (n - k) * QAnalogue.qBinom q n k‖
            ≤ ‖QAnalogue.qBinom q n (k + 1)‖ + ‖q ^ (n - k) * QAnalogue.qBinom q n k‖ :=
              norm_add_le _ _
        _ ≤ (n.choose (k + 1) : ℝ) + ‖q‖ ^ (n - k) * ‖QAnalogue.qBinom q n k‖ := by
              rw [norm_mul, norm_pow]; linarith [ih (k + 1)]
        _ ≤ (n.choose (k + 1) : ℝ) + 1 * (n.choose k : ℝ) := by
              gcongr
              · exact pow_le_one₀ (norm_nonneg q) hq
              · exact ih k
        _ = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by ring

private theorem norm_Fabc_exp_neg_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (c : ℕ)
    {z : ℂ} (hz : 0 < z.re) (hz1 : z.re ≤ 1) :
    ‖Fabc a b c (Complex.exp (-z))‖ ≤ (2 : ℝ) ^ (c + 1) / z.re ^ (c + 1) := by
  have hq : ‖Complex.exp (-z)‖ < 1 := norm_exp_neg_lt_one hz
  have hge : z.re / 2 ≤ 1 - ‖Complex.exp (-z)‖ := by
    rw [Complex.norm_exp, Complex.neg_re]; exact one_sub_exp_neg_ge_half_mul hz hz1
  calc
    ‖Fabc a b c (Complex.exp (-z))‖ ≤ 1 / (1 - ‖Complex.exp (-z)‖) ^ (c + 1) :=
      norm_Fabc_le ha hb c hq
    _ ≤ 1 / (z.re / 2) ^ (c + 1) :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos (by linarith) _)
        (pow_le_pow_left₀ (by linarith) hge _)
    _ = (2 : ℝ) ^ (c + 1) / z.re ^ (c + 1) := by rw [div_pow, one_div_div]

private theorem norm_term_le_pow_inv {E n l a b c N : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c ≤ N)
    {z : ℂ} (hz : 0 < z.re) (hz1 : z.re ≤ 1) :
    ‖Complex.exp (-z) ^ E * QAnalogue.qBinom (Complex.exp (-z) ^ 2) n l *
        Fabc a b c (Complex.exp (-z))‖ ≤
      ((n.choose l : ℝ) * (2 : ℝ) ^ (N + 1)) / z.re ^ (N + 1) := by
  have hq : ‖Complex.exp (-z)‖ < 1 := norm_exp_neg_lt_one hz
  have hq2 : ‖Complex.exp (-z) ^ 2‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le
  rw [norm_mul, norm_mul, norm_pow]
  have hpow : ‖Complex.exp (-z)‖ ^ E ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
  have hbin : ‖QAnalogue.qBinom (Complex.exp (-z) ^ 2) n l‖ ≤ (n.choose l : ℝ) :=
    norm_qBinom_le_choose hq2 n l
  have hF : ‖Fabc a b c (Complex.exp (-z))‖ ≤ (2 : ℝ) ^ (c + 1) / z.re ^ (c + 1) :=
    norm_Fabc_exp_neg_le ha hb c hz hz1
  have hmono : (2 : ℝ) ^ (c + 1) / z.re ^ (c + 1) ≤ (2 : ℝ) ^ (N + 1) / z.re ^ (N + 1) := by
    rw [← div_pow, ← div_pow]
    have hge1 : (1 : ℝ) ≤ 2 / z.re := by rw [le_div_iff₀ hz]; linarith
    exact pow_le_pow_right₀ hge1 (by omega)
  calc
    ‖Complex.exp (-z)‖ ^ E * ‖QAnalogue.qBinom (Complex.exp (-z) ^ 2) n l‖ *
        ‖Fabc a b c (Complex.exp (-z))‖
        ≤ 1 * (n.choose l : ℝ) * ((2 : ℝ) ^ (N + 1) / z.re ^ (N + 1)) := by
          gcongr; exact hF.trans hmono
    _ = ((n.choose l : ℝ) * (2 : ℝ) ^ (N + 1)) / z.re ^ (N + 1) := by ring

/-- Repaired minor-arc polynomial bound (Lemma `LH3`): for every `t ≥ 1`, there exist `C > 0` and
`c : ℕ` such that `‖oddDistinctHookRatio t (Complex.exp (-z))‖ ≤ C / z.re ^ c` for all `z : ℂ`
with `0 < z.re ≤ 1`. -/
theorem oddDistinctHookRatio_minor_arc_bound {t : ℕ} (ht : 1 ≤ t) :
    ∃ C > 0, ∃ c : ℕ, ∀ z : ℂ, 0 < z.re → z.re ≤ 1 →
      ‖oddDistinctHookRatio t (Complex.exp (-z))‖ ≤ C / z.re ^ c := by
  rcases Nat.even_or_odd t with heven | hodd
  · have ht2 : 2 ≤ t := by rcases heven with ⟨r, rfl⟩; omega
    let S₁ : ℝ := ∑ k ∈ Finset.range ((t + 2) / 6),
      ((((t - 2 * k - 2) / 2).choose (2 * k + 1) : ℝ) * (2 : ℝ) ^ (t + 1))
    let S₂ : ℝ := ∑ k ∈ Finset.range ((t + 4) / 6),
      ((((t - 2 * k - 2) / 2).choose (2 * k) : ℝ) * (2 : ℝ) ^ (t + 1))
    refine ⟨1 + S₁ + S₂, by dsimp [S₁, S₂]; positivity, t + 1, fun z hz hz1 ↦ ?_⟩
    rw [oddDistinctHookRatio_eq_even ht2 heven (norm_exp_neg_lt_one hz)]
    have hs1 : ‖∑ k ∈ Finset.range ((t + 2) / 6),
          Complex.exp (-z) ^ (t + 4 * k ^ 2 + 2 * k) *
            QAnalogue.qBinom (Complex.exp (-z) ^ 2) ((t - 2 * k - 2) / 2) (2 * k + 1) *
            Fabc (2 * (2 * k + 2)) 1 ((t - 2 * k) / 2) (Complex.exp (-z))‖ ≤
        S₁ / z.re ^ (t + 1) := by
      dsimp only [S₁]; rw [Finset.sum_div]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        norm_term_le_pow_inv (by omega) le_rfl (by omega) hz hz1)
    have hs2 : ‖∑ k ∈ Finset.range ((t + 4) / 6),
          Complex.exp (-z) ^ (t + 4 * k ^ 2 + 2 * k + 1) *
            QAnalogue.qBinom (Complex.exp (-z) ^ 2) ((t - 2 * k - 2) / 2) (2 * k) *
            Fabc (2 * (2 * k + 1)) 3 ((t - 2 * k) / 2) (Complex.exp (-z))‖ ≤
        S₂ / z.re ^ (t + 1) := by
      dsimp only [S₂]; rw [Finset.sum_div]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        norm_term_le_pow_inv (by omega) (by omega) (by omega) hz hz1)
    have hpos : 0 ≤ (1 : ℝ) / z.re ^ (t + 1) := by positivity
    have htri := norm_add_le
      (∑ k ∈ Finset.range ((t + 2) / 6),
        Complex.exp (-z) ^ (t + 4 * k ^ 2 + 2 * k) *
          QAnalogue.qBinom (Complex.exp (-z) ^ 2) ((t - 2 * k - 2) / 2) (2 * k + 1) *
          Fabc (2 * (2 * k + 2)) 1 ((t - 2 * k) / 2) (Complex.exp (-z)))
      (∑ k ∈ Finset.range ((t + 4) / 6),
        Complex.exp (-z) ^ (t + 4 * k ^ 2 + 2 * k + 1) *
          QAnalogue.qBinom (Complex.exp (-z) ^ 2) ((t - 2 * k - 2) / 2) (2 * k) *
          Fabc (2 * (2 * k + 1)) 3 ((t - 2 * k) / 2) (Complex.exp (-z)))
    rw [add_div, add_div]; linarith
  · let S₁ : ℝ := ∑ k ∈ Finset.range ((t + 5) / 6),
      ((((t - 2 * k - 1) / 2).choose (2 * k) : ℝ) * (2 : ℝ) ^ (t + 2))
    let S₂ : ℝ := ∑ k ∈ Finset.range ((t + 1) / 6),
      ((((t - 2 * k - 3) / 2).choose (2 * k + 1) : ℝ) * (2 : ℝ) ^ (t + 2))
    refine ⟨1 + S₁ + S₂, by dsimp [S₁, S₂]; positivity, t + 2, fun z hz hz1 ↦ ?_⟩
    rw [oddDistinctHookRatio_eq_odd hodd (norm_exp_neg_lt_one hz)]
    have hs1 : ‖∑ k ∈ Finset.range ((t + 5) / 6),
          Complex.exp (-z) ^ (t + 4 * k ^ 2 - 2 * k) *
            QAnalogue.qBinom (Complex.exp (-z) ^ 2) ((t - 2 * k - 1) / 2) (2 * k) *
            Fabc (2 * (2 * k + 1)) 1 ((t - 2 * k + 1) / 2) (Complex.exp (-z))‖ ≤
        S₁ / z.re ^ (t + 2) := by
      dsimp only [S₁]; rw [Finset.sum_div]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        norm_term_le_pow_inv (by omega) le_rfl (by omega) hz hz1)
    have hs2 : ‖∑ k ∈ Finset.range ((t + 1) / 6),
          Complex.exp (-z) ^ (t + 4 * k ^ 2 + 6 * k + 3) *
            QAnalogue.qBinom (Complex.exp (-z) ^ 2) ((t - 2 * k - 3) / 2) (2 * k + 1) *
            Fabc (2 * (2 * k + 2)) 3 ((t - 2 * k - 1) / 2) (Complex.exp (-z))‖ ≤
        S₂ / z.re ^ (t + 2) := by
      dsimp only [S₂]; rw [Finset.sum_div]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        norm_term_le_pow_inv (by omega) (by omega) (by omega) hz hz1)
    have hpos : 0 ≤ (1 : ℝ) / z.re ^ (t + 2) := by positivity
    have htri := norm_add_le
      (∑ k ∈ Finset.range ((t + 5) / 6),
        Complex.exp (-z) ^ (t + 4 * k ^ 2 - 2 * k) *
          QAnalogue.qBinom (Complex.exp (-z) ^ 2) ((t - 2 * k - 1) / 2) (2 * k) *
          Fabc (2 * (2 * k + 1)) 1 ((t - 2 * k + 1) / 2) (Complex.exp (-z)))
      (∑ k ∈ Finset.range ((t + 1) / 6),
        Complex.exp (-z) ^ (t + 4 * k ^ 2 + 6 * k + 3) *
          QAnalogue.qBinom (Complex.exp (-z) ^ 2) ((t - 2 * k - 3) / 2) (2 * k + 1) *
          Fabc (2 * (2 * k + 2)) 3 ((t - 2 * k - 1) / 2) (Complex.exp (-z)))
    rw [add_div, add_div]; linarith

/-! ### Section 4: Rationality and Near-Rationality of $L_t(q)$ (Proposition `nearlyrational`) -/

private def IsDiskRational (f : ℂ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, (∀ q : ℂ, ‖q‖ < 1 → Q.eval q ≠ 0) ∧
    ∀ q : ℂ, ‖q‖ < 1 → f q = P.eval q / Q.eval q

private theorem isDiskRational_zero : IsDiskRational (fun _ ↦ 0) :=
  ⟨0, 1, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private theorem isDiskRational_poly (P : Polynomial ℂ) : IsDiskRational (fun q ↦ P.eval q) :=
  ⟨P, 1, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

private theorem isDiskRational_add {f g : ℂ → ℂ} (hf : IsDiskRational f) (hg : IsDiskRational g) :
    IsDiskRational (fun q ↦ f q + g q) := by
  rcases hf with ⟨P₁, Q₁, hQ₁, hf⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, hg⟩
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, fun q hq ↦ by
    rw [Polynomial.eval_mul]; exact mul_ne_zero (hQ₁ q hq) (hQ₂ q hq), fun q hq ↦ ?_⟩
  dsimp only
  rw [hf q hq, hg q hq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_mul]
  field_simp [hQ₁ q hq, hQ₂ q hq]

private theorem isDiskRational_mul {f g : ℂ → ℂ} (hf : IsDiskRational f) (hg : IsDiskRational g) :
    IsDiskRational (fun q ↦ f q * g q) := by
  rcases hf with ⟨P₁, Q₁, hQ₁, hf⟩
  rcases hg with ⟨P₂, Q₂, hQ₂, hg⟩
  refine ⟨P₁ * P₂, Q₁ * Q₂, fun q hq ↦ by
    rw [Polynomial.eval_mul]; exact mul_ne_zero (hQ₁ q hq) (hQ₂ q hq), fun q hq ↦ ?_⟩
  dsimp only
  rw [hf q hq, hg q hq, Polynomial.eval_mul, Polynomial.eval_mul]
  field_simp [hQ₁ q hq, hQ₂ q hq]

private theorem isDiskRational_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsDiskRational (f i)) :
    IsDiskRational (fun q ↦ ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiskRational_zero
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using isDiskRational_add h1 h2

private theorem isDiskRational_congr {f g : ℂ → ℂ} (h : ∀ q : ℂ, ‖q‖ < 1 → f q = g q)
    (hg : IsDiskRational g) : IsDiskRational f := by
  rcases hg with ⟨P, Q, hQ, hg⟩
  exact ⟨P, Q, hQ, fun q hq ↦ (h q hq).trans (hg q hq)⟩

private theorem isDiskRational_inv_one_add_pow {r : ℕ} (hr : 1 ≤ r) :
    IsDiskRational (fun q ↦ (1 + q ^ r)⁻¹) := by
  refine ⟨1, 1 + Polynomial.X ^ r, fun q hq ↦ ?_, fun q _ ↦ by simp [one_div]⟩
  simpa using one_add_pow_ne_zero_of_pos hq hr

private theorem isDiskRational_inv_qPochhammer_sq (d : ℕ) :
    IsDiskRational (fun q ↦ (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹) := by
  let Q : Polynomial ℂ :=
    TauCeti.qPochhammer ((Polynomial.X : Polynomial ℂ) ^ 2) (Polynomial.X ^ 2) d
  have hQeval : ∀ q : ℂ, Q.eval q = TauCeti.qPochhammer (q ^ 2) (q ^ 2) d := fun q ↦ by
    change (Polynomial.evalRingHom q) Q = _; simp [Q, TauCeti.map_qPochhammer]
  refine ⟨1, Q, fun q hq ↦ ?_, fun q _ ↦ by rw [Polynomial.eval_one, hQeval, one_div]⟩
  rw [hQeval]
  exact QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero) d

private theorem isDiskRational_pow_mul_qBinom (E n l : ℕ) :
    IsDiskRational (fun q ↦ q ^ E * QAnalogue.qBinom (q ^ 2) n l) := by
  refine isDiskRational_congr (g := fun q ↦
    ((Polynomial.X : Polynomial ℂ) ^ E * QAnalogue.qBinom (Polynomial.X ^ 2) n l).eval q)
    (fun q _ ↦ ?_) (isDiskRational_poly _)
  change _ = (Polynomial.evalRingHom q) _
  rw [map_mul, map_pow, QAnalogue.map_qBinom]; simp

private theorem norm_prod_Icc_one_sub_le (d j : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∏ r ∈ Finset.Icc 1 d, ‖1 - q ^ (2 * (j + r))‖ ≤ (2 : ℝ) ^ d := by
  calc
    ∏ r ∈ Finset.Icc 1 d, ‖1 - q ^ (2 * (j + r))‖
        ≤ ∏ _r ∈ Finset.Icc 1 d, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ by
            have hlt : ‖q ^ (2 * (j + r))‖ ≤ 1 := by
              rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
            linarith [norm_sub_le (1 : ℂ) (q ^ (2 * (j + r))), norm_one (α := ℂ)]
    _ = (2 : ℝ) ^ d := by simp [Nat.card_Icc]

private theorem Fabc_eq_tsum_prod {A : ℕ} (hA : 1 ≤ A) (b d : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Fabc (2 * A) (2 * b + 1) (d + 1) q =
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ *
        ∑' j : ℕ,
          (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) *
            (-q ^ (2 * b + 1)) ^ j / (1 - q ^ (2 * (j + A))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hqd_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) d ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 d
  have hinner : ∀ m : ℕ,
      1 / TauCeti.qPochhammer (-q ^ (2 * m + (2 * b + 1))) (q ^ 2) (d + 1) =
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ *
          ∑' j : ℕ, (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) *
            (-q ^ (2 * m + (2 * b + 1))) ^ j := fun m ↦ by
    have ht : ‖-q ^ (2 * m + (2 * b + 1))‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hqb := QCalculus.tsum_qPochhammer_add_div_self_mul_pow d hq2 ht
    have hterm : ∀ j : ℕ,
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (d + j) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) j =
          ∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r))) := fun j ↦ by
      have hqj_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) j ≠ 0 :=
        QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 j
      rw [show d + j = j + d by omega, TauCeti.qPochhammer_add (q ^ 2) (q ^ 2) j d,
        mul_div_cancel_left₀ _ hqj_ne, TauCeti.qPochhammer_def]
      refine Finset.prod_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ ⟨r - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega),
          by have := Finset.mem_Icc.mp hr; omega⟩)
        fun k _ ↦ by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 2; ring
    have hqb' : TauCeti.qPochhammer (q ^ 2) (q ^ 2) d /
          TauCeti.qPochhammer (-q ^ (2 * m + (2 * b + 1))) (q ^ 2) (d + 1) =
        ∑' j : ℕ, (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) *
          (-q ^ (2 * m + (2 * b + 1))) ^ j := by
      rw [← hqb]; exact tsum_congr fun j ↦ by rw [hterm j]
    rw [← hqb', inv_mul_eq_div, div_div_cancel_left₀ hqd_ne, one_div]
  let f : ℕ → ℕ → ℂ := fun m j ↦
    q ^ (2 * A * m) * ((∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) *
      (-q ^ (2 * m + (2 * b + 1))) ^ j)
  have hf_bound : ∀ m j : ℕ, ‖f m j‖ ≤ (2 : ℝ) ^ d * (‖q‖ ^ (2 * A)) ^ m * ‖q‖ ^ j := fun m j ↦ by
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_neg, norm_pow, norm_prod, pow_mul]
    have hprod := norm_prod_Icc_one_sub_le d j hq
    have hpow2 : (‖q‖ ^ (2 * m + (2 * b + 1))) ^ j ≤ ‖q‖ ^ j :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg q) _)
        ((pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)).trans_eq (pow_one _)) j
    calc
      (‖q‖ ^ (2 * A)) ^ m * ((∏ r ∈ Finset.Icc 1 d, ‖1 - q ^ (2 * (j + r))‖) *
          (‖q‖ ^ (2 * m + (2 * b + 1))) ^ j)
          ≤ (‖q‖ ^ (2 * A)) ^ m * ((2 : ℝ) ^ d * ‖q‖ ^ j) := by gcongr
      _ = (2 : ℝ) ^ d * (‖q‖ ^ (2 * A)) ^ m * ‖q‖ ^ j := by ring
  have hqa : ‖q‖ ^ (2 * A) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hprod_sum : Summable (Function.uncurry f) := by
    have hdom : Summable fun x : ℕ × ℕ ↦ ((2 : ℝ) ^ d * (‖q‖ ^ (2 * A)) ^ x.1) * ‖q‖ ^ x.2 := by
      rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
      refine ⟨fun m ↦ (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        ((2 : ℝ) ^ d * (‖q‖ ^ (2 * A)) ^ m), ?_⟩
      simp_rw [tsum_mul_left]
      exact ((summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) _) hqa).mul_left
        ((2 : ℝ) ^ d)).mul_right _
    exact Summable.of_norm_bounded hdom fun ⟨m, j⟩ ↦ hf_bound m j
  have hrow : ∀ m : ℕ,
      q ^ (2 * A * m) / TauCeti.qPochhammer (-q ^ (2 * m + (2 * b + 1))) (q ^ 2) (d + 1) =
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ * ∑' j : ℕ, f m j := fun m ↦ by
    rw [div_eq_mul_one_div, hinner m, ← mul_assoc, mul_comm (q ^ (2 * A * m)), mul_assoc,
      ← tsum_mul_left]
  have hcol : ∀ j : ℕ,
      ∑' m : ℕ, f m j =
        (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) *
          (-q ^ (2 * b + 1)) ^ j / (1 - q ^ (2 * (j + A))) := fun j ↦ by
    have hrewrite : ∀ m : ℕ, f m j =
        ((∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) * (-q ^ (2 * b + 1)) ^ j) *
          (q ^ (2 * (j + A))) ^ m := fun m ↦ by
      dsimp only [f]
      rw [pow_add q (2 * m) (2 * b + 1), show -(q ^ (2 * m) * q ^ (2 * b + 1)) =
        q ^ (2 * m) * (-q ^ (2 * b + 1)) by ring, mul_pow, ← pow_mul, ← pow_mul]
      calc
        q ^ (2 * A * m) * ((∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) *
            (q ^ (2 * m * j) * (-q ^ (2 * b + 1)) ^ j))
            = (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) * (-q ^ (2 * b + 1)) ^ j *
                (q ^ (2 * A * m) * q ^ (2 * m * j)) := by ring
        _ = (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) * (-q ^ (2 * b + 1)) ^ j *
              q ^ (2 * (j + A) * m) := by rw [← pow_add, show 2 * A * m + 2 * m * j =
                2 * (j + A) * m by ring]
    simp_rw [hrewrite, tsum_mul_left]
    have hqja : ‖q ^ (2 * (j + A))‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [tsum_geometric_of_norm_lt_one hqja, div_eq_mul_inv]
  rw [Fabc_def]
  simp_rw [hrow, tsum_mul_left]
  rw [← hprod_sum.tsum_comm]
  congr 1
  exact tsum_congr hcol

private theorem isDiskRational_Fabc_of_le {A d : ℕ} (hA1 : 1 ≤ A) (hAd : A ≤ d) (b : ℕ) :
    IsDiskRational (fun q ↦ Fabc (2 * A) (2 * b + 1) (d + 1) q) := by
  let S : Finset ℕ := (Finset.Icc 1 d).erase A
  let Ppoly : Polynomial (Polynomial ℂ) :=
    ∏ r ∈ S, (1 - Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ (2 * r)) * Polynomial.X)
  have hP_eval : ∀ (q : ℂ) (j : ℕ),
      (Ppoly.map (Polynomial.evalRingHom q)).eval (q ^ (2 * j)) =
        ∏ r ∈ S, (1 - q ^ (2 * (j + r))) := fun q j ↦ by
    dsimp only [Ppoly]
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_pow]
    rw [← pow_add, show 2 * r + 2 * j = 2 * (j + r) by ring]
  let N : ℕ := Ppoly.natDegree + 1
  have hsum_eq : ∀ q : ℂ, ‖q‖ < 1 →
      Fabc (2 * A) (2 * b + 1) (d + 1) q =
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ *
          ∑ i ∈ Finset.range N,
            (Ppoly.coeff i).eval q * (1 + q ^ (2 * (i + b) + 1))⁻¹ := by
    intro q hq
    rw [Fabc_eq_tsum_prod hA1 b d hq]
    congr 1
    have hA_mem : A ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hA1, hAd⟩
    have hcancel : ∀ j : ℕ,
        (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) * (-q ^ (2 * b + 1)) ^ j /
            (1 - q ^ (2 * (j + A))) =
          ∑ i ∈ Finset.range N, (Ppoly.coeff i).eval q * (-q ^ (2 * (i + b) + 1)) ^ j := by
      intro j
      rw [← Finset.mul_prod_erase _ _ hA_mem, mul_assoc,
        mul_div_cancel_left₀ _ (one_sub_pow_ne_zero_of_pos hq (by omega)),
        ← hP_eval q j, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt
          Polynomial.natDegree_map_le (Nat.lt_succ_self _)),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, mul_assoc]
      congr 1
      rw [← pow_mul, show q ^ (2 * j * i) = (q ^ (2 * i)) ^ j by
        rw [← pow_mul]; congr 1; ring, ← mul_pow]
      congr 1; rw [mul_neg, ← pow_add]; congr 2; ring
    simp_rw [hcancel]
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tsum_mul_left]
      have hlt : ‖-q ^ (2 * (i + b) + 1)‖ < 1 := by
        rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      rw [tsum_geometric_of_norm_lt_one hlt, sub_neg_eq_add]
    · intro i _
      have hlt : ‖-q ^ (2 * (i + b) + 1)‖ < 1 := by
        rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
      exact (summable_geometric_of_norm_lt_one hlt).mul_left _
  refine isDiskRational_congr hsum_eq ?_
  refine isDiskRational_mul (isDiskRational_inv_qPochhammer_sq d) ?_
  refine isDiskRational_sum (Finset.range N) _ fun i _ ↦ ?_
  exact isDiskRational_mul (isDiskRational_poly (Ppoly.coeff i))
    (isDiskRational_inv_one_add_pow (by omega))

private theorem two_mul_sum_Icc (d : ℕ) : 2 * ∑ s ∈ Finset.Icc 1 d, s = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring

private noncomputable def case2Poly (b d : ℕ) : Polynomial (Polynomial ℂ) :=
  Polynomial.X ^ b *
    ∏ s ∈ Finset.Icc 1 d, (Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ (2 * s)) - Polynomial.X)

private theorem case2Poly_eval_pow (b d : ℕ) (q : ℂ) (j : ℕ) :
    q ^ ((d + 2 * b) * (d + 1)) * q ^ (2 * b * j) *
        (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) =
      ((case2Poly b d).map (Polynomial.evalRingHom q)).eval (q ^ (2 * (j + (d + 1)))) := by
  dsimp only [case2Poly]
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod]
  have hprod_eq :
      (∏ s ∈ Finset.Icc 1 d,
          ((Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ (2 * s)) - Polynomial.X).map
            (Polynomial.evalRingHom q)).eval (q ^ (2 * (j + (d + 1))))) =
        q ^ (d * (d + 1)) * ∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r))) := by
    have hq_d : q ^ (d * (d + 1)) = ∏ s ∈ Finset.Icc 1 d, q ^ (2 * s) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, two_mul_sum_Icc]
    have hprod_rev :
        ∏ s ∈ Finset.Icc 1 d, q ^ (2 * s) = ∏ r ∈ Finset.Icc 1 d, q ^ (2 * (d + 1 - r)) :=
      Finset.prod_bij (fun s _ ↦ d + 1 - s)
        (fun s hs ↦ by have := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun s₁ h₁ s₂ h₂ heq ↦ by
          have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
        (fun r hr ↦ ⟨d + 1 - r, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega),
          by have := Finset.mem_Icc.mp hr; omega⟩)
        fun s hs ↦ by have := Finset.mem_Icc.mp hs; congr 2; omega
    rw [hq_d, hprod_rev, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun s _ ↦ d + 1 - s)
      (fun s hs ↦ by have := Finset.mem_Icc.mp hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun s₁ h₁ s₂ h₂ heq ↦ by
        have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
      (fun r hr ↦ ⟨d + 1 - r, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hr; omega),
        by have := Finset.mem_Icc.mp hr; omega⟩)
      fun s hs ↦ ?_
    have hs' := Finset.mem_Icc.mp hs
    simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_pow]
    rw [show d + 1 - (d + 1 - s) = s by omega, mul_sub, mul_one, ← pow_add,
      show 2 * s + 2 * (j + (d + 1 - s)) = 2 * (j + (d + 1)) by omega]
  rw [hprod_eq, ← mul_assoc, ← pow_mul, ← pow_add, ← pow_add]
  congr 2; ring

private theorem case2Poly_eval_one (b d : ℕ) (q : ℂ) :
    ((case2Poly b d).map (Polynomial.evalRingHom q)).eval 1 =
      (-1 : ℂ) ^ d * TauCeti.qPochhammer (q ^ 2) (q ^ 2) d := by
  dsimp only [case2Poly]
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow, one_mul,
    Polynomial.eval_prod, TauCeti.qPochhammer_def]
  have hpow_d : (-1 : ℂ) ^ d = ∏ _k ∈ Finset.range d, (-1 : ℂ) := by simp
  rw [hpow_d, ← Finset.prod_mul_distrib]
  refine Finset.prod_bij (fun s _ ↦ s - 1)
    (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
    (fun s₁ h₁ s₂ h₂ heq ↦ by
      have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
      by omega⟩)
    fun s hs ↦ ?_
  have hs' := Finset.mem_Icc.mp hs
  simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_evalRingHom, Polynomial.eval_pow]
  rw [← pow_mul, ← pow_add, show 2 + 2 * (s - 1) = 2 * s by omega]; ring

private theorem case2Poly_div_sub (b d : ℕ) (q Y : ℂ) (hY : 1 - Y ≠ 0) :
    ((case2Poly b d).map (Polynomial.evalRingHom q)).eval Y / (1 - Y) -
        ((case2Poly b d).map (Polynomial.evalRingHom q)).eval 1 * Y / (1 - Y) =
      ((case2Poly b d).map (Polynomial.evalRingHom q)).eval 1 -
        ∑ i ∈ Finset.range ((case2Poly b d).natDegree + 1),
          ((case2Poly b d).coeff i).eval q * ∑ u ∈ Finset.range i, Y ^ u := by
  set H := case2Poly b d
  have h1 : (H.map (Polynomial.evalRingHom q)).eval Y -
        (H.map (Polynomial.evalRingHom q)).eval 1 =
      -(1 - Y) * ∑ i ∈ Finset.range (H.natDegree + 1),
        (H.coeff i).eval q * ∑ u ∈ Finset.range i, Y ^ u := by
    have hdeg : (H.map (Polynomial.evalRingHom q)).natDegree < H.natDegree + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
    rw [Polynomial.eval_eq_sum_range' hdeg, Polynomial.eval_eq_sum_range' hdeg,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, one_pow, mul_one]
    have hgeom : (∑ u ∈ Finset.range i, Y ^ u) * (Y - 1) = Y ^ i - 1 := geom_sum_mul Y i
    linear_combination -(H.coeff i).eval q * hgeom
  rw [← sub_div, div_eq_iff hY]
  linear_combination h1

private theorem case2_tsum_eq (b d : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    q ^ ((d + 2 * b + 1) * (d + 1)) * Fabc (2 * (d + 1)) (2 * b + 1) (d + 1) q +
        q ^ (2 * (d + 1)) *
          ∑' j : ℕ, (-q) ^ (3 * j + (d + 1)) / (1 - q ^ (2 * (j + (d + 1)))) =
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ * q ^ (d + 1) *
        ((((case2Poly b d).map (Polynomial.evalRingHom q)).eval 1) * (1 + q)⁻¹ -
          ∑ i ∈ Finset.range ((case2Poly b d).natDegree + 1),
            ((case2Poly b d).coeff i).eval q *
              ∑ u ∈ Finset.range i, q ^ (2 * (d + 1) * u) * (1 + q ^ (2 * u + 1))⁻¹) := by
  let α : ℕ := d + 1
  let H := case2Poly b d
  let N : ℕ := H.natDegree + 1
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hqd_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) d ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 d
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hden_ge : ∀ j : ℕ, 1 - ‖q‖ ≤ ‖1 - q ^ (2 * (j + α))‖ := fun j ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) (q ^ (2 * (j + α)))
    have hpow : ‖q ^ (2 * (j + α))‖ ≤ ‖q‖ := by
      rw [norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)).trans_eq (pow_one _)
    rw [norm_one] at htri; linarith
  have hsum_tail : Summable fun j : ℕ ↦ (-q) ^ (3 * j + α) / (1 - q ^ (2 * (j + α))) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (1 - ‖q‖)⁻¹) fun j ↦ ?_
    rw [norm_div, norm_pow, norm_neg, div_eq_mul_inv]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
      (inv_anti₀ h1q (hden_ge j)) (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg (norm_nonneg q) j)
  have hsum_F : Summable fun j : ℕ ↦
      (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) * (-q ^ (2 * b + 1)) ^ j /
        (1 - q ^ (2 * (j + α))) := by
    refine Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ((2 : ℝ) ^ d)).mul_right
        (1 - ‖q‖)⁻¹) fun j ↦ ?_
    rw [norm_div, norm_mul, norm_prod, norm_pow, norm_neg, norm_pow, div_eq_mul_inv]
    have hpow : (‖q‖ ^ (2 * b + 1)) ^ j ≤ ‖q‖ ^ j :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg q) _)
        ((pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)).trans_eq (pow_one _)) j
    exact mul_le_mul (mul_le_mul (norm_prod_Icc_one_sub_le d j hq) hpow (by positivity)
      (by positivity)) (inv_anti₀ h1q (hden_ge j)) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  rw [Fabc_eq_tsum_prod (by omega : 1 ≤ α) b d hq]
  have hcomb :
      q ^ ((d + 2 * b + 1) * α) *
          ((TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ *
            ∑' j : ℕ, (∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) * (-q ^ (2 * b + 1)) ^ j /
              (1 - q ^ (2 * (j + α)))) +
          q ^ (2 * α) * ∑' j : ℕ, (-q) ^ (3 * j + α) / (1 - q ^ (2 * (j + α))) =
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ * q ^ α *
          ∑' j : ℕ, (-q) ^ j *
            ((H.map (Polynomial.evalRingHom q)).eval 1 -
              ∑ i ∈ Finset.range N, (H.coeff i).eval q *
                ∑ u ∈ Finset.range i, (q ^ (2 * (j + α))) ^ u) := by
    rw [← mul_assoc, mul_comm (q ^ ((d + 2 * b + 1) * α)), mul_assoc,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((hsum_F.mul_left _).mul_left _).tsum_add (hsum_tail.mul_left _)]
    refine tsum_congr fun j ↦ ?_
    rw [← case2Poly_div_sub b d q (q ^ (2 * (j + α))) (one_sub_pow_ne_zero_of_pos hq (by omega))]
    have hE : (d + 2 * b + 1) * α = α + (d + 2 * b) * α := by ring
    have hneg : (-q ^ (2 * b + 1)) ^ j = q ^ (2 * b * j) * (-q) ^ j := by
      rw [show -q ^ (2 * b + 1) = q ^ (2 * b) * (-q) by rw [pow_succ]; ring, mul_pow, ← pow_mul]
    have hterm1 :
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ *
            (q ^ ((d + 2 * b + 1) * α) *
              ((∏ r ∈ Finset.Icc 1 d, (1 - q ^ (2 * (j + r)))) * (-q ^ (2 * b + 1)) ^ j /
                (1 - q ^ (2 * (j + α))))) =
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ * q ^ α *
            ((-q) ^ j * ((H.map (Polynomial.evalRingHom q)).eval (q ^ (2 * (j + α))) /
              (1 - q ^ (2 * (j + α))))) := by
      rw [hE, pow_add, hneg, ← case2Poly_eval_pow b d q j]; ring
    have hterm2 :
        q ^ (2 * α) * ((-q) ^ (3 * j + α) / (1 - q ^ (2 * (j + α)))) =
          -((TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ * q ^ α *
            ((-q) ^ j * ((H.map (Polynomial.evalRingHom q)).eval 1 * q ^ (2 * (j + α)) /
              (1 - q ^ (2 * (j + α)))))) := by
      rw [case2Poly_eval_one b d q]
      have hneg3 : (-q) ^ (3 * j + α) = -((-1 : ℂ) ^ d * (-q) ^ j * q ^ (2 * j + α)) := by
        have h2j : (-1 : ℂ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
        have hpow1 : (-1 : ℂ) ^ (3 * j + α) = -((-1 : ℂ) ^ d * (-1 : ℂ) ^ j) := by
          calc
            (-1 : ℂ) ^ (3 * j + α) = (-1 : ℂ) ^ (2 * j) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (d + 1) := by
              rw [← pow_add, ← pow_add]; congr 1; dsimp [α]; omega
            _ = 1 * (-1 : ℂ) ^ j * ((-1 : ℂ) ^ d * (-1 : ℂ)) := by rw [h2j, pow_succ]
            _ = -((-1 : ℂ) ^ d * (-1 : ℂ) ^ j) := by ring
        rw [neg_eq_neg_one_mul q, mul_pow, hpow1, mul_pow,
          show q ^ (3 * j + α) = q ^ j * q ^ (2 * j + α) by rw [← pow_add]; congr 1; omega]
        ring
      have hcancel : (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) d = 1 := inv_mul_cancel₀ hqd_ne
      have hqpow : q ^ (2 * α) * q ^ (2 * j + α) = q ^ α * q ^ (2 * (j + α)) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hneg3]
      calc
        q ^ (2 * α) * (-((-1 : ℂ) ^ d * (-q) ^ j * q ^ (2 * j + α)) / (1 - q ^ (2 * (j + α))))
            = -((1 : ℂ) * (-1 : ℂ) ^ d * (q ^ (2 * α) * q ^ (2 * j + α)) * (-q) ^ j /
                (1 - q ^ (2 * (j + α)))) := by ring
        _ = -(((TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ *
                TauCeti.qPochhammer (q ^ 2) (q ^ 2) d) *
              (-1 : ℂ) ^ d * (q ^ α * q ^ (2 * (j + α))) * (-q) ^ j /
                (1 - q ^ (2 * (j + α)))) := by rw [hcancel, hqpow]
        _ = -((TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ * q ^ α *
              ((-q) ^ j * ((-1 : ℂ) ^ d * TauCeti.qPochhammer (q ^ 2) (q ^ 2) d *
                q ^ (2 * (j + α)) / (1 - q ^ (2 * (j + α)))))) := by ring
    rw [hterm1, hterm2]; ring
  rw [hcomb]
  congr 1
  have hnegq : ‖-q‖ < 1 := by rwa [norm_neg]
  have hsum1 : Summable fun j : ℕ ↦ (-q) ^ j * (H.map (Polynomial.evalRingHom q)).eval 1 :=
    (summable_geometric_of_norm_lt_one hnegq).mul_right _
  have hrew : ∀ (i u j : ℕ), (-q) ^ j * ((H.coeff i).eval q * (q ^ (2 * (j + α))) ^ u) =
      ((H.coeff i).eval q * q ^ (2 * α * u)) * (-q ^ (2 * u + 1)) ^ j := fun i u j ↦ by
    rw [← pow_mul, show 2 * (j + α) * u = 2 * α * u + 2 * u * j by ring, pow_add,
      show q ^ (2 * u * j) = (q ^ (2 * u)) ^ j by rw [← pow_mul]]
    calc
      (-q) ^ j * ((H.coeff i).eval q * (q ^ (2 * α * u) * (q ^ (2 * u)) ^ j))
          = (H.coeff i).eval q * q ^ (2 * α * u) * ((q ^ (2 * u)) ^ j * (-q) ^ j) := by ring
      _ = (H.coeff i).eval q * q ^ (2 * α * u) * (q ^ (2 * u) * (-q)) ^ j := by rw [← mul_pow]
      _ = (H.coeff i).eval q * q ^ (2 * α * u) * (-q ^ (2 * u + 1)) ^ j := by
            congr 2; rw [pow_succ]; ring
  have hsum2_inner : ∀ i u : ℕ,
      Summable fun j : ℕ ↦ (-q) ^ j * ((H.coeff i).eval q * (q ^ (2 * (j + α))) ^ u) := fun i u ↦ by
    simp_rw [hrew i u]
    have hlt : ‖-q ^ (2 * u + 1)‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    exact (summable_geometric_of_norm_lt_one hlt).mul_left _
  have hexpand : (fun j : ℕ ↦ (-q) ^ j * ∑ i ∈ Finset.range N, (H.coeff i).eval q *
        ∑ u ∈ Finset.range i, (q ^ (2 * (j + α))) ^ u) =
      fun j : ℕ ↦ ∑ i ∈ Finset.range N, ∑ u ∈ Finset.range i,
        (-q) ^ j * ((H.coeff i).eval q * (q ^ (2 * (j + α))) ^ u) := by
    ext j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hsum2 : Summable fun j : ℕ ↦
      (-q) ^ j * ∑ i ∈ Finset.range N, (H.coeff i).eval q *
        ∑ u ∈ Finset.range i, (q ^ (2 * (j + α))) ^ u := by
    rw [hexpand]; exact summable_sum fun i _ ↦ summable_sum fun u _ ↦ hsum2_inner i u
  simp_rw [mul_sub]
  rw [hsum1.tsum_sub hsum2]
  congr 1
  · rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hnegq, sub_neg_eq_add, mul_comm]
  · rw [hexpand, Summable.tsum_finsetSum fun i _ ↦ summable_sum fun u _ ↦ hsum2_inner i u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Summable.tsum_finsetSum fun u _ ↦ hsum2_inner i u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [hrew i u, tsum_mul_left]
    have hlt : ‖-q ^ (2 * u + 1)‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [tsum_geometric_of_norm_lt_one hlt, sub_neg_eq_add, mul_assoc]

private theorem isDiskRational_case2_add_tail (b d : ℕ) :
    IsDiskRational (fun q ↦
      q ^ ((d + 2 * b + 1) * (d + 1)) * Fabc (2 * (d + 1)) (2 * b + 1) (d + 1) q +
        q ^ (2 * (d + 1)) *
          ∑' j : ℕ, (-q) ^ (3 * j + (d + 1)) / (1 - q ^ (2 * (j + (d + 1))))) := by
  let α : ℕ := d + 1
  let H := case2Poly b d
  let N : ℕ := H.natDegree + 1
  refine isDiskRational_congr (fun q hq ↦ case2_tsum_eq b d hq) ?_
  have h1 : IsDiskRational (fun q ↦ (TauCeti.qPochhammer (q ^ 2) (q ^ 2) d)⁻¹ * q ^ α) :=
    isDiskRational_mul (isDiskRational_inv_qPochhammer_sq d)
      (isDiskRational_congr (g := fun q ↦ ((Polynomial.X : Polynomial ℂ) ^ α).eval q)
        (fun q _ ↦ by simp) (isDiskRational_poly _))
  have hH1_rat : IsDiskRational (fun q ↦ (H.map (Polynomial.evalRingHom q)).eval 1) :=
    isDiskRational_congr (g := fun q ↦ (∑ i ∈ Finset.range N, (H.coeff i).eval q))
      (fun q _ ↦ by
        rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
          (Nat.lt_succ_self _))]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, one_pow, mul_one])
      (isDiskRational_sum (Finset.range N) _ fun i _ ↦ isDiskRational_poly (H.coeff i))
  have htermA : IsDiskRational (fun q ↦ (H.map (Polynomial.evalRingHom q)).eval 1 * (1 + q)⁻¹) :=
    isDiskRational_mul hH1_rat
      (isDiskRational_congr (fun q _ ↦ by rw [pow_one]) (isDiskRational_inv_one_add_pow le_rfl))
  have htermB : IsDiskRational (fun q ↦
      -(∑ i ∈ Finset.range N, (H.coeff i).eval q *
          ∑ u ∈ Finset.range i, q ^ (2 * α * u) * (1 + q ^ (2 * u + 1))⁻¹)) := by
    refine isDiskRational_congr (fun q _ ↦ by rw [neg_eq_neg_one_mul])
      (isDiskRational_mul (isDiskRational_congr (g := fun q ↦ (Polynomial.C (-1 : ℂ)).eval q)
        (fun _ _ ↦ by simp) (isDiskRational_poly _)) ?_)
    refine isDiskRational_sum (Finset.range N) _ fun i _ ↦
      isDiskRational_mul (isDiskRational_poly (H.coeff i))
        (isDiskRational_sum (Finset.range i) _ fun u _ ↦
          isDiskRational_mul
            (isDiskRational_congr
              (g := fun q ↦ ((Polynomial.X : Polynomial ℂ) ^ (2 * α * u)).eval q)
              (fun _ _ ↦ by simp) (isDiskRational_poly _))
            (isDiskRational_inv_one_add_pow (by omega)))
  exact isDiskRational_mul h1 (isDiskRational_congr (fun _ _ ↦ sub_eq_add_neg _ _)
    (isDiskRational_add htermA htermB))

private theorem isDiskRational_term_of_lt {E n l A b c : ℕ} (hA : 1 ≤ A) (hAc : A < c) :
    IsDiskRational
      (fun q ↦ q ^ E * QAnalogue.qBinom (q ^ 2) n l * Fabc (2 * A) (2 * b + 1) c q) := by
  have hc : c = (c - 1) + 1 := by omega
  rw [hc]
  exact isDiskRational_mul (isDiskRational_pow_mul_qBinom E n l)
    (isDiskRational_Fabc_of_le hA (by omega) b)

/-- **Proposition `nearlyrational`, part (1)**: when `3 ∣ t` (and `1 ≤ t`), the normalized
hook-length ratio `oddDistinctHookRatio t q = L_t(q)` is a rational function of `q` on the open
unit disk `‖q‖ < 1` (with denominator nonvanishing on `‖q‖ < 1`). -/
theorem oddDistinctHookRatio_rational_of_dvd {t : ℕ} (ht : 1 ≤ t) (hdvd : 3 ∣ t) :
    ∃ P Q : Polynomial ℂ, (∀ q : ℂ, ‖q‖ < 1 → Q.eval q ≠ 0) ∧
      ∀ q : ℂ, ‖q‖ < 1 → oddDistinctHookRatio t q = P.eval q / Q.eval q := by
  change IsDiskRational (oddDistinctHookRatio t)
  rcases Nat.even_or_odd t with heven | hodd
  · obtain ⟨r, rfl⟩ := hdvd
    have hev_r : Even r := by
      rcases heven with ⟨m, hm⟩; exact ⟨m - r, by omega⟩
    obtain ⟨m, rfl⟩ := hev_r
    have hm : 1 ≤ m := by omega
    refine isDiskRational_congr
      (fun q hq ↦ oddDistinctHookRatio_eq_even (by omega) ⟨3 * m, by omega⟩ hq) ?_
    refine isDiskRational_add (isDiskRational_sum _ _ fun k hk ↦ ?_)
      (isDiskRational_sum _ _ fun k hk ↦ ?_)
    · have hk' := Finset.mem_range.mp hk
      exact isDiskRational_term_of_lt (b := 0) (by omega) (by omega)
    · have hk' := Finset.mem_range.mp hk
      exact isDiskRational_term_of_lt (b := 1) (by omega) (by omega)
  · obtain ⟨r, rfl⟩ := hdvd
    have hodd_r : Odd r := by
      rcases hodd with ⟨m, hm⟩; exact ⟨m - r, by omega⟩
    obtain ⟨m, rfl⟩ := hodd_r
    refine isDiskRational_congr
      (fun q hq ↦ oddDistinctHookRatio_eq_odd ⟨3 * m + 1, by omega⟩ hq) ?_
    refine isDiskRational_add (isDiskRational_sum _ _ fun k hk ↦ ?_)
      (isDiskRational_sum _ _ fun k hk ↦ ?_)
    · have hk' := Finset.mem_range.mp hk
      exact isDiskRational_term_of_lt (b := 0) (by omega) (by omega)
    · have hk' := Finset.mem_range.mp hk
      exact isDiskRational_term_of_lt (b := 1) (by omega) (by omega)

/-- **Proposition `nearlyrational`, part (2) (repaired)**: when `3 ∤ t` (and `1 ≤ t`), letting
`α = (t + 2) / 3 = ⌈t / 3⌉`, the normalized hook-length ratio `oddDistinctHookRatio t q = L_t(q)`
equals a rational function of `q` (with denominator nonvanishing on `‖q‖ < 1`) minus the tail
`q ^ (2 * α) * ∑' j : ℕ, (-q) ^ (3 * j + α) / (1 - q ^ (2 * (j + α)))`. -/
theorem oddDistinctHookRatio_nearly_rational {t : ℕ} (ht : 1 ≤ t) (hndvd : ¬ 3 ∣ t) :
    let α : ℕ := (t + 2) / 3
    ∃ P Q : Polynomial ℂ, (∀ q : ℂ, ‖q‖ < 1 → Q.eval q ≠ 0) ∧
      ∀ q : ℂ, ‖q‖ < 1 →
        oddDistinctHookRatio t q =
          P.eval q / Q.eval q -
            q ^ (2 * α) * ∑' j : ℕ, (-q) ^ (3 * j + α) / (1 - q ^ (2 * (j + α))) := by
  intro α
  let tail : ℂ → ℂ := fun q ↦
    q ^ (2 * α) * ∑' j : ℕ, (-q) ^ (3 * j + α) / (1 - q ^ (2 * (j + α)))
  suffices h : IsDiskRational (fun q ↦ oddDistinctHookRatio t q + tail q) by
    rcases h with ⟨P, Q, hQ, hrat⟩
    exact ⟨P, Q, hQ, fun q hq ↦ eq_sub_of_add_eq (hrat q hq)⟩
  let e1 : ℕ → ℂ → ℂ := fun k q ↦
    q ^ (t + 4 * k ^ 2 + 2 * k) * QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 2) / 2) (2 * k + 1) *
      Fabc (2 * (2 * k + 2)) 1 ((t - 2 * k) / 2) q
  let e2 : ℕ → ℂ → ℂ := fun k q ↦
    q ^ (t + 4 * k ^ 2 + 2 * k + 1) * QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 2) / 2) (2 * k) *
      Fabc (2 * (2 * k + 1)) 3 ((t - 2 * k) / 2) q
  let o1 : ℕ → ℂ → ℂ := fun k q ↦
    q ^ (t + 4 * k ^ 2 - 2 * k) * QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 1) / 2) (2 * k) *
      Fabc (2 * (2 * k + 1)) 1 ((t - 2 * k + 1) / 2) q
  let o2 : ℕ → ℂ → ℂ := fun k q ↦
    q ^ (t + 4 * k ^ 2 + 6 * k + 3) * QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 3) / 2) (2 * k + 1) *
      Fabc (2 * (2 * k + 2)) 3 ((t - 2 * k - 1) / 2) q
  have hcase : ∀ (f g : ℕ → ℂ → ℂ) (m n k₀ : ℕ),
      (∀ q : ℂ, ‖q‖ < 1 → oddDistinctHookRatio t q =
        (∑ k ∈ Finset.range m, f k q) + ∑ k ∈ Finset.range n, g k q) →
      m = k₀ + 1 → (∀ k < k₀, IsDiskRational (f k)) → (∀ k < n, IsDiskRational (g k)) →
      IsDiskRational (fun q ↦ f k₀ q + tail q) →
      IsDiskRational (fun q ↦ oddDistinctHookRatio t q + tail q) :=
    fun f g m n k₀ heq hm hf hg htop ↦
      isDiskRational_congr (fun q hq ↦ by rw [heq q hq, hm, Finset.sum_range_succ]; ring)
        (isDiskRational_add
          (isDiskRational_add
            (isDiskRational_sum _ _ fun k hk ↦ hf k (Finset.mem_range.mp hk))
            (isDiskRational_sum _ _ fun k hk ↦ hg k (Finset.mem_range.mp hk)))
          htop)
  have hmod : t % 6 = 1 ∨ t % 6 = 2 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
  rcases hmod with h1 | h2 | h4 | h5
  · let k₀ : ℕ := (t - 1) / 6
    refine hcase o1 o2 ((t + 5) / 6) ((t + 1) / 6) k₀
      (fun _ hq ↦ oddDistinctHookRatio_eq_odd (Nat.odd_iff.mpr (by omega)) hq) (by omega)
      (fun k hk ↦ isDiskRational_term_of_lt (b := 0) (by omega) (by omega))
      (fun k hk ↦ isDiskRational_term_of_lt (b := 1) (by omega) (by omega)) ?_
    refine isDiskRational_congr (fun q _ ↦ ?_) (isDiskRational_case2_add_tail 0 (2 * k₀))
    have hE : t + 4 * k₀ ^ 2 - 2 * k₀ = (2 * k₀ + 2 * 0 + 1) * (2 * k₀ + 1) := by
      have ht_eq : t = 6 * k₀ + 1 := by omega
      have hle : 2 * k₀ ≤ 6 * k₀ + 1 + 4 * k₀ ^ 2 := by nlinarith
      rw [ht_eq]; zify [hle]; ring
    simp only [o1, tail, show (t - 2 * k₀ - 1) / 2 = 2 * k₀ by omega, QAnalogue.qBinom_self,
      mul_one, show (t - 2 * k₀ + 1) / 2 = 2 * k₀ + 1 by omega, hE, show α = 2 * k₀ + 1 by omega]
  · let k₀ : ℕ := (t - 2) / 6
    refine hcase e2 e1 ((t + 4) / 6) ((t + 2) / 6) k₀
      (fun _ hq ↦ by
        rw [oddDistinctHookRatio_eq_even (by omega) (Nat.even_iff.mpr (by omega)) hq, add_comm])
      (by omega)
      (fun k hk ↦ isDiskRational_term_of_lt (b := 1) (by omega) (by omega))
      (fun k hk ↦ isDiskRational_term_of_lt (b := 0) (by omega) (by omega)) ?_
    refine isDiskRational_congr (fun q _ ↦ ?_) (isDiskRational_case2_add_tail 1 (2 * k₀))
    have hE : t + 4 * k₀ ^ 2 + 2 * k₀ + 1 = (2 * k₀ + 2 * 1 + 1) * (2 * k₀ + 1) := by
      rw [show t = 6 * k₀ + 2 by omega]; ring
    simp only [e2, tail, show (t - 2 * k₀ - 2) / 2 = 2 * k₀ by omega, QAnalogue.qBinom_self,
      mul_one, show (t - 2 * k₀) / 2 = 2 * k₀ + 1 by omega, hE, show α = 2 * k₀ + 1 by omega]
  · let k₀ : ℕ := (t - 4) / 6
    refine hcase e1 e2 ((t + 2) / 6) ((t + 4) / 6) k₀
      (fun _ hq ↦ oddDistinctHookRatio_eq_even (by omega) (Nat.even_iff.mpr (by omega)) hq)
      (by omega)
      (fun k hk ↦ isDiskRational_term_of_lt (b := 0) (by omega) (by omega))
      (fun k hk ↦ isDiskRational_term_of_lt (b := 1) (by omega) (by omega)) ?_
    refine isDiskRational_congr (fun q _ ↦ ?_) (isDiskRational_case2_add_tail 0 (2 * k₀ + 1))
    have hE : t + 4 * k₀ ^ 2 + 2 * k₀ = ((2 * k₀ + 1) + 2 * 0 + 1) * ((2 * k₀ + 1) + 1) := by
      rw [show t = 6 * k₀ + 4 by omega]; ring
    simp only [e1, tail, show (t - 2 * k₀ - 2) / 2 = 2 * k₀ + 1 by omega, QAnalogue.qBinom_self,
      mul_one, show (t - 2 * k₀) / 2 = (2 * k₀ + 1) + 1 by omega, hE,
      show 2 * k₀ + 2 = (2 * k₀ + 1) + 1 by omega, show α = (2 * k₀ + 1) + 1 by omega]
  · let k₀ : ℕ := (t - 5) / 6
    refine hcase o2 o1 ((t + 1) / 6) ((t + 5) / 6) k₀
      (fun _ hq ↦ by rw [oddDistinctHookRatio_eq_odd (Nat.odd_iff.mpr (by omega)) hq, add_comm])
      (by omega)
      (fun k hk ↦ isDiskRational_term_of_lt (b := 1) (by omega) (by omega))
      (fun k hk ↦ isDiskRational_term_of_lt (b := 0) (by omega) (by omega)) ?_
    refine isDiskRational_congr (fun q _ ↦ ?_) (isDiskRational_case2_add_tail 1 (2 * k₀ + 1))
    have hE : t + 4 * k₀ ^ 2 + 6 * k₀ + 3 = ((2 * k₀ + 1) + 2 * 1 + 1) * ((2 * k₀ + 1) + 1) := by
      rw [show t = 6 * k₀ + 5 by omega]; ring
    simp only [o2, tail, show (t - 2 * k₀ - 3) / 2 = 2 * k₀ + 1 by omega, QAnalogue.qBinom_self,
      mul_one, show (t - 2 * k₀ - 1) / 2 = (2 * k₀ + 1) + 1 by omega, hE,
      show 2 * k₀ + 2 = (2 * k₀ + 1) + 1 by omega, show α = (2 * k₀ + 1) + 1 by omega]

end Papers.arxiv_2406_18480

end
