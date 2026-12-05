module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   derangement numbers and polynomials", arXiv:2401.03986, https://arxiv.org/abs/2401.03986v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03986.Preliminaries

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Probabilistic $r$-Derangement Numbers, Type 2 Polynomials, and Gamma Specialization

This module formalizes the remaining main results (lines 241--388, Theorems 2.5--2.12) of
Taekyun Kim and Dae San Kim, *Probabilistic derangement numbers and polynomials*
(`arXiv:2401.03986v1`), under standard Lean axioms, together with intended-domain Gamma
non-vacuity and boundary counterexample witnesses:

1. **Probabilistic $r$-derangement numbers**: Defining $D_n^{(r, Y)}$ (`probRDerangementNum`) via
   the $n$-th derivative at $0$ of $\frac{t^r}{(1 - t)^{r + 1}} E[e^{-Yt}]$, we establish vanishing
   for $n < r$, boundary specializations at $r = 0$ and $Y = 1$, convergent exponential generating
   series, the alternating moment convolution formula, the convolution with $D_{n - l}^Y$ (for
   $1 \le r \le n$ in `Nat.choose` and for all $0 \le r \le n$ via `Ring.choose`, accompanied by a
   concrete $\Gamma(1, 1)$ counterexample at $r = n = 0$ under the standard negative-upper-index
   binomial convention `intBinom`), the inverse moment expansion for $E[Y^n]$, and the shifted
   convolution formula for $D_{n + r}^{(r, Y)}$.
2. **Probabilistic derangement polynomials of type 2**: Defining $d_n^Y(x)$
   (`probDerangementPolyType2`) via the $n$-th derivative at $0$ of $\frac{1}{1 - xt} E[e^{-Yt}]$,
   we establish its convergent EGF, specializations at $Y = 1$, $x = 1$, and $n = 0$, the explicit
   moment polynomial sum and first-order recurrence, the Stirling-number-of-the-second-kind Fubini
   convolution identity, and the unsigned-Stirling-first-kind expansion.
3. **$\Gamma(1, 1)$ specialization and joint non-vacuity**: For $Y \sim \Gamma(1, 1)$, we prove
   $E[e^{(x - Y)t}] = \frac{1}{1 + t} e^t e^{(x - 1)t}$ for $t > -1$, its alternating classical
   derangement-polynomial EGF, the finite sum $D_n^Y(x) = n! \sum_{l=0}^n \frac{(-1)^l}{l!}
   D_l(1 - x)$, and a joint intended-domain witness across all $\Gamma(\alpha, \beta)$ laws
   ($\alpha, \beta > 0$) separating $D_2^Y = 2$ from $D_2 = 1$ at $(\alpha, \beta) = (1, 1)$.

## Main declarations

- `probRDerangementNum`, `probRDerangementNum_eq_zero_of_lt`, `probRDerangementNum_zero_left`,
  `probRDerangementNum_const_one`, `hasSum_probRDerangementNum_egf`,
  `hasSum_probRDerangementNum_egf_nat_add`.
- `probRDerangementNum_eq_factorial_mul_sum`, `probRDerangementNum_eq_sum_choose_sub_one`,
  `probRDerangementNum_eq_sum_ringChoose_sub`, `intBinom`,
  `gamma_counterexample_probRDerangementNum_r_zero`,
  `moment_eq_factorial_mul_sum_probRDerangementNum`,
  `probRDerangementNum_add_eq_factorial_mul_sum`,
  `probRDerangementNum_add_eq_factorial_mul_sum_natChoose`.
- `probDerangementPolyType2`, `hasSum_probDerangementPolyType2_egf`,
  `probDerangementPolyType2_const_one`, `probDerangementPolyType2_one_right`,
  `probDerangementPolyType2_zero_left`, `probDerangementPolyType2_eq_factorial_mul_sum`,
  `probDerangementPolyType2_eq_mul_pred_add`,
  `sum_probDerangementPolyType2_mul_stirlingSecond_eq`,
  `probDerangementPolyType2_eq_sum_stirlingFirst`.
- `mgf_const_sub_of_hasLaw_gammaMeasure_one_one`,
  `hasSum_neg_one_pow_mul_derangementPoly_of_hasLaw_gammaMeasure_one_one`,
  `probDerangementPoly_of_hasLaw_gammaMeasure_one_one`,
  `probDerangementPoly_gammaMeasure_one_one`, `gamma_domain_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2401.03986v1`, lines 241--388):
- Eq. (26) & Theorem 2.5 (lines 241--257): `probRDerangementNum`, `probRDerangementNum_def`,
  `probRDerangementNum_eq_zero_of_lt`, `probRDerangementNum_zero_left`,
  `probRDerangementNum_const_one`, `hasSum_probRDerangementNum_egf`,
  `hasSum_probRDerangementNum_egf_nat_add`, `probRDerangementNum_eq_factorial_mul_sum`.
- Eq. (28) & Theorem 2.6 (lines 258--270): `probRDerangementNum_eq_sum_choose_sub_one`,
  `probRDerangementNum_eq_sum_ringChoose_sub`, `intBinom`,
  `gamma_counterexample_probRDerangementNum_r_zero`.
- Eq. (29) & Theorem 2.7 (lines 271--285): `moment_eq_factorial_mul_sum_probRDerangementNum`.
- Eqs. (31)--(32) & Theorem 2.8 (lines 286--304):
  `probRDerangementNum_add_eq_factorial_mul_sum`,
  `probRDerangementNum_add_eq_factorial_mul_sum_natChoose`.
- Eqs. (34)--(37) & Theorem 2.9 (lines 305--335): `probDerangementPolyType2`,
  `probDerangementPolyType2_def`, `hasSum_probDerangementPolyType2_egf`,
  `probDerangementPolyType2_const_one`, `probDerangementPolyType2_one_right`,
  `probDerangementPolyType2_zero_left`, `probDerangementPolyType2_eq_factorial_mul_sum`,
  `probDerangementPolyType2_eq_mul_pred_add`.
- Eqs. (38)--(39) & Theorem 2.10 (lines 336--354):
  `sum_probDerangementPolyType2_mul_stirlingSecond_eq`.
- Eq. (40) & Theorem 2.11 (lines 355--367): `probDerangementPolyType2_eq_sum_stirlingFirst`.
- Eqs. (41)--(42) & Theorem 2.12 (lines 368--384):
  `mgf_const_sub_of_hasLaw_gammaMeasure_one_one`,
  `hasSum_neg_one_pow_mul_derangementPoly_of_hasLaw_gammaMeasure_one_one`,
  `probDerangementPoly_of_hasLaw_gammaMeasure_one_one`,
  `probDerangementPoly_gammaMeasure_one_one`, `gamma_domain_witness`.

## Formalization Notes

- **Theorem 2.6 (`arXiv:2401.03986v1`, eq. (28) and lines 265--270)**: The theorem states
  $D_n^{(r, Y)} = n! \sum_{l=r}^n \binom{l - 1}{r - 1} \frac{D_{n - l}^Y}{(n - l)!}$ for
  $n \ge r \ge 0$. In eq. (28), the expansion $\left(\frac{t}{1 - t}\right)^r =
  \sum_{l=r}^{\infty} \binom{l - 1}{r - 1} t^l$ requires $r \ge 1$; at $r = 0$,
  $\left(\frac{t}{1 - t}\right)^0 = 1$, whereas under the standard integer binomial convention
  $\binom{m}{k} = 0$ for $k < 0$ (`intBinom`), every term $\binom{l - 1}{-1}$ vanishes, giving $0$
  on the right-hand side while $D_0^{(0, Y)} = D_0^Y = 1$ for any probability law (see
  `gamma_counterexample_probRDerangementNum_r_zero` on $\Gamma(1, 1)$). Restricting to
  $1 \le r \le n$ gives `probRDerangementNum_eq_sum_choose_sub_one`, and writing the binomial
  factor in upper-negated form $\binom{l - 1}{l - r}$ (`Ring.choose ((l : ℤ) - 1) (l - r)`) gives
  `probRDerangementNum_eq_sum_ringChoose_sub`, valid for all $0 \le r \le n$.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2401_03986

/-! ### Private analytic and power-series helpers -/

private lemma choose_mul_factorial_div_eq {n k : ℕ} (hle : k ≤ n) :
    (n.choose k : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) / (k.factorial : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  exact_mod_cast (mul_right_comm _ _ _).trans (Nat.choose_mul_factorial_mul_factorial hle)

private lemma hasFPowerSeriesOnBall_of_hasSum_egf {f : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t)) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ a n / (n.factorial : ℝ))) 0
      (ENNReal.ofReal R) where
  r_le := ENNReal.le_of_forall_nnreal_lt fun r hr ↦ by
    have hsr := (hsum (r : ℝ)
      (by rw [abs_of_nonneg r.coe_nonneg]; exact ENNReal.coe_lt_ofReal.mp hr)).summable
    have h0 := hsr.tendsto_atTop_zero.norm; rw [norm_zero] at h0
    refine FormalMultilinearSeries.le_radius_of_tendsto _ (h0.congr fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_div, abs_div, abs_pow, abs_of_nonneg r.coe_nonneg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]; ring
  r_pos := ENNReal.ofReal_pos.mpr hR
  hasSum {y} hy := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff hR] at hy
    rw [zero_add]; refine (hsum y hy).congr_fun fun n ↦ ?_
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    ring

private lemma iteratedDeriv_zero_eq_of_hasSum_egf {f : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t))
    (n : ℕ) : iteratedDeriv n f 0 = a n := by
  have hp := (hasFPowerSeriesOnBall_of_hasSum_egf hR hsum).hasFPowerSeriesAt
  have heq := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ ↦ q.coeff n)
    (hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at heq
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))).mp heq.symm

private lemma summable_norm_of_hasSum_egf {f : ℝ → ℝ} {a : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t))
    {t : ℝ} (ht : |t| < R) : Summable (fun n : ℕ ↦ ‖a n * (t ^ n / (n.factorial : ℝ))‖) := by
  have hball := hasFPowerSeriesOnBall_of_hasSum_egf hR hsum
  have hmem : t ∈ Metric.eball (0 : ℝ)
      (FormalMultilinearSeries.ofScalars ℝ (fun n ↦ a n / (n.factorial : ℝ))).radius :=
    Metric.eball_subset_eball hball.r_le <| by
      rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_lt_ofReal_iff hR]
  refine (FormalMultilinearSeries.summable_norm_apply _ hmem).congr fun n ↦ congrArg norm ?_
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]; ring

private lemma hasSum_egf_mul_at {a b : ℕ → ℝ} {A B t : ℝ}
    (ha : HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) A)
    (hb : HasSum (fun n : ℕ ↦ b n * (t ^ n / (n.factorial : ℝ))) B)
    (hna : Summable (fun n : ℕ ↦ ‖a n * (t ^ n / (n.factorial : ℝ))‖))
    (hnb : Summable (fun n : ℕ ↦ ‖b n * (t ^ n / (n.factorial : ℝ))‖)) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k * b (n - k)) *
        (t ^ n / (n.factorial : ℝ))) (A * B) := by
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hna hnb
  rw [ha.tsum_eq, hb.tsum_eq] at hcauchy; refine hcauchy.congr_fun fun n ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hden : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
  calc (n.choose k : ℝ) * a k * b (n - k) * (t ^ n / (n.factorial : ℝ))
      = ((n.choose k : ℝ) * a k * b (n - k) * t ^ n) / (n.factorial : ℝ) := by ring
    _ = (a k * b (n - k) * (t ^ k * t ^ (n - k))) /
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
        rw [div_eq_div_iff hn0 hden, hpow, ← hchoose]; ring
    _ = a k * (t ^ k / (k.factorial : ℝ)) *
          (b (n - k) * (t ^ (n - k) / ((n - k).factorial : ℝ))) := by ring

private lemma hasSum_egf_mul {f g : ℝ → ℝ} {a b : ℕ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ a n * (t ^ n / (n.factorial : ℝ))) (f t))
    (hg : ∀ t : ℝ, |t| < R → HasSum (fun n : ℕ ↦ b n * (t ^ n / (n.factorial : ℝ))) (g t))
    {t : ℝ} (ht : |t| < R) :
    HasSum (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k * b (n - k)) *
        (t ^ n / (n.factorial : ℝ))) (f t * g t) :=
  hasSum_egf_mul_at (hf t ht) (hg t ht)
    (summable_norm_of_hasSum_egf hR hf ht) (summable_norm_of_hasSum_egf hR hg ht)

private lemma exists_hasSum_iteratedDeriv_of_analyticAt {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ iteratedDeriv n f 0 * (t ^ n / (n.factorial : ℝ))) (f t) := by
  obtain ⟨R, hR⟩ := hf.hasFPowerSeriesAt
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR.r_pos
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr0)
  refine ⟨(r : ℝ), hr_pos, fun t ht ↦ ?_⟩
  have hmem : t ∈ Metric.eball (0 : ℝ) R := lt_trans (by
    rw [edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr ht) hrR
  refine (hR.hasSum_sub hmem).congr_fun fun n ↦ ?_
  simp only [sub_zero, FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]; ring

private lemma iteratedDeriv_pow_eq_zero_of_lt {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0) :
    ∀ {k n : ℕ}, n < k → iteratedDeriv n (g ^ k) 0 = 0
  | 0, _, hnk => absurd hnk (Nat.not_lt_zero _)
  | k + 1, n, hnk => by
    rw [pow_succ' g k, iteratedDeriv_mul hg.contDiffAt (hg.pow k).contDiffAt]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [hg0]
    · rw [iteratedDeriv_pow_eq_zero_of_lt hg hg0
        (by have := Finset.mem_range_succ_iff.mp hi; omega), mul_zero]

private lemma iteratedDeriv_eq_zero_on_Ioi {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 < t → f t = 0) :
    ∀ (k : ℕ) {t : ℝ}, 0 < t → iteratedDeriv k f t = 0
  | 0, t, ht => hf t ht
  | k + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k f =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact iteratedDeriv_eq_zero_on_Ioi hf k hs
    rw [hev.deriv_eq, deriv_const]

private lemma iteratedDeriv_zero_of_eq_zero_on_Ici {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 ≤ t → f t = 0) :
    ∀ k : ℕ, iteratedDeriv k f 0 = 0
  | 0 => hf 0 le_rfl
  | k + 1 => by
    rw [iteratedDeriv_succ]
    have hw : HasDerivWithinAt (iteratedDeriv k f) 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const 0 (Set.Ici 0) (0 : ℝ)).congr
        (fun t ht ↦ by
          rcases lt_or_eq_of_le ht with hpos | rfl
          · exact iteratedDeriv_eq_zero_on_Ioi (fun s hs ↦ hf s hs.le) k hpos
          · exact iteratedDeriv_zero_of_eq_zero_on_Ici hf k)
        (iteratedDeriv_zero_of_eq_zero_on_Ici hf k)
    exact hw.deriv_eq_zero (uniqueDiffWithinAt_Ici 0)

private lemma hasSum_pow_div_one_sub_pow_egf (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
        (if r ≤ n then (n.choose r : ℝ) * (n.factorial : ℝ) else 0) * (t ^ n / (n.factorial : ℝ)))
      (t ^ r / (1 - t) ^ (r + 1)) := by
  let f : ℕ → ℝ := fun n ↦
    (if r ≤ n then (n.choose r : ℝ) * (n.factorial : ℝ) else 0) * (t ^ n / (n.factorial : ℝ))
  have hshift : HasSum (fun k : ℕ ↦ f (k + r)) (t ^ r / (1 - t) ^ (r + 1)) := by
    rw [show t ^ r / (1 - t) ^ (r + 1) = t ^ r * (1 - t)⁻¹ ^ (r + 1) by
      rw [inv_pow, div_eq_mul_inv]]
    refine ((Real.hasSum_choose_add_mul_pow r ht).mul_left (t ^ r)).congr_fun fun k ↦ ?_
    dsimp only [f]; rw [ite_eq_left (Nat.le_add_left r k), Nat.choose_symm_add, pow_add]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + r))]
  have hinit : ∑ j ∈ Finset.range r, f j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    dsimp only [f]; rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)), zero_mul]
  have h := (hasSum_nat_add_iff r).mp hshift; rwa [hinit, add_zero] at h

private lemma iteratedDeriv_pow_div_one_sub_pow_zero (r k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1)) 0 =
      if r ≤ k then (k.choose r : ℝ) * (k.factorial : ℝ) else 0 :=
  iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one
    (fun _ ht ↦ hasSum_pow_div_one_sub_pow_egf r ht) k

private lemma hasSum_inv_one_sub_pow_ringChoose_egf (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun l : ℕ ↦
        ((Ring.choose ((r : ℤ) + l - 1) l : ℝ) * (l.factorial : ℝ)) *
          (t ^ l / (l.factorial : ℝ)))
      ((1 - t)⁻¹ ^ r) := by
  rcases r with _ | d
  · simp only [pow_zero, CharP.cast_eq_zero]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun l ↦ ?_
    rcases l with _ | l
    · simp
    · have harg : (((0 : ℤ) : ℝ) + ((l + 1 : ℕ) : ℝ) - 1) = (l : ℝ) := by push_cast; ring
      rw [harg, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self l)]
      simp
  · refine (Real.hasSum_choose_add_mul_pow d ht).congr_fun fun l ↦ ?_
    have harg : ((((d + 1 : ℕ) : ℤ) : ℝ) + (l : ℝ) - 1) = ((l + d : ℕ) : ℝ) := by
      push_cast; ring
    rw [harg, Ring.choose_natCast]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]

private lemma hasSum_mul_pow_egf {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (r : ℕ) :
    ∃ R > 0, ∀ t : ℝ, |t| < R →
      HasSum (fun m : ℕ ↦
        (if r ≤ m then
          iteratedDeriv (m - r) g 0 * ((m.factorial : ℝ) / ((m - r).factorial : ℝ))
        else 0) * (t ^ m / (m.factorial : ℝ))) (t ^ r * g t) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_hasSum_iteratedDeriv_of_analyticAt hg
  refine ⟨R, hR_pos, fun t ht ↦ ?_⟩
  let f : ℕ → ℝ := fun m ↦
    (if r ≤ m then
      iteratedDeriv (m - r) g 0 * ((m.factorial : ℝ) / ((m - r).factorial : ℝ))
    else 0) * (t ^ m / (m.factorial : ℝ))
  have hshift : HasSum (fun n : ℕ ↦ f (n + r)) (t ^ r * g t) := by
    refine ((hR t ht).mul_left (t ^ r)).congr_fun fun n ↦ ?_
    dsimp only [f]
    rw [ite_eq_left (Nat.le_add_left r n), Nat.add_sub_cancel, pow_add]
    have hnr : ((n + r).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + r))
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hnr, hn]
  have hinit : ∑ j ∈ Finset.range r, f j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    dsimp only [f]; rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hj)), zero_mul]
  have h := (hasSum_nat_add_iff r).mp hshift; rwa [hinit, add_zero] at h

private lemma iteratedDeriv_pow_mul_add_zero {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (r n : ℕ) :
    iteratedDeriv (n + r) (fun t : ℝ ↦ t ^ r * g t) 0 =
      iteratedDeriv n g 0 * (((n + r).factorial : ℝ) / (n.factorial : ℝ)) := by
  obtain ⟨R, hR_pos, hR⟩ := hasSum_mul_pow_egf hg r
  rw [iteratedDeriv_zero_eq_of_hasSum_egf hR_pos hR (n + r),
    ite_eq_left (Nat.le_add_left r n), Nat.add_sub_cancel]

private lemma iteratedDeriv_one_sub_pow_zero (m j : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ (1 - t) ^ m) 0 =
      (-1 : ℝ) ^ j * (m.choose j : ℝ) * (j.factorial : ℝ) := by
  have hsum : ∀ t : ℝ, |t| < 1 →
      HasSum (fun k : ℕ ↦
        ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (k.factorial : ℝ)) *
          (t ^ k / (k.factorial : ℝ))) ((1 - t) ^ m) := fun t _ ↦ by
    have hb : (1 - t) ^ m = ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (k.factorial : ℝ)) * (t ^ k / (k.factorial : ℝ)) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk0]
    rw [hb]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range_succ_iff, not_le] at hk
    simp [Nat.choose_eq_zero_of_lt hk]
  exact iteratedDeriv_zero_eq_of_hasSum_egf zero_lt_one hsum j

private lemma iteratedDeriv_inv_one_sub_mul_zero (x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ 1 / (1 - x * t)) 0 = x ^ n * (n.factorial : ℝ) := by
  let R : ℝ := if x = 0 then 1 else |x|⁻¹
  have hR : 0 < R := by dsimp only [R]; split_ifs with hx; exacts [zero_lt_one, by positivity]
  have hsum : ∀ t : ℝ, |t| < R →
      HasSum (fun k : ℕ ↦ (x ^ k * (k.factorial : ℝ)) * (t ^ k / (k.factorial : ℝ)))
        (1 / (1 - x * t)) := fun t ht ↦ by
    have hxt : |x * t| < 1 := by
      by_cases hx : x = 0
      · simp [hx]
      · simp only [R, hx, ↓reduceIte] at ht
        calc |x * t| = |x| * |t| := abs_mul x t
          _ < |x| * |x|⁻¹ := mul_lt_mul_of_pos_left ht (abs_pos.mpr hx)
          _ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr hx)
    exact one_div (1 - x * t) ▸ (hasSum_geometric_of_abs_lt_one hxt).congr_fun fun k ↦ by
      rw [mul_pow, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  exact iteratedDeriv_zero_eq_of_hasSum_egf hR hsum n

/-! ### 1. Probabilistic $r$-derangement numbers and finite convolution identities -/

/-- The probabilistic $r$-derangement number $D_n^{(r, Y)}$, defined via the $n$-th derivative at
$0$ of $\frac{t^r}{(1 - t)^{r + 1}} E[e^{-Yt}]$. -/
noncomputable def probRDerangementNum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (r n : ℕ) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * mgf Y P (-t)) 0

/-- Definitional unfolding of `probRDerangementNum`. -/
theorem probRDerangementNum_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (r n : ℕ) : probRDerangementNum P Y r n =
      iteratedDeriv n (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * mgf Y P (-t)) 0 := rfl

/-- Standard integer binomial coefficient $\binom{m}{k}$, equal to `Ring.choose m k.toNat` for
$k \ge 0$ and $0$ for $k < 0$. -/
def intBinom (m k : ℤ) : ℤ :=
  if k < 0 then 0 else Ring.choose m k.toNat

/-- Definitional unfolding of `intBinom`. -/
theorem intBinom_def (m k : ℤ) : intBinom m k = if k < 0 then 0 else Ring.choose m k.toNat := rfl

/-- Vanishing of `intBinom m k` for negative lower index $k < 0$. -/
@[simp, grind =]
theorem intBinom_of_neg {m k : ℤ} (hk : k < 0) : intBinom m k = 0 := by
  rw [intBinom_def, ite_eq_left hk]

/-- Evaluation of `intBinom m k` for nonnegative lower index $k \ge 0$. -/
@[simp, grind =]
theorem intBinom_of_nonneg {m k : ℤ} (hk : 0 ≤ k) : intBinom m k = Ring.choose m k.toNat := by
  rw [intBinom_def, ite_eq_right (not_lt.mpr hk)]

/-- Agreement of `intBinom` with `Nat.choose` on natural-number casts. -/
theorem intBinom_natCast_natCast (a b : ℕ) : intBinom (a : ℤ) (b : ℤ) = (a.choose b : ℤ) := by
  rw [intBinom_of_nonneg (Int.natCast_nonneg b), Int.toNat_natCast, Ring.choose_natCast]

section ProbRDerangement

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Below index $r$, the probabilistic $r$-derangement numbers vanish: $D_n^{(r, Y)} = 0$ for
$n < r$. -/
theorem probRDerangementNum_eq_zero_of_lt {Y : Ω → ℝ} {r n : ℕ} (hnr : n < r) :
    probRDerangementNum P Y r n = 0 := by
  rw [probRDerangementNum_def]
  let f : ℝ → ℝ := fun t ↦ t ^ r / (1 - t) ^ (r + 1) * mgf Y P (-t)
  have hf0 : f 0 = 0 := by
    have hr0 : r ≠ 0 := by omega
    simp [f, zero_pow hr0]
  by_cases hY : 0 ∈ interior (integrableExpSet Y P)
  · have hinv : AnalyticAt ℝ (fun t : ℝ ↦ ((1 - t) ^ (r + 1))⁻¹) 0 :=
      ((analyticAt_const.sub analyticAt_id).pow (r + 1)).inv (by norm_num)
    have hfactor : f = (id : ℝ → ℝ) ^ r *
        ((fun t : ℝ ↦ ((1 - t) ^ (r + 1))⁻¹) * fun t ↦ mgf Y P (-t)) := funext fun t ↦ by
      simp only [f, id_eq, Pi.mul_apply, Pi.pow_apply, div_eq_mul_inv]; ring
    change iteratedDeriv n f 0 = 0
    rw [hfactor, iteratedDeriv_mul (analyticAt_id.pow r).contDiffAt
      (hinv.mul (analyticAt_mgf_neg hY)).contDiffAt]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [iteratedDeriv_pow_eq_zero_of_lt analyticAt_id rfl
        (lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hi) hnr), mul_zero, zero_mul]
  · have hnot_both : ¬ ((∃ a > 0, -a ∈ integrableExpSet Y P) ∧
        (∃ b > 0, b ∈ integrableExpSet Y P)) := by
      rintro ⟨⟨a, ha_pos, ha⟩, ⟨b, hb_pos, hb⟩⟩
      apply hY
      refine mem_interior.mpr ⟨Set.Ioo (-a) b, ?_, isOpen_Ioo, ⟨by linarith, hb_pos⟩⟩
      intro x hx
      exact (convex_integrableExpSet.ordConnected.out ha hb) ⟨hx.1.le, hx.2.le⟩
    rcases not_and_or.mp hnot_both with hno_neg | hno_pos
    · push Not at hno_neg
      exact iteratedDeriv_zero_of_eq_zero_on_Ici (f := f) (fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · exact hf0
        · simp [f, mgf_undef (hno_neg t ht_pos)]) n
    · push Not at hno_pos
      have hneg : iteratedDeriv n (fun t : ℝ ↦ f (-t)) 0 = 0 :=
        iteratedDeriv_zero_of_eq_zero_on_Ici (fun t ht ↦ by
          rcases eq_or_lt_of_le ht with rfl | ht_pos
          · simpa using hf0
          · simp [f, mgf_undef (hno_pos t ht_pos)]) n
      rw [iteratedDeriv_comp_neg n f 0, neg_zero, smul_eq_mul] at hneg
      exact (mul_eq_zero.mp hneg).resolve_left (pow_ne_zero n (by norm_num))

/-- At $r = 0$, $D_n^{(0, Y)}$ coincides with `probDerangementNum P Y n`. -/
@[simp, grind =]
theorem probRDerangementNum_zero_left (P : Measure Ω) (Y : Ω → ℝ) (n : ℕ) :
    probRDerangementNum P Y 0 n = probDerangementNum P Y n := by
  simp [probRDerangementNum_def, probDerangementNum_eq_iteratedDeriv]

/-- For $Y = 1$ on a probability space, `probRDerangementNum` specializes to `rDerangementNum`. -/
@[simp]
theorem probRDerangementNum_const_one (P : Measure Ω) [IsProbabilityMeasure P] (r n : ℕ) :
    probRDerangementNum P (fun _ : Ω ↦ (1 : ℝ)) r n = rDerangementNum r n := by
  simp [probRDerangementNum_def, rDerangementNum_def]

/-- Convergent EGF $\sum_{n=0}^{\infty} D_n^{(r, Y)} \frac{t^n}{n!} =
\frac{t^r}{(1 - t)^{r + 1}} E[e^{-Yt}]$ near $0$. -/
theorem hasSum_probRDerangementNum_egf {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (r : ℕ) :
    ∃ R > 0, ∀ t : ℝ, |t| < R →
      HasSum (fun n : ℕ ↦ probRDerangementNum P Y r n * (t ^ n / (n.factorial : ℝ)))
        (t ^ r / (1 - t) ^ (r + 1) * mgf Y P (-t)) := by
  have hinv : AnalyticAt ℝ (fun t : ℝ ↦ ((1 - t) ^ (r + 1))⁻¹) 0 :=
    ((analyticAt_const.sub analyticAt_id).pow (r + 1)).inv (by norm_num)
  have han : AnalyticAt ℝ (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * mgf Y P (-t)) 0 := by
    rw [show (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * mgf Y P (-t)) =
      (fun t : ℝ ↦ t ^ r) * (fun t ↦ ((1 - t) ^ (r + 1))⁻¹ * mgf Y P (-t)) from
      funext fun _ ↦ by dsimp only [Pi.mul_apply]; ring]
    exact (analyticAt_id.pow r).mul (hinv.mul (analyticAt_mgf_neg hY))
  exact exists_hasSum_iteratedDeriv_of_analyticAt han

/-- Shifted convergent EGF $\sum_{n=0}^{\infty} D_{n + r}^{(r, Y)} \frac{t^{n + r}}{(n + r)!} =
\frac{t^r}{(1 - t)^{r + 1}} E[e^{-Yt}]$ near $0$. -/
theorem hasSum_probRDerangementNum_egf_nat_add {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (r : ℕ) :
    ∃ R > 0, ∀ t : ℝ, |t| < R →
      HasSum (fun n : ℕ ↦
        probRDerangementNum P Y r (n + r) * (t ^ (n + r) / ((n + r).factorial : ℝ)))
        (t ^ r / (1 - t) ^ (r + 1) * mgf Y P (-t)) := by
  obtain ⟨R, hR_pos, hR⟩ := hasSum_probRDerangementNum_egf hY r
  refine ⟨R, hR_pos, fun t ht ↦ (hasSum_nat_add_iff
    (f := fun n ↦ probRDerangementNum P Y r n * (t ^ n / (n.factorial : ℝ))) r).mpr ?_⟩
  rw [Finset.sum_eq_zero fun i hi ↦ by
    rw [probRDerangementNum_eq_zero_of_lt (Finset.mem_range.mp hi), zero_mul], add_zero]
  exact hR t ht

/-- Explicit alternating-moment formula
$D_n^{(r, Y)} = n! \sum_{k=r}^n \binom{k}{r} (-1)^{n - k} \frac{E[Y^{n - k}]}{(n - k)!}$ for
$0 \le r \le n$. -/
theorem probRDerangementNum_eq_factorial_mul_sum {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) {r n : ℕ} (hrn : r ≤ n) :
    probRDerangementNum P Y r n =
      (n.factorial : ℝ) * ∑ k ∈ Finset.Icc r n,
        (k.choose r : ℝ) * (-1 : ℝ) ^ (n - k) * (∫ ω, Y ω ^ (n - k) ∂P) /
          ((n - k).factorial : ℝ) := by
  have hrat_cd : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1)) 0 := by
    fun_prop (disch := norm_num)
  rw [probRDerangementNum_def,
    iteratedDeriv_fun_mul hrat_cd (analyticAt_mgf_neg hY).contDiffAt]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrn
  rw [show r + d + 1 = r + (d + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun k hk ↦ by
      rw [iteratedDeriv_pow_div_one_sub_pow_zero r k,
        ite_eq_right (not_le.mpr (Finset.mem_range.mp hk)), mul_zero, zero_mul],
    zero_add, Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ r + j)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right r j,
      Nat.add_le_add_left (Finset.mem_range_succ_iff.mp hj) r⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - r, Finset.mem_range_succ_iff.mpr (by
      have := (Finset.mem_Icc.mp hk).2; omega), by
      have := (Finset.mem_Icc.mp hk).1; omega⟩)
    fun j hj ↦ ?_
  have hjd : j ≤ d := Finset.mem_range_succ_iff.mp hj
  have hkn : r + j ≤ r + d := Nat.add_le_add_left hjd r
  rw [iteratedDeriv_pow_div_one_sub_pow_zero r (r + j), ite_eq_left (Nat.le_add_right r j),
    iteratedDeriv_mgf_neg_zero hY (r + d - (r + j))]
  have hcf : ((r + d).choose (r + j) : ℝ) * ((r + j).factorial : ℝ) =
      ((r + d).factorial : ℝ) / ((r + d - (r + j)).factorial : ℝ) := by
    have h := choose_mul_factorial_div_eq (Nat.sub_le (r + d) (r + j))
    rwa [Nat.sub_sub_self hkn, Nat.choose_symm hkn] at h
  calc ((r + d).choose (r + j) : ℝ) * (((r + j).choose r : ℝ) * ((r + j).factorial : ℝ)) *
        ((-1 : ℝ) ^ (r + d - (r + j)) * ∫ ω, Y ω ^ (r + d - (r + j)) ∂P)
      = (((r + d).choose (r + j) : ℝ) * ((r + j).factorial : ℝ)) * ((r + j).choose r : ℝ) *
          (-1 : ℝ) ^ (r + d - (r + j)) * (∫ ω, Y ω ^ (r + d - (r + j)) ∂P) := by ring
    _ = ((r + d).factorial : ℝ) *
          (((r + j).choose r : ℝ) * (-1 : ℝ) ^ (r + d - (r + j)) *
            (∫ ω, Y ω ^ (r + d - (r + j)) ∂P) / ((r + d - (r + j)).factorial : ℝ)) := by
        rw [hcf]; ring

/-- Shifted probabilistic $r$-derangement convolution
$D_{n + r}^{(r, Y)} = (n + r)! \sum_{l=0}^n \binom{r + l - 1}{l} \frac{D_{n - l}^Y}{(n - l)!}$
valid for all $n, r \ge 0$ via `Ring.choose`. -/
theorem probRDerangementNum_add_eq_factorial_mul_sum {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n r : ℕ) :
    probRDerangementNum P Y r (n + r) =
      ((n + r).factorial : ℝ) * ∑ l ∈ Finset.range (n + 1),
        (Ring.choose ((r : ℤ) + l - 1) l : ℝ) * probDerangementNum P Y (n - l) /
          ((n - l).factorial : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ 1 / (1 - t) ^ (r + 1) * mgf Y P (-t)
  have hg_an : AnalyticAt ℝ g 0 := by
    have hinv : AnalyticAt ℝ (fun t : ℝ ↦ ((1 - t) ^ (r + 1))⁻¹) 0 :=
      ((analyticAt_const.sub analyticAt_id).pow (r + 1)).inv (by norm_num)
    rw [show g = fun t ↦ ((1 - t) ^ (r + 1))⁻¹ * mgf Y P (-t) from
      funext fun _ ↦ by dsimp only [g]; ring]
    exact hinv.mul (analyticAt_mgf_neg hY)
  have hrel : probRDerangementNum P Y r (n + r) =
      iteratedDeriv n g 0 * (((n + r).factorial : ℝ) / (n.factorial : ℝ)) := by
    rw [probRDerangementNum_def,
      show (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * mgf Y P (-t)) = fun t ↦ t ^ r * g t from
        funext fun _ ↦ by dsimp only [g]; ring]
    exact iteratedDeriv_pow_mul_add_zero hg_an r n
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hasSum_probDerangementNum_egf hY
  let R : ℝ := min 1 R₀
  have hR_pos : 0 < R := lt_min zero_lt_one hR₀_pos
  have hg_sum : ∀ t : ℝ, |t| < R →
      HasSum (fun m : ℕ ↦
        (∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) *
          ((Ring.choose ((r : ℤ) + l - 1) l : ℝ) * (l.factorial : ℝ)) *
          probDerangementNum P Y (m - l)) *
        (t ^ m / (m.factorial : ℝ))) (g t) := fun t ht ↦ by
    have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp ht1).2)
    have hsplit : g t = (1 - t)⁻¹ ^ r * (1 / (1 - t) * mgf Y P (-t)) := by
      dsimp only [g]
      rw [pow_succ', inv_pow]
      field_simp [hne, pow_ne_zero r hne]
    rw [hsplit]
    exact hasSum_egf_mul hR_pos
      (fun _ hs ↦ hasSum_inv_one_sub_pow_ringChoose_egf r (lt_of_lt_of_le hs (min_le_left _ _)))
      (fun s hs ↦ hR₀ s (lt_of_lt_of_le hs (min_le_right _ _))) ht
  rw [hrel, iteratedDeriv_zero_eq_of_hasSum_egf hR_pos hg_sum n]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc (∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) *
          ((Ring.choose ((r : ℤ) + l - 1) l : ℝ) * (l.factorial : ℝ)) *
          probDerangementNum P Y (n - l)) *
        (((n + r).factorial : ℝ) / (n.factorial : ℝ))
      = ((n + r).factorial : ℝ) * ((1 / (n.factorial : ℝ)) *
          ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) *
            ((Ring.choose ((r : ℤ) + l - 1) l : ℝ) * (l.factorial : ℝ)) *
            probDerangementNum P Y (n - l)) := by ring
    _ = ((n + r).factorial : ℝ) * ∑ l ∈ Finset.range (n + 1),
          (Ring.choose ((r : ℤ) + l - 1) l : ℝ) * probDerangementNum P Y (n - l) /
            ((n - l).factorial : ℝ) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hln : l ≤ n := Finset.mem_range_succ_iff.mp hl
        have hcf : (n.choose l : ℝ) * (l.factorial : ℝ) =
            (n.factorial : ℝ) / ((n - l).factorial : ℝ) := by
          have h := choose_mul_factorial_div_eq (Nat.sub_le n l)
          rwa [Nat.sub_sub_self hln, Nat.choose_symm hln] at h
        calc 1 / (n.factorial : ℝ) *
              ((n.choose l : ℝ) * ((Ring.choose ((r : ℤ) + l - 1) l : ℝ) * (l.factorial : ℝ)) *
                probDerangementNum P Y (n - l))
            = (1 / (n.factorial : ℝ)) * ((n.choose l : ℝ) * (l.factorial : ℝ)) *
                (Ring.choose ((r : ℤ) + l - 1) l : ℝ) * probDerangementNum P Y (n - l) := by ring
          _ = (Ring.choose ((r : ℤ) + l - 1) l : ℝ) * probDerangementNum P Y (n - l) /
                ((n - l).factorial : ℝ) := by rw [hcf]; field_simp [hn0]

/-- Shifted probabilistic $r$-derangement convolution
$D_{n + r}^{(r, Y)} = (n + r)! \sum_{l=0}^n \binom{r + l - 1}{l} \frac{D_{n - l}^Y}{(n - l)!}$
in `Nat.choose` for $r \ge 1$. -/
theorem probRDerangementNum_add_eq_factorial_mul_sum_natChoose {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    probRDerangementNum P Y r (n + r) =
      ((n + r).factorial : ℝ) * ∑ l ∈ Finset.range (n + 1),
        ((r + l - 1).choose l : ℝ) * probDerangementNum P Y (n - l) /
          ((n - l).factorial : ℝ) := by
  rw [probRDerangementNum_add_eq_factorial_mul_sum hY n r]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have harg : (((r : ℤ) : ℝ) + (l : ℝ) - 1) = ((r + l - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r + l)]; push_cast; ring
  rw [harg, Ring.choose_natCast]

/-- Convolution formula
$D_n^{(r, Y)} = n! \sum_{l=r}^n \binom{l - 1}{l - r} \frac{D_{n - l}^Y}{(n - l)!}$ valid for all
$0 \le r \le n$ via `Ring.choose`. -/
theorem probRDerangementNum_eq_sum_ringChoose_sub {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) {r n : ℕ} (hrn : r ≤ n) :
    probRDerangementNum P Y r n =
      (n.factorial : ℝ) * ∑ l ∈ Finset.Icc r n,
        (Ring.choose ((l : ℤ) - 1) (l - r) : ℝ) * probDerangementNum P Y (n - l) /
          ((n - l).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrn
  rw [add_comm r m, probRDerangementNum_add_eq_factorial_mul_sum hY m r]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ r + j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun l hl ↦ ⟨l - r, ?_, ?_⟩) fun j _ ↦ ?_
  · rw [Finset.mem_Icc]
    have := Finset.mem_range_succ_iff.mp hj; omega
  · rw [Finset.mem_range_succ_iff]
    have := (Finset.mem_Icc.mp hl).2; omega
  · have := (Finset.mem_Icc.mp hl).1; omega
  · have hsub1 : r + j - r = j := Nat.add_sub_cancel_left r j
    have hsub2 : m + r - (r + j) = m - j := by omega
    have hcast : (((r + j : ℕ) : ℤ) : ℝ) - 1 = ((r : ℤ) : ℝ) + (j : ℝ) - 1 := by push_cast; ring
    rw [hsub1, hsub2, hcast]

/-- Convolution formula
$D_n^{(r, Y)} = n! \sum_{l=r}^n \binom{l - 1}{r - 1} \frac{D_{n - l}^Y}{(n - l)!}$ for
$1 \le r \le n$. -/
theorem probRDerangementNum_eq_sum_choose_sub_one {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) {r n : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    probRDerangementNum P Y r n =
      (n.factorial : ℝ) * ∑ l ∈ Finset.Icc r n,
        ((l - 1).choose (r - 1) : ℝ) * probDerangementNum P Y (n - l) /
          ((n - l).factorial : ℝ) := by
  rw [probRDerangementNum_eq_sum_ringChoose_sub hY hrn]; congr 1
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hrl : r ≤ l := (Finset.mem_Icc.mp hl).1
  have harg : (((l : ℤ) : ℝ) - 1) = ((l - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ l)]; push_cast; ring
  have hsub : l - 1 - (r - 1) = l - r := by omega
  rw [harg, Ring.choose_natCast, ← hsub, Nat.choose_symm (by omega)]

/-- Concrete $r = 0, n = 0$ counterexample on $Y \sim \Gamma(1, 1)$ showing that under the standard
integer binomial convention $\binom{l - 1}{r - 1} = 0$ for $r = 0$ (`intBinom`), the literal
$r = 0$ case of $n! \sum_{l=r}^n \binom{l - 1}{r - 1} \frac{D_{n - l}^Y}{(n - l)!}$ evaluates to
$0 \neq 1 = D_0^{(0, Y)}$. -/
theorem gamma_counterexample_probRDerangementNum_r_zero :
    IsProbabilityMeasure (gammaMeasure 1 1) ∧
      0 ∈ interior (integrableExpSet id (gammaMeasure 1 1)) ∧
      probRDerangementNum (gammaMeasure 1 1) id 0 0 ≠
        ((0 : ℕ).factorial : ℝ) * ∑ l ∈ Finset.Icc (0 : ℕ) 0,
          (intBinom ((l : ℤ) - 1) ((0 : ℤ) - 1) : ℝ) *
            probDerangementNum (gammaMeasure 1 1) id (0 - l) / (((0 - l) : ℕ).factorial : ℝ) := by
  have hprob : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_of_hasLaw_gammaMeasure zero_lt_one zero_lt_one HasLaw.id
  refine ⟨hprob, mem_interior_integrableExpSet_of_hasLaw_gammaMeasure
    zero_lt_one zero_lt_one HasLaw.id, ?_⟩
  simp [intBinom_of_neg]

/-- Inverse moment identity
$E[Y^n] = n! \sum_{k=0}^n \frac{D_{k + r}^{(r, Y)}}{(k + r)!} (-1)^k \binom{r + 1}{n - k}$ for all
$n, r \ge 0$. -/
theorem moment_eq_factorial_mul_sum_probRDerangementNum {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n r : ℕ) :
    ∫ ω, Y ω ^ n ∂P =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
        probRDerangementNum P Y r (k + r) / ((k + r).factorial : ℝ) *
          (-1 : ℝ) ^ k * ((r + 1).choose (n - k) : ℝ) := by
  let g : ℝ → ℝ := fun t ↦ 1 / (1 - t) ^ (r + 1) * mgf Y P (-t)
  have hg_an : AnalyticAt ℝ g 0 := by
    have hinv : AnalyticAt ℝ (fun t : ℝ ↦ ((1 - t) ^ (r + 1))⁻¹) 0 :=
      ((analyticAt_const.sub analyticAt_id).pow (r + 1)).inv (by norm_num)
    rw [show g = fun t ↦ ((1 - t) ^ (r + 1))⁻¹ * mgf Y P (-t) from
      funext fun _ ↦ by dsimp only [g]; ring]
    exact hinv.mul (analyticAt_mgf_neg hY)
  have hg_deriv : ∀ k : ℕ, iteratedDeriv k g 0 =
      (k.factorial : ℝ) * (probRDerangementNum P Y r (k + r) / ((k + r).factorial : ℝ)) := by
    intro k
    have hrel : probRDerangementNum P Y r (k + r) =
        iteratedDeriv k g 0 * (((k + r).factorial : ℝ) / (k.factorial : ℝ)) := by
      rw [probRDerangementNum_def,
        show (fun t : ℝ ↦ t ^ r / (1 - t) ^ (r + 1) * mgf Y P (-t)) = fun t ↦ t ^ r * g t from
          funext fun _ ↦ by dsimp only [g]; ring]
      exact iteratedDeriv_pow_mul_add_zero hg_an r k
    rw [hrel]
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkr0 : ((k + r).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + r))
    field_simp [hk0, hkr0]
  have hev : (fun t : ℝ ↦ mgf Y P (-t)) =ᶠ[𝓝 0] fun t : ℝ ↦ g t * (1 - t) ^ (r + 1) := by
    filter_upwards [isOpen_Iio.mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    dsimp only [g]
    have hne : (1 - t) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) (sub_ne_zero.mpr (ne_of_gt ht))
    field_simp [hne]
  have h1t_cd : ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t) ^ (r + 1)) 0 := by fun_prop
  have hlhs := hev.iteratedDeriv_eq n
  rw [iteratedDeriv_mgf_neg_zero hY n, iteratedDeriv_fun_mul hg_an.contDiffAt h1t_cd] at hlhs
  have hsign : ∀ k : ℕ, k ≤ n → (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]
    simp
  calc ∫ ω, Y ω ^ n ∂P
      = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * ∫ ω, Y ω ^ n ∂P) := by
          rw [← mul_assoc, ← mul_pow]; simp
    _ = (-1 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDeriv k g 0 *
            iteratedDeriv (n - k) (fun t : ℝ ↦ (1 - t) ^ (r + 1)) 0 := by rw [hlhs]
    _ = (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1),
          probRDerangementNum P Y r (k + r) / ((k + r).factorial : ℝ) *
            (-1 : ℝ) ^ k * ((r + 1).choose (n - k) : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
        rw [hg_deriv k, iteratedDeriv_one_sub_pow_zero (r + 1) (n - k)]
        have hcf : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
            (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
        calc (-1 : ℝ) ^ n * ((n.choose k : ℝ) *
              ((k.factorial : ℝ) * (probRDerangementNum P Y r (k + r) / ((k + r).factorial : ℝ))) *
              ((-1 : ℝ) ^ (n - k) * ((r + 1).choose (n - k) : ℝ) * ((n - k).factorial : ℝ)))
            = ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) *
                (probRDerangementNum P Y r (k + r) / ((k + r).factorial : ℝ)) *
                ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k)) * ((r + 1).choose (n - k) : ℝ) := by ring
          _ = (n.factorial : ℝ) *
                (probRDerangementNum P Y r (k + r) / ((k + r).factorial : ℝ) *
                  (-1 : ℝ) ^ k * ((r + 1).choose (n - k) : ℝ)) := by
              rw [hcf, hsign k hkn]; ring

end ProbRDerangement

/-! ### 2. Probabilistic derangement polynomials of type 2 -/

/-- The probabilistic derangement polynomial of type 2 $d_n^Y(x)$, defined via the $n$-th
derivative at $0$ of $\frac{1}{1 - xt} E[e^{-Yt}]$. -/
noncomputable def probDerangementPolyType2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n (fun t : ℝ ↦ 1 / (1 - x * t) * mgf Y P (-t)) 0

/-- Definitional unfolding of `probDerangementPolyType2`. -/
theorem probDerangementPolyType2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (n : ℕ) (x : ℝ) : probDerangementPolyType2 P Y n x =
      iteratedDeriv n (fun t : ℝ ↦ 1 / (1 - x * t) * mgf Y P (-t)) 0 := rfl

section ProbDerangementPolyType2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Convergent EGF $\sum_{n=0}^{\infty} d_n^Y(x) \frac{t^n}{n!} = \frac{1}{1 - xt} E[e^{-Yt}]$ near
$0$. -/
theorem hasSum_probDerangementPolyType2_egf {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ probDerangementPolyType2 P Y n x * (t ^ n / (n.factorial : ℝ)))
        (1 / (1 - x * t) * mgf Y P (-t)) := by
  have hinv : AnalyticAt ℝ (fun t : ℝ ↦ (1 - x * t)⁻¹) 0 :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by norm_num)
  have han : AnalyticAt ℝ (fun t : ℝ ↦ 1 / (1 - x * t) * mgf Y P (-t)) 0 := by
    rw [show (fun t : ℝ ↦ 1 / (1 - x * t) * mgf Y P (-t)) =
      (fun t : ℝ ↦ (1 - x * t)⁻¹) * fun t ↦ mgf Y P (-t) from
      funext fun _ ↦ by dsimp only [Pi.mul_apply]; ring]
    exact hinv.mul (analyticAt_mgf_neg hY)
  exact exists_hasSum_iteratedDeriv_of_analyticAt han

/-- For $Y = 1$ on a probability space, `probDerangementPolyType2` specializes to
`derangementPolyType2`. -/
@[simp]
theorem probDerangementPolyType2_const_one (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (x : ℝ) : probDerangementPolyType2 P (fun _ : Ω ↦ (1 : ℝ)) n x = derangementPolyType2 n x := by
  simp [probDerangementPolyType2_def, derangementPolyType2_def]

/-- Evaluating `probDerangementPolyType2` at $x = 1$ recovers `probDerangementNum`. -/
@[simp, grind =]
theorem probDerangementPolyType2_one_right (P : Measure Ω) (Y : Ω → ℝ) (n : ℕ) :
    probDerangementPolyType2 P Y n 1 = probDerangementNum P Y n := by
  simp [probDerangementPolyType2_def, probDerangementNum_eq_iteratedDeriv]

/-- Degree-zero probabilistic type 2 derangement polynomial $d_0^Y(x) = 1$. -/
@[simp, grind =]
theorem probDerangementPolyType2_zero_left [IsProbabilityMeasure P] (Y : Ω → ℝ) (x : ℝ) :
    probDerangementPolyType2 P Y 0 x = 1 := by
  simp [probDerangementPolyType2_def]

/-- Explicit moment-polynomial formula
$d_n^Y(x) = n! \sum_{k=0}^n \frac{(-1)^k}{k!} E[Y^k] x^{n - k}$. -/
theorem probDerangementPolyType2_eq_factorial_mul_sum {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n : ℕ) (x : ℝ) :
    probDerangementPolyType2 P Y n x =
      (n.factorial : ℝ) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) * (∫ ω, Y ω ^ k ∂P) *
          x ^ (n - k) := by
  have hinv : ContDiffAt ℝ n (fun t : ℝ ↦ 1 / (1 - x * t)) 0 := by fun_prop (disch := norm_num)
  rw [probDerangementPolyType2_def,
    show (fun t : ℝ ↦ 1 / (1 - x * t) * mgf Y P (-t)) =
      fun t : ℝ ↦ (fun s ↦ mgf Y P (-s)) t * (1 / (1 - x * t)) from funext fun _ ↦ by ring,
    iteratedDeriv_fun_mul (analyticAt_mgf_neg hY).contDiffAt hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [iteratedDeriv_mgf_neg_zero hY k, iteratedDeriv_inv_one_sub_mul_zero x (n - k)]
  have hcf := choose_mul_factorial_div_eq hkn
  calc (n.choose k : ℝ) * ((-1 : ℝ) ^ k * ∫ ω, Y ω ^ k ∂P) * (x ^ (n - k) * ((n - k).factorial : ℝ))
      = ((n.choose k : ℝ) * ((n - k).factorial : ℝ)) * (-1 : ℝ) ^ k * (∫ ω, Y ω ^ k ∂P) *
          x ^ (n - k) := by ring
    _ = (n.factorial : ℝ) *
          ((-1 : ℝ) ^ k / (k.factorial : ℝ) * (∫ ω, Y ω ^ k ∂P) * x ^ (n - k)) := by
        rw [hcf]; ring

/-- First-order recurrence $d_n^Y(x) = n x d_{n - 1}^Y(x) + (-1)^n E[Y^n]$ for $n \ge 1$. -/
theorem probDerangementPolyType2_eq_mul_pred_add {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    probDerangementPolyType2 P Y n x =
      (n : ℝ) * x * probDerangementPolyType2 P Y (n - 1) x +
        (-1 : ℝ) ^ n * ∫ ω, Y ω ^ n ∂P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, probDerangementPolyType2_eq_factorial_mul_sum hY (m + 1) x,
    probDerangementPolyType2_eq_factorial_mul_sum hY m x, Finset.sum_range_succ, mul_add]
  have hlast : ((m + 1).factorial : ℝ) *
      ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) * (∫ ω, Y ω ^ (m + 1) ∂P) *
        x ^ (m + 1 - (m + 1))) = (-1 : ℝ) ^ (m + 1) * ∫ ω, Y ω ^ (m + 1) ∂P := by
    rw [Nat.sub_self, pow_zero, mul_one]
    have hm1 : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    field_simp [hm1]
  rw [hlast]; congr 1
  rw [Nat.factorial_succ]
  push_cast
  calc ((m : ℝ) + 1) * (m.factorial : ℝ) *
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k / (k.factorial : ℝ) * (∫ ω, Y ω ^ k ∂P) * x ^ (m + 1 - k)
      = ((m : ℝ) + 1) * (m.factorial : ℝ) *
          (x * ∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ k / (k.factorial : ℝ) * (∫ ω, Y ω ^ k ∂P) * x ^ (m - k)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Finset.mem_range_succ_iff.mp hk
          have hpow : x ^ (m + 1 - k) = x * x ^ (m - k) := by
            rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
          rw [hpow]; ring
    _ = ((m : ℝ) + 1) * x * ((m.factorial : ℝ) * ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k / (k.factorial : ℝ) * (∫ ω, Y ω ^ k ∂P) * x ^ (m - k)) := by ring

/-- Stirling-Fubini convolution identity
$\sum_{m=0}^n d_m^Y(x) \genfrac{\{}{\}}{0pt}{}{n}{m} =
\sum_{m=0}^n \sum_{l=0}^m (-1)^l \genfrac{\{}{\}}{0pt}{}{m}{l} \binom{n}{m} E[Y^l] F_{n - m}(x)$.
-/
theorem sum_probDerangementPolyType2_mul_stirlingSecond_eq {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n : ℕ) (x : ℝ) :
    ∑ m ∈ Finset.range (n + 1), probDerangementPolyType2 P Y m x * (n.stirlingSecond m : ℝ) =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ l * (m.stirlingSecond l : ℝ) * (n.choose m : ℝ) *
          (∫ ω, Y ω ^ l ∂P) * fubiniPoly x (n - m) := by
  let F : ℝ → ℝ := fun u ↦ 1 / (1 - x * u) * mgf Y P (-u)
  let g : ℝ → ℝ := fun t ↦ Real.exp t - 1
  have hg_an : AnalyticAt ℝ g 0 := by dsimp only [g]; fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hF_an : AnalyticAt ℝ F 0 := by
    have hinv : AnalyticAt ℝ (fun u : ℝ ↦ (1 - x * u)⁻¹) 0 :=
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by norm_num)
    rw [show F = (fun u : ℝ ↦ (1 - x * u)⁻¹) * fun u ↦ mgf Y P (-u) from
      funext fun _ ↦ by dsimp only [F, Pi.mul_apply]; ring]
    exact hinv.mul (analyticAt_mgf_neg hY)
  have hlhs : iteratedDeriv n (fun t : ℝ ↦ F (g t)) 0 =
      ∑ m ∈ Finset.range (n + 1), probDerangementPolyType2 P Y m x * (n.stirlingSecond m : ℝ) := by
    rw [iteratedDeriv_comp_zero_of_map_zero hF_an hg_an hg0 n]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← probDerangementPolyType2_def]
    congr 1
    exact iteratedDeriv_exp_sub_one_pow_div_factorial_zero n m
  have hmgf_comp : AnalyticAt ℝ (fun t : ℝ ↦ mgf Y P (-g t)) 0 :=
    AnalyticAt.comp (g := fun u : ℝ ↦ mgf Y P (-u)) (f := g)
      (by rw [hg0]; exact analyticAt_mgf_neg hY) hg_an
  have hfub_cd : ContDiffAt ℝ n (fun t : ℝ ↦ 1 / (1 - x * (Real.exp t - 1))) 0 := by
    fun_prop (disch := norm_num)
  have hrhs : iteratedDeriv n (fun t : ℝ ↦ F (g t)) 0 =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ l * (m.stirlingSecond l : ℝ) * (n.choose m : ℝ) *
          (∫ ω, Y ω ^ l ∂P) * fubiniPoly x (n - m) := by
    rw [show (fun t : ℝ ↦ F (g t)) =
        fun t : ℝ ↦ (fun s ↦ mgf Y P (-g s)) t * (1 / (1 - x * (Real.exp t - 1))) from
        funext fun _ ↦ by dsimp only [F, g]; ring,
      iteratedDeriv_fun_mul hmgf_comp.contDiffAt hfub_cd]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [iteratedDeriv_comp_zero_of_map_zero (analyticAt_mgf_neg hY) hg_an hg0 m,
      iteratedDeriv_fubini_egf_zero (n - m) x, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iteratedDeriv_mgf_neg_zero hY l]
    have hst : iteratedDeriv m (fun t : ℝ ↦ g t ^ l / (l.factorial : ℝ)) 0 =
        (m.stirlingSecond l : ℝ) := iteratedDeriv_exp_sub_one_pow_div_factorial_zero m l
    rw [hst]; ring
  exact hlhs.symm.trans hrhs

/-- Unsigned-Stirling-first-kind expansion
$d_n^Y(x) = \sum_{j=0}^n \sum_{l=0}^j \genfrac{[}{]}{0pt}{}{j}{l} \binom{n}{j} x^j (-1)^{n - j}
E[Y^{n - j}]$. -/
theorem probDerangementPolyType2_eq_sum_stirlingFirst {Y : Ω → ℝ}
    (hY : 0 ∈ interior (integrableExpSet Y P)) (n : ℕ) (x : ℝ) :
    probDerangementPolyType2 P Y n x =
      ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (j + 1),
        (j.stirlingFirst l : ℝ) * (n.choose j : ℝ) * x ^ j * (-1 : ℝ) ^ (n - j) *
          ∫ ω, Y ω ^ (n - j) ∂P := by
  have hcollapse : ∀ j : ℕ,
      ∑ l ∈ Finset.range (j + 1),
        (j.stirlingFirst l : ℝ) * (n.choose j : ℝ) * x ^ j * (-1 : ℝ) ^ (n - j) *
          (∫ ω, Y ω ^ (n - j) ∂P) =
        (j.factorial : ℝ) * (n.choose j : ℝ) * x ^ j * (-1 : ℝ) ^ (n - j) *
          ∫ ω, Y ω ^ (n - j) ∂P := fun j ↦ by
    have hsum : ∑ l ∈ Finset.range (j + 1), (j.stirlingFirst l : ℝ) = (j.factorial : ℝ) := by
      exact_mod_cast Nat.sum_stirlingFirst j
    rw [← hsum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  simp_rw [hcollapse]
  rw [← Finset.sum_range_reflect, probDerangementPolyType2_eq_factorial_mul_sum hY n x,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self hkn]
  rw [Nat.choose_symm hkn, mul_comm (((n - k).factorial : ℝ)) (n.choose k : ℝ),
    choose_mul_factorial_div_eq hkn]
  ring

end ProbDerangementPolyType2

/-! ### 3. $\Gamma(1, 1)$ specialization and intended-domain joint non-vacuity -/

section GammaSpecialization

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

/-- For $Y \sim \Gamma(1, 1)$ and $t > -1$,
$E[e^{(x - Y)t}] = \frac{1}{1 + t} e^t e^{(x - 1)t}$. -/
theorem mgf_const_sub_of_hasLaw_gammaMeasure_one_one
    (hY : HasLaw Y (gammaMeasure 1 1) P) (x : ℝ) {t : ℝ} (ht : -1 < t) :
    ∫ ω, Real.exp ((x - Y ω) * t) ∂P =
      1 / (1 + t) * Real.exp t * Real.exp ((x - 1) * t) := by
  have hnt : -t < 1 := by linarith
  have heq : (fun ω ↦ Real.exp ((x - Y ω) * t)) =
      fun ω ↦ Real.exp (x * t) * Real.exp ((-t) * Y ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  have hexp : Real.exp (x * t) = Real.exp t * Real.exp ((x - 1) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul, ← mgf,
    mgf_of_hasLaw_gammaMeasure zero_lt_one zero_lt_one hY hnt,
    div_one, sub_neg_eq_add, Real.rpow_neg_one, hexp]
  ring

/-- For $Y \sim \Gamma(1, 1)$ and $|t| < 1$,
$\sum_{l=0}^{\infty} (-1)^l D_l(1 - x) \frac{t^l}{l!} = E[e^{(x - Y)t}]$. -/
theorem hasSum_neg_one_pow_mul_derangementPoly_of_hasLaw_gammaMeasure_one_one
    (hY : HasLaw Y (gammaMeasure 1 1) P) (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun l : ℕ ↦ (-1 : ℝ) ^ l * derangementPoly l (1 - x) * (t ^ l / (l.factorial : ℝ)))
      (∫ ω, Real.exp ((x - Y ω) * t) ∂P) := by
  rw [mgf_const_sub_of_hasLaw_gammaMeasure_one_one hY x (abs_lt.mp ht).1]
  have hnt : |-t| < 1 := by simpa using ht
  have h := hasSum_derangementPoly_egf (1 - x) hnt
  have hrhs : Real.exp ((1 - x) * -t) / (1 - -t) * Real.exp (-(-t)) =
      1 / (1 + t) * Real.exp t * Real.exp ((x - 1) * t) := by
    rw [neg_neg, sub_neg_eq_add, show (1 - x) * -t = (x - 1) * t by ring]; ring
  rw [hrhs] at h
  refine h.congr_fun fun l ↦ ?_
  rw [neg_eq_neg_one_mul t, mul_pow]
  ring

/-- For $Y \sim \Gamma(1, 1)$,
$D_n^Y(x) = n! \sum_{l=0}^n \frac{(-1)^l}{l!} D_l(1 - x)$. -/
theorem probDerangementPoly_of_hasLaw_gammaMeasure_one_one
    (hY : HasLaw Y (gammaMeasure 1 1) P) (n : ℕ) (x : ℝ) :
    probDerangementPoly P Y n x =
      (n.factorial : ℝ) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ l / (l.factorial : ℝ) * derangementPoly l (1 - x) := by
  have hint := mem_interior_integrableExpSet_of_hasLaw_gammaMeasure zero_lt_one zero_lt_one hY
  rw [probDerangementPoly_eq_factorial_mul_sum hint n x]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpow : (fun ω ↦ (x - Y ω) ^ l) = fun ω ↦ (-1 : ℝ) ^ l * (Y ω - 1 + (1 - x)) ^ l := by
    ext ω
    rw [show x - Y ω = -1 * (Y ω - 1 + (1 - x)) by ring, mul_pow]
  rw [hpow, integral_const_mul, expect_sub_one_add_pow_eq_derangementPoly hY l (1 - x)]
  ring

/-- Concrete canonical-measure specialization of $D_n^Y(x)$ on `P = gammaMeasure 1 1` and
`Y = id`. -/
theorem probDerangementPoly_gammaMeasure_one_one (n : ℕ) (x : ℝ) :
    probDerangementPoly (gammaMeasure 1 1) id n x =
      (n.factorial : ℝ) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ l / (l.factorial : ℝ) * derangementPoly l (1 - x) :=
  probDerangementPoly_of_hasLaw_gammaMeasure_one_one HasLaw.id n x

/-- Under $Y \sim \Gamma(1, 1)$, the second probabilistic derangement number evaluates to
$D_2^Y = 2$, strictly separating it from the classical derangement number $D_2 = 1$. -/
theorem probDerangementNum_gammaMeasure_one_one_two :
    probDerangementNum (gammaMeasure 1 1) id 2 = 2 := by
  rw [probDerangementNum_def, probDerangementPoly_gammaMeasure_one_one 2 0, sub_zero]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    derangementPoly_one_right, Nat.factorial]
  norm_num

/-- Joint intended-domain non-vacuity witness: for every $\alpha > 0$ and $\beta > 0$, the
canonical Gamma probability space $(\mathbb{R}, \Gamma(\alpha, \beta), \mathrm{id})$ and its
countable product space $(\mathbb{N} \to \mathbb{R}, \bigotimes_j \Gamma(\alpha, \beta),
\mathrm{iidSeq}(\mathrm{id}))$ simultaneously satisfy all standing probability, law, MGF-interior,
and i.i.d. copy hypotheses of the paper, while at $(\alpha, \beta) = (1, 1)$ the probabilistic
derangement sequence $D_2^Y = 2$ strictly differs from the constant-one classical sequence
$D_2 = 1$. -/
theorem gamma_domain_witness {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (gammaMeasure α β) ∧
      IsProbabilityMeasure (iidMeasure (gammaMeasure α β)) ∧
      HasLaw (id : ℝ → ℝ) (gammaMeasure α β) (gammaMeasure α β) ∧
      0 ∈ interior (integrableExpSet (id : ℝ → ℝ) (gammaMeasure α β)) ∧
      iIndepFun (iidSeq (id : ℝ → ℝ)) (iidMeasure (gammaMeasure α β)) ∧
      (∀ j : ℕ, IdentDistrib (iidSeq (id : ℝ → ℝ) j) (id : ℝ → ℝ)
        (iidMeasure (gammaMeasure α β)) (gammaMeasure α β)) ∧
      probDerangementNum (gammaMeasure 1 1) id 2 ≠ (numDerangements 2 : ℝ) := by
  have hprob : IsProbabilityMeasure (gammaMeasure α β) :=
    isProbabilityMeasure_of_hasLaw_gammaMeasure hα hβ HasLaw.id
  refine ⟨hprob, inferInstance, HasLaw.id,
    mem_interior_integrableExpSet_of_hasLaw_gammaMeasure hα hβ HasLaw.id,
    iIndepFun_iidSeq measurable_id, identDistrib_iidSeq measurable_id, ?_⟩
  rw [probDerangementNum_gammaMeasure_one_one_two]
  norm_num [numDerangements]

end GammaSpecialization

end Papers.arxiv_2401_03986
