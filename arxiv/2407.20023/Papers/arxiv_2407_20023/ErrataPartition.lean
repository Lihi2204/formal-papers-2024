module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tingyu Tao, "Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
Zeta Function", arXiv:2407.20023 (v1), https://arxiv.org/abs/2407.20023v1. Original paper
copyright (c) 2024 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2407_20023/README.md. -/

public import Papers.arxiv_2407_20023.Parameters

import Papers.arxiv_2407_20023.Errata
import PaperLib.NumberTheory.Analytic.HarperSplitting
import PaperLib.NumberTheory.ZetaMoments.CosineDiagonal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Additional Counterexamples for Partition and Prime-Square Discrepancies in `arXiv:2407.20023v1`

Companion module to `Papers.arxiv_2407_20023.Errata` providing constructive Lean 4
counterexamples on the genuine definitions of `Papers.arxiv_2407_20023` for three additional
statement discrepancies in `main.tex` (`arXiv:2407.20023v1`):

1. **Direction reversal in the cutoff exponential bound (`main.tex`, line 171)**:
   - `erratum_sec2_cutoff_exp_dominance`: `main.tex` line 171 states
     $\beta_{\mathcal{I}} \le c_1 e^{-c_2 k} = O(e^{-c_2 k})$, hence
     $e^{2k / \beta_{\mathcal{I}}} = O(e^{e^{c_2 k}})$. In Theorem 1's large-$T$ regime
     ($T \ge \exp(\exp(\exp(c_2 k / 2)))$), $\beta_1 \le e^{-c_2 k}$ gives $\mathcal{I} \ge 2$ and
     $0 < \beta_{\mathcal{I}} \le c_1 e^{-c_2 k}$, which yields the lower bound
     $\exp(2 k c_1^{-1} e^{c_2 k}) \le \exp(2 k / \beta_{\mathcal{I}})$; consequently, for every
     $C \in \mathbb{R}$, $C \exp(e^{c_2 k}) < \exp(2 k / \beta_{\mathcal{I}})$ for all sufficiently
     large $k$ and $T$, refuting $e^{2k / \beta_{\mathcal{I}}} = O(e^{e^{c_2 k}})$.
2. **Non-reality of the un-real-parted prime-square sum in Lemmas 3 and 4 (`main.tex`, lines 128,
   136)**:
   - `erratum_lemma3_lemma4_primeSqSum_nonreal`: at $k = 1$ and $T = \exp(\exp(10000^2))$
     (satisfying all standing hypotheses of Lemmas 3 and 4), there exists
     $t \in \mathcal{T}_{1, T}$ where
     $\mathrm{Im}\sum_{p \le \log T} \frac{1/2}{p^{1 + 2it}} \ne 0$, so the second sum written
     outside $\mathrm{Re}(\cdots)$ inside $\exp(\cdots)$ in Lemmas 3 and 4 is not real-valued.
3. **Failure of Lemma 2 part 1 for small $c_3$ (`main.tex`, line 115)**:
   - `erratum_lemma2_zero_small_c3`: for any $c_1 > 1$, $c_2 > 0$, $0 < c_3 \le 1 / 5$, $k \ge 1$,
     and $M > 0$, there exists $T \ge \exp(\exp((10000 k)^2))$ such that
     $M T \exp(-2 (\log\log T)^2 / c_1) < \mathrm{meas}(\mathcal{S}_{k, T}(0))$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_20023`:
- `erratum_sec2_cutoff_exp_dominance`
- `erratum_lemma3_lemma4_primeSqSum_nonreal`
- `erratum_lemma2_zero_small_c3`

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.20023v1`):
- Line 171 (Section 2, proof of Theorem 1): `erratum_sec2_cutoff_exp_dominance`.
- Line 128 and line 136:
  `erratum_lemma3_lemma4_primeSqSum_nonreal`.
- Line 115 (`\label{lemma2}`, first estimate): `erratum_lemma2_zero_small_c3`.

## Formalization Notes

All statements in this module formalize explicit counterexamples to the source discrepancies
listed above.
-/

@[expose] public section

open AnalyticNumberTheory Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_2407_20023

/-! ### 1. Cutoff Exponential Direction Reversal (`main.tex`, line 171) -/

/-- Counterexample for the cutoff dominance claim
"$\beta_{\mathcal{I}} \le c_1 e^{-c_2 k} = O(e^{-c_2 k})$, hence
$e^{2k / \beta_{\mathcal{I}}} = O(e^{e^{c_2 k}})$" (`line 171` of `arXiv:2407.20023v1`): whenever
$c_1 > 1$, $c_2 > 0$, $k > 0$, and $T \ge \exp(\exp(\exp(c_2 k / 2)))$, we have $\mathcal{I} \ge 2$
and $0 < \beta_{\mathcal{I}} \le c_1 e^{-c_2 k}$, which gives the lower bound
$\exp(2 k c_1^{-1} e^{c_2 k}) \le \exp(2 k / \beta_{\mathcal{I}})$; consequently, for any
$C \in \mathbb{R}$, there exist $k \ge 1$ and $T_0 > e$ such that
$C \exp(e^{c_2 k}) < \exp(2 k / \beta_{\mathcal{I}})$ for all $T \ge T_0$. -/
theorem erratum_sec2_cutoff_exp_dominance {c₁ c₂ : ℝ} (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) :
    (∀ k : ℝ, 0 < k → ∀ T : ℝ, Real.exp (Real.exp (Real.exp (c₂ * k / 2))) ≤ T →
      2 ≤ harperIndex c₁ c₂ k T ∧
      harperBeta c₁ T (harperIndex c₁ c₂ k T) ≤ c₁ * Real.exp (-c₂ * k) ∧
      Real.exp (2 * k * c₁⁻¹ * Real.exp (c₂ * k)) ≤
        Real.exp (2 * k / harperBeta c₁ T (harperIndex c₁ c₂ k T))) ∧
    (∀ C : ℝ, ∃ k : ℝ, 1 ≤ k ∧ ∃ T₀ : ℝ, Real.exp 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        C * Real.exp (Real.exp (c₂ * k)) <
          Real.exp (2 * k / harperBeta c₁ T (harperIndex c₁ c₂ k T))) := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have h_large : ∀ k : ℝ, 0 < k → ∀ T : ℝ, Real.exp (Real.exp (Real.exp (c₂ * k / 2))) ≤ T →
      2 ≤ harperIndex c₁ c₂ k T ∧
      harperBeta c₁ T (harperIndex c₁ c₂ k T) ≤ c₁ * Real.exp (-c₂ * k) ∧
      Real.exp (2 * k * c₁⁻¹ * Real.exp (c₂ * k)) ≤
        Real.exp (2 * k / harperBeta c₁ T (harperIndex c₁ c₂ k T)) := by
    intro k hk T hT
    have hexp_pos : 1 < Real.exp (c₂ * k / 2) := Real.one_lt_exp_iff.mpr (by positivity)
    have hlogT_ge : Real.exp (Real.exp (c₂ * k / 2)) ≤ Real.log T :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT)
    have hloglogT_ge : Real.exp (c₂ * k / 2) ≤ Real.log (Real.log T) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hlogT_ge)
    have hT_gt_e : Real.exp 1 < T := by
      have h1 : (1 : ℝ) < Real.exp (Real.exp (c₂ * k / 2)) :=
        Real.one_lt_exp_iff.mpr (zero_lt_one.trans hexp_pos)
      exact (Real.exp_lt_exp.mpr h1).trans_le hT
    have hsq_ge : Real.exp (c₂ * k) ≤ (Real.log (Real.log T)) ^ 2 := by
      calc Real.exp (c₂ * k) = (Real.exp (c₂ * k / 2)) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ (Real.log (Real.log T)) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hloglogT_ge 2
    have hβ₁_le : harperBeta c₁ T 1 ≤ Real.exp (-c₂ * k) := by
      rw [harperBeta_succ, pow_zero, show -c₂ * k = -(c₂ * k) by ring, Real.exp_neg,
        one_div, inv_le_inv₀ (sq_pos_of_pos (zero_lt_one.trans (hexp_pos.trans_le hloglogT_ge)))
          (Real.exp_pos _)]
      exact hsq_ge
    obtain ⟨hI2, hβI_le⟩ := two_le_harperIndex_of_beta_one_le hc₁ hT_gt_e hβ₁_le
    have hβI_pos : 0 < harperBeta c₁ T (harperIndex c₁ c₂ k T) :=
      harperBeta_pos hc₁_pos hT_gt_e (by omega)
    have hdiv_ge : 2 * k * c₁⁻¹ * Real.exp (c₂ * k) ≤
        2 * k / harperBeta c₁ T (harperIndex c₁ c₂ k T) := by
      have hrew : 2 * k * c₁⁻¹ * Real.exp (c₂ * k) = 2 * k / (c₁ * Real.exp (-c₂ * k)) := by
        rw [show -c₂ * k = -(c₂ * k) by ring, Real.exp_neg]
        field_simp [hc₁_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left (by positivity) hβI_pos hβI_le
    exact ⟨hI2, hβI_le, Real.exp_le_exp.mpr hdiv_ge⟩
  refine ⟨h_large, fun C ↦ ?_⟩
  let k : ℝ := max c₁ (max 1 ((|Real.log (|C| + 1)| + 1) / c₂))
  have hc₁_le_k : c₁ ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk_pos : 0 < k := zero_lt_one.trans_le hk1
  let T₀ : ℝ := Real.exp (Real.exp (Real.exp (c₂ * k / 2)))
  have hT₀ : Real.exp 1 < T₀ := by
    have h1 : (1 : ℝ) < Real.exp (Real.exp (c₂ * k / 2)) :=
      Real.one_lt_exp_iff.mpr (Real.exp_pos _)
    exact Real.exp_lt_exp.mpr h1
  refine ⟨k, hk1, T₀, hT₀, fun T hT ↦ ?_⟩
  obtain ⟨_, _, hrev⟩ := h_large k hk_pos T hT
  let E : ℝ := Real.exp (c₂ * k)
  have hE_pos : 0 < E := Real.exp_pos _
  have hlogC_le_E : Real.log (|C| + 1) + 1 ≤ E := by
    have h1 : (|Real.log (|C| + 1)| + 1) / c₂ ≤ k :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : |Real.log (|C| + 1)| + 1 ≤ c₂ * k := by
      rw [div_le_iff₀ hc₂] at h1; linarith
    have h3 : Real.log (|C| + 1) ≤ |Real.log (|C| + 1)| := le_abs_self _
    have h4 : c₂ * k ≤ E := by linarith [Real.add_one_le_exp (c₂ * k)]
    linarith
  have hC1_lt_expE : |C| + 1 < Real.exp E := by
    have hpos_C1 : 0 < |C| + 1 := by positivity
    calc |C| + 1 = Real.exp (Real.log (|C| + 1)) := (Real.exp_log hpos_C1).symm
      _ < Real.exp E := Real.exp_lt_exp.mpr (by linarith)
  have h2E_le : 2 * E ≤ 2 * k * c₁⁻¹ * E := by
    have h1 : (1 : ℝ) ≤ k * c₁⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hc₁_pos]
      exact hc₁_le_k
    nlinarith
  have hexp_ge : C * Real.exp E < Real.exp (2 * k * c₁⁻¹ * E) := by
    have h1 : C * Real.exp E ≤ (|C| + 1) * Real.exp E :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.exp_pos _).le
    have h2 : (|C| + 1) * Real.exp E < Real.exp E * Real.exp E :=
      mul_lt_mul_of_pos_right hC1_lt_expE (Real.exp_pos _)
    have h3 : Real.exp E * Real.exp E = Real.exp (2 * E) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp (2 * E) ≤ Real.exp (2 * k * c₁⁻¹ * E) := Real.exp_le_exp.mpr h2E_le
    linarith
  exact hexp_ge.trans_le hrev

/-! ### 2. Non-Reality of the Prime-Square Sum in Lemmas 3 and 4 (`main.tex`, lines 128, 136) -/

private lemma abs_intervalIntegral_cos_mul_le {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    |∫ t in a..b, Real.cos (ω * t)| ≤ 2 / |ω| := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x) / ω) (Real.cos (ω * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ω * x) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * t) * ω) t :=
      (Real.hasDerivAt_sin (ω * t)).comp t h1
    convert h2.div_const ω using 1
    field_simp [hω]
  have hcont : Continuous (fun t : ℝ ↦ Real.cos (ω * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b),
    ← sub_div, abs_div]
  have hnum : |Real.sin (ω * b) - Real.sin (ω * a)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one (ω * b), Real.abs_sin_le_one (ω * a)])
  exact div_le_div_of_nonneg_right hnum (abs_nonneg ω)

private lemma im_half_div_prime_cpow_one_add_two_t_I {p : ℕ} (hp : p.Prime) (t : ℝ) :
    (((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).im =
      -(1 / (2 * (p : ℝ))) * Real.sin (2 * t * Real.log (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcpow : (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) =
      ((p : ℝ) : ℂ) * Complex.exp ((2 * t * Real.log (p : ℝ) : ℝ) * Complex.I) := by
    rw [Complex.cpow_add _ _ hp_ne, Complex.cpow_one, Complex.cpow_def_of_ne_zero hp_ne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    congr 2; push_cast; ring
  have hdiv : ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I) =
      ((1 / (2 * (p : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-(2 * t * Real.log (p : ℝ)) : ℝ) * Complex.I) := by
    rw [hcpow, div_eq_mul_inv, mul_inv, ← Complex.exp_neg]
    field_simp [hp_ne]; push_cast; ring_nf; rw [mul_inv_cancel_right₀ hp_ne]
  rw [hdiv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_mul_I,
    Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
    Complex.I_re, Complex.I_im, Complex.sin_ofReal_im, Real.sin_neg]
  ring

private lemma intervalIntegral_sinPrimeSqSum_sq_ge {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {M : ℕ} (hPM : ∀ p ∈ P, p ≤ M) (hM_pos : 0 < M) {a : ℕ → ℝ} (ha_nn : ∀ p ∈ P, 0 ≤ a p)
    (ha_le : ∀ p ∈ P, a p ≤ 1) {T : ℝ} (hT_pos : 0 < T) :
    (T / 2 - 1) * (∑ p ∈ P, a p ^ 2) - 2 * (M : ℝ) ^ 3 ≤
      ∫ t in T..(2 * T), (∑ p ∈ P, a p * Real.sin (2 * t * Real.log (p : ℝ))) ^ 2 := by
  have hT_le : T ≤ 2 * T := by linarith
  have hsin_prod : ∀ p q : ℕ, ∀ t : ℝ,
      Real.sin (2 * t * Real.log (p : ℝ)) * Real.sin (2 * t * Real.log (q : ℝ)) =
        (Real.cos ((2 * (Real.log (p : ℝ) - Real.log (q : ℝ))) * t) -
          Real.cos ((2 * (Real.log (p : ℝ) + Real.log (q : ℝ))) * t)) / 2 := fun p q t ↦ by
    have h1 := Real.cos_sub (2 * t * Real.log (p : ℝ)) (2 * t * Real.log (q : ℝ))
    have h2 := Real.cos_add (2 * t * Real.log (p : ℝ)) (2 * t * Real.log (q : ℝ))
    have harg1 : 2 * t * Real.log (p : ℝ) - 2 * t * Real.log (q : ℝ) =
        2 * (Real.log (p : ℝ) - Real.log (q : ℝ)) * t := by ring
    have harg2 : 2 * t * Real.log (p : ℝ) + 2 * t * Real.log (q : ℝ) =
        2 * (Real.log (p : ℝ) + Real.log (q : ℝ)) * t := by ring
    rw [harg1] at h1; rw [harg2] at h2; linarith
  have hexpand : ∀ t : ℝ, (∑ p ∈ P, a p * Real.sin (2 * t * Real.log (p : ℝ))) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P,
        (a p * a q / 2) *
          (Real.cos ((2 * (Real.log (p : ℝ) - Real.log (q : ℝ))) * t) -
            Real.cos ((2 * (Real.log (p : ℝ) + Real.log (q : ℝ))) * t)) := fun t ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    calc (a p * Real.sin (2 * t * Real.log (p : ℝ))) *
          (a q * Real.sin (2 * t * Real.log (q : ℝ)))
        = (a p * a q) *
            (Real.sin (2 * t * Real.log (p : ℝ)) * Real.sin (2 * t * Real.log (q : ℝ))) := by ring
      _ = (a p * a q / 2) *
            (Real.cos ((2 * (Real.log (p : ℝ) - Real.log (q : ℝ))) * t) -
              Real.cos ((2 * (Real.log (p : ℝ) + Real.log (q : ℝ))) * t)) := by
          rw [hsin_prod]; ring
  have hint_eq : ∫ t in T..(2 * T), (∑ p ∈ P, a p * Real.sin (2 * t * Real.log (p : ℝ))) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (a p * a q / 2) *
        ((∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) - Real.log (q : ℝ))) * t)) -
          (∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) + Real.log (q : ℝ))) * t))) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun p _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ ∑ q ∈ P, _).intervalIntegrable T (2 * T)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable T (2 * T)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable T (2 * T))
        ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable T (2 * T))]
  have hdiag : ∀ p ∈ P,
      T - 2 ≤ (∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) - Real.log (p : ℝ))) * t)) -
        (∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) + Real.log (p : ℝ))) * t)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    have hlog2 : (1 : ℝ) ≤ 2 * (Real.log (p : ℝ) + Real.log (p : ℝ)) := by
      have h1 : Real.exp 1 ≤ (p : ℝ) * (p : ℝ) := by
        linarith [Real.exp_one_lt_d9, show (4 : ℝ) ≤ (p : ℝ) * (p : ℝ) by nlinarith]
      have h3 := Real.log_le_log (Real.exp_pos 1) h1
      rw [Real.log_exp, Real.log_mul (by linarith) (by linarith)] at h3; linarith
    have hω_ne : 2 * (Real.log (p : ℝ) + Real.log (p : ℝ)) ≠ 0 := by linarith
    have habs_le :
        |∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) + Real.log (p : ℝ))) * t)| ≤ 2 := by
      refine (abs_intervalIntegral_cos_mul_le hω_ne T (2 * T)).trans ?_
      rw [abs_of_pos (by linarith), div_le_iff₀ (by linarith)]; linarith
    have h0 : ∫ t in T..(2 * T),
        Real.cos ((2 * (Real.log (p : ℝ) - Real.log (p : ℝ))) * t) = T := by
      simp [intervalIntegral.integral_const]; ring
    rw [h0]; linarith [(abs_le.mp habs_le).2]
  have hoff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      -2 * (M : ℝ) ≤
        (∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) - Real.log (q : ℝ))) * t)) -
          (∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) + Real.log (q : ℝ))) * t)) := by
    intro p hp q hq hpq
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP q hq).two_le
    have hpM : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hPM p hp
    have hqM : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hPM q hq
    have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := hp2.trans hpM
    have hlog_add : (1 : ℝ) ≤ 2 * (Real.log (p : ℝ) + Real.log (q : ℝ)) := by
      have h1 : Real.exp 1 ≤ (p : ℝ) * (q : ℝ) := by
        linarith [Real.exp_one_lt_d9, show (4 : ℝ) ≤ (p : ℝ) * (q : ℝ) by nlinarith]
      have h3 := Real.log_le_log (Real.exp_pos 1) h1
      rw [Real.log_exp, Real.log_mul (by linarith) (by linarith)] at h3; linarith
    have hadd_le :
        |∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) + Real.log (q : ℝ))) * t)| ≤ 2 := by
      refine (abs_intervalIntegral_cos_mul_le (by linarith) T (2 * T)).trans ?_
      rw [abs_of_pos (by linarith), div_le_iff₀ (by linarith)]; linarith
    have hdiff_ge : 2 / (M : ℝ) ≤ |2 * (Real.log (p : ℝ) - Real.log (q : ℝ))| := by
      rw [abs_mul, abs_of_pos two_pos]
      have h1 : 1 / (M : ℝ) ≤ |Real.log (p : ℝ) - Real.log (q : ℝ)| := by
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr (Real.log_lt_log (by linarith) (by exact_mod_cast hlt))),
            neg_sub, ← Real.log_div (by linarith) (by linarith)]
          have hinv := Real.one_sub_inv_le_log_of_pos
            (div_pos (by linarith : (0 : ℝ) < (q : ℝ)) (by linarith : (0 : ℝ) < (p : ℝ)))
          rw [inv_div] at hinv
          have hqp : (1 : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
            have : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
            linarith
          have hstep : 1 / (M : ℝ) ≤ 1 - (p : ℝ) / (q : ℝ) := by
            rw [one_sub_div (by linarith)]
            calc 1 / (M : ℝ) ≤ 1 / (q : ℝ) :=
                  div_le_div_of_nonneg_left zero_le_one (by linarith) hqM
              _ ≤ ((q : ℝ) - (p : ℝ)) / (q : ℝ) := div_le_div_of_nonneg_right hqp (by linarith)
          linarith
        · rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log (by linarith) (by exact_mod_cast hgt))),
            ← Real.log_div (by linarith) (by linarith)]
          have hinv := Real.one_sub_inv_le_log_of_pos
            (div_pos (by linarith : (0 : ℝ) < (p : ℝ)) (by linarith : (0 : ℝ) < (q : ℝ)))
          rw [inv_div] at hinv
          have hpq' : (1 : ℝ) ≤ (p : ℝ) - (q : ℝ) := by
            have : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
            linarith
          have hstep : 1 / (M : ℝ) ≤ 1 - (q : ℝ) / (p : ℝ) := by
            rw [one_sub_div (by linarith)]
            calc 1 / (M : ℝ) ≤ 1 / (p : ℝ) :=
                  div_le_div_of_nonneg_left zero_le_one (by linarith) hpM
              _ ≤ ((p : ℝ) - (q : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right hpq' (by linarith)
          linarith
      calc 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
        _ ≤ 2 * |Real.log (p : ℝ) - Real.log (q : ℝ)| := by gcongr
    have hdiff_ne : 2 * (Real.log (p : ℝ) - Real.log (q : ℝ)) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hdiff_ge
      linarith [div_pos two_pos (by positivity : (0 : ℝ) < (M : ℝ))]
    have hsub_le :
        |∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) - Real.log (q : ℝ))) * t)| ≤
          (M : ℝ) := by
      refine (abs_intervalIntegral_cos_mul_le hdiff_ne T (2 * T)).trans ?_
      rw [div_le_iff₀ (abs_pos.mpr hdiff_ne)]
      calc (2 : ℝ) = (M : ℝ) * (2 / (M : ℝ)) := by field_simp [(by positivity : (M : ℝ) ≠ 0)]
        _ ≤ (M : ℝ) * |2 * (Real.log (p : ℝ) - Real.log (q : ℝ))| := by gcongr
    linarith [(abs_le.mp hsub_le).1, (abs_le.mp hadd_le).2]
  have hcard_le : (P.card : ℝ) ≤ (M : ℝ) := by
    have hsub : P ⊆ Finset.Icc 1 M := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(hP p hp).pos, hPM p hp⟩
    have hc : P.card ≤ M := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast hc
  rw [hint_eq]
  have hterm_ge : ∀ p ∈ P, ∀ q ∈ P,
      (if p = q then (T / 2 - 1) * a p ^ 2 else -(M : ℝ)) ≤
        (a p * a q / 2) *
          ((∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) - Real.log (q : ℝ))) * t)) -
            (∫ t in T..(2 * T), Real.cos ((2 * (Real.log (p : ℝ) + Real.log (q : ℝ))) * t))) := by
    intro p hp q hq
    split_ifs with hpq
    · subst hpq
      have h1 := mul_le_mul_of_nonneg_left (hdiag p hp)
        (by have := ha_nn p hp; positivity : 0 ≤ a p * a p / 2)
      linarith [show a p * a p / 2 * (T - 2) = (T / 2 - 1) * a p ^ 2 by ring]
    · have ha_prod : 0 ≤ a p * a q / 2 ∧ a p * a q / 2 ≤ 1 / 2 := by
        refine ⟨by have := ha_nn p hp; have := ha_nn q hq; positivity, ?_⟩
        have := ha_nn p hp; have := ha_nn q hq; have := ha_le p hp; have := ha_le q hq
        nlinarith
      have h1 := mul_le_mul_of_nonneg_left (hoff p hp q hq hpq) ha_prod.1
      have h2 : -(M : ℝ) ≤ (a p * a q / 2) * (-2 * (M : ℝ)) := by nlinarith
      linarith
  have hsum_ge := Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm_ge p hp q hq
  have hsplit : ∑ p ∈ P, ∑ q ∈ P, (if p = q then (T / 2 - 1) * a p ^ 2 else -(M : ℝ)) ≥
      (T / 2 - 1) * (∑ p ∈ P, a p ^ 2) - 2 * (M : ℝ) ^ 3 := by
    have hinner : ∀ p ∈ P,
        (T / 2 - 1) * a p ^ 2 - (P.card : ℝ) * (M : ℝ) ≤
          ∑ q ∈ P, (if p = q then (T / 2 - 1) * a p ^ 2 else -(M : ℝ)) := fun p hp ↦ by
      rw [← Finset.add_sum_erase _ _ hp, ite_eq_left rfl]
      have herase : ∑ q ∈ P.erase p, (if p = q then (T / 2 - 1) * a p ^ 2 else -(M : ℝ)) =
          -((P.erase p).card : ℝ) * (M : ℝ) := by
        have hcongr : ∑ q ∈ P.erase p, (if p = q then (T / 2 - 1) * a p ^ 2 else -(M : ℝ)) =
            ∑ _q ∈ P.erase p, -(M : ℝ) :=
          Finset.sum_congr rfl fun q hq ↦ ite_eq_right (Finset.ne_of_mem_erase hq).symm
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]; ring
      rw [herase]
      have hcard_e : ((P.erase p).card : ℝ) ≤ (P.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.erase_subset p P)
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
    have houter := Finset.sum_le_sum hinner
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at houter
    have hM3 : (P.card : ℝ) * ((P.card : ℝ) * (M : ℝ)) ≤ 2 * (M : ℝ) ^ 3 := by
      have hsq : (P.card : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
    linarith
  linarith

/-- Counterexample showing that the un-real-parted prime-square sum
$\sum_{p \le \log T} \frac{1/2}{p^{1 + 2 i t}}$ written inside $\exp(\cdots)$ in Lemmas 3 and 4
(`lines 128` and `136` of `arXiv:2407.20023v1`) is not real-valued under the standing hypotheses
$k = 1$, $T = \exp(\exp(10000^2))$, and $t \in \mathcal{T}_{1, T}$: there exists
$t \in \mathcal{T}_{1, T}$ where its imaginary part is nonzero. -/
theorem erratum_lemma3_lemma4_primeSqSum_nonreal :
    let k : ℝ := 1
    let T : ℝ := Real.exp (Real.exp ((10000 : ℝ) ^ 2))
    ∃ t ∈ harperSetT taoC1 taoC2 taoC3 k T,
      (∑ p ∈ Nat.primesBelow (⌊Real.log T⌋₊ + 1),
        ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).im ≠ 0 := by
  intro k T
  set P : Finset ℕ := Nat.primesBelow (⌊Real.log T⌋₊ + 1)
  let a : ℕ → ℝ := fun p ↦ 1 / (2 * (p : ℝ))
  let f : ℝ → ℝ := fun t ↦ ∑ p ∈ P, a p * Real.sin (2 * t * Real.log (p : ℝ))
  have him_eq : ∀ t : ℝ,
      (∑ p ∈ P, ((1 / 2 : ℝ) : ℂ) / (p : ℂ) ^ ((1 : ℂ) + 2 * (t : ℂ) * Complex.I)).im = -f t :=
    fun t ↦ by
      rw [Complex.im_sum]
      simp_rw [f, a, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h := im_half_div_prime_cpow_one_add_two_t_I (Nat.mem_primesBelow.mp hp).2 t
      linarith
  have hlogT : Real.log T = Real.exp ((10000 : ℝ) ^ 2) := Real.log_exp _
  have hT_pos : 0 < T := Real.exp_pos _
  have hlogT_ge2 : 2 ≤ Real.log T := by
    rw [hlogT]
    have h1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    exact h1.trans (Real.exp_le_exp.mpr (by norm_num))
  have hT_ge_100 : (100 : ℝ) ≤ T := by
    have h1 : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    have h2 : (100 : ℝ) ≤ Real.exp ((10000 : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp ((10000 : ℝ) ^ 2)]
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hP_prime : ∀ p ∈ P, p.Prime := fun _ hp ↦ (Nat.mem_primesBelow.mp hp).2
  set M : ℕ := ⌊Real.log T⌋₊ + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hPM : ∀ p ∈ P, p ≤ M := fun p hp ↦ (Nat.mem_primesBelow.mp hp).1.le
  have ha_nn : ∀ p ∈ P, 0 ≤ a p := fun p _ ↦ by dsimp [a]; positivity
  have ha_le : ∀ p ∈ P, a p ≤ 1 := fun p hp ↦ by
    dsimp [a]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_prime p hp).two_le
    rw [div_le_one (by linarith)]; linarith
  have h2_mem : 2 ∈ P := by
    rw [Nat.mem_primesBelow]
    refine ⟨?_, Nat.prime_two⟩
    have : 2 ≤ ⌊Real.log T⌋₊ := Nat.le_floor hlogT_ge2
    omega
  have hsum_a2_ge : (1 / 16 : ℝ) ≤ ∑ p ∈ P, a p ^ 2 := by
    have h1 := Finset.single_le_sum (f := fun p ↦ a p ^ 2) (fun _ _ ↦ sq_nonneg _) h2_mem
    have h2 : (1 / 16 : ℝ) = a 2 ^ 2 := by dsimp [a]; norm_num
    exact h2.le.trans h1
  have hM_le : (M : ℝ) ≤ 2 * Real.log T := by
    have hfl : (⌊Real.log T⌋₊ : ℝ) ≤ Real.log T := Nat.floor_le (by linarith)
    dsimp [M]; push_cast; linarith
  have hM3_le : 2 * (M : ℝ) ^ 3 ≤ T / 1000 := by
    have h4 : (Real.log T) ^ 4 / 24 ≤ T := by
      have hs := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.log T) 5
      have ht : (Real.log T) ^ 4 / ((4 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 5, (Real.log T) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (Real.log T) ^ i / (i.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
      rw [Real.exp_log hT_pos] at hs
      norm_num [Nat.factorial] at ht
      exact ht.trans hs
    have hlogT_big : (10 : ℝ) ^ 6 ≤ Real.log T := by
      rw [hlogT]
      linarith [Real.add_one_le_exp ((10000 : ℝ) ^ 2)]
    have h1 : 16 * (Real.log T) ^ 3 ≤ (Real.log T) ^ 4 / 24000 := by
      have hpos : 0 ≤ (Real.log T) ^ 3 := by positivity
      have : (16 : ℝ) ≤ Real.log T / 24000 := by linarith
      nlinarith [show (Real.log T) ^ 4 / 24000 = (Real.log T / 24000) * (Real.log T) ^ 3 by ring]
    have h2 : 2 * (M : ℝ) ^ 3 ≤ 16 * (Real.log T) ^ 3 := by
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 3
      linarith [show (2 * Real.log T) ^ 3 = 8 * (Real.log T) ^ 3 by ring]
    linarith
  have hf_abs : ∀ t : ℝ, |f t| ≤ 31 := fun t ↦ by
    have hsum_inv : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ 62 := by
      have hmert := AnalyticNumberTheory.sum_inv_primes_le hlogT_ge2
      have hloglog : Real.log (Real.log T) = (10000 : ℝ) ^ 2 := by rw [hlogT, Real.log_exp]
      have hlog3 : Real.log (Real.log (Real.log T)) < 29 := by
        rw [hloglog]
        have h1 : ((10000 : ℝ) ^ 2) < (2 : ℝ) ^ 29 := by norm_num
        have h2 : (2 : ℝ) ^ 29 ≤ Real.exp 29 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 29
          rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at this
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (h1.trans_le h2)
      have hMM : EulerProduct.meisselMertensConstant < 2 / 3 := by
        have htsum : 0 ≤ ∑' p : ℕ, EulerProduct.primeLogDefect p :=
          tsum_nonneg EulerProduct.primeLogDefect_nonneg
        linarith [EulerProduct.meisselMertensConstant_add_tsum_primeLogDefect,
          Real.eulerMascheroniConstant_lt_two_thirds]
      have h15 : 15 / Real.log (Real.log T) ≤ 1 := by rw [hloglog]; norm_num
      linarith
    have htri : |f t| ≤ (1 / 2 : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      dsimp [a]
      rw [abs_mul, abs_of_nonneg (by positivity),
        show (1 / 2 : ℝ) * (1 / (p : ℝ)) = 1 / (2 * (p : ℝ)) by ring]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    linarith
  have hfull_sq : T / 64 ≤ ∫ t in Set.Icc T (2 * T), (f t) ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    have hge := intervalIntegral_sinPrimeSqSum_sq_ge hP_prime hPM hM_pos ha_nn ha_le hT_pos
    have h1 : (T / 2 - 1) * (1 / 16 : ℝ) ≤ (T / 2 - 1) * ∑ p ∈ P, a p ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_a2_ge (by linarith)
    linarith
  set S_T := harperSetTFull taoC1 taoC2 taoC3 k T
  set S_C := Set.Icc T (2 * T) \ S_T
  have hS_T_sub : S_T ⊆ Set.Icc T (2 * T) := harperSetTFull_subset_Icc taoC1 taoC2 taoC3 k T
  have hS_T_meas : MeasurableSet S_T := measurableSet_harperSetTFull taoC1 taoC2 taoC3 k T
  have hS_C_meas : MeasurableSet S_C := measurableSet_Icc.diff hS_T_meas
  have hdisj : Disjoint S_T S_C := disjoint_sdiff_self_right
  have hunion : S_T ∪ S_C = Set.Icc T (2 * T) := Set.union_sdiff_cancel hS_T_sub
  have hf_cont : Continuous f := by
    dsimp [f]; fun_prop
  have hint_sq_icc : IntegrableOn (fun t ↦ (f t) ^ 2) (Set.Icc T (2 * T)) :=
    (hf_cont.pow 2).continuousOn.integrableOn_Icc
  have hmeas_C : (volume S_C).toReal ≤ T / 10 ^ 12 :=
    volume_Icc_sdiff_harperSetTFull_le (k := k) (M := (10000 : ℝ) ^ 2) le_rfl (by norm_num)
      (by norm_num)
  have hC_ne_top : volume S_C ≠ ⊤ := by
    refine ne_of_lt ((measure_mono Set.sdiff_subset).trans_lt ?_)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hC_bd : ∫ t in S_C, (f t) ^ 2 ≤ 961 * (T / 10 ^ 12) := by
    have hle : ∫ t in S_C, (f t) ^ 2 ≤ ∫ _ in S_C, (961 : ℝ) :=
      setIntegral_mono_on (hint_sq_icc.mono_set Set.sdiff_subset)
        (integrableOn_const hC_ne_top) hS_C_meas fun t _ ↦ by
        have h1 := hf_abs t
        have h2 : (f t) ^ 2 ≤ 31 ^ 2 := by
          rw [← sq_abs (f t)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    exact hle.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hmeas_C (by norm_num))
  have hsplit : ∫ t in Set.Icc T (2 * T), (f t) ^ 2 =
      (∫ t in S_T, (f t) ^ 2) + ∫ t in S_C, (f t) ^ 2 := by
    rw [← hunion, setIntegral_union hdisj hS_C_meas (hint_sq_icc.mono_set hS_T_sub)
      (hint_sq_icc.mono_set Set.sdiff_subset)]
  have hS_T_pos : 0 < ∫ t in S_T, (f t) ^ 2 := by linarith
  by_contra hno
  push Not at hno
  have hzero : ∫ t in S_T, (f t) ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have h1 := hno t (harperSetTFull_subset_harperSetT taoC1 taoC2 taoC3 k T ht)
    rw [him_eq] at h1
    have hft : f t = 0 := by linarith
    simp [hft]
  linarith

/-! ### 3. Failure of Lemma 2 Part 1 for Small $c_3$ (`main.tex`, line 115) -/

private lemma intervalIntegral_cosPrimeSum_sq_ge {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {M : ℕ} (hPM : ∀ p ∈ P, p ≤ M) (hM_pos : 0 < M) {a : ℕ → ℝ} (ha_nn : ∀ p ∈ P, 0 ≤ a p)
    (ha_le : ∀ p ∈ P, a p ≤ 1) {T : ℝ} (hT_pos : 0 < T) :
    (T / 2 - 1) * (∑ p ∈ P, a p ^ 2) - 2 * (M : ℝ) ^ 3 ≤
      ∫ t in T..(2 * T), (cosPrimeSum P a t) ^ 2 := by
  have hT_le : T ≤ 2 * T := by linarith
  have hcos_prod : ∀ p q : ℕ, ∀ t : ℝ,
      Real.cos (t * Real.log (p : ℝ)) * Real.cos (t * Real.log (q : ℝ)) =
        (Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t) +
          Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t)) / 2 := fun p q t ↦ by
    have h1 := Real.cos_add (t * Real.log (p : ℝ)) (t * Real.log (q : ℝ))
    have h2 := Real.cos_sub (t * Real.log (p : ℝ)) (t * Real.log (q : ℝ))
    have harg1 : t * Real.log (p : ℝ) + t * Real.log (q : ℝ) =
        (Real.log (p : ℝ) + Real.log (q : ℝ)) * t := by ring
    have harg2 : t * Real.log (p : ℝ) - t * Real.log (q : ℝ) =
        (Real.log (p : ℝ) - Real.log (q : ℝ)) * t := by ring
    rw [harg1] at h1; rw [harg2] at h2; linarith
  have hexpand : ∀ t : ℝ, (cosPrimeSum P a t) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P,
        (a p * a q / 2) *
          (Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t) +
            Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t)) := fun t ↦ by
    rw [cosPrimeSum_def, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    calc (a p * Real.cos (t * Real.log (p : ℝ))) * (a q * Real.cos (t * Real.log (q : ℝ)))
        = (a p * a q) * (Real.cos (t * Real.log (p : ℝ)) * Real.cos (t * Real.log (q : ℝ))) := by
          ring
      _ = (a p * a q / 2) *
            (Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t) +
              Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t)) := by
          rw [hcos_prod]; ring
  have hint_eq : ∫ t in T..(2 * T), (cosPrimeSum P a t) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, (a p * a q / 2) *
        ((∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t)) +
          (∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t))) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum fun p _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ ∑ q ∈ P, _).intervalIntegrable T (2 * T)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun q _ ↦
      (by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable T (2 * T)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable T (2 * T))
        ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable T (2 * T))]
  have hdiag : ∀ p ∈ P,
      T - 2 ≤ (∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) + Real.log (p : ℝ)) * t)) +
        (∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) - Real.log (p : ℝ)) * t)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    have hlog2 : (1 : ℝ) ≤ Real.log (p : ℝ) + Real.log (p : ℝ) := by
      have h1 : Real.exp 1 ≤ (p : ℝ) * (p : ℝ) := by
        linarith [Real.exp_one_lt_d9, show (4 : ℝ) ≤ (p : ℝ) * (p : ℝ) by nlinarith]
      have h3 := Real.log_le_log (Real.exp_pos 1) h1
      rw [Real.log_exp, Real.log_mul (by linarith) (by linarith)] at h3; exact h3
    have hω_ne : Real.log (p : ℝ) + Real.log (p : ℝ) ≠ 0 := by linarith
    have habs_le :
        |∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) + Real.log (p : ℝ)) * t)| ≤ 2 := by
      refine (abs_intervalIntegral_cos_mul_le hω_ne T (2 * T)).trans ?_
      rw [abs_of_pos (by linarith), div_le_iff₀ (by linarith)]
      linarith
    have hzero : ∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) - Real.log (p : ℝ)) * t) = T := by
      simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      ring
    linarith [(abs_le.mp habs_le).1]
  have hoff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      -2 * (M : ℝ) ≤
        (a p * a q / 2) *
          ((∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t)) +
            (∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t))) := by
    intro p hp q hq hpq
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp).pos
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (hP q hq).pos
    have hsum_ge : (1 : ℝ) / (M : ℝ) ≤ |Real.log (p : ℝ) + Real.log (q : ℝ)| := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP q hq).two_le
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have h1 : (1 : ℝ) / (M : ℝ) ≤ 1 := div_le_one_of_le₀ hM1 (by positivity)
      have h2 : (1 : ℝ) ≤ Real.log (p : ℝ) + Real.log (q : ℝ) := by
        have he4 : Real.exp 1 ≤ (p : ℝ) * (q : ℝ) := by
          linarith [Real.exp_one_lt_d9, show (4 : ℝ) ≤ (p : ℝ) * (q : ℝ) by nlinarith]
        have h3 := Real.log_le_log (Real.exp_pos 1) he4
        rw [Real.log_exp, Real.log_mul hp_pos.ne' hq_pos.ne'] at h3; exact h3
      rw [abs_of_pos (by linarith)]; linarith
    have hdiff_ge : (1 : ℝ) / (M : ℝ) ≤ |Real.log (p : ℝ) - Real.log (q : ℝ)| := by
      have hp_le_M : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hPM p hp
      have hq_le_M : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hPM q hq
      have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hlog_step : ∀ {a b : ℕ}, 0 < a → a < b → (b : ℝ) ≤ (M : ℝ) →
          (1 : ℝ) / (M : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
        intro a b ha hab hbM
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
        have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (ha.trans hab)
        have hba : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
        have hinv : (1 : ℝ) / (M : ℝ) ≤ 1 - ((b : ℝ) / (a : ℝ))⁻¹ := by
          rw [inv_div, one_sub_div hb_pos.ne', div_le_div_iff₀ hM_real_pos hb_pos]
          nlinarith
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb_pos ha_pos)
        rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hlog
        exact hinv.trans hlog
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · rw [abs_sub_comm]
        exact (hlog_step (hP p hp).pos hlt hq_le_M).trans (le_abs_self _)
      · exact (hlog_step (hP q hq).pos hgt hp_le_M).trans (le_abs_self _)
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have h1 : |∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t)| ≤
        2 * (M : ℝ) := by
      have hne : Real.log (p : ℝ) + Real.log (q : ℝ) ≠ 0 :=
        abs_pos.mp ((by positivity : (0 : ℝ) < 1 / (M : ℝ)).trans_le hsum_ge)
      refine (abs_intervalIntegral_cos_mul_le hne T (2 * T)).trans ?_
      rw [div_le_iff₀ (abs_pos.mpr hne)]
      calc (2 : ℝ) = (2 * (M : ℝ)) * (1 / (M : ℝ)) := by field_simp [hM_real_pos.ne']
        _ ≤ (2 * (M : ℝ)) * |Real.log (p : ℝ) + Real.log (q : ℝ)| :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    have h2 : |∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t)| ≤
        2 * (M : ℝ) := by
      have hne : Real.log (p : ℝ) - Real.log (q : ℝ) ≠ 0 :=
        abs_pos.mp ((by positivity : (0 : ℝ) < 1 / (M : ℝ)).trans_le hdiff_ge)
      refine (abs_intervalIntegral_cos_mul_le hne T (2 * T)).trans ?_
      rw [div_le_iff₀ (abs_pos.mpr hne)]
      calc (2 : ℝ) = (2 * (M : ℝ)) * (1 / (M : ℝ)) := by field_simp [hM_real_pos.ne']
        _ ≤ (2 * (M : ℝ)) * |Real.log (p : ℝ) - Real.log (q : ℝ)| :=
            mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
    have hapq_nn : 0 ≤ a p * a q / 2 := by
      have := ha_nn p hp; have := ha_nn q hq; positivity
    have hapq_le : a p * a q / 2 ≤ 1 / 2 := by
      have := ha_nn p hp; have := ha_nn q hq; have := ha_le p hp; have := ha_le q hq; nlinarith
    have hsum_low : -(4 * (M : ℝ)) ≤
        (∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t)) +
          (∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t)) := by
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
    calc -2 * (M : ℝ) = (1 / 2 : ℝ) * -(4 * (M : ℝ)) := by ring
      _ ≤ (a p * a q / 2) * -(4 * (M : ℝ)) := by nlinarith
      _ ≤ (a p * a q / 2) * _ := mul_le_mul_of_nonneg_left hsum_low hapq_nn
  have hP_card : (P.card : ℝ) ≤ (M : ℝ) := by
    have hsub : P ⊆ Finset.Icc 1 M := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(hP p hp).pos, hPM p hp⟩
    calc (P.card : ℝ) ≤ ((Finset.Icc 1 M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (M : ℝ) := by simp
  rw [hint_eq]
  have hsplit : ∀ p ∈ P,
      (a p ^ 2 / 2) * (T - 2) + ∑ q ∈ P.erase p, (-2 * (M : ℝ)) ≤
        ∑ q ∈ P, (a p * a q / 2) *
          ((∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t)) +
            (∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t))) := by
    intro p hp
    rw [← Finset.add_sum_erase P _ hp]
    have h1 : (a p ^ 2 / 2) * (T - 2) ≤ (a p * a p / 2) *
        ((∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) + Real.log (p : ℝ)) * t)) +
          (∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) - Real.log (p : ℝ)) * t))) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hdiag p hp) (by nlinarith [ha_nn p hp])
    have h2 : ∑ q ∈ P.erase p, (-2 * (M : ℝ)) ≤
        ∑ q ∈ P.erase p, (a p * a q / 2) *
          ((∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) + Real.log (q : ℝ)) * t)) +
            (∫ t in T..(2 * T), Real.cos ((Real.log (p : ℝ) - Real.log (q : ℝ)) * t))) :=
      Finset.sum_le_sum fun q hq ↦ hoff p hp q (Finset.mem_of_mem_erase hq)
        (Finset.ne_of_mem_erase hq).symm
    linarith
  calc (T / 2 - 1) * (∑ p ∈ P, a p ^ 2) - 2 * (M : ℝ) ^ 3
      ≤ ∑ p ∈ P, ((a p ^ 2 / 2) * (T - 2) + ∑ q ∈ P.erase p, (-2 * (M : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        have hM2_nonpos : -2 * (M : ℝ) ≤ 0 := by nlinarith
        have hM3_nonpos : (M : ℝ) * (-2 * (M : ℝ)) ≤ 0 := by nlinarith
        have herase : ∀ p ∈ P, ∑ _q ∈ P.erase p, (-2 * (M : ℝ)) ≤ 0 := fun p _ ↦
          Finset.sum_nonpos fun _ _ ↦ hM2_nonpos
        have hsum_er : ∑ p ∈ P, ∑ _q ∈ P.erase p, (-2 * (M : ℝ)) ≥ -2 * (M : ℝ) ^ 3 := by
          have hcard_er : ∀ p ∈ P, ((P.erase p).card : ℝ) ≤ (M : ℝ) := fun p _ ↦
            (by exact_mod_cast Finset.card_erase_le : ((P.erase p).card : ℝ) ≤ (P.card : ℝ)).trans
              hP_card
          calc ∑ p ∈ P, ∑ _q ∈ P.erase p, (-2 * (M : ℝ))
              = ∑ p ∈ P, ((P.erase p).card : ℝ) * (-2 * (M : ℝ)) := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≥ ∑ _p ∈ P, (M : ℝ) * (-2 * (M : ℝ)) :=
                Finset.sum_le_sum fun p hp ↦ by nlinarith [hcard_er p hp]
            _ = (P.card : ℝ) * ((M : ℝ) * (-2 * (M : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≥ (M : ℝ) * ((M : ℝ) * (-2 * (M : ℝ))) :=
                mul_le_mul_of_nonpos_right hP_card hM3_nonpos
            _ = -2 * (M : ℝ) ^ 3 := by ring
        linarith [show (∑ p ∈ P, a p ^ 2 / 2) * (T - 2) =
          (T / 2 - 1) * (∑ p ∈ P, a p ^ 2) by rw [← Finset.sum_div]; ring]
    _ ≤ _ := Finset.sum_le_sum hsplit

private lemma erratum_lemma2_zero_small_c3_sum_bounds {u T β₁ : ℝ}
    (hu_ge_10_20 : (10 : ℝ) ^ 20 ≤ u) (hT_gt1 : 1 < T)
    (hlogT : Real.log T = Real.exp u) (hβ₁_eq : β₁ = 1 / u ^ 2)
    (hTβ₁_ge2 : 2 ≤ T ^ β₁) :
    u / 32 ≤
        ∑ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1),
          (harperWeight (T ^ β₁) p / Real.sqrt (p : ℝ)) ^ 2 ∧
      ∑ p ∈ Nat.primesBelow (⌊T ^ β₁⌋₊ + 1),
        (harperWeight (T ^ β₁) p / Real.sqrt (p : ℝ)) ^ 2 ≤ u := by
  have hu_pos : 0 < u := by positivity
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hTβ₁_gt1 : 1 < T ^ β₁ := by linarith
  let P : Finset ℕ := Nat.primesBelow (⌊T ^ β₁⌋₊ + 1)
  let a : ℕ → ℝ := fun p ↦ harperWeight (T ^ β₁) p / Real.sqrt (p : ℝ)
  have hsum_sq_le : ∑ p ∈ P, a p ^ 2 ≤ u := by
    have hterm : ∀ p ∈ P, a p ^ 2 ≤ (1 : ℝ) / (p : ℝ) := fun p hp ↦ by
      have hp_mem := Nat.mem_primesBelow.mp hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_mem.2.pos
      have hw_nn := harperWeight_nonneg hTβ₁_gt1 hp_mem.2.pos
        ((Nat.le_floor_iff (Real.rpow_nonneg hT_pos.le _)).mp (Nat.lt_succ_iff.mp hp_mem.1))
      have hw_le1 := harperWeight_le_one hTβ₁_gt1 hp_mem.2.pos
        ((Nat.le_floor_iff (Real.rpow_nonneg hT_pos.le _)).mp (Nat.lt_succ_iff.mp hp_mem.1))
      dsimp [a]; rw [div_pow, Real.sq_sqrt hp_pos.le]
      exact div_le_div_of_nonneg_right (by nlinarith) hp_pos.le
    have hlogTβ₁ : Real.log (T ^ β₁) = β₁ * Real.log T := Real.log_rpow hT_pos _
    have hloglog : Real.log (Real.log (T ^ β₁)) = u - 2 * Real.log u := by
      rw [hlogTβ₁, hlogT, hβ₁_eq, one_div, Real.log_mul (by positivity) (Real.exp_pos u).ne',
        Real.log_inv, Real.log_pow, Real.log_exp]
      change -((2 : ℝ) * Real.log u) + u = u - 2 * Real.log u; ring
    have hlog_u : 20 ≤ Real.log u := by
      have he : Real.exp 20 ≤ u := by
        have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        calc Real.exp 20 = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (3 : ℝ) ^ 20 := pow_le_pow_left₀ (Real.exp_pos _).le he1 20
          _ ≤ (10 : ℝ) ^ 20 := by norm_num
          _ ≤ u := hu_ge_10_20
      linarith [Real.log_le_log (Real.exp_pos 20) he, Real.log_exp 20]
    have h15 : 15 / Real.log (T ^ β₁) ≤ 1 / 3 := by
      rw [hlogTβ₁, hlogT, hβ₁_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : u ^ 2 * 45 < Real.exp u := by
        have hs := Real.sum_le_exp_of_nonneg hu_pos.le 4
        have ht : u ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
            ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
        norm_num [Nat.factorial] at ht; nlinarith
      rw [one_div_mul_eq_div, one_mul, le_div_iff₀ (sq_pos_of_pos hu_pos)]
      linarith [show (15 : ℝ) * 3 * u ^ 2 = u ^ 2 * 45 by ring]
    have hB_le : EulerProduct.meisselMertensConstant ≤ 32 := by
      have h2 := abs_le.mp
        (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
          (by norm_num : (2 : ℝ) ≤ 2))
      have hm2 : EulerProduct.mertensSecondSum 2 = 1 / 2 := by
        rw [EulerProduct.mertensSecondSum_eq]
        have hp2 : Nat.primesLE ⌊(2 : ℝ)⌋₊ = {2} := by rw [Nat.floor_ofNat]; decide
        rw [hp2, Finset.sum_singleton]; norm_num
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num) ?_
          rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
          linarith [Real.exp_one_lt_d9]
        linarith [Real.log_le_log (Real.exp_pos _) h3, Real.log_exp (1 / 2 : ℝ)]
      have hlog2_le : Real.log 2 ≤ 1 := by
        have h3 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
        linarith [Real.log_le_log (by norm_num) h3, Real.log_exp 1]
      have hll2_ge : -1 ≤ Real.log (Real.log 2) := by
        calc (-1 : ℝ) ≤ -Real.log 2 := by linarith
          _ = Real.log ((1 / 2 : ℝ)) := by rw [one_div, Real.log_inv]
          _ ≤ Real.log (Real.log 2) := Real.log_le_log (by norm_num) hlog2_ge
      have h15_log2 : 15 / Real.log 2 ≤ 30 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    calc ∑ p ∈ P, a p ^ 2 ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum hterm
      _ ≤ Real.log (Real.log (T ^ β₁)) + EulerProduct.meisselMertensConstant +
            15 / Real.log (T ^ β₁) := sum_inv_primes_le hTβ₁_ge2
      _ ≤ u := by linarith
  have hsum_sq_ge : u / 32 ≤ ∑ p ∈ P, a p ^ 2 := by
    let Y : ℝ := T ^ (β₁ / 2)
    have hY_ge2 : 2 ≤ Y := by
      have h1 : Real.exp 1 ≤ Y := by
        dsimp [Y]; rw [Real.rpow_def_of_pos hT_pos, Real.exp_le_exp, hlogT, hβ₁_eq]
        have hs := Real.sum_le_exp_of_nonneg hu_pos.le 4
        have ht : u ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
            ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
        norm_num [Nat.factorial] at ht
        rw [div_div, mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith
      linarith [Real.exp_one_gt_two]
    let Q : Finset ℕ := Nat.primesLE ⌊Y⌋₊
    have hβ₁_nonneg : (0 : ℝ) ≤ β₁ := by rw [hβ₁_eq]; positivity
    have hQ_sub : Q ⊆ P := fun p hp ↦ by
      rw [Nat.mem_primesLE] at hp
      rw [Nat.mem_primesBelow, Nat.lt_succ_iff]
      refine ⟨hp.1.trans (Nat.floor_mono ?_), hp.2⟩
      exact Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by linarith)
    have hw_lower : ∀ p ∈ Q, (1 / 16 : ℝ) * ((1 : ℝ) / (p : ℝ)) ≤ a p ^ 2 := fun p hp ↦ by
      rw [Nat.mem_primesLE] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.2.pos
      have hp_le_Y : (p : ℝ) ≤ Y :=
        (Nat.cast_le.mpr hp.1).trans (Nat.floor_le (by linarith))
      have hlogp_le : Real.log (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log (T ^ β₁) := by
        calc Real.log (p : ℝ) ≤ Real.log Y := Real.log_le_log hp_pos hp_le_Y
          _ = (β₁ / 2) * Real.log T := Real.log_rpow hT_pos _
          _ = (1 / 2 : ℝ) * Real.log (T ^ β₁) := by rw [Real.log_rpow hT_pos]; ring
      have hpow_ge : (1 / 2 : ℝ) ≤ (p : ℝ) ^ (-(1 / Real.log (T ^ β₁))) := by
        rw [Real.rpow_def_of_pos hp_pos]
        have h1 : -(1 / 2 : ℝ) ≤ Real.log (p : ℝ) * -(1 / Real.log (T ^ β₁)) := by
          have hlogTβ₁_pos : 0 < Real.log (T ^ β₁) := Real.log_pos hTβ₁_gt1
          rw [mul_neg, neg_le_neg_iff, mul_one_div, div_le_iff₀ hlogTβ₁_pos]
          linarith
        have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          rw [Real.exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _)]
          refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num) ?_
          rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
          linarith [Real.exp_one_lt_d9]
        exact h2.trans (Real.exp_le_exp.mpr h1)
      have hlog_rat_ge : (1 / 2 : ℝ) ≤ Real.log (T ^ β₁ / (p : ℝ)) / Real.log (T ^ β₁) := by
        have hlogTβ₁_pos : 0 < Real.log (T ^ β₁) := Real.log_pos hTβ₁_gt1
        rw [Real.log_div (by positivity) hp_pos.ne', le_div_iff₀ hlogTβ₁_pos]
        linarith
      have hw_ge : (1 / 4 : ℝ) ≤ harperWeight (T ^ β₁) p := by
        rw [harperWeight_def]; nlinarith
      have hw_sq : (1 / 16 : ℝ) ≤ harperWeight (T ^ β₁) p ^ 2 := by nlinarith
      dsimp [a]; rw [div_pow, Real.sq_sqrt hp_pos.le]
      exact (by ring : (1 / 16 : ℝ) * ((1 : ℝ) / (p : ℝ)) = (1 / 16 : ℝ) / (p : ℝ)).le.trans
        (div_le_div_of_nonneg_right hw_sq hp_pos.le)
    have hQ_mert : u / 2 ≤ ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) := by
      have hm := abs_le.mp
        (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hY_ge2)
      rw [EulerProduct.mertensSecondSum_eq] at hm
      have hllY : Real.log (Real.log Y) = u - Real.log (2 * u ^ 2) := by
        have hlogY : Real.log Y = Real.exp u / (2 * u ^ 2) := by
          dsimp [Y]; rw [Real.log_rpow hT_pos, hlogT, hβ₁_eq]; ring
        rw [hlogY, Real.log_div (Real.exp_pos u).ne' (by positivity), Real.log_exp]
      have hlog_bd : Real.log (2 * u ^ 2) ≤ u / 4 := by
        have h1 : 2 * u ^ 2 ≤ Real.exp (u / 4) := by
          have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u / 4) 4
          have ht : (u / 4) ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
              ∑ i ∈ Finset.range 4, (u / 4) ^ i / (i.factorial : ℝ) :=
            Finset.single_le_sum (f := fun i : ℕ ↦ (u / 4) ^ i / (i.factorial : ℝ))
              (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
          norm_num [Nat.factorial] at ht; nlinarith
        linarith [Real.log_le_log (by positivity) h1, Real.log_exp (u / 4)]
      have hB_ge : -30 ≤ EulerProduct.meisselMertensConstant := by
        have h2 := abs_le.mp
          (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
            (by norm_num : (2 : ℝ) ≤ 2))
        have hm2 : EulerProduct.mertensSecondSum 2 = 1 / 2 := by
          rw [EulerProduct.mertensSecondSum_eq]
          have hp2 : Nat.primesLE ⌊(2 : ℝ)⌋₊ = {2} := by rw [Nat.floor_ofNat]; decide
          rw [hp2, Finset.sum_singleton]; norm_num
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h3 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num) ?_
            rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
            linarith [Real.exp_one_lt_d9]
          linarith [Real.log_le_log (Real.exp_pos _) h3, Real.log_exp (1 / 2 : ℝ)]
        have h15_log2 : 15 / Real.log 2 ≤ 30 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hll2 : Real.log (Real.log 2) ≤ 0 :=
          Real.log_nonpos (Real.log_nonneg (by norm_num)) (by
            have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_two]
            linarith [Real.log_le_log (by norm_num) h3, Real.log_exp 1])
        linarith
      have h15_Y : 15 / Real.log Y ≤ 30 := by
        rw [div_le_iff₀ (Real.log_pos (by linarith))]
        have hlogY_ge : (1 / 2 : ℝ) ≤ Real.log Y := by
          have h3 : Real.exp (1 / 2 : ℝ) ≤ Y := by
            have h4 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by norm_num) ?_
              rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
              linarith [Real.exp_one_lt_d9]
            linarith
          linarith [Real.log_le_log (Real.exp_pos _) h3, Real.log_exp (1 / 2 : ℝ)]
        linarith
      linarith
    calc u / 32 = (1 / 16 : ℝ) * (u / 2) := by ring
      _ ≤ (1 / 16 : ℝ) * ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) := by linarith
      _ = ∑ p ∈ Q, (1 / 16 : ℝ) * ((1 : ℝ) / (p : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ Q, a p ^ 2 := Finset.sum_le_sum hw_lower
      _ ≤ ∑ p ∈ P, a p ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun p hp _ ↦ sq_nonneg _
  exact ⟨hsum_sq_ge, hsum_sq_le⟩

private lemma erratum_lemma2_zero_small_c3_vol_bound {c₁ c₂ c₃ k u T β₁ : ℝ}
    (hc₃_pos : 0 < c₃) (hc₃_le : c₃ ≤ 1 / 5)
    (hu_ge_10_20 : (10 : ℝ) ^ 20 ≤ u) (hT_gt1 : 1 < T)
    (hT_eq : T = Real.exp (Real.exp u))
    (hlogT : Real.log T = Real.exp u)
    (hβ₁_def : β₁ = harperBeta c₁ T 1)
    (hβ₁_eq : β₁ = 1 / u ^ 2)
    (hTβ₁_ge2 : 2 ≤ T ^ β₁) :
    (1 / 2097152 : ℝ) * T ≤ (MeasureTheory.volume (harperSetS c₁ c₂ c₃ k T 0)).toReal := by
  have hu_pos : 0 < u := by positivity
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  have hTβ₁_gt1 : 1 < T ^ β₁ := by linarith
  have hT_le : T ≤ 2 * T := by linarith
  let B : ℝ := β₁ ^ (-c₃)
  have hB_eq : B = u ^ (2 * c₃) := by
    dsimp [B]; rw [hβ₁_eq, one_div, Real.inv_rpow (sq_nonneg u), ← Real.rpow_natCast,
      ← Real.rpow_mul hu_pos.le, ← Real.rpow_neg hu_pos.le]
    congr 1; push_cast; ring
  let P : Finset ℕ := Nat.primesBelow (⌊T ^ β₁⌋₊ + 1)
  have hP_prime : ∀ p ∈ P, p.Prime := fun _ hp ↦ (Nat.mem_primesBelow.mp hp).2
  have hB1_eq : harperBlockPrimes c₁ T 1 = P := by
    ext p; simp only [P, harperBlockPrimes_def, ← hβ₁_def, Finset.mem_filter,
      and_iff_left_iff_imp]
    intro hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt
    simpa [harperBeta_zero] using hp1
  let a : ℕ → ℝ := fun p ↦ harperWeight (T ^ β₁) p / Real.sqrt (p : ℝ)
  have ha_nn : ∀ p ∈ P, 0 ≤ a p := fun p hp ↦ by
    have hp_mem := Nat.mem_primesBelow.mp hp
    have hw := harperWeight_nonneg hTβ₁_gt1 hp_mem.2.pos
      ((Nat.le_floor_iff (Real.rpow_nonneg hT_pos.le _)).mp (Nat.lt_succ_iff.mp hp_mem.1))
    dsimp [a]; positivity
  have ha_le1 : ∀ p ∈ P, a p ≤ 1 := fun p hp ↦ by
    have hp_mem := Nat.mem_primesBelow.mp hp
    have hw := harperWeight_le_one hTβ₁_gt1 hp_mem.2.pos
      ((Nat.le_floor_iff (Real.rpow_nonneg hT_pos.le _)).mp (Nat.lt_succ_iff.mp hp_mem.1))
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast hp_mem.2.pos)
    dsimp [a]; rw [div_le_one (by positivity)]; linarith
  have hGre_eq : ∀ t : ℝ, (harperG c₁ T 1 1 t).re = cosPrimeSum P a t := fun t ↦ by
    rw [harperG_re, hB1_eq, cosPrimeSum_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_prime p hp).pos
    dsimp [a]; rw [harperWeight_def, ← hβ₁_def, Real.rpow_def_of_pos hT_pos, hlogT, Real.log_exp,
      mul_comm (Real.exp u)]
    have hsplit : (p : ℝ) ^ (1 / 2 + 1 / (β₁ * Real.exp u)) =
        Real.sqrt (p : ℝ) * (p : ℝ) ^ (1 / (β₁ * Real.exp u)) := by
      rw [Real.rpow_add hp_pos, Real.sqrt_eq_rpow]
    have hneg : (p : ℝ) ^ (-(1 / (β₁ * Real.exp u))) =
        ((p : ℝ) ^ (1 / (β₁ * Real.exp u)))⁻¹ := Real.rpow_neg hp_pos.le _
    rw [hsplit, hneg]; field_simp [hp_pos.ne']
  let S₀ : Set ℝ := harperSetS c₁ c₂ c₃ k T 0
  have hS₀_meas : MeasurableSet S₀ := measurableSet_harperSetS c₁ c₂ c₃ k T 0
  have hS₀_sub : S₀ ⊆ Set.Icc T (2 * T) := harperSetS_subset_Icc c₁ c₂ c₃ k T 0
  have hpt : ∀ t ∈ Set.Icc T (2 * T),
      (cosPrimeSum P a t) ^ 2 ≤
        B ^ 2 + S₀.indicator (fun _ ↦ 4096 * u) t +
          (1 / (16384 * u)) * (cosPrimeSum P a t) ^ 4 := by
    intro t ht
    by_cases htS : t ∈ S₀
    · rw [Set.indicator_of_mem htS]
      have hamgm : (cosPrimeSum P a t) ^ 2 ≤
          4096 * u + (1 / (16384 * u)) * (cosPrimeSum P a t) ^ 4 := by
        have h16384 : 0 < 16384 * u := by positivity
        suffices h : (cosPrimeSum P a t) ^ 2 * (16384 * u) ≤
            (4096 * u) * (16384 * u) + (cosPrimeSum P a t) ^ 4 by
          have hdiv := div_le_div_of_nonneg_right h h16384.le
          rw [mul_div_cancel_right₀ _ h16384.ne', add_div,
            mul_div_cancel_right₀ _ h16384.ne'] at hdiv
          rwa [one_div_mul_eq_div]
        nlinarith [sq_nonneg ((cosPrimeSum P a t) ^ 2 - 8192 * u)]
      linarith [sq_nonneg B]
    · rw [Set.indicator_of_notMem htS]
      have habs_le : |cosPrimeSum P a t| ≤ B := by
        by_contra hgt
        push Not at hgt
        have hB01 : harperBeta c₁ T (0 + 1) ^ (-c₃) = B := by
          dsimp [B]; rw [← hβ₁_def]
        have hmem : t ∈ S₀ := by
          rw [mem_harperSetS_iff]
          refine ⟨ht, fun i hi ↦ ?_,
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_harperIndex c₁ c₂ k T⟩, ?_⟩⟩
          · rw [Finset.mem_Icc] at hi; omega
          · rwa [hGre_eq, hB01]
        exact htS hmem
      have hsq_le : (cosPrimeSum P a t) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      have h4_nn : 0 ≤ (1 / (16384 * u)) * (cosPrimeSum P a t) ^ 4 := by positivity
      linarith
  have hcont_cos : Continuous (cosPrimeSum P a) := continuous_cosPrimeSum P a
  have hint_mono :
      ∫ t in T..(2 * T), (cosPrimeSum P a t) ^ 2 ≤
        T * B ^ 2 + (4096 * u) * (MeasureTheory.volume S₀).toReal +
          (1 / (16384 * u)) * ∫ t in T..(2 * T), (cosPrimeSum P a t) ^ 4 := by
    rw [intervalIntegral.integral_of_le hT_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le hT_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hint_lhs : IntegrableOn (fun t : ℝ ↦ (cosPrimeSum P a t) ^ 2) (Set.Icc T (2 * T)) :=
      (hcont_cos.pow 2).continuousOn.integrableOn_Icc
    have hint_ind : IntegrableOn (S₀.indicator (fun _ ↦ 4096 * u)) (Set.Icc T (2 * T)) :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).indicator hS₀_meas
    have hint_4 : IntegrableOn (fun t : ℝ ↦ (1 / (16384 * u)) * (cosPrimeSum P a t) ^ 4)
        (Set.Icc T (2 * T)) :=
      ((hcont_cos.pow 4).const_mul _).continuousOn.integrableOn_Icc
    have hint_const : IntegrableOn (fun _ : ℝ ↦ B ^ 2) (Set.Icc T (2 * T)) :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have h1 := setIntegral_mono_on hint_lhs ((hint_const.add hint_ind).add hint_4)
      measurableSet_Icc hpt
    simp only [Pi.add_apply] at h1
    have h1_rhs :
        (∫ x in Set.Icc T (2 * T),
          B ^ 2 + S₀.indicator (fun _ : ℝ ↦ 4096 * u) x +
            (1 / (16384 * u)) * (cosPrimeSum P a x) ^ 4) =
          T * B ^ 2 + (4096 * u) * (MeasureTheory.volume S₀).toReal +
            (1 / (16384 * u)) * ∫ t in Set.Icc T (2 * T), (cosPrimeSum P a t) ^ 4 := by
      have h_split1 :
          (∫ x in Set.Icc T (2 * T),
            (B ^ 2 + S₀.indicator (fun _ : ℝ ↦ 4096 * u) x) +
              (1 / (16384 * u)) * (cosPrimeSum P a x) ^ 4) =
            (∫ x in Set.Icc T (2 * T), B ^ 2 + S₀.indicator (fun _ : ℝ ↦ 4096 * u) x) +
              (∫ x in Set.Icc T (2 * T), (1 / (16384 * u)) * (cosPrimeSum P a x) ^ 4) :=
        integral_add
          (f := fun x ↦ B ^ 2 + S₀.indicator (fun _ : ℝ ↦ 4096 * u) x)
          (g := fun x ↦ (1 / (16384 * u)) * (cosPrimeSum P a x) ^ 4)
          (hint_const.add hint_ind) hint_4
      have h_split2 :
          (∫ x in Set.Icc T (2 * T), B ^ 2 + S₀.indicator (fun _ : ℝ ↦ 4096 * u) x) =
            (∫ x in Set.Icc T (2 * T), B ^ 2) +
              (∫ x in Set.Icc T (2 * T), S₀.indicator (fun _ : ℝ ↦ 4096 * u) x) :=
        integral_add
          (f := fun _ ↦ B ^ 2)
          (g := fun x ↦ S₀.indicator (fun _ : ℝ ↦ 4096 * u) x)
          hint_const hint_ind
      rw [h_split1, h_split2, setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith),
        setIntegral_indicator hS₀_meas, Set.inter_eq_right.mpr hS₀_sub,
        setIntegral_const, Measure.real, integral_const_mul]
      simp only [smul_eq_mul, show 2 * T - T = T by ring, mul_comm (4096 * u)]
    exact h1.trans_eq h1_rhs
  obtain ⟨hsum_sq_ge, hsum_sq_le⟩ :=
    erratum_lemma2_zero_small_c3_sum_bounds hu_ge_10_20 hT_gt1 hlogT hβ₁_eq hTβ₁_ge2
  let M_p : ℕ := ⌊T ^ β₁⌋₊ + 1
  have hPM : ∀ p ∈ P, p ≤ M_p := fun p hp ↦ le_of_lt (Nat.mem_primesBelow.mp hp).1
  have hM_le_T : (M_p : ℝ) ^ 3 ≤ T := by
    have hM1 : (M_p : ℝ) ≤ 2 * T ^ β₁ := by
      dsimp [M_p]; push_cast
      linarith [Nat.floor_le (Real.rpow_nonneg hT_pos.le β₁), hTβ₁_gt1]
    have hpow : (M_p : ℝ) ^ 3 ≤ 8 * T ^ (3 * β₁) := by
      calc (M_p : ℝ) ^ 3 ≤ (2 * T ^ β₁) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM1 3
        _ = 8 * (T ^ β₁) ^ 3 := by ring
        _ = 8 * T ^ (3 * β₁) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 2; push_cast; ring
    have h3β : 8 * T ^ (3 * β₁) ≤ T := by
      rw [hT_eq, ← Real.exp_mul]
      have h1 : (8 : ℝ) ≤ Real.exp 3 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp (3 + Real.exp u * (3 * β₁)) ≤ Real.exp (Real.exp u) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hβ₁_eq]
        have hu2 : (6 : ℝ) ≤ u ^ 2 := by nlinarith
        have h3 : 3 * (1 / u ^ 2) * Real.exp u ≤ (1 / 2 : ℝ) * Real.exp u :=
          mul_le_mul_of_nonneg_right
            (by rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hu_pos) (by norm_num)]; linarith)
            (Real.exp_pos u).le
        have hexp6 : (6 : ℝ) ≤ Real.exp u := by
          linarith [Real.add_one_le_exp u]
        linarith
      calc 8 * Real.exp (Real.exp u * (3 * β₁))
          ≤ Real.exp 3 * Real.exp (Real.exp u * (3 * β₁)) := by gcongr
        _ = Real.exp (3 + Real.exp u * (3 * β₁)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (Real.exp u) := h2
    exact hpow.trans h3β
  have h4_le : (1 / (16384 * u)) * ∫ t in T..(2 * T), (cosPrimeSum P a t) ^ 4 ≤
      (1 / 512 : ℝ) * T * u := by
    have hpt4 : ∀ t ∈ Set.Icc T (2 * T),
        (cosPrimeSum P a t) ^ 4 ≤
          ‖∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ (2 * 2) := by
      intro t _
      have hre_eq : cosPrimeSum P a t =
          (∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
        rw [cosPrimeSum_def, Complex.re_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_prime p hp).pos
        have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_prime p hp).ne_zero
        rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
          ← Complex.ofReal_log hp_pos.le]
        have harg : (Real.log (p : ℝ) : ℂ) * -(Complex.I * (t : ℂ)) =
            ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.I_re, Complex.I_im, Complex.sin_ofReal_im, Real.cos_neg]
        ring
      have habs := Complex.abs_re_le_norm
        (∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ))))
      have h4eq : (∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re ^ 4 =
          |(∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))).re| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
      rw [hre_eq, show 2 * 2 = 4 by norm_num]
      exact h4eq.le.trans (pow_le_pow_left₀ (abs_nonneg _) habs 4)
    have hmom4 := intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le (q := 2) hP_prime hPM
      (Nat.succ_pos _) (fun p ↦ ((a p : ℝ) : ℂ)) hT_le
    have hnorm_sum : ∑ p ∈ P, ‖((a p : ℝ) : ℂ)‖ ^ 2 ≤ u := by
      simpa [Complex.norm_real, Real.norm_of_nonneg, ha_nn] using hsum_sq_le
    have hM2_le_T : (M_p : ℝ) ^ 2 ≤ T := by
      have h1 : (M_p : ℝ) ^ 2 ≤ (M_p : ℝ) ^ 3 :=
        pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos _) (by norm_num)
      exact h1.trans hM_le_T
    have hcont_cos4 : Continuous fun t : ℝ ↦ (cosPrimeSum P a t) ^ 4 := hcont_cos.pow 4
    have hcont_sum : Continuous fun t : ℝ ↦
        ∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
      revert hP_prime
      induction P using Finset.cons_induction_on with
      | empty => intro _; simpa using continuous_const
      | cons p s hp ih =>
        intro hP_prime
        simp only [Finset.sum_cons]
        refine Continuous.add (Continuous.mul continuous_const
          (Continuous.const_cpow (by fun_prop)
            (Or.inl (Nat.cast_ne_zero.mpr (hP_prime p (Finset.mem_cons_self _ _)).ne_zero))))
          (ih fun q hq ↦ hP_prime q (Finset.mem_cons_of_mem hq))
    have hcont4 : Continuous fun t : ℝ ↦
        ‖∑ p ∈ P, ((a p : ℝ) : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ (2 * 2) :=
      Continuous.pow (Continuous.norm hcont_sum) (2 * 2)
    have hint_4_le : ∫ t in T..(2 * T), (cosPrimeSum P a t) ^ 4 ≤ 18 * T * u ^ 2 := by
      have h1 := intervalIntegral.integral_mono_on hT_le
        (hcont_cos4.intervalIntegrable (μ := MeasureTheory.volume) T (2 * T))
        (hcont4.intervalIntegrable (μ := MeasureTheory.volume) T (2 * T)) hpt4
      refine h1.trans (hmom4.trans ?_)
      norm_num [Nat.factorial]
      have hpre' : 2 * T - T + 2 * Real.pi * (M_p : ℝ) ^ 2 ≤ 9 * T := by
        have := Real.pi_lt_four; nlinarith
      have hsq4 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hnorm_sum 2
      calc (2 * T - T + 2 * Real.pi * (M_p : ℝ) ^ 2) * 2 * (∑ p ∈ P, a p ^ 2) ^ 2
          ≤ (9 * T) * 2 * u ^ 2 := by gcongr
        _ = 18 * T * u ^ 2 := by ring
    calc (1 / (16384 * u)) * ∫ t in T..(2 * T), (cosPrimeSum P a t) ^ 4
        ≤ (1 / (16384 * u)) * (18 * T * u ^ 2) := by gcongr
      _ = (18 / 16384 : ℝ) * T * u := by field_simp [hu_pos.ne']
      _ ≤ (1 / 512 : ℝ) * T * u := by nlinarith
  have hB2_le : T * B ^ 2 ≤ (1 / 512 : ℝ) * T * u := by
    have hu1 : 1 ≤ u := by linarith
    have hB2_small : B ^ 2 ≤ (1 / 512 : ℝ) * u := by
      have hw5 : (512 : ℝ) ≤ u ^ (1 / 5 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0)
          (Real.rpow_nonneg hu_pos.le _) ?_
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
        norm_num; linarith
      have h45 : B ^ 2 ≤ u ^ (4 / 5 : ℝ) := by
        rw [hB_eq, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
      have hprod : u ^ (4 / 5 : ℝ) * u ^ (1 / 5 : ℝ) = u := by
        rw [← Real.rpow_add hu_pos]; norm_num
      have hmul : u ^ (4 / 5 : ℝ) * 512 ≤ u ^ (4 / 5 : ℝ) * u ^ (1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hw5 (Real.rpow_nonneg hu_pos.le _)
      linarith
    nlinarith
  have hdiag_ge : (3 / 512 : ℝ) * T * u ≤ ∫ t in T..(2 * T), (cosPrimeSum P a t) ^ 2 := by
    have hlow :=
      intervalIntegral_cosPrimeSum_sq_ge hP_prime hPM (Nat.succ_pos _) ha_nn ha_le1 hT_pos
    have hT_ge4 : (4 : ℝ) ≤ T := by
      have h1 : Real.exp 2 < T := by
        rw [hT_eq]
        exact Real.exp_lt_exp.mpr (by linarith [Real.add_one_lt_exp (by positivity : u ≠ 0)])
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hT_sub : T / 4 ≤ T / 2 - 1 := by linarith
    have h1 : (1 / 128 : ℝ) * T * u ≤ (T / 2 - 1) * ∑ p ∈ P, a p ^ 2 := by
      calc (1 / 128 : ℝ) * T * u = (T / 4) * (u / 32) := by ring
        _ ≤ (T / 2 - 1) * ∑ p ∈ P, a p ^ 2 := by nlinarith [hsum_sq_ge]
    have h2 : 2 * (M_p : ℝ) ^ 3 ≤ (1 / 512 : ℝ) * T * u := by nlinarith
    linarith
  have h1 : (1 / 512 : ℝ) * T * u ≤ (MeasureTheory.volume S₀).toReal * (4096 * u) := by
    linarith
  have h2 : (1 / 2097152 : ℝ) * T * (4096 * u) ≤ (MeasureTheory.volume S₀).toReal * (4096 * u) := by
    linarith [show (1 / 2097152 : ℝ) * T * (4096 * u) = (1 / 512 : ℝ) * T * u by ring]
  exact le_of_mul_le_mul_right h2 (by positivity)

/-- Counterexample for Lemma 2 part 1 (`line 115` of `arXiv:2407.20023v1`) when $c_3$ is small:
for any $c_1 > 1$, $c_2 > 0$, $0 < c_3 \le 1 / 5$, $k \ge 1$, and $M > 0$, there exists
$T \ge \exp(\exp((10000 k)^2))$ such that
$M T \exp(-2 (\log \log T)^2 / c_1) < \mathrm{meas}(\mathcal{S}_{k, T}(0))$. -/
theorem erratum_lemma2_zero_small_c3 {c₁ c₂ c₃ k M : ℝ}
    (hc₁ : 1 < c₁) (hc₃_pos : 0 < c₃) (hc₃_le : c₃ ≤ 1 / 5)
    (hk : 1 ≤ k) (hM : 0 < M) :
    ∃ T : ℝ, Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T ∧
      M * T * Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / c₁) <
        (MeasureTheory.volume (harperSetS c₁ c₂ c₃ k T 0)).toReal := by
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  let u : ℝ := max ((10000 * k) ^ 2) (max (10 ^ 20) (c₁ * (|Real.log (2097152 * M)| + 1)))
  have hu_ge_k : (10000 * k) ^ 2 ≤ u := le_max_left _ _
  have hu_ge_10_20 : (10 : ℝ) ^ 20 ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hu_ge_M : c₁ * (|Real.log (2097152 * M)| + 1) ≤ u :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hu_pos : 0 < u := by positivity
  let T : ℝ := Real.exp (Real.exp u)
  have hT_ge : Real.exp (Real.exp ((10000 * k) ^ 2)) ≤ T :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hu_ge_k)
  have hlogT : Real.log T = Real.exp u := Real.log_exp _
  have hloglogT : Real.log (Real.log T) = u := by rw [hlogT, Real.log_exp]
  have hT_gt_e : Real.exp 1 < T :=
    Real.exp_lt_exp.mpr ((by linarith [Real.add_one_lt_exp (by positivity : u ≠ 0)] :
      (1 : ℝ) < Real.exp u))
  have hT_gt1 : 1 < T :=
    (by linarith [Real.add_one_lt_exp one_ne_zero] : (1 : ℝ) < Real.exp 1).trans hT_gt_e
  have hT_pos : 0 < T := zero_lt_one.trans hT_gt1
  let β₁ : ℝ := harperBeta c₁ T 1
  have hβ₁_eq : β₁ = 1 / u ^ 2 := by
    dsimp [β₁]; rw [harperBeta_succ, pow_zero, hloglogT]
  have hTβ₁_ge2 : 2 ≤ T ^ β₁ := by
    have hgt_e : Real.exp 1 < T ^ β₁ := by
      rw [Real.rpow_def_of_pos hT_pos, Real.exp_lt_exp, hlogT, hβ₁_eq]
      have h1 : u ^ 2 < Real.exp u := by
        have hs := Real.sum_le_exp_of_nonneg hu_pos.le 4
        have ht : u ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
            ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
            (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
        norm_num [Nat.factorial] at ht; nlinarith
      rw [mul_one_div, lt_div_iff₀ (sq_pos_of_pos hu_pos)]; linarith
    linarith [Real.exp_one_gt_two]
  have hvol_ge : (1 / 2097152 : ℝ) * T ≤
      (MeasureTheory.volume (harperSetS c₁ c₂ c₃ k T 0)).toReal :=
    erratum_lemma2_zero_small_c3_vol_bound hc₃_pos hc₃_le hu_ge_10_20 hT_gt1 rfl hlogT rfl
      hβ₁_eq hTβ₁_ge2
  have hexp_lt : M * Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / c₁) < 1 / 2097152 := by
    rw [hloglogT]
    have h2u2 : |Real.log (2097152 * M)| + 1 ≤ 2 * u ^ 2 / c₁ := by
      rw [le_div_iff₀ hc₁_pos]
      have hu2 : u ≤ 2 * u ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hu2 hc₁_pos.le]
    have hpos_M : 0 < 2097152 * M := by positivity
    have hlog_le : Real.log (2097152 * M) ≤ |Real.log (2097152 * M)| := le_abs_self _
    have h1 : Real.exp (Real.log (2097152 * M) + 1) ≤ Real.exp (2 * u ^ 2 / c₁) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log hpos_M] at h1
    have he2 : (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
    have h2 : 2097152 * M < Real.exp (2 * u ^ 2 / c₁) := by nlinarith
    rw [show -2 * u ^ 2 / c₁ = -(2 * u ^ 2 / c₁) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  refine ⟨T, hT_ge, ?_⟩
  calc M * T * Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / c₁)
      = (M * Real.exp (-2 * (Real.log (Real.log T)) ^ 2 / c₁)) * T := by ring
    _ < (1 / 2097152 : ℝ) * T := mul_lt_mul_of_pos_right hexp_lt hT_pos
    _ ≤ (MeasureTheory.volume (harperSetS c₁ c₂ c₃ k T 0)).toReal := hvol_ge

end Papers.arxiv_2407_20023
