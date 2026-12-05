module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14791.Basic
public import Papers.arxiv_2412_14791.Tractability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2412_14791.LatticeCount

/-!
# Worst-Case Tractability and Exponential Convergence for Gevrey Kernels

Establishes the complete worst-case tractability and exponential convergence classification
(Lemma 2.1) for the periodic Gevrey spectral worst-case error sequence `spectralWorErr α β p`:

- Failure of ALG-PT and ALG-SPT for all `α, β, p > 0`;
- Characterization of ALG-QPT (`p ≤ α`);
- Universal ALG-UWT, ALG-`(s, t)`-WT, and ALG-WT for all `α, β, p > 0`;
- Fixed-dimension two-sided stretched-exponential error bounds, exponential convergence with
  exact exponent `α / d`, and failure of uniform exponential convergence;
- Characterization of EXP-`(s, t)`-WT (`1 < t ∨ p / α < s`), EXP-WT (`p < α`), and failure of
  EXP-UWT.

All proofs rely solely on standard Lean axioms.

## Main declarations

- `not_isAlgPT_spectralWorErr`, `not_isAlgSPT_spectralWorErr`
- `isAlgQPT_spectralWorErr_iff`
- `isAlgUWT_spectralWorErr`, `isAlgWeaklyTractableST_spectralWorErr`, `isAlgWT_spectralWorErr`
- `spectralWorErr_le_exp_neg_rpow`, `exp_neg_rpow_le_spectralWorErr`
- `isExpConv_spectralWorErr`, `expConvExponent_spectralWorErr`, `not_isUExpConv_spectralWorErr`
- `isExpWeaklyTractableST_spectralWorErr_iff`, `isExpWT_spectralWorErr_iff`,
  `not_isExpUWT_spectralWorErr`

## Source correspondence

Section 2.4 Lemma 2.1 in `main.tex` (`arXiv:2412.14791`).

-/

public section

open Filter Topology

namespace Papers.arxiv_2412_14791

/-! ### Auxiliary asymptotics and complexity bounds -/

private lemma tendsto_log_rpow_div_rpow_zero {k δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun u : ℝ ↦ (Real.log u) ^ k / u ^ δ) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop k hδ).tendsto_div_nhds_zero

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
    _ = 1 := Real.log_exp 1

private lemma rpow_le_one_add_of_le_one {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x ^ θ ≤ 1 + x := by
  rcases le_total x 1 with hx1 | hx1
  · calc x ^ θ ≤ (1 : ℝ) ^ θ := Real.rpow_le_rpow hx hx1 hθ0
      _ = 1 := Real.one_rpow θ
      _ ≤ 1 + x := by linarith
  · calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
      _ = x := Real.rpow_one x
      _ ≤ 1 + x := by linarith

/-- Test-error lower bound: for `ε = exp (-β * (m + 1)^(α / p))` and `1 ≤ m ≤ d`,
`m * log (2 * d / m) ≤ log (max 1 (n(ε, d)))` and `(2 * d / m)^m ≤ n(ε, d)`. -/
private lemma test_eps_complexity_lower {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (cri : ErrorCriterion) {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    let ε := Real.exp (-β * ((m : ℝ) + 1) ^ (α / p))
    0 < ε ∧ ε < 1 ∧
      Real.log ε⁻¹ = β * ((m : ℝ) + 1) ^ (α / p) ∧
      (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) ≤
        Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) ∧
      (2 * (d : ℝ) / (m : ℝ)) ^ m ≤ (infoComplexity (spectralWorErr α β p) cri ε d : ℝ) := by
  intro ε
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpow_pos : 0 < ((m : ℝ) + 1) ^ (α / p) := Real.rpow_pos_of_pos hm1_pos _
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hlogε : Real.log ε⁻¹ = β * ((m : ℝ) + 1) ^ (α / p) := by
    rw [Real.log_inv, Real.log_exp]
    ring
  have hR_eq : (Real.log ε⁻¹ / β) ^ (p / α) = (m : ℝ) + 1 := by
    rw [hlogε, mul_div_cancel_left₀ _ hβ.ne', ← Real.rpow_mul hm1_pos.le]
    have hexp : (α / p) * (p / α) = 1 := by field_simp [hα.ne', hp.ne']
    rw [hexp, Real.rpow_one]
  have hn_eq : infoComplexity (spectralWorErr α β p) cri ε d =
      lpLatticeCardLt d ((m : ℝ) + 1) p := by
    rw [infoComplexity_spectralWorErr_eq_ncard hα hβ hp cri hε0 hε1, hR_eq]
  have hcard_le : lpLatticeCard d (m : ℝ) p ≤ infoComplexity (spectralWorErr α β p) cri ε d := by
    rw [hn_eq]
    exact lpLatticeCard_le_lpLatticeCardLt hp (lt_add_one (m : ℝ))
  have hcard_pos : (0 : ℝ) < (lpLatticeCard d (m : ℝ) p : ℝ) := by
    have := one_le_lpLatticeCard (d := d) (Nat.cast_nonneg m) hp
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hlog_le : (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) ≤
      Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) := by
    calc (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ))
        ≤ Real.log (lpLatticeCard d (m : ℝ) p) := sparse_log_lpLatticeCard_lower hm hmd hp
      _ ≤ Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) :=
          Real.log_le_log hcard_pos ((Nat.cast_le.mpr hcard_le).trans (le_max_right _ _))
  have hn_ge1 : (1 : ℝ) ≤ (infoComplexity (spectralWorErr α β p) cri ε d : ℝ) := by
    exact_mod_cast one_le_infoComplexity_spectralWorErr hα hβ hp cri hε0 hε1
  have hpow_le : (2 * (d : ℝ) / (m : ℝ)) ^ m ≤
      (infoComplexity (spectralWorErr α β p) cri ε d : ℝ) := by
    have hdm_pos : 0 < 2 * (d : ℝ) / (m : ℝ) := by
      have : 1 ≤ d := le_trans hm hmd
      positivity
    have hlog_pow : Real.log ((2 * (d : ℝ) / (m : ℝ)) ^ m) ≤
        Real.log (infoComplexity (spectralWorErr α β p) cri ε d : ℝ) := by
      rw [Real.log_pow]
      rwa [max_eq_right hn_ge1] at hlog_le
    exact (Real.log_le_log_iff (pow_pos hdm_pos m) (lt_of_lt_of_le zero_lt_one hn_ge1)).mp hlog_pow
  exact ⟨hε0, hε1, hlogε, hlog_le, hpow_le⟩

/-- Universal upper bound on `log (max 1 n^{wor, ★}(ε, d))` via `R * log (2 * d)`. -/
private lemma exists_const_log_infoComplexity_le_R_mul_log_d {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) ≤
        C * (Real.log ε⁻¹ / β) ^ (p / α) * Real.log (2 * (d : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_log_lpLatticeCard_le_mul_log_d hp
  refine ⟨C, hC, fun d hd ε hε0 hε1 ↦ ?_⟩
  set R : ℝ := (Real.log ε⁻¹ / β) ^ (p / α)
  have hlogε : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hlogε hβ) _
  have hn_eq : infoComplexity (spectralWorErr α β p) cri ε d = lpLatticeCardLt d R p :=
    infoComplexity_spectralWorErr_eq_ncard hα hβ hp cri hε0 hε1
  have hn_ge1 : (1 : ℝ) ≤ (infoComplexity (spectralWorErr α β p) cri ε d : ℝ) := by
    exact_mod_cast one_le_infoComplexity_spectralWorErr hα hβ hp cri hε0 hε1
  rw [max_eq_right hn_ge1, hn_eq]
  rcases le_or_gt R 1 with hR1 | hR1
  · rw [lpLatticeCardLt_eq_one_of_le_one hR_pos hR1 hp, Nat.cast_one, Real.log_one]
    have hlogd : 0 ≤ Real.log (2 * (d : ℝ)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    positivity
  · have hlt_pos : (0 : ℝ) < (lpLatticeCardLt d R p : ℝ) := by
      have := one_le_lpLatticeCardLt (d := d) hR_pos hp
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
    calc Real.log (lpLatticeCardLt d R p)
        ≤ Real.log (lpLatticeCard d R p) :=
          Real.log_le_log hlt_pos (Nat.cast_le.mpr (lpLatticeCardLt_le_lpLatticeCard hp))
      _ ≤ C * R * Real.log (2 * (d : ℝ)) := hbound d hd R hR1.le

/-- Universal upper bound on `log (max 1 n^{wor, ★}(ε, d))` via `d * log (2 * max d R)`. -/
private lemma exists_const_log_infoComplexity_le_d_mul_log_max {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) ≤
        C * (d : ℝ) * Real.log (2 * max (d : ℝ) ((Real.log ε⁻¹ / β) ^ (p / α))) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_log_lpLatticeCard_le_d_mul_log hp
  refine ⟨C, hC, fun d hd ε hε0 hε1 ↦ ?_⟩
  set R : ℝ := (Real.log ε⁻¹ / β) ^ (p / α)
  have hlogε : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hlogε hβ) _
  have hn_eq : infoComplexity (spectralWorErr α β p) cri ε d = lpLatticeCardLt d R p :=
    infoComplexity_spectralWorErr_eq_ncard hα hβ hp cri hε0 hε1
  have hn_ge1 : (1 : ℝ) ≤ (infoComplexity (spectralWorErr α β p) cri ε d : ℝ) := by
    exact_mod_cast one_le_infoComplexity_spectralWorErr hα hβ hp cri hε0 hε1
  rw [max_eq_right hn_ge1, hn_eq]
  rcases le_or_gt R 1 with hR1 | hR1
  · rw [lpLatticeCardLt_eq_one_of_le_one hR_pos hR1 hp, Nat.cast_one, Real.log_one]
    have hlogm : 0 ≤ Real.log (2 * max (d : ℝ) R) := by
      apply Real.log_nonneg
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith [le_max_left (d : ℝ) R]
    positivity
  · have hlt_pos : (0 : ℝ) < (lpLatticeCardLt d R p : ℝ) := by
      have := one_le_lpLatticeCardLt (d := d) hR_pos hp
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
    calc Real.log (lpLatticeCardLt d R p)
        ≤ Real.log (lpLatticeCard d R p) :=
          Real.log_le_log hlt_pos (Nat.cast_le.mpr (lpLatticeCardLt_le_lpLatticeCard hp))
      _ ≤ C * (d : ℝ) * Real.log (2 * max (d : ℝ) R) := hbound d hd R hR1.le

/-! ### Part (i): Failure of ALG-PT and ALG-SPT -/

/-- Worst-case approximation with Gevrey kernels is not ALG-PT for any `α, β, p > 0`. -/
theorem not_isAlgPT_spectralWorErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsAlgPT (infoComplexity (spectralWorErr α β p) cri) := by
  rw [isAlgPT_iff]
  rintro ⟨C, hC, r, hr, q, hq, hbound⟩
  set m : ℕ := ⌊q⌋₊ + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hqm : q < (m : ℝ) := by
    have := Nat.lt_floor_add_one q
    simpa [m, Nat.cast_add, Nat.cast_one] using this
  set δ : ℝ := (m : ℝ) - q
  have hδ : 0 < δ := sub_pos.mpr hqm
  set ε : ℝ := Real.exp (-β * ((m : ℝ) + 1) ^ (α / p))
  have hε0 : 0 < ε := Real.exp_pos _
  have hK_pos : 0 < (2 / (m : ℝ)) ^ m := by positivity
  set K : ℝ := C * ε ^ (-r) / (2 / (m : ℝ)) ^ m
  set B : ℝ := max 1 (K + 1)
  have hB : 1 ≤ B := le_max_left _ _
  set d : ℕ := max m (⌈B ^ (1 / δ)⌉₊ + 1)
  have hmd : m ≤ d := le_max_left _ _
  have hd1 : 1 ≤ d := le_trans hm hmd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have htest := test_eps_complexity_lower hα hβ hp cri hm hmd
  have hlow : (2 * (d : ℝ) / (m : ℝ)) ^ m ≤
      (infoComplexity (spectralWorErr α β p) cri ε d : ℝ) := htest.2.2.2.2
  have hupp := hbound d hd1 ε htest.1 htest.2.1
  have hcomb : (2 / (m : ℝ)) ^ m * (d : ℝ) ^ (m : ℝ) ≤ C * (d : ℝ) ^ q * ε ^ (-r) := by
    have hmul : (2 * (d : ℝ) / (m : ℝ)) ^ m = (2 / (m : ℝ)) ^ m * (d : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast, ← mul_pow]
      congr 1
      ring
    linarith
  have hdiv_d : (2 / (m : ℝ)) ^ m * (d : ℝ) ^ δ ≤ C * ε ^ (-r) := by
    have hdq : 0 < (d : ℝ) ^ q := Real.rpow_pos_of_pos hd_pos q
    have h1 : (2 / (m : ℝ)) ^ m * (d : ℝ) ^ (m : ℝ) / (d : ℝ) ^ q ≤
        C * (d : ℝ) ^ q * ε ^ (-r) / (d : ℝ) ^ q :=
      div_le_div_of_nonneg_right hcomb hdq.le
    rw [mul_div_assoc, ← Real.rpow_sub hd_pos] at h1
    have h2 : C * (d : ℝ) ^ q * ε ^ (-r) / (d : ℝ) ^ q = C * ε ^ (-r) := by
      field_simp [hdq.ne']
    rwa [h2] at h1
  have hd_le_K : (d : ℝ) ^ δ ≤ K := (le_div_iff₀' hK_pos).mpr hdiv_d
  have hd_gt : B ^ (1 / δ) < (d : ℝ) := by
    have h1 : B ^ (1 / δ) ≤ (⌈B ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈B ^ (1 / δ)⌉₊ : ℝ) < ((⌈B ^ (1 / δ)⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 : ((⌈B ^ (1 / δ)⌉₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast le_max_right m (⌈B ^ (1 / δ)⌉₊ + 1)
    linarith
  have hpow_gt : B < (d : ℝ) ^ δ := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hd_gt hδ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  linarith [le_max_right (1 : ℝ) (K + 1)]

/-- Worst-case approximation with Gevrey kernels is not ALG-SPT for any `α, β, p > 0`. -/
theorem not_isAlgSPT_spectralWorErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsAlgSPT (infoComplexity (spectralWorErr α β p) cri) :=
  fun h ↦ not_isAlgPT_spectralWorErr hα hβ hp cri (isAlgPT_of_isAlgSPT h)

/-! ### Part (ii): Characterization of ALG-QPT -/

/-- Worst-case approximation with Gevrey kernels is ALG-QPT if and only if `p ≤ α`. -/
theorem isAlgQPT_spectralWorErr_iff {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    IsAlgQPT (infoComplexity (spectralWorErr α β p) cri) ↔ p ≤ α := by
  rw [isAlgQPT_iff]
  constructor
  · intro hqpt
    by_contra hlt
    push Not at hlt
    rcases hqpt with ⟨C, hC, t, ht, hbound⟩
    set θ : ℝ := α / p
    have hθ0 : 0 < θ := div_pos hα hp
    have hθ1 : θ < 1 := (div_lt_one hp).mpr hlt
    have h1mθ : 0 < 1 - θ := sub_pos.mpr hθ1
    set A : ℝ := β * (2 : ℝ) ^ θ
    have hlim : Tendsto (fun u : ℝ ↦
        (Real.log C + t * (1 + Real.log u) * (1 + A * u ^ θ)) / u) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ (Real.log C + t) / u) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using tendsto_log_rpow_div_rpow_zero (k := 1) (δ := 1) zero_lt_one
      have h3 : Tendsto (fun u : ℝ ↦ u ^ (-(1 - θ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop h1mθ
      have h4 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 - θ)) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using tendsto_log_rpow_div_rpow_zero (k := 1) (δ := 1 - θ) h1mθ
      have hcomb := ((h1.add (h2.const_mul t)).add (h3.const_mul (t * A))).add
        (h4.const_mul (t * A))
      simp only [mul_zero, add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      have huθ : u ^ θ / u = u ^ (-(1 - θ)) := by
        rw [div_eq_iff hu0.ne', ← Real.rpow_add_one hu0.ne']
        congr 1; ring
      have hulog : Real.log u * u ^ θ / u = Real.log u / u ^ (1 - θ) := by
        rw [mul_div_assoc, huθ, Real.rpow_neg hu0.le, div_eq_mul_inv]
      have hsplit : (Real.log C + t * (1 + Real.log u) * (1 + A * u ^ θ)) / u =
          (Real.log C + t) / u + t * (Real.log u / u) +
            t * A * (u ^ θ / u) + t * A * (Real.log u * u ^ θ / u) := by
        field_simp [hu0.ne']
        ring
      rw [hsplit, huθ, hulog]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨U₀, hU₀⟩ :=
      Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim (Real.log 2) hlog2)
    set m : ℕ := max 1 ⌈U₀⌉₊
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm_ge : U₀ ≤ (m : ℝ) :=
      (Nat.le_ceil U₀).trans (by exact_mod_cast le_max_right 1 ⌈U₀⌉₊)
    set ε : ℝ := Real.exp (-β * ((m : ℝ) + 1) ^ θ)
    have htest := test_eps_complexity_lower hα hβ hp cri hm1 (le_refl m)
    have hn_ge1_nat : 1 ≤ infoComplexity (spectralWorErr α β p) cri ε m :=
      one_le_infoComplexity_spectralWorErr hα hβ hp cri htest.1 htest.2.1
    have hn_ge1 : (1 : ℝ) ≤ (infoComplexity (spectralWorErr α β p) cri ε m : ℝ) :=
      Nat.one_le_cast.mpr hn_ge1_nat
    have hlow : (m : ℝ) * Real.log 2 ≤
        Real.log (infoComplexity (spectralWorErr α β p) cri ε m : ℝ) := by
      have h2eq : 2 * (m : ℝ) / (m : ℝ) = 2 := mul_div_cancel_right₀ 2 hm_pos.ne'
      have h := htest.2.2.2.1
      rwa [h2eq, max_eq_right hn_ge1] at h
    have hn_pos : (0 : ℝ) < (infoComplexity (spectralWorErr α β p) cri ε m : ℝ) :=
      lt_of_lt_of_le zero_lt_one hn_ge1
    have hupp : Real.log (infoComplexity (spectralWorErr α β p) cri ε m : ℝ) ≤
        Real.log C + t * (1 + Real.log (m : ℝ)) * (1 + A * (m : ℝ) ^ θ) := by
      have hb := hbound m hm1 ε htest.1 htest.2.1
      have hlog_b := Real.log_le_log hn_pos hb
      rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, htest.2.2.1] at hlog_b
      have hm1_le : ((m : ℝ) + 1) ^ θ ≤ (2 : ℝ) ^ θ * (m : ℝ) ^ θ := by
        rw [← Real.mul_rpow (by norm_num) hm_pos.le]
        apply Real.rpow_le_rpow (by positivity) _ hθ0.le
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        linarith
      have hprod_le : β * ((m : ℝ) + 1) ^ θ ≤ A * (m : ℝ) ^ θ := by
        calc β * ((m : ℝ) + 1) ^ θ ≤ β * ((2 : ℝ) ^ θ * (m : ℝ) ^ θ) :=
              mul_le_mul_of_nonneg_left hm1_le hβ.le
          _ = A * (m : ℝ) ^ θ := by simp only [A]; ring
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      have h1 : t * (1 + Real.log (m : ℝ)) * (1 + β * ((m : ℝ) + 1) ^ θ) ≤
          t * (1 + Real.log (m : ℝ)) * (1 + A * (m : ℝ) ^ θ) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht (by linarith))
      linarith
    have hratio : Real.log 2 ≤
        (Real.log C + t * (1 + Real.log (m : ℝ)) * (1 + A * (m : ℝ) ^ θ)) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, mul_comm]
      exact hlow.trans hupp
    have hlt_U := hU₀ (m : ℝ) hm_ge
    rw [Real.dist_eq, sub_zero] at hlt_U
    linarith [le_abs_self
      ((Real.log C + t * (1 + Real.log (m : ℝ)) * (1 + A * (m : ℝ) ^ θ)) / (m : ℝ))]
  · intro hpa
    obtain ⟨C, hC, hbound⟩ := exists_const_log_infoComplexity_le_R_mul_log_d hα hβ hp cri
    set t : ℝ := C * β ^ (-(p / α))
    have ht : 0 ≤ t := by positivity
    refine ⟨1, zero_lt_one, t, ht, fun d hd ε hε0 hε1 ↦ ?_⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    have hpa_le : p / α ≤ 1 := (div_le_one hα).mpr hpa
    have hR_le : (Real.log ε⁻¹ / β) ^ (p / α) ≤ β ^ (-(p / α)) * (1 + Real.log ε⁻¹) := by
      rw [Real.div_rpow hlogε_nn hβ.le, div_eq_mul_inv, mul_comm, ← Real.rpow_neg hβ.le]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_one_add_of_le_one hlogε_nn (div_pos hp hα).le hpa_le)
        (Real.rpow_nonneg hβ.le _)
    have hlog2d : Real.log (2 * (d : ℝ)) ≤ 1 + Real.log (d : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      linarith [log_two_le_one]
    have hn_ge1 : (1 : ℝ) ≤ (infoComplexity (spectralWorErr α β p) cri ε d : ℝ) := by
      exact_mod_cast one_le_infoComplexity_spectralWorErr hα hβ hp cri hε0 hε1
    have hlog_n : Real.log (infoComplexity (spectralWorErr α β p) cri ε d : ℝ) ≤
        t * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) := by
      have hb := hbound d hd ε hε0 hε1
      rw [max_eq_right hn_ge1] at hb
      have hlog2d_nn : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by linarith)
      calc Real.log (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)
          ≤ C * (Real.log ε⁻¹ / β) ^ (p / α) * Real.log (2 * (d : ℝ)) := hb
        _ ≤ C * (β ^ (-(p / α)) * (1 + Real.log ε⁻¹)) * (1 + Real.log (d : ℝ)) := by
            apply mul_le_mul _ hlog2d hlog2d_nn (by positivity)
            exact mul_le_mul_of_nonneg_left hR_le hC.le
        _ = t * (1 + Real.log (d : ℝ)) * (1 + Real.log ε⁻¹) := by
            simp only [t]; ring
    rw [one_mul, ← Real.exp_log (lt_of_lt_of_le zero_lt_one hn_ge1)]
    exact Real.exp_le_exp.mpr hlog_n

/-! ### Part (iii): Algebraic weak and uniform weak tractability -/

/-- Worst-case approximation with Gevrey kernels is ALG-UWT for all `α, β, p > 0`. -/
theorem isAlgUWT_spectralWorErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    IsAlgUWT (infoComplexity (spectralWorErr α β p) cri) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_log_infoComplexity_le_R_mul_log_d hα hβ hp cri
  rw [isAlgUWT_iff]
  intro σ hσ τ hτ
  rw [isAlgWeaklyTractableST_iff]
  intro δ hδ
  set K : ℝ := C * (σ * β) ^ (-(p / α)) * (1 + 1 / τ)
  have hK : 0 < K := by positivity
  have hlim : Tendsto (fun u : ℝ ↦ K * ((Real.log u) ^ (p / α + 1) / u)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ (Real.log u) ^ (p / α + 1) / u) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        tendsto_log_rpow_div_rpow_zero (k := p / α + 1) (δ := 1) zero_lt_one
    simpa using h0.const_mul K
  obtain ⟨U₀, hU₀⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
  set U : ℝ := max (Real.exp 1) U₀
  have hU_ge_e : Real.exp 1 ≤ U := le_max_left _ _
  have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 1) hU_ge_e
  refine ⟨2 * max (U ^ (1 / σ)) (U ^ (1 / τ)), fun d hd ε hε0 hε1 hge ↦ ?_⟩
  set u : ℝ := ε ^ (-σ) + (d : ℝ) ^ τ
  have hu_ge : U ≤ u := by
    have hmax : max (U ^ (1 / σ)) (U ^ (1 / τ)) ≤ ε⁻¹ ∨
        max (U ^ (1 / σ)) (U ^ (1 / τ)) ≤ (d : ℝ) := by
      by_contra hboth
      push Not at hboth
      linarith
    rcases hmax with h1 | h2
    · have h1' : U ^ (1 / σ) ≤ ε⁻¹ := (le_max_left _ _).trans h1
      have hpow := Real.rpow_le_rpow (by positivity) h1' hσ.le
      rw [← Real.rpow_mul hU_pos.le, one_div_mul_cancel hσ.ne', Real.rpow_one,
        Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le] at hpow
      exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg d) τ))
    · have h2' : U ^ (1 / τ) ≤ (d : ℝ) := (le_max_right _ _).trans h2
      have hpow := Real.rpow_le_rpow (by positivity) h2' hτ.le
      rw [← Real.rpow_mul hU_pos.le, one_div_mul_cancel hτ.ne', Real.rpow_one] at hpow
      exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hε0.le (-σ)))
  have hu_pos : 0 < u := lt_of_lt_of_le hU_pos hu_ge
  have hlogu_ge1 : 1 ≤ Real.log u := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) (hU_ge_e.trans hu_ge)
  have hlogu_pos : 0 < Real.log u := lt_of_lt_of_le zero_lt_one hlogu_ge1
  have hlogd : Real.log (d : ℝ) ≤ Real.log u / τ := by
    rw [le_div_iff₀ hτ, mul_comm, ← Real.log_rpow (by positivity : (0 : ℝ) < d)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (by positivity) τ)
      (le_add_of_nonneg_left (Real.rpow_nonneg hε0.le (-σ)))
  have hlogε : Real.log ε⁻¹ ≤ Real.log u / σ := by
    rw [le_div_iff₀ hσ, mul_comm, ← Real.log_rpow (inv_pos.mpr hε0),
      Real.inv_rpow hε0.le, ← Real.rpow_neg hε0.le]
    exact Real.log_le_log (Real.rpow_pos_of_pos hε0 (-σ))
      (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg d) τ))
  have hR_le : (Real.log ε⁻¹ / β) ^ (p / α) ≤ (σ * β) ^ (-(p / α)) * (Real.log u) ^ (p / α) := by
    have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)
    have hdiv : Real.log ε⁻¹ / β ≤ Real.log u / (σ * β) := by
      calc Real.log ε⁻¹ / β ≤ (Real.log u / σ) / β := div_le_div_of_nonneg_right hlogε hβ.le
        _ = Real.log u / (σ * β) := div_div _ _ _
    calc (Real.log ε⁻¹ / β) ^ (p / α)
        ≤ (Real.log u / (σ * β)) ^ (p / α) :=
          Real.rpow_le_rpow (div_nonneg hlogε_nn hβ.le) hdiv (div_pos hp hα).le
      _ = (σ * β) ^ (-(p / α)) * (Real.log u) ^ (p / α) := by
          rw [Real.div_rpow hlogu_pos.le (by positivity), div_eq_mul_inv, mul_comm,
            ← Real.rpow_neg (by positivity)]
  have hlog2d : Real.log (2 * (d : ℝ)) ≤ (1 + 1 / τ) * Real.log u := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h1 : Real.log 2 ≤ 1 * Real.log u := by linarith [log_two_le_one]
    have h2 : Real.log (d : ℝ) ≤ (1 / τ) * Real.log u := by
      rw [one_div_mul_eq_div]
      exact hlogd
    linarith
  have hnum : Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) ≤
      K * (Real.log u) ^ (p / α + 1) := by
    have hb := hbound d hd ε hε0 hε1
    have hlog2d_nn : 0 ≤ Real.log (2 * (d : ℝ)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    calc Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ))
        ≤ C * (Real.log ε⁻¹ / β) ^ (p / α) * Real.log (2 * (d : ℝ)) := hb
      _ ≤ C * ((σ * β) ^ (-(p / α)) * (Real.log u) ^ (p / α)) * ((1 + 1 / τ) * Real.log u) := by
          apply mul_le_mul _ hlog2d hlog2d_nn (by positivity)
          exact mul_le_mul_of_nonneg_left hR_le hC.le
      _ = K * ((Real.log u) ^ (p / α) * (Real.log u) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; simp only [K]; ring
      _ = K * (Real.log u) ^ (p / α + 1) := by rw [← Real.rpow_add hlogu_pos]
  have hU := hU₀ u ((le_max_right (Real.exp 1) U₀).trans hu_ge)
  rw [Real.dist_eq, sub_zero] at hU
  calc Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) / u
      ≤ (K * (Real.log u) ^ (p / α + 1)) / u := div_le_div_of_nonneg_right hnum hu_pos.le
    _ = K * ((Real.log u) ^ (p / α + 1) / u) := mul_div_assoc _ _ _
    _ ≤ |K * ((Real.log u) ^ (p / α + 1) / u)| := le_abs_self _
    _ < δ := hU

/-- Worst-case approximation with Gevrey kernels is ALG-`(s, t)`-WT for all `s, t > 0`. -/
theorem isAlgWeaklyTractableST_spectralWorErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsAlgWeaklyTractableST (infoComplexity (spectralWorErr α β p) cri) s t :=
  ((isAlgUWT_iff _).mp (isAlgUWT_spectralWorErr hα hβ hp cri)) s hs t ht

/-- Worst-case approximation with Gevrey kernels is ALG-WT for all `α, β, p > 0`. -/
theorem isAlgWT_spectralWorErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    IsAlgWT (infoComplexity (spectralWorErr α β p) cri) :=
  (isAlgWT_iff _).mpr (isAlgWeaklyTractableST_spectralWorErr hα hβ hp cri zero_lt_one zero_lt_one)

/-! ### Part (iv): Fixed-dimension eigenvalue bounds, EXP, exponent `α / d`, and ¬ UEXP -/

/-- Fixed-dimension stretched-exponential upper bound on the worst-case error:
`spectralWorErr α β p n d ≤ exp (-c * n^(α / d))`. -/
theorem spectralWorErr_le_exp_neg_rpow {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∃ c > 0, ∀ n : ℕ, spectralWorErr α β p n d ≤ Real.exp (-c * (n : ℝ) ^ (α / (d : ℝ))) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set c : ℝ := β / (6 : ℝ) ^ α
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun n ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    rw [spectralWorErr_zero hα hβ.le hp, Nat.cast_zero,
      Real.zero_rpow (div_pos hα hd_pos).ne', mul_zero, Real.exp_zero]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hnsmall : n < 3 ^ d
    · have heig : gevreyEig d α β p n ≤ Real.exp (-2 * β) := by
        rw [gevreyEig_def]
        apply TauCeti.decreasingRearrangement_le_of_card_le (Real.exp_pos _).le (s := {0})
        · simpa using hn1
        · intro k hk
          rw [Finset.mem_singleton] at hk
          rw [gevreyWeight_def]
          apply Real.exp_le_exp.mpr
          have h1 : (1 : ℝ) ≤ (lpNorm p k) ^ α :=
            Real.one_le_rpow (one_le_lpNorm_of_ne_zero hp hk) hα.le
          nlinarith
      have hsqrt : spectralWorErr α β p n d ≤ Real.exp (-β) := by
        rw [spectralWorErr_def]
        calc Real.sqrt (gevreyEig d α β p n)
            ≤ Real.sqrt (Real.exp (-2 * β)) := Real.sqrt_le_sqrt heig
          _ = Real.exp (-β) := by
              rw [show -2 * β = -β + -β by ring, Real.exp_add,
                Real.sqrt_mul_self (Real.exp_pos _).le]
      have hpow_le : (n : ℝ) ^ (α / (d : ℝ)) ≤ (6 : ℝ) ^ α := by
        have hn_le : (n : ℝ) ≤ (3 : ℝ) ^ d := by exact_mod_cast hnsmall.le
        calc (n : ℝ) ^ (α / (d : ℝ))
            ≤ ((3 : ℝ) ^ d) ^ (α / (d : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (div_pos hα hd_pos).le
          _ = ((3 : ℝ) ^ (d : ℝ)) ^ (α / (d : ℝ)) := by rw [Real.rpow_natCast]
          _ = (3 : ℝ) ^ α := by
              rw [← Real.rpow_mul (by norm_num), mul_div_cancel₀ α hd_pos.ne']
          _ ≤ (6 : ℝ) ^ α := Real.rpow_le_rpow (by norm_num) (by norm_num) hα.le
      refine hsqrt.trans (Real.exp_le_exp.mpr ?_)
      have hmul : c * (n : ℝ) ^ (α / (d : ℝ)) ≤ β := by
        calc c * (n : ℝ) ^ (α / (d : ℝ))
            ≤ c * (6 : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow_le hc.le
          _ = β := by simp only [c]; exact div_mul_cancel₀ β (by positivity)
      linarith
    · push Not at hnsmall
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      set M : ℕ := ⌊(n : ℝ) ^ (1 / (d : ℝ)) / 3⌋₊
      have h3_le : (3 : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
        have h1 : ((3 : ℝ) ^ d) ≤ (n : ℝ) := by exact_mod_cast hnsmall
        have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hd_pos).le
        rw [← Real.rpow_natCast (3 : ℝ) d, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h2
        exact h2
      have hM1 : 1 ≤ M := Nat.le_floor (by linarith)
      have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (1 / (d : ℝ)) / 3 :=
        Nat.floor_le (by positivity)
      have hbox_le : (2 * M + 1) ^ d ≤ n := by
        have hbase : (2 * (M : ℝ) + 1) ≤ (n : ℝ) ^ (1 / (d : ℝ)) := by
          have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          linarith
        have hpow := pow_le_pow_left₀ (by positivity) hbase d
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (d : ℝ))) d, ← Real.rpow_mul hn_pos.le,
          one_div_mul_cancel hd_pos.ne', Real.rpow_one] at hpow
        exact_mod_cast hpow
      set R : ℝ := (M : ℝ) ^ p
      have hR_pow : R ^ (1 / p) = (M : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg M), mul_one_div_cancel hp.ne', Real.rpow_one]
      have hcard_le : lpLatticeCard d R p ≤ n := by
        calc lpLatticeCard d R p
            ≤ (2 * ⌊R ^ (1 / p)⌋₊ + 1) ^ d := lpLatticeCard_le_pow_d hp
          _ = (2 * M + 1) ^ d := by rw [hR_pow, Nat.floor_natCast]
          _ ≤ n := hbox_le
      have hfin := lpLatticeBall_finite (d := d) hp R
      have hfin_card : hfin.toFinset.card ≤ n := by
        rwa [← Set.ncard_eq_toFinset_card _ hfin, ← lpLatticeCard_def]
      have heig : gevreyEig d α β p n ≤ Real.exp (-2 * β * (M : ℝ) ^ α) := by
        rw [gevreyEig_def]
        apply TauCeti.decreasingRearrangement_le_of_card_le (Real.exp_pos _).le
          (s := hfin.toFinset) hfin_card
        intro k hk
        rw [hfin.mem_toFinset, mem_lpLatticeBall, not_le] at hk
        rw [gevreyWeight_def]
        apply Real.exp_le_exp.mpr
        have hnorm : (M : ℝ) ^ α ≤ (lpNorm p k) ^ α := by
          rw [lpNorm_rpow_eq_lpPowSum_rpow]
          calc (M : ℝ) ^ α = R ^ (α / p) := by
                simp only [R]
                rw [← Real.rpow_mul (Nat.cast_nonneg M), mul_div_cancel₀ α hp.ne']
            _ ≤ (lpPowSum p k) ^ (α / p) :=
                Real.rpow_le_rpow (by positivity) hk.le (div_pos hα hp).le
        nlinarith
      have hsqrt : spectralWorErr α β p n d ≤ Real.exp (-β * (M : ℝ) ^ α) := by
        rw [spectralWorErr_def]
        calc Real.sqrt (gevreyEig d α β p n)
            ≤ Real.sqrt (Real.exp (-2 * β * (M : ℝ) ^ α)) := Real.sqrt_le_sqrt heig
          _ = Real.exp (-β * (M : ℝ) ^ α) := by
              rw [show -2 * β * (M : ℝ) ^ α = -β * (M : ℝ) ^ α + -β * (M : ℝ) ^ α by ring,
                Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
      have hM_ge : (n : ℝ) ^ (1 / (d : ℝ)) / 6 ≤ (M : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / (d : ℝ)) / 3)
        have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        linarith
      have hM_pow : (n : ℝ) ^ (α / (d : ℝ)) / (6 : ℝ) ^ α ≤ (M : ℝ) ^ α := by
        have h := Real.rpow_le_rpow (by positivity) hM_ge hα.le
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hn_pos.le,
          one_div_mul_eq_div] at h
        exact h
      refine hsqrt.trans (Real.exp_le_exp.mpr ?_)
      have hmul : c * (n : ℝ) ^ (α / (d : ℝ)) ≤ β * (M : ℝ) ^ α := by
        calc c * (n : ℝ) ^ (α / (d : ℝ))
            = β * ((n : ℝ) ^ (α / (d : ℝ)) / (6 : ℝ) ^ α) := by simp only [c]; ring
          _ ≤ β * (M : ℝ) ^ α := mul_le_mul_of_nonneg_left hM_pow hβ.le
      linarith

/-- Fixed-dimension stretched-exponential lower bound on the worst-case error:
`exp (-c * (n + 1)^(α / d)) ≤ spectralWorErr α β p n d`. -/
theorem exp_neg_rpow_le_spectralWorErr {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∃ c > 0, ∀ n : ℕ, Real.exp (-c * ((n : ℝ) + 1) ^ (α / (d : ℝ))) ≤
      spectralWorErr α β p n d := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set c : ℝ := β * (d : ℝ) ^ (α / p) * (2 : ℝ) ^ α
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun n ↦ ?_⟩
  have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set L : ℕ := ⌈((n : ℝ) + 1) ^ (1 / (d : ℝ))⌉₊
  have hroot_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / (d : ℝ)) :=
    Real.one_le_rpow hn1_ge1 (one_div_pos.mpr hd_pos).le
  have hL_ge : ((n : ℝ) + 1) ^ (1 / (d : ℝ)) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_le : (L : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / (d : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hn1_pos.le (1 / (d : ℝ)))
    linarith
  set R : ℝ := (d : ℝ) * (L : ℝ) ^ p
  have hR_nn : 0 ≤ R := by positivity
  have hR_div : (R / (d : ℝ)) ^ (1 / p) = (L : ℝ) := by
    simp only [R]
    rw [mul_div_cancel_left₀ _ hd_pos.ne', ← Real.rpow_mul (Nat.cast_nonneg L),
      mul_one_div_cancel hp.ne', Real.rpow_one]
  have hbox_ge : n + 1 ≤ (2 * L + 1) ^ d := by
    have hbase : ((n : ℝ) + 1) ^ (1 / (d : ℝ)) ≤ (2 * (L : ℝ) + 1) := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase d
    rw [← Real.rpow_natCast (((n : ℝ) + 1) ^ (1 / (d : ℝ))) d, ← Real.rpow_mul hn1_pos.le,
      one_div_mul_cancel hd_pos.ne', Real.rpow_one] at hpow
    exact_mod_cast hpow
  have hcard_ge : n + 1 ≤ lpLatticeCard d R p := by
    calc n + 1 ≤ (2 * L + 1) ^ d := hbox_ge
      _ = (2 * ⌊(R / (d : ℝ)) ^ (1 / p)⌋₊ + 1) ^ d := by rw [hR_div, Nat.floor_natCast]
      _ ≤ lpLatticeCard d R p := pow_d_le_lpLatticeCard hd hp hR_nn
  have hfin := lpLatticeBall_finite (d := d) hp R
  have hfin_card : n + 1 ≤ hfin.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card _ hfin, ← lpLatticeCard_def]
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hfin_card
  have heig : Real.exp (-2 * β * R ^ (α / p)) ≤ gevreyEig d α β p n := by
    rw [gevreyEig_def]
    apply TauCeti.le_decreasingRearrangement (bddAbove_range_gevreyWeight hβ.le)
      (s := s) hs_card
    intro k hk
    have hk' := hs_sub hk
    rw [hfin.mem_toFinset, mem_lpLatticeBall] at hk'
    rw [gevreyWeight_def]
    apply Real.exp_le_exp.mpr
    have hnorm : (lpNorm p k) ^ α ≤ R ^ (α / p) := by
      rw [lpNorm_rpow_eq_lpPowSum_rpow]
      exact Real.rpow_le_rpow (lpPowSum_nonneg p k) hk' (div_pos hα hp).le
    nlinarith
  have hsqrt : Real.exp (-β * R ^ (α / p)) ≤ spectralWorErr α β p n d := by
    rw [spectralWorErr_def]
    calc Real.exp (-β * R ^ (α / p))
        = Real.sqrt (Real.exp (-2 * β * R ^ (α / p))) := by
            rw [show -2 * β * R ^ (α / p) = -β * R ^ (α / p) + -β * R ^ (α / p) by ring,
              Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
      _ ≤ Real.sqrt (gevreyEig d α β p n) := Real.sqrt_le_sqrt heig
  have hR_pow : R ^ (α / p) = (d : ℝ) ^ (α / p) * (L : ℝ) ^ α := by
    simp only [R]
    rw [Real.mul_rpow hd_pos.le (Real.rpow_nonneg (Nat.cast_nonneg L) p),
      ← Real.rpow_mul (Nat.cast_nonneg L), mul_div_cancel₀ α hp.ne']
  have hL_pow : (L : ℝ) ^ α ≤ (2 : ℝ) ^ α * ((n : ℝ) + 1) ^ (α / (d : ℝ)) := by
    calc (L : ℝ) ^ α ≤ (2 * ((n : ℝ) + 1) ^ (1 / (d : ℝ))) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg L) hL_le hα.le
      _ = (2 : ℝ) ^ α * (((n : ℝ) + 1) ^ (1 / (d : ℝ))) ^ α :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ α * ((n : ℝ) + 1) ^ (α / (d : ℝ)) := by
          rw [← Real.rpow_mul hn1_pos.le, one_div_mul_eq_div]
  refine (Real.exp_le_exp.mpr ?_).trans hsqrt
  have hmul : β * R ^ (α / p) ≤ c * ((n : ℝ) + 1) ^ (α / (d : ℝ)) := by
    rw [hR_pow]
    calc β * ((d : ℝ) ^ (α / p) * (L : ℝ) ^ α)
        ≤ β * ((d : ℝ) ^ (α / p) * ((2 : ℝ) ^ α * ((n : ℝ) + 1) ^ (α / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hL_pow (by positivity)) hβ.le
      _ = c * ((n : ℝ) + 1) ^ (α / (d : ℝ)) := by simp only [c]; ring
  linarith

/-- Helper: any exponential convergence exponent `r` for `spectralWorErr α β p` at dimension
`d ≥ 1` satisfies `r ≤ α / d`. -/
private lemma r_le_div_of_expConv_bound {d : ℕ} (hd : 1 ≤ d) {α β p r q C C₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hq0 : 0 < q) (hq1 : q < 1) (hC : 0 < C) (hC₁ : 0 < C₁)
    (hbound : ∀ n : ℕ, spectralWorErr α β p n d ≤ C * q ^ (((n : ℝ) / C₁) ^ r)) :
    r ≤ α / (d : ℝ) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c₀, hc₀, hlow⟩ := exp_neg_rpow_le_spectralWorErr hd hα hβ hp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set γ : ℝ := α / (d : ℝ)
  have hγ : 0 < γ := div_pos hα hd_pos
  have hδ : 0 < r - γ := sub_pos.mpr hlt
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  set a : ℝ := (-Real.log q) / C₁ ^ r
  have ha : 0 < a := div_pos (neg_pos.mpr hlogq) (Real.rpow_pos_of_pos hC₁ r)
  set K : ℝ := |Real.log C| + c₀ * (2 : ℝ) ^ γ
  have hle_K : ∀ n : ℕ, 1 ≤ n → a * (n : ℝ) ^ (r - γ) ≤ K := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : Real.exp (-c₀ * ((n : ℝ) + 1) ^ γ) ≤ C * q ^ (((n : ℝ) / C₁) ^ r) :=
      (hlow n).trans (hbound n)
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hq0 _).ne',
      Real.log_rpow hq0] at hlog
    have hpow_q : ((n : ℝ) / C₁) ^ r * Real.log q = -a * (n : ℝ) ^ r := by
      rw [Real.div_rpow hn_pos.le hC₁.le]
      simp only [a]
      ring
    rw [hpow_q] at hlog
    have hn1_le : ((n : ℝ) + 1) ^ γ ≤ (2 : ℝ) ^ γ * (n : ℝ) ^ γ := by
      rw [← Real.mul_rpow (by norm_num) hn_pos.le]
      apply Real.rpow_le_rpow (by positivity) _ hγ.le
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hstep : a * (n : ℝ) ^ r ≤ |Real.log C| + c₀ * (2 : ℝ) ^ γ * (n : ℝ) ^ γ := by
      have hC_abs : Real.log C ≤ |Real.log C| := le_abs_self _
      have hmul : c₀ * ((n : ℝ) + 1) ^ γ ≤ c₀ * (2 : ℝ) ^ γ * (n : ℝ) ^ γ := by
        calc c₀ * ((n : ℝ) + 1) ^ γ ≤ c₀ * ((2 : ℝ) ^ γ * (n : ℝ) ^ γ) :=
              mul_le_mul_of_nonneg_left hn1_le hc₀.le
          _ = c₀ * (2 : ℝ) ^ γ * (n : ℝ) ^ γ := by ring
      linarith
    have hnγ_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ γ :=
      Real.one_le_rpow (by exact_mod_cast hn) hγ.le
    have hnγ_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
    have hdiv := div_le_div_of_nonneg_right hstep hnγ_pos.le
    have hlhs : a * (n : ℝ) ^ r / (n : ℝ) ^ γ = a * (n : ℝ) ^ (r - γ) := by
      rw [mul_div_assoc, ← Real.rpow_sub hn_pos]
    have hrhs : (|Real.log C| + c₀ * (2 : ℝ) ^ γ * (n : ℝ) ^ γ) / (n : ℝ) ^ γ ≤ K := by
      rw [add_div, mul_div_cancel_right₀ _ hnγ_pos.ne']
      have h1' : |Real.log C| / (n : ℝ) ^ γ ≤ |Real.log C| :=
        div_le_self (abs_nonneg _) hnγ_ge1
      simp only [K]
      linarith
    linarith
  set B : ℝ := max 1 (K / a + 1)
  have hB : 1 ≤ B := le_max_left _ _
  set n : ℕ := max 1 (⌈B ^ (1 / (r - γ))⌉₊ + 1)
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn_gt : B ^ (1 / (r - γ)) < (n : ℝ) := by
    have h1 : B ^ (1 / (r - γ)) ≤ (⌈B ^ (1 / (r - γ))⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈B ^ (1 / (r - γ))⌉₊ : ℝ) < ((⌈B ^ (1 / (r - γ))⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 : ((⌈B ^ (1 / (r - γ))⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_max_right 1 (⌈B ^ (1 / (r - γ))⌉₊ + 1)
    linarith
  have hpow_gt : B < (n : ℝ) ^ (r - γ) := by
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hn_gt hδ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  have hcontra : K < a * (n : ℝ) ^ (r - γ) := by
    have h1 : K / a < (n : ℝ) ^ (r - γ) := by linarith [le_max_right (1 : ℝ) (K / a + 1)]
    rwa [div_lt_iff₀ ha, mul_comm] at h1
  linarith [hle_K n hn1]

/-- Worst-case approximation with Gevrey kernels achieves exponential convergence (EXP). -/
theorem isExpConv_spectralWorErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    IsExpConv (spectralWorErr α β p) := by
  classical
  have hchoose : ∀ d ≥ 1, ∃ c > 0, ∀ n : ℕ,
      spectralWorErr α β p n d ≤ Real.exp (-c * (n : ℝ) ^ (α / (d : ℝ))) :=
    fun d hd ↦ spectralWorErr_le_exp_neg_rpow hd hα hβ hp
  let c : ℕ → ℝ := fun d ↦ if hd : 1 ≤ d then (hchoose d hd).choose else 1
  have hc_pos : ∀ d ≥ 1, 0 < c d := fun d hd ↦ by
    simp only [c, hd, ↓reduceDIte]
    exact (hchoose d hd).choose_spec.1
  have hc_bound : ∀ d ≥ 1, ∀ n : ℕ,
      spectralWorErr α β p n d ≤ Real.exp (-c d * (n : ℝ) ^ (α / (d : ℝ))) := fun d hd n ↦ by
    simp only [c, hd, ↓reduceDIte]
    exact (hchoose d hd).choose_spec.2 n
  rw [isExpConv_iff]
  refine ⟨Real.exp (-1), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩,
    fun d ↦ α / (d : ℝ), fun _ ↦ 1, fun d ↦ (c d) ^ (-(d : ℝ) / α), ?_, ?_⟩
  · intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    exact ⟨div_pos hα hd_pos, zero_lt_one, Real.rpow_pos_of_pos (hc_pos d hd) _⟩
  · intro d hd n
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hcd : 0 < c d := hc_pos d hd
    have hC1 : 0 < (c d) ^ (-(d : ℝ) / α) := Real.rpow_pos_of_pos hcd _
    rw [one_mul, ← Real.exp_mul]
    have hexp_eq : -1 * ((n : ℝ) / (c d) ^ (-(d : ℝ) / α)) ^ (α / (d : ℝ)) =
        -c d * (n : ℝ) ^ (α / (d : ℝ)) := by
      rw [Real.div_rpow (Nat.cast_nonneg n) hC1.le, ← Real.rpow_mul hcd.le]
      have hmul : (-(d : ℝ) / α) * (α / (d : ℝ)) = -1 := by
        field_simp [hα.ne', hd_pos.ne']
      rw [hmul, Real.rpow_neg_one, div_inv_eq_mul]
      ring
    rw [hexp_eq]
    exact hc_bound d hd n

/-- The exact exponent of exponential convergence for worst-case Gevrey approximation is `α / d`. -/
theorem expConvExponent_spectralWorErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) {d : ℕ} (hd : 1 ≤ d) :
    expConvExponent (spectralWorErr α β p) d = α / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  obtain ⟨c, hc, hbound⟩ := spectralWorErr_le_exp_neg_rpow hd hα hβ hp
  set S : Set ℝ :=
    {r : ℝ | 0 < r ∧ ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∃ C₁ > (0 : ℝ),
      ∀ n : ℕ, spectralWorErr α β p n d ≤ C * q ^ (((n : ℝ) / C₁) ^ r)}
  have hmem : α / (d : ℝ) ∈ S := by
    refine ⟨div_pos hα hd_pos, Real.exp (-1),
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩,
      1, zero_lt_one, c ^ (-(d : ℝ) / α), Real.rpow_pos_of_pos hc _, fun n ↦ ?_⟩
    have hC1 : 0 < c ^ (-(d : ℝ) / α) := Real.rpow_pos_of_pos hc _
    rw [one_mul, ← Real.exp_mul]
    have hexp_eq : -1 * ((n : ℝ) / c ^ (-(d : ℝ) / α)) ^ (α / (d : ℝ)) =
        -c * (n : ℝ) ^ (α / (d : ℝ)) := by
      rw [Real.div_rpow (Nat.cast_nonneg n) hC1.le, ← Real.rpow_mul hc.le]
      have hmul : (-(d : ℝ) / α) * (α / (d : ℝ)) = -1 := by
        field_simp [hα.ne', hd_pos.ne']
      rw [hmul, Real.rpow_neg_one, div_inv_eq_mul]
      ring
    rw [hexp_eq]
    exact hbound n
  have hub : ∀ r ∈ S, r ≤ α / (d : ℝ) := by
    rintro r ⟨_, q, ⟨hq0, hq1⟩, C, hC, C₁, hC₁, hb⟩
    exact r_le_div_of_expConv_bound hd hα hβ hp hq0 hq1 hC hC₁ hb
  rw [expConvExponent_def]
  exact le_antisymm (csSup_le ⟨α / (d : ℝ), hmem⟩ hub) (le_csSup ⟨α / (d : ℝ), hub⟩ hmem)

/-- Worst-case approximation with Gevrey kernels does not achieve uniform exponential
convergence (UEXP). -/
theorem not_isUExpConv_spectralWorErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ¬ IsUExpConv (spectralWorErr α β p) := by
  rw [isUExpConv_iff]
  rintro ⟨q, ⟨hq0, hq1⟩, r, hr, C, C₁, hpos, hbound⟩
  set d : ℕ := ⌈α / r⌉₊ + 1
  have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hle := r_le_div_of_expConv_bound hd hα hβ hp hq0 hq1
    (hpos d hd).1 (hpos d hd).2 (hbound d hd)
  have hd_gt : α / r < (d : ℝ) := by
    have h1 : α / r ≤ (⌈α / r⌉₊ : ℝ) := Nat.le_ceil _
    simp only [d, Nat.cast_add, Nat.cast_one]
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h1 : α / (d : ℝ) < r := by
    rw [div_lt_iff₀ hd_pos]
    have h2 := (div_lt_iff₀ hr).mp hd_gt
    linarith
  linarith

/-! ### Parts (vii), (vi), (v): Exponential weak and uniform weak tractability -/

/-- Helper: when `ε⁻¹ + d ≥ 2 * max (exp (U^(1/s))) (U^(1/t))`, we have
`U ≤ (1 + log ε⁻¹)^s + d^t`. -/
private lemma exp_denom_ge_of_sum_ge {U s t ε : ℝ} {d : ℕ}
    (hU : 0 < U) (hs : 0 < s) (ht : 0 < t) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hge : 2 * max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)) ≤ ε⁻¹ + (d : ℝ)) :
    U ≤ (1 + Real.log ε⁻¹) ^ s + (d : ℝ) ^ t := by
  have hL1 : 0 ≤ 1 + Real.log ε⁻¹ := by
    linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
  have hmax : max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)) ≤ ε⁻¹ ∨
      max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)) ≤ (d : ℝ) := by
    by_contra hboth
    push Not at hboth
    linarith
  rcases hmax with h1 | h2
  · have h1' : Real.exp (U ^ (1 / s)) ≤ ε⁻¹ := (le_max_left _ _).trans h1
    have hlog : U ^ (1 / s) ≤ 1 + Real.log ε⁻¹ := by
      have := Real.log_le_log (Real.exp_pos _) h1'
      rw [Real.log_exp] at this
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hlog hs.le
    rw [← Real.rpow_mul hU.le, one_div_mul_cancel hs.ne', Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg d) t))
  · have h2' : U ^ (1 / t) ≤ (d : ℝ) := (le_max_right _ _).trans h2
    have hpow := Real.rpow_le_rpow (by positivity) h2' ht.le
    rw [← Real.rpow_mul hU.le, one_div_mul_cancel ht.ne', Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hL1 s))

/-- Worst-case approximation with Gevrey kernels is EXP-`(s, t)`-WT if and only if
`1 < t ∨ p / α < s`. -/
theorem isExpWeaklyTractableST_spectralWorErr_iff {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsExpWeaklyTractableST (infoComplexity (spectralWorErr α β p) cri) s t ↔
      1 < t ∨ p / α < s := by
  constructor
  · intro hwt
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ht1, hs1⟩
    have hαps : (α / p) * s ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hs1 (div_pos hα hp).le
      have h2 : (α / p) * (p / α) = 1 := by field_simp [hα.ne', hp.ne']
      linarith
    set A : ℝ := β * (2 : ℝ) ^ (α / p)
    set K : ℝ := (1 + A) ^ s + 1
    have hK : 0 < K := by positivity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [isExpWeaklyTractableST_iff] at hwt
    obtain ⟨M, hM⟩ := hwt (Real.log 2 / K) (div_pos hlog2 hK)
    set m : ℕ := max 1 ⌈M⌉₊
    have hm1 : 1 ≤ m := le_max_left _ _
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    set ε : ℝ := Real.exp (-β * ((m : ℝ) + 1) ^ (α / p))
    have htest := test_eps_complexity_lower hα hβ hp cri hm1 (le_refl m)
    have hgeM : M ≤ ε⁻¹ + (m : ℝ) := by
      have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
      have h2 : (⌈M⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 ⌈M⌉₊
      linarith [inv_pos.mpr htest.1]
    have hlt := hM m hm1 ε htest.1 htest.2.1 hgeM
    have hnum_ge : (m : ℝ) * Real.log 2 ≤
        Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε m : ℝ)) := by
      have h2eq : 2 * (m : ℝ) / (m : ℝ) = 2 := mul_div_cancel_right₀ 2 hm_pos.ne'
      have h := htest.2.2.2.1
      rwa [h2eq] at h
    have hL_le : 1 + Real.log ε⁻¹ ≤ (1 + A) * (m : ℝ) ^ (α / p) := by
      rw [htest.2.2.1]
      have hm1_le : ((m : ℝ) + 1) ^ (α / p) ≤ (2 : ℝ) ^ (α / p) * (m : ℝ) ^ (α / p) := by
        rw [← Real.mul_rpow (by norm_num) hm_pos.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (div_pos hα hp).le
      have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ (α / p) :=
        Real.one_le_rpow hm_ge1 (div_pos hα hp).le
      have hmul : β * ((m : ℝ) + 1) ^ (α / p) ≤ A * (m : ℝ) ^ (α / p) := by
        calc β * ((m : ℝ) + 1) ^ (α / p) ≤ β * ((2 : ℝ) ^ (α / p) * (m : ℝ) ^ (α / p)) :=
              mul_le_mul_of_nonneg_left hm1_le hβ.le
          _ = A * (m : ℝ) ^ (α / p) := by simp only [A]; ring
      linarith
    have hLs_le : (1 + Real.log ε⁻¹) ^ s ≤ (1 + A) ^ s * (m : ℝ) := by
      have hL_nn : 0 ≤ 1 + Real.log ε⁻¹ := by
        linarith [Real.log_nonneg ((one_le_inv₀ htest.1).mpr htest.2.1.le)]
      calc (1 + Real.log ε⁻¹) ^ s
          ≤ ((1 + A) * (m : ℝ) ^ (α / p)) ^ s := Real.rpow_le_rpow hL_nn hL_le hs.le
        _ = (1 + A) ^ s * ((m : ℝ) ^ (α / p)) ^ s := Real.mul_rpow (by positivity) (by positivity)
        _ = (1 + A) ^ s * (m : ℝ) ^ ((α / p) * s) := by rw [← Real.rpow_mul hm_pos.le]
        _ ≤ (1 + A) ^ s * (m : ℝ) ^ (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.rpow_le_rpow_of_exponent_le hm_ge1 hαps
        _ = (1 + A) ^ s * (m : ℝ) := by rw [Real.rpow_one]
    have hmt_le : (m : ℝ) ^ t ≤ (m : ℝ) := by
      calc (m : ℝ) ^ t ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm_ge1 ht1
        _ = (m : ℝ) := Real.rpow_one (m : ℝ)
    have hden_le : (1 + Real.log ε⁻¹) ^ s + (m : ℝ) ^ t ≤ K * (m : ℝ) := by
      simp only [K]
      linarith
    have hden_pos : 0 < (1 + Real.log ε⁻¹) ^ s + (m : ℝ) ^ t := by
      have hL_pos : 0 < 1 + Real.log ε⁻¹ := by
        linarith [Real.log_nonneg ((one_le_inv₀ htest.1).mpr htest.2.1.le)]
      exact add_pos (Real.rpow_pos_of_pos hL_pos s) (Real.rpow_pos_of_pos hm_pos t)
    have hge_ratio : Real.log 2 / K ≤
        Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε m : ℝ)) /
          ((1 + Real.log ε⁻¹) ^ s + (m : ℝ) ^ t) := by
      calc Real.log 2 / K = ((m : ℝ) * Real.log 2) / (K * (m : ℝ)) := by
            field_simp [hm_pos.ne', hK.ne']
        _ ≤ ((m : ℝ) * Real.log 2) / ((1 + Real.log ε⁻¹) ^ s + (m : ℝ) ^ t) :=
            div_le_div_of_nonneg_left (mul_nonneg hm_pos.le hlog2.le) hden_pos hden_le
        _ ≤ Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε m : ℝ)) /
              ((1 + Real.log ε⁻¹) ^ s + (m : ℝ) ^ t) :=
            div_le_div_of_nonneg_right hnum_ge hden_pos.le
    linarith
  · rintro (ht1 | hs1)
    · -- Sufficiency when `1 < t`
      obtain ⟨C, hC, hbound⟩ := exists_const_log_infoComplexity_le_d_mul_log_max hα hβ hp cri
      rw [isExpWeaklyTractableST_iff]
      intro δ hδ
      set γ : ℝ := max (1 / t) (p / (α * s))
      have hγ : 0 < γ := lt_max_of_lt_left (one_div_pos.mpr ht)
      set K₁ : ℝ := max 1 (β ^ (-(p / α)))
      have hK₁ : 1 ≤ K₁ := le_max_left _ _
      set K₂ : ℝ := C * (Real.log (2 * K₁) + γ)
      have hlog2K₁ : 0 < Real.log (2 * K₁) := Real.log_pos (by linarith)
      have hK₂ : 0 < K₂ := by positivity
      have hη : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht).mpr ht1)
      have hlim : Tendsto (fun u : ℝ ↦ K₂ * (Real.log u / u ^ (1 - 1 / t))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 - 1 / t)) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using
            tendsto_log_rpow_div_rpow_zero (k := 1) (δ := 1 - 1 / t) hη
        simpa using h0.const_mul K₂
      obtain ⟨U₀, hU₀⟩ :=
        Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
      set U : ℝ := max (Real.exp 1) U₀
      have hU_ge_e : Real.exp 1 ≤ U := le_max_left _ _
      have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 1) hU_ge_e
      refine ⟨2 * max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)), fun d hd ε hε0 hε1 hge ↦ ?_⟩
      set L : ℝ := 1 + Real.log ε⁻¹
      set u : ℝ := L ^ s + (d : ℝ) ^ t
      have hu_ge : U ≤ u := exp_denom_ge_of_sum_ge hU_pos hs ht hε0 hε1 hge
      have hu_ge1 : 1 ≤ u :=
        le_trans (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hU_ge_e) hu_ge
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
      have hlogu_ge1 : 1 ≤ Real.log u := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) (hU_ge_e.trans hu_ge)
      have hL_ge1 : 1 ≤ L := by
        linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
      have hd_le_u : (d : ℝ) ≤ u ^ (1 / t) := by
        have h1 : (d : ℝ) ^ t ≤ u := le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) s)
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) t) h1
          (one_div_pos.mpr ht).le
        rwa [← Real.rpow_mul (Nat.cast_nonneg d), mul_one_div_cancel ht.ne', Real.rpow_one] at h2
      have hL_le_u : L ≤ u ^ (1 / s) := by
        have h1 : L ^ s ≤ u := le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg d) t)
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) s) h1 (one_div_pos.mpr hs).le
        rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel hs.ne', Real.rpow_one] at h2
      set R : ℝ := (Real.log ε⁻¹ / β) ^ (p / α)
      have hR_le : R ≤ K₁ * u ^ γ := by
        have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)
        calc R ≤ (L / β) ^ (p / α) :=
              Real.rpow_le_rpow (div_nonneg hlogε_nn hβ.le)
                (div_le_div_of_nonneg_right (by linarith) hβ.le) (div_pos hp hα).le
          _ = β ^ (-(p / α)) * L ^ (p / α) := by
              rw [Real.div_rpow (by linarith) hβ.le, div_eq_mul_inv, mul_comm,
                ← Real.rpow_neg hβ.le]
          _ ≤ β ^ (-(p / α)) * (u ^ (1 / s)) ^ (p / α) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by linarith) hL_le_u (div_pos hp hα).le)
                (Real.rpow_nonneg hβ.le _)
          _ = β ^ (-(p / α)) * u ^ (p / (α * s)) := by
              rw [← Real.rpow_mul hu_pos.le]
              congr 2
              field_simp [hα.ne', hs.ne']
          _ ≤ K₁ * u ^ γ := by
              apply mul_le_mul (le_max_right _ _)
                (Real.rpow_le_rpow_of_exponent_le hu_ge1 (le_max_right _ _))
                (by positivity) (by positivity)
      have hd_le_K : (d : ℝ) ≤ K₁ * u ^ γ := by
        calc (d : ℝ) ≤ 1 * u ^ (1 / t) := by linarith
          _ ≤ K₁ * u ^ γ := by
              apply mul_le_mul hK₁ (Real.rpow_le_rpow_of_exponent_le hu_ge1 (le_max_left _ _))
                (by positivity) (by positivity)
      have hlog_max : Real.log (2 * max (d : ℝ) R) ≤ (Real.log (2 * K₁) + γ) * Real.log u := by
        have hpos_m : 0 < 2 * max (d : ℝ) R := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith [le_max_left (d : ℝ) R]
        calc Real.log (2 * max (d : ℝ) R)
            ≤ Real.log (2 * K₁ * u ^ γ) := by
              apply Real.log_le_log hpos_m
              have hmax_le : max (d : ℝ) R ≤ K₁ * u ^ γ := max_le hd_le_K hR_le
              linarith
          _ = Real.log (2 * K₁) + γ * Real.log u := by
              rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hu_pos γ).ne',
                Real.log_rpow hu_pos]
          _ ≤ (Real.log (2 * K₁) + γ) * Real.log u := by
              have h1 : Real.log (2 * K₁) ≤ Real.log (2 * K₁) * Real.log u :=
                le_mul_of_one_le_right hlog2K₁.le hlogu_ge1
              linarith
      have hnum : Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) ≤
          K₂ * (u ^ (1 / t) * Real.log u) := by
        have hb := hbound d hd ε hε0 hε1
        have hlogm_nn : 0 ≤ Real.log (2 * max (d : ℝ) R) := by
          apply Real.log_nonneg
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith [le_max_left (d : ℝ) R]
        calc Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ))
            ≤ C * (d : ℝ) * Real.log (2 * max (d : ℝ) R) := hb
          _ ≤ C * u ^ (1 / t) * ((Real.log (2 * K₁) + γ) * Real.log u) := by
              apply mul_le_mul _ hlog_max hlogm_nn (by positivity)
              exact mul_le_mul_of_nonneg_left hd_le_u hC.le
          _ = K₂ * (u ^ (1 / t) * Real.log u) := by simp only [K₂]; ring
      have hU := hU₀ u ((le_max_right (Real.exp 1) U₀).trans hu_ge)
      rw [Real.dist_eq, sub_zero] at hU
      have hdiv_eq : K₂ * (u ^ (1 / t) * Real.log u) / u =
          K₂ * (Real.log u / u ^ (1 - 1 / t)) := by
        have hmul_u : u ^ (1 / t) * u ^ (1 - 1 / t) = u := by
          rw [← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
        have hpow_pos : 0 < u ^ (1 - 1 / t) := Real.rpow_pos_of_pos hu_pos _
        rw [mul_div_assoc]
        congr 1
        rw [div_eq_div_iff hu_pos.ne' hpow_pos.ne']
        nlinarith [hmul_u]
      calc Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) / u
          ≤ K₂ * (u ^ (1 / t) * Real.log u) / u := div_le_div_of_nonneg_right hnum hu_pos.le
        _ = K₂ * (Real.log u / u ^ (1 - 1 / t)) := hdiv_eq
        _ ≤ |K₂ * (Real.log u / u ^ (1 - 1 / t))| := le_abs_self _
        _ < δ := hU
    · -- Sufficiency when `p / α < s`
      obtain ⟨C, hC, hbound⟩ := exists_const_log_infoComplexity_le_R_mul_log_d hα hβ hp cri
      rw [isExpWeaklyTractableST_iff]
      intro δ hδ
      set θ : ℝ := p / (α * s)
      have hθ1 : θ < 1 := by
        have h1 : p / α / s < 1 := (div_lt_one hs).mpr hs1
        have h2 : p / α / s = θ := by simp only [θ]; rw [div_div]
        linarith
      have hη : 0 < 1 - θ := sub_pos.mpr hθ1
      set K : ℝ := C * β ^ (-(p / α)) * (1 + 1 / t)
      have hK : 0 < K := by positivity
      have hlim : Tendsto (fun u : ℝ ↦ K * (Real.log u / u ^ (1 - θ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 - θ)) atTop (𝓝 0) := by
          simpa [Real.rpow_one] using
            tendsto_log_rpow_div_rpow_zero (k := 1) (δ := 1 - θ) hη
        simpa using h0.const_mul K
      obtain ⟨U₀, hU₀⟩ :=
        Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim δ hδ)
      set U : ℝ := max (Real.exp 1) U₀
      have hU_ge_e : Real.exp 1 ≤ U := le_max_left _ _
      have hU_pos : 0 < U := lt_of_lt_of_le (Real.exp_pos 1) hU_ge_e
      refine ⟨2 * max (Real.exp (U ^ (1 / s))) (U ^ (1 / t)), fun d hd ε hε0 hε1 hge ↦ ?_⟩
      set L : ℝ := 1 + Real.log ε⁻¹
      set u : ℝ := L ^ s + (d : ℝ) ^ t
      have hu_ge : U ≤ u := exp_denom_ge_of_sum_ge hU_pos hs ht hε0 hε1 hge
      have hu_pos : 0 < u := lt_of_lt_of_le hU_pos hu_ge
      have hlogu_ge1 : 1 ≤ Real.log u := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) (hU_ge_e.trans hu_ge)
      have hL_ge1 : 1 ≤ L := by
        linarith [Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)]
      have hL_le_u : L ≤ u ^ (1 / s) := by
        have h1 : L ^ s ≤ u := le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg d) t)
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) s) h1 (one_div_pos.mpr hs).le
        rwa [← Real.rpow_mul (by linarith), mul_one_div_cancel hs.ne', Real.rpow_one] at h2
      have hlogd : Real.log (d : ℝ) ≤ Real.log u / t := by
        rw [le_div_iff₀ ht, mul_comm, ← Real.log_rpow (by positivity : (0 : ℝ) < d)]
        exact Real.log_le_log (Real.rpow_pos_of_pos (by positivity) t)
          (le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) s))
      have hlog2d : Real.log (2 * (d : ℝ)) ≤ (1 + 1 / t) * Real.log u := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        have h1 : Real.log 2 ≤ 1 * Real.log u := by linarith [log_two_le_one]
        have h2 : Real.log (d : ℝ) ≤ (1 / t) * Real.log u := by
          rw [one_div_mul_eq_div]
          exact hlogd
        linarith
      have hR_le : (Real.log ε⁻¹ / β) ^ (p / α) ≤ β ^ (-(p / α)) * u ^ θ := by
        have hlogε_nn : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε0).mpr hε1.le)
        calc (Real.log ε⁻¹ / β) ^ (p / α)
            ≤ (L / β) ^ (p / α) :=
              Real.rpow_le_rpow (div_nonneg hlogε_nn hβ.le)
                (div_le_div_of_nonneg_right (by linarith) hβ.le) (div_pos hp hα).le
          _ = β ^ (-(p / α)) * L ^ (p / α) := by
              rw [Real.div_rpow (by linarith) hβ.le, div_eq_mul_inv, mul_comm,
                ← Real.rpow_neg hβ.le]
          _ ≤ β ^ (-(p / α)) * (u ^ (1 / s)) ^ (p / α) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by linarith) hL_le_u (div_pos hp hα).le)
                (Real.rpow_nonneg hβ.le _)
          _ = β ^ (-(p / α)) * u ^ θ := by
              rw [← Real.rpow_mul hu_pos.le]
              congr 2
              simp only [θ]
              field_simp [hα.ne', hs.ne']
      have hnum : Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) ≤
          K * (u ^ θ * Real.log u) := by
        have hb := hbound d hd ε hε0 hε1
        have hlog2d_nn : 0 ≤ Real.log (2 * (d : ℝ)) := by
          apply Real.log_nonneg
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        calc Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ))
            ≤ C * (Real.log ε⁻¹ / β) ^ (p / α) * Real.log (2 * (d : ℝ)) := hb
          _ ≤ C * (β ^ (-(p / α)) * u ^ θ) * ((1 + 1 / t) * Real.log u) := by
              apply mul_le_mul _ hlog2d hlog2d_nn (by positivity)
              exact mul_le_mul_of_nonneg_left hR_le hC.le
          _ = K * (u ^ θ * Real.log u) := by simp only [K]; ring
      have hU := hU₀ u ((le_max_right (Real.exp 1) U₀).trans hu_ge)
      rw [Real.dist_eq, sub_zero] at hU
      have hdiv_eq : K * (u ^ θ * Real.log u) / u = K * (Real.log u / u ^ (1 - θ)) := by
        have hmul_u : u ^ θ * u ^ (1 - θ) = u := by
          rw [← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
        have hpow_pos : 0 < u ^ (1 - θ) := Real.rpow_pos_of_pos hu_pos _
        rw [mul_div_assoc]
        congr 1
        rw [div_eq_div_iff hu_pos.ne' hpow_pos.ne']
        nlinarith [hmul_u]
      calc Real.log (max 1 (infoComplexity (spectralWorErr α β p) cri ε d : ℝ)) / u
          ≤ K * (u ^ θ * Real.log u) / u := div_le_div_of_nonneg_right hnum hu_pos.le
        _ = K * (Real.log u / u ^ (1 - θ)) := hdiv_eq
        _ ≤ |K * (Real.log u / u ^ (1 - θ))| := le_abs_self _
        _ < δ := hU

/-- Worst-case approximation with Gevrey kernels is EXP-WT if and only if `p < α`. -/
theorem isExpWT_spectralWorErr_iff {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    IsExpWT (infoComplexity (spectralWorErr α β p) cri) ↔ p < α := by
  rw [isExpWT_iff, isExpWeaklyTractableST_spectralWorErr_iff hα hβ hp cri zero_lt_one zero_lt_one]
  simp [div_lt_one hα]

/-- Worst-case approximation with Gevrey kernels is not EXP-UWT for any `α, β, p > 0`. -/
theorem not_isExpUWT_spectralWorErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsExpUWT (infoComplexity (spectralWorErr α β p) cri) := by
  intro huwt
  rw [isExpUWT_iff] at huwt
  have hst := huwt (p / α) (div_pos hp hα) 1 zero_lt_one
  rw [isExpWeaklyTractableST_spectralWorErr_iff hα hβ hp cri (div_pos hp hα) zero_lt_one] at hst
  rcases hst with h1 | h2
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2

end Papers.arxiv_2412_14791
