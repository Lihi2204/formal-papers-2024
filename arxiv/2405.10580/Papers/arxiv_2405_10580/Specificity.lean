module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10580.SingleTrial

/-!
# Specificity and Multi-Ligand Sensitivity of the Constant-Rate KPR Model

This module formalizes the single-ligand specificity theory (critical unbinding time and
large-`N` response-probability transition profiles) and the multi-ligand sensitivity analysis
for the constant-rate stochastic Hopfield-Ninio kinetic proofreading (KPR) model from Franco and
Velázquez (`arXiv:2405.10580`, DOI `10.1137/24m1664861`):

1. Critical unbinding time `τ_c(M, N)` solving `M * p(τ_c) = 1`, its uniqueness, monotonicity
   in `M`, upper bound `N / log M`, and large-`N` asymptotics for constant `M > 1` as well as
   sub-exponential, exponential, and super-exponential trial counts `M_N → ∞`.
2. Sharp response-probability transition limits for constant `M > 1` and for `M_N → ∞`,
   including the universal Gumbel profile `1 - exp (-exp ξ)` and its transition-width scalings.
3. Multi-ligand critical unbinding time `τ_c(M, L, N)` solving `L * M * p(τ_c(L)) = 1` and its
   large-`N` asymptotics across constant, sub-exponential, exponential, and super-exponential
   regimes of `M_N` and `L_N`, together with counterexamples and corrected statements for the
   super-exponential multi-ligand proposition.

## Main declarations

* `Papers.arxiv_2405_10580.criticalTime`: critical unbinding time `((M : ℝ) ^ ((N : ℝ)⁻¹) - 1)⁻¹`,
  with `criticalTime_pos`, `mul_singleTrialProb_criticalTime_eq_one`, `criticalTime_unique`,
  `criticalTime_le_div_log`, `strictAntiOn_criticalTime`, and `antitoneOn_criticalTime`.
* `Papers.arxiv_2405_10580.tendsto_criticalTime_const_trials`,
  `Papers.arxiv_2405_10580.tendsto_multiTrialProb_const_trials`: large-`N` critical time and
  response-probability limits for constant `M > 1`.
* `Papers.arxiv_2405_10580.tendsto_criticalTime_subexp`,
  `Papers.arxiv_2405_10580.tendsto_criticalTime_exp`,
  `Papers.arxiv_2405_10580.tendsto_criticalTime_superexp`: large-`N` critical-time asymptotics
  when `M_N → ∞`.
* `Papers.arxiv_2405_10580.tendsto_multiTrialProb_critical_perturbed`,
  `Papers.arxiv_2405_10580.tendsto_multiTrialProb_critical`,
  `Papers.arxiv_2405_10580.tendsto_multiTrialProb_critical_subexp`,
  `Papers.arxiv_2405_10580.tendsto_multiTrialProb_critical_superexp`: universal transition
  profile `1 - exp (-exp ξ)` and its sub-exponential and super-exponential thickness corollaries.
* `Papers.arxiv_2405_10580.multiLigandCriticalTime`: multi-ligand critical unbinding time
  `criticalTime (M * L) N`, with `mul_mul_singleTrialProb_multiLigandCriticalTime_eq_one`.
* `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_const`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_const_trials_subexp_ligands`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_subexp_log_ratio_zero`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_subexp_log_ratio_pos`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_subexp_log_ratio_atTop`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_exp`: multi-ligand critical-time
  limits.
* `Papers.arxiv_2405_10580.prop_sensitivity_superexp_literal_counterexamples`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_superexp_prod`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_superexp_mul_ligands_rpow_zero`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_superexp_case2_zero`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_superexp_zero`,
  `Papers.arxiv_2405_10580.tendsto_multiLigandCriticalTime_superexp_of_log_ligands_div_zero`:
  counterexamples to the literal super-exponential multi-ligand asymptotics and the sharp
  repaired statements.

## Source correspondence

Compiled source: `arXiv:2405.10580` (`main.tex`):
* `\label{def:critimal time}`: `criticalTime`, `mul_singleTrialProb_criticalTime_eq_one`,
  `criticalTime_unique`, `antitoneOn_criticalTime`.
* `\label{lem:asympt tau_c M order 1}`: `tendsto_criticalTime_const_trials`.
* `\label{prop: M approx1}`: `tendsto_multiTrialProb_const_trials`.
* `\label{lem:asympt tau_c M less than expo}`: `tendsto_criticalTime_subexp`,
  `tendsto_criticalTime_exp`, `tendsto_criticalTime_superexp`.
* `\label{thm: M >>1}`: `tendsto_multiTrialProb_critical`.
* `\label{cor:different thicknesses}`: `tendsto_multiTrialProb_critical_subexp`,
  `tendsto_multiTrialProb_critical_superexp`.
* `\label{def:critimal time L>1}`: `multiLigandCriticalTime`,
  `mul_mul_singleTrialProb_multiLigandCriticalTime_eq_one`, `multiLigandCriticalTime_unique`.
* `\label{lem:asympt tau_c LM order 1}`: `tendsto_multiLigandCriticalTime_const`.
* `\label{lem M order 1 and log(L) ll N}`:
  `tendsto_multiLigandCriticalTime_const_trials_subexp_ligands`.
* `\label{lem:asympt tau_c LM less than expo}`:
  `tendsto_multiLigandCriticalTime_subexp_log_ratio_zero`,
  `tendsto_multiLigandCriticalTime_subexp_log_ratio_pos`,
  `tendsto_multiLigandCriticalTime_subexp_log_ratio_atTop`.
* `\label{lem:asympt tau_c LM expo}`: `tendsto_multiLigandCriticalTime_exp`.
* `\label{lem:asympt tau_c LM more than expo}`:
  `prop_sensitivity_superexp_literal_counterexamples`,
  `tendsto_multiLigandCriticalTime_superexp_prod`,
  `tendsto_multiLigandCriticalTime_superexp_mul_ligands_rpow_zero`,
  `tendsto_multiLigandCriticalTime_superexp_case2_zero`,
  `tendsto_multiLigandCriticalTime_superexp_zero`,
  `tendsto_multiLigandCriticalTime_superexp_of_log_ligands_div_zero`.

## Formalization Notes

* In `\label{lem:asympt tau_c LM more than expo}`, the source asserts that when
  `log (M_N) / N → ∞`, the three regimes `log (M_N) / log (L_N) → 0`, `→ d > 0`, and `→ ∞`
  yield `τ_c(L_N) * L_N^(1/N) → 1`, `(d + 1) * L_N^(1/N) * τ_c(L_N) → 1`, and
  `M_N^(1/N) * τ_c(L_N) → 1`, respectively. In fact, `τ_c(L_N) ~ (L_N * M_N)^(-1/N)`, so the
  first two expressions tend to `0` (as `M_N^(-1/N) → 0`), while the third tends to `1` only
  under the additional hypothesis `log (L_N) / N → 0` (for `M_N = ⌈exp (N^2)⌉` and
  `L_N = ⌈exp N⌉`, `log (M_N) / log (L_N) → ∞` yet `M_N^(1/N) * τ_c(L_N) → exp (-1) ≠ 1`).
  See `prop_sensitivity_superexp_literal_counterexamples`,
  `tendsto_multiLigandCriticalTime_superexp_prod`,
  `tendsto_multiLigandCriticalTime_superexp_mul_ligands_rpow_zero`,
  `tendsto_multiLigandCriticalTime_superexp_case2_zero`, and
  `tendsto_multiLigandCriticalTime_superexp_of_log_ligands_div_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter Real Set
open scoped Topology

/-! ### Private analytic helpers -/

private lemma tendsto_one_add_pow_exp {a : ℝ} {u : ℕ → ℝ} {v : ℕ → ℕ}
    (hv : Tendsto (fun n ↦ (v n : ℝ)) atTop atTop)
    (hu : Tendsto (fun n ↦ (v n : ℝ) * u n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (1 + u n) ^ (v n)) atTop (𝓝 (Real.exp a)) := by
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hprod := (tendsto_inv_atTop_zero.comp hv).mul hu
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hv.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply, Pi.mul_apply]
    field_simp [hn.ne']
  have hlog : Tendsto (fun n ↦ (v n : ℝ) * Real.log (1 + u n)) atTop (𝓝 a) := by
    have hdlog : HasDerivAt (fun x ↦ Real.log (1 + x)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hslope : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
      refine hdlog.tendsto_slope_zero.congr fun x ↦ ?_
      simp only [zero_add, add_zero, Real.log_one, sub_zero, smul_eq_mul]
      ring
    have hratio : Tendsto (fun n ↦ if u n = 0 then (1 : ℝ) else Real.log (1 + u n) / u n)
        atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds] at hslope ⊢
      intro ε hε
      rcases Metric.mem_nhdsWithin_iff.mp (hslope ε hε) with ⟨δ, hδ, hsub⟩
      filter_upwards [(Metric.tendsto_nhds.mp hu0) δ hδ] with n hn
      by_cases h0 : u n = 0
      · simp [h0, hε]
      · simp only [h0, ↓reduceIte]
        exact hsub ⟨hn, h0⟩
    have hmul := hu.mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards with n
    by_cases h0 : u n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; field_simp [h0]
  have hexp : Tendsto (fun n ↦ Real.exp ((v n : ℝ) * Real.log (1 + u n)))
      atTop (𝓝 (Real.exp a)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [hu0.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn
  have hpos : 0 < 1 + u n := by linarith
  rw [← Real.log_pow, Real.exp_log (pow_pos hpos _)]

private lemma tendsto_inv_exp_sub_one_mul_self :
    Tendsto (fun u : ℝ ↦ (Real.exp u - 1)⁻¹ * u) (𝓝[≠] 0) (𝓝 1) := by
  have hslope : Tendsto (fun u : ℝ ↦ (Real.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    rw [Real.exp_zero] at h
    refine h.congr fun u ↦ ?_
    simp only [zero_add, smul_eq_mul]
    ring
  have hinv := hslope.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr fun u ↦ ?_
  rw [inv_div, div_eq_inv_mul]

private lemma log_ceil_exp_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ≤ Real.log (Nat.ceil (Real.exp x) : ℝ) ∧
      Real.log (Nat.ceil (Real.exp x) : ℝ) ≤ x + Real.log 2 := by
  have hexp_ge : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hle : Real.exp x ≤ (Nat.ceil (Real.exp x) : ℝ) := Nat.le_ceil _
  have hlt : (Nat.ceil (Real.exp x) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one hexp_pos.le
  have hpos : 0 < (Nat.ceil (Real.exp x) : ℝ) := lt_of_lt_of_le hexp_pos hle
  have hupper : (Nat.ceil (Real.exp x) : ℝ) ≤ 2 * Real.exp x := by linarith
  refine ⟨?_, ?_⟩
  · simpa [Real.log_exp] using Real.log_le_log hexp_pos hle
  · have hlog := Real.log_le_log hpos hupper
    rw [Real.log_mul two_ne_zero hexp_pos.ne', Real.log_exp] at hlog
    linarith

/-! ### Section 1: Critical unbinding time and single-ligand specificity -/

/-- Critical unbinding time `τ_c(M, N) = (M ^ (1 / N) - 1)⁻¹` solving `M * p(τ_c) = 1` for
`M > 1` and `N ≥ 1`. -/
noncomputable def criticalTime (M N : ℕ) : ℝ :=
  ((M : ℝ) ^ ((N : ℝ)⁻¹) - 1)⁻¹

theorem criticalTime_def (M N : ℕ) :
    criticalTime M N = ((M : ℝ) ^ ((N : ℝ)⁻¹) - 1)⁻¹ := rfl

@[simp, grind =]
theorem criticalTime_zero_steps (M : ℕ) : criticalTime M 0 = 0 := by
  simp [criticalTime_def]

@[simp, grind =]
theorem criticalTime_one_trial (N : ℕ) : criticalTime 1 N = 0 := by
  simp [criticalTime_def]

/-- Exponential representation `τ_c(M, N) = (exp (log M / N) - 1)⁻¹` for `M ≥ 1`. -/
theorem criticalTime_eq_exp_inv {M N : ℕ} (hM : 1 ≤ M) :
    criticalTime M N = (Real.exp (Real.log M / N) - 1)⁻¹ := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [criticalTime_def, Real.rpow_def_of_pos hMpos, div_eq_mul_inv]

/-- Positivity of `criticalTime M N` for `M > 1` and `N ≥ 1`. -/
theorem criticalTime_pos {M N : ℕ} (hM : 1 < M) (hN : 1 ≤ N) : 0 < criticalTime M N := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hNinv : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hpow : (1 : ℝ) < (M : ℝ) ^ ((N : ℝ)⁻¹) := Real.one_lt_rpow hM' hNinv
  rw [criticalTime_def]
  exact inv_pos.mpr (sub_pos.mpr hpow)

/-- Defining equation `M * singleTrialProb (criticalTime M N) N = 1` for `M > 1` and `N ≥ 1`. -/
theorem mul_singleTrialProb_criticalTime_eq_one {M N : ℕ} (hM : 1 < M) (hN : 1 ≤ N) :
    (M : ℝ) * singleTrialProb (criticalTime M N) N = 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha : (1 : ℝ) < (M : ℝ) ^ ((N : ℝ)⁻¹) := Real.one_lt_rpow hM' (inv_pos.mpr hNpos)
  have ha1 : (M : ℝ) ^ ((N : ℝ)⁻¹) - 1 ≠ 0 := by linarith
  have ha0 : (M : ℝ) ^ ((N : ℝ)⁻¹) ≠ 0 := by linarith
  have hfrac : criticalTime M N / (1 + criticalTime M N) = ((M : ℝ) ^ ((N : ℝ)⁻¹))⁻¹ := by
    rw [criticalTime_def]
    have hden : 1 + ((M : ℝ) ^ ((N : ℝ)⁻¹) - 1)⁻¹ ≠ 0 := by
      have : 0 < ((M : ℝ) ^ ((N : ℝ)⁻¹) - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr ha)
      linarith
    field_simp [ha1, ha0, hden]; ring
  have hpow : ((M : ℝ) ^ ((N : ℝ)⁻¹)) ^ N = (M : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le, inv_mul_cancel₀ hNpos.ne', Real.rpow_one]
  rw [singleTrialProb_def, hfrac, inv_pow, hpow, mul_inv_cancel₀ hMpos.ne']

/-- Uniqueness of the nonnegative solution `τ` to `M * singleTrialProb τ N = 1` for `M > 1` and
`N ≥ 1`. -/
theorem criticalTime_unique {M N : ℕ} (hM : 1 < M) (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : (M : ℝ) * singleTrialProb τ N = 1) : τ = criticalTime M N := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcrit := mul_singleTrialProb_criticalTime_eq_one hM hN
  have heq : singleTrialProb τ N = singleTrialProb (criticalTime M N) N :=
    mul_left_cancel₀ hM0 (h.trans hcrit.symm)
  exact (strictMonoOn_singleTrialProb hN).injOn hτ (criticalTime_pos hM hN).le heq

/-- Upper bound `criticalTime M N ≤ N / log M` for `M > 1` and `N ≥ 1`. -/
theorem criticalTime_le_div_log {M N : ℕ} (hM : 1 < M) (hN : 1 ≤ N) :
    criticalTime M N ≤ (N : ℝ) / Real.log M := by
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hlog : 0 < Real.log M := Real.log_pos hM'
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiv_pos : 0 < Real.log M / N := div_pos hlog hNpos
  have hexp : Real.log M / N ≤ Real.exp (Real.log M / N) - 1 := by
    linarith [Real.add_one_le_exp (Real.log M / N)]
  rw [criticalTime_eq_exp_inv (by omega)]
  have hinv := inv_anti₀ hdiv_pos hexp
  rwa [inv_div] at hinv

/-- Strict antitonicity of `M ↦ criticalTime M N` on `{M : ℕ | 1 < M}` for `N ≥ 1`. -/
theorem strictAntiOn_criticalTime {N : ℕ} (hN : 1 ≤ N) :
    StrictAntiOn (fun M : ℕ ↦ criticalTime M N) (Set.Ioi 1) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  have hM₁' : (1 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hlt' : (M₁ : ℝ) < M₂ := by exact_mod_cast hlt
  have hNinv : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have h1 : (1 : ℝ) < (M₁ : ℝ) ^ ((N : ℝ)⁻¹) := Real.one_lt_rpow hM₁' hNinv
  have hpow : (M₁ : ℝ) ^ ((N : ℝ)⁻¹) < (M₂ : ℝ) ^ ((N : ℝ)⁻¹) :=
    Real.rpow_lt_rpow (by linarith) hlt' hNinv
  dsimp only
  rw [criticalTime_def, criticalTime_def]
  exact inv_strictAnti₀ (sub_pos.mpr h1) (sub_lt_sub_right hpow 1)

/-- Antitonicity of `M ↦ criticalTime M N` on `{M : ℕ | 1 < M}` for `N ≥ 1`. -/
theorem antitoneOn_criticalTime {N : ℕ} (hN : 1 ≤ N) :
    AntitoneOn (fun M : ℕ ↦ criticalTime M N) (Set.Ioi 1) :=
  (strictAntiOn_criticalTime hN).antitoneOn

private lemma tendsto_criticalTime_mul_log_div_of_tendsto_zero {K : ℕ → ℕ}
    (hK : ∀ᶠ N : ℕ in atTop, 1 < K N)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (K N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ criticalTime (K N) N * Real.log (K N : ℝ) / N) atTop (𝓝 1) := by
  have hne : ∀ᶠ N : ℕ in atTop, Real.log (K N : ℝ) / N ≠ 0 := by
    filter_upwards [hK, eventually_gt_atTop 0] with N hKN hN
    have hK' : (1 : ℝ) < K N := by exact_mod_cast hKN
    exact (div_pos (Real.log_pos hK') (Nat.cast_pos.mpr hN)).ne'
  have hcomp : Tendsto (fun N : ℕ ↦ (Real.exp (Real.log (K N : ℝ) / N) - 1)⁻¹ *
      (Real.log (K N : ℝ) / N)) atTop (𝓝 1) :=
    tendsto_inv_exp_sub_one_mul_self.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hlog hne)
  refine hcomp.congr' ?_
  filter_upwards [hK] with N hKN
  rw [criticalTime_eq_exp_inv (by omega), mul_div_assoc]

private lemma tendsto_criticalTime_of_log_div_tendsto {K : ℕ → ℕ} {b : ℝ} (hb : 0 < b)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (K N : ℝ) / N) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ ↦ criticalTime (K N) N) atTop (𝓝 (Real.exp b - 1)⁻¹) := by
  have hsub : Real.exp b - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hb).ne'
  have hlim : Tendsto (fun N : ℕ ↦ (Real.exp (Real.log (K N : ℝ) / N) - 1)⁻¹) atTop
      (𝓝 (Real.exp b - 1)⁻¹) :=
    ((Real.continuous_exp.continuousAt.tendsto.comp hlog).sub_const 1).inv₀ hsub
  refine hlim.congr' ?_
  filter_upwards [hK] with N hKN
  exact (criticalTime_eq_exp_inv hKN).symm

private lemma tendsto_criticalTime_mul_rpow_of_log_div_atTop {K : ℕ → ℕ}
    (hK : ∀ᶠ N : ℕ in atTop, 1 < K N)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (K N : ℝ) / N) atTop atTop) :
    Tendsto (fun N : ℕ ↦ criticalTime (K N) N * (K N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (Real.log (K N : ℝ) / N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlog
  have hinv : Tendsto (fun N : ℕ ↦ (1 - (Real.exp (Real.log (K N : ℝ) / N))⁻¹)⁻¹)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun N : ℕ ↦ 1 - (Real.exp (Real.log (K N : ℝ) / N))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hexp)
    simpa using h1.inv₀ one_ne_zero
  refine hinv.congr' ?_
  filter_upwards [hK, eventually_gt_atTop 0] with N hKN hN
  have hKpos : (0 : ℝ) < K N := Nat.cast_pos.mpr (by omega)
  have hK' : (1 : ℝ) < K N := by exact_mod_cast hKN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrpow : (K N : ℝ) ^ ((N : ℝ)⁻¹) = Real.exp (Real.log (K N : ℝ) / N) := by
    rw [Real.rpow_def_of_pos hKpos, div_eq_mul_inv]
  have hgt : 1 < Real.exp (Real.log (K N : ℝ) / N) :=
    Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos hK') hNpos)
  have he : Real.exp (Real.log (K N : ℝ) / N) ≠ 0 := Real.exp_ne_zero _
  have he1 : Real.exp (Real.log (K N : ℝ) / N) - 1 ≠ 0 := by linarith
  have hden : 1 - (Real.exp (Real.log (K N : ℝ) / N))⁻¹ ≠ 0 := by
    have : (Real.exp (Real.log (K N : ℝ) / N))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    linarith
  rw [criticalTime_eq_exp_inv (by omega), hrpow]
  field_simp [he, he1, hden]

/-- Large-`N` critical unbinding time asymptotics for constant trial count `M > 1`:
`criticalTime M N * log M / N → 1`. -/
theorem tendsto_criticalTime_const_trials {M : ℕ} (hM : 1 < M) :
    Tendsto (fun N : ℕ ↦ criticalTime M N * Real.log M / N) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (M : ℝ) / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log (M : ℝ))
  exact tendsto_criticalTime_mul_log_div_of_tendsto_zero (Eventually.of_forall fun _ ↦ hM) hlog

/-- Large-`N` response probability limit for constant trial count `M > 1` and rescaling `ξ > 0`:
`multiTrialProb (ξ * criticalTime M N) N M → 1 - (1 - exp (-log M / ξ)) ^ M`. -/
theorem tendsto_multiTrialProb_const_trials {M : ℕ} (hM : 1 < M) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun N : ℕ ↦ multiTrialProb (ξ * criticalTime M N) N M) atTop
      (𝓝 (1 - (1 - Real.exp (-(Real.log M / ξ))) ^ M)) := by
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hnu : Tendsto (fun N : ℕ ↦ (N : ℝ) * (ξ * criticalTime M N)⁻¹) atTop
      (𝓝 (Real.log M / ξ)) := by
    have hinv := (tendsto_criticalTime_const_trials hM).inv₀ one_ne_zero
    rw [inv_one] at hinv
    have hmul := hinv.const_mul (Real.log M / ξ)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hτ : criticalTime M N ≠ 0 := (criticalTime_pos hM hN).ne'
    field_simp [hN', hτ, hξ.ne', hlogM.ne']
  have hpow : Tendsto (fun N : ℕ ↦ (1 + (ξ * criticalTime M N)⁻¹) ^ N) atTop
      (𝓝 (Real.exp (Real.log M / ξ))) :=
    tendsto_one_add_pow_exp tendsto_natCast_atTop_atTop hnu
  have hsingle : Tendsto (fun N : ℕ ↦ singleTrialProb (ξ * criticalTime M N) N) atTop
      (𝓝 (Real.exp (-(Real.log M / ξ)))) := by
    have hinv := hpow.inv₀ (Real.exp_ne_zero _)
    rw [← Real.exp_neg] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hτc : 0 < criticalTime M N := criticalTime_pos hM hN
    have h1 : 1 + ξ * criticalTime M N ≠ 0 := by positivity
    have hbase : (1 + (ξ * criticalTime M N)⁻¹)⁻¹ =
        (ξ * criticalTime M N) / (1 + ξ * criticalTime M N) := by
      rw [inv_eq_iff_eq_inv, inv_div]
      field_simp [hξ.ne', hτc.ne', h1]
      ring
    rw [singleTrialProb_def, ← inv_pow, hbase]
  have hmulti := ((tendsto_const_nhds (x := (1 : ℝ))).sub hsingle).pow M |>.const_sub 1
  refine hmulti.congr fun N ↦ ?_
  rw [multiTrialProb_def]

/-- Critical-time asymptotics when `M_N → ∞` sub-exponentially (`log (M_N) / N → 0`):
`criticalTime (M_N) N * log (M_N) / N → 1`. -/
theorem tendsto_criticalTime_subexp {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ criticalTime (M N) N * Real.log (M N : ℝ) / N) atTop (𝓝 1) := by
  have hK : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN
    exact_mod_cast hMN
  exact tendsto_criticalTime_mul_log_div_of_tendsto_zero hK hlog

/-- Critical-time asymptotics when `M_N → ∞` exponentially (`log (M_N) / N → b > 0`):
`criticalTime (M_N) N → (exp b - 1)⁻¹`. -/
theorem tendsto_criticalTime_exp {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ ↦ criticalTime (M N) N) atTop (𝓝 (Real.exp b - 1)⁻¹) := by
  have hK : ∀ᶠ N : ℕ in atTop, 1 ≤ M N := by
    filter_upwards [hM.eventually_ge_atTop 1] with N hMN
    exact_mod_cast hMN
  exact tendsto_criticalTime_of_log_div_tendsto hb hK hlog

/-- Critical-time asymptotics when `M_N → ∞` super-exponentially (`log (M_N) / N → ∞`):
`criticalTime (M_N) N * M_N ^ (1 / N) → 1`. -/
theorem tendsto_criticalTime_superexp {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop) :
    Tendsto (fun N : ℕ ↦ criticalTime (M N) N * (M N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hK : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN
    exact_mod_cast hMN
  exact tendsto_criticalTime_mul_rpow_of_log_div_atTop hK hlog

/-- Perturbed critical-neighborhood response-probability limit when `M_N → ∞` and `ξ_N → ξ`:
`multiTrialProb (τ_c + τ_c * ξ_N * (1 + τ_c) / N) N M_N → 1 - exp (-exp ξ)`. -/
theorem tendsto_multiTrialProb_critical_perturbed {M : ℕ → ℕ} {ξSeq : ℕ → ℝ} {ξ : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hξ : Tendsto ξSeq atTop (𝓝 ξ)) :
    Tendsto (fun N : ℕ ↦
      multiTrialProb
        (criticalTime (M N) N +
          criticalTime (M N) N * ξSeq N * (1 + criticalTime (M N) N) / N)
        N (M N))
      atTop (𝓝 (1 - Real.exp (-Real.exp ξ))) := by
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN
    exact_mod_cast hMN
  have hτ_div : Tendsto (fun N : ℕ ↦ criticalTime (M N) N / N) atTop (𝓝 0) := by
    have hlog_inv : Tendsto (fun N : ℕ ↦ (Real.log (M N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hM)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_inv ?_ ?_
    · filter_upwards [hMgt, eventually_gt_atTop 0] with N hMN hN
      exact div_nonneg (criticalTime_pos hMN hN).le (Nat.cast_nonneg N)
    · filter_upwards [hMgt, eventually_gt_atTop 0] with N hMN hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hle := criticalTime_le_div_log hMN hN
      have hdiv := div_le_div_of_nonneg_right hle hNpos.le
      rwa [div_right_comm, div_self hNpos.ne', one_div] at hdiv
  have hden : Tendsto (fun N : ℕ ↦ 1 + criticalTime (M N) N / N * ξSeq N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hτ_div.mul hξ)
  let u : ℕ → ℝ := fun N ↦ (ξSeq N / N) / (1 + criticalTime (M N) N / N * ξSeq N)
  have hNu : Tendsto (fun N : ℕ ↦ (N : ℝ) * u N) atTop (𝓝 ξ) := by
    have hdiv : Tendsto (fun N : ℕ ↦ ξSeq N / (1 + criticalTime (M N) N / N * ξSeq N))
        atTop (𝓝 ξ) := by
      have h := hξ.div hden one_ne_zero
      rwa [div_one] at h
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    dsimp only [u]
    field_simp [hN']
  have hpow : Tendsto (fun N : ℕ ↦ (1 + u N) ^ N) atTop (𝓝 (Real.exp ξ)) :=
    tendsto_one_add_pow_exp tendsto_natCast_atTop_atTop hNu
  have hMp : Tendsto (fun N : ℕ ↦ (M N : ℝ) *
      singleTrialProb
        (criticalTime (M N) N +
          criticalTime (M N) N * ξSeq N * (1 + criticalTime (M N) N) / N) N)
      atTop (𝓝 (Real.exp ξ)) := by
    refine hpow.congr' ?_
    filter_upwards [hMgt, eventually_gt_atTop 0,
      hden.eventually (Ioi_mem_nhds zero_lt_one)] with N hMN hN hden_pos
    set τc := criticalTime (M N) N
    set τ := τc + τc * ξSeq N * (1 + τc) / N
    have hτc_pos : 0 < τc := criticalTime_pos hMN hN
    have h1τc : 0 < 1 + τc := by linarith
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h1τ_eq : 1 + τ = (1 + τc) * (1 + τc / N * ξSeq N) := by
      dsimp only [τ]; field_simp [hN']; ring
    have hbase : ((1 + τc) / τc) * (τ / (1 + τ)) = 1 + u N := by
      have hu_eq : u N = (ξSeq N / N) / (1 + τc / N * ξSeq N) := rfl
      have hNτ : (N : ℝ) + τc * ξSeq N ≠ 0 := by
        have hmul : 0 < (N : ℝ) * (1 + τc / N * ξSeq N) :=
          mul_pos (Nat.cast_pos.mpr hN) hden_pos
        have heq : (N : ℝ) * (1 + τc / N * ξSeq N) = (N : ℝ) + τc * ξSeq N := by
          field_simp [hN']
        linarith
      rw [h1τ_eq, hu_eq]
      dsimp only [τ]
      field_simp [hτc_pos.ne', h1τc.ne', hden_pos.ne', hN', hNτ]
      ring
    have hcrit := mul_singleTrialProb_criticalTime_eq_one hMN hN
    have hM_eq : (M N : ℝ) = (singleTrialProb τc N)⁻¹ := eq_inv_of_mul_eq_one_left hcrit
    rw [hM_eq, singleTrialProb_def, singleTrialProb_def, ← inv_pow, ← mul_pow, inv_div, hbase]
  have hneg : Tendsto (fun N : ℕ ↦ (M N : ℝ) *
      (-singleTrialProb
        (criticalTime (M N) N +
          criticalTime (M N) N * ξSeq N * (1 + criticalTime (M N) N) / N) N))
      atTop (𝓝 (-Real.exp ξ)) := by
    simpa [mul_neg] using hMp.neg
  have hfail := tendsto_one_add_pow_exp hM hneg
  have hresp := hfail.const_sub 1
  refine hresp.congr fun N ↦ ?_
  rw [multiTrialProb_def, ← sub_eq_add_neg]

/-- Universal Gumbel transition limit when `M_N → ∞`: for every `ξ ∈ ℝ`,
`multiTrialProb (τ_c + τ_c * ξ * (1 + τ_c) / N) N M_N → 1 - exp (-exp ξ)`. -/
theorem tendsto_multiTrialProb_critical {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦
      multiTrialProb
        (criticalTime (M N) N +
          criticalTime (M N) N * ξ * (1 + criticalTime (M N) N) / N)
        N (M N))
      atTop (𝓝 (1 - Real.exp (-Real.exp ξ))) :=
  tendsto_multiTrialProb_critical_perturbed hM tendsto_const_nhds

/-- Transition-width scaling in the sub-exponential regime `M_N → ∞`, `log (M_N) / N → 0`:
for every `ξ ∈ ℝ`, `multiTrialProb (τ_c + τ_c * ξ / log (M_N)) N M_N → 1 - exp (-exp ξ)`. -/
theorem tendsto_multiTrialProb_critical_subexp {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 0)) (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦
      multiTrialProb
        (criticalTime (M N) N + criticalTime (M N) N * ξ / Real.log (M N : ℝ)) N (M N))
      atTop (𝓝 (1 - Real.exp (-Real.exp ξ))) := by
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN
    exact_mod_cast hMN
  let ξSeq : ℕ → ℝ := fun N ↦ ξ * N / (Real.log (M N : ℝ) * (1 + criticalTime (M N) N))
  have hden : Tendsto (fun N : ℕ ↦
      Real.log (M N : ℝ) / N + criticalTime (M N) N * Real.log (M N : ℝ) / N)
      atTop (𝓝 1) := by
    simpa using hlog.add (tendsto_criticalTime_subexp hM hlog)
  have hξSeq : Tendsto ξSeq atTop (𝓝 ξ) := by
    have hdiv : Tendsto (fun N : ℕ ↦
        ξ / (Real.log (M N : ℝ) / N + criticalTime (M N) N * Real.log (M N : ℝ) / N))
        atTop (𝓝 ξ) := by
      have h := (tendsto_const_nhds (x := ξ)).div hden one_ne_zero
      rwa [div_one] at h
    refine hdiv.congr' ?_
    filter_upwards [hMgt, eventually_gt_atTop 0] with N hMN hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hlog_pos : 0 < Real.log (M N : ℝ) := Real.log_pos (by exact_mod_cast hMN)
    have h1τ : 0 < 1 + criticalTime (M N) N := by linarith [criticalTime_pos hMN hN]
    have hsum : Real.log (M N : ℝ) / N + criticalTime (M N) N * Real.log (M N : ℝ) / N ≠ 0 := by
      have : Real.log (M N : ℝ) / N + criticalTime (M N) N * Real.log (M N : ℝ) / N =
          Real.log (M N : ℝ) * (1 + criticalTime (M N) N) / N := by ring
      rw [this]
      exact (div_pos (mul_pos hlog_pos h1τ) (Nat.cast_pos.mpr hN)).ne'
    dsimp only [ξSeq]
    field_simp [hN', hlog_pos.ne', h1τ.ne', hsum]
  refine (tendsto_multiTrialProb_critical_perturbed hM hξSeq).congr' ?_
  filter_upwards [hMgt, eventually_gt_atTop 0] with N hMN hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hlog_pos : 0 < Real.log (M N : ℝ) := Real.log_pos (by exact_mod_cast hMN)
  have h1τ : 0 < 1 + criticalTime (M N) N := by linarith [criticalTime_pos hMN hN]
  dsimp only [ξSeq]
  congr 1
  field_simp [hN', hlog_pos.ne', h1τ.ne']

/-- Transition-width scaling in the super-exponential regime `M_N → ∞`, `log (M_N) / N → ∞`:
for every `ξ ∈ ℝ`, `multiTrialProb (τ_c + τ_c * ξ / N) N M_N → 1 - exp (-exp ξ)`. -/
theorem tendsto_multiTrialProb_critical_superexp {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop) (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦
      multiTrialProb (criticalTime (M N) N + criticalTime (M N) N * ξ / N) N (M N))
      atTop (𝓝 (1 - Real.exp (-Real.exp ξ))) := by
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN
    exact_mod_cast hMN
  have hτ0 : Tendsto (fun N : ℕ ↦ criticalTime (M N) N) atTop (𝓝 0) := by
    have hexp_sub : Tendsto (fun N : ℕ ↦ Real.exp (Real.log (M N : ℝ) / N) - 1) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hlog).atTop_add tendsto_const_nhds
    refine (tendsto_inv_atTop_zero.comp hexp_sub).congr' ?_
    filter_upwards [hMgt] with N hMN
    exact (criticalTime_eq_exp_inv (by omega)).symm
  let ξSeq : ℕ → ℝ := fun N ↦ ξ / (1 + criticalTime (M N) N)
  have h1τ : Tendsto (fun N : ℕ ↦ 1 + criticalTime (M N) N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hτ0
  have hξSeq : Tendsto ξSeq atTop (𝓝 ξ) := by
    have h := (tendsto_const_nhds (x := ξ)).div h1τ one_ne_zero
    rwa [div_one] at h
  refine (tendsto_multiTrialProb_critical_perturbed hM hξSeq).congr' ?_
  filter_upwards [hMgt, eventually_gt_atTop 0] with N hMN hN
  have h1τ_ne : 1 + criticalTime (M N) N ≠ 0 := by linarith [criticalTime_pos hMN hN]
  dsimp only [ξSeq]
  congr 1
  field_simp [h1τ_ne]

/-! ### Section 2: Multi-ligand critical unbinding time and sensitivity -/

/-- Critical unbinding time `τ_c(M, L, N) = ((L * M) ^ (1 / N) - 1)⁻¹` solving
`L * M * p(τ_c(L)) = 1` for `L` independent ligands each making `M` trials. -/
noncomputable def multiLigandCriticalTime (M L N : ℕ) : ℝ :=
  criticalTime (M * L) N

theorem multiLigandCriticalTime_def (M L N : ℕ) :
    multiLigandCriticalTime M L N = criticalTime (M * L) N := rfl

@[simp, grind =]
theorem multiLigandCriticalTime_one_ligand (M N : ℕ) :
    multiLigandCriticalTime M 1 N = criticalTime M N := by
  simp [multiLigandCriticalTime_def]

@[simp, grind =]
theorem multiLigandCriticalTime_zero_steps (M L : ℕ) :
    multiLigandCriticalTime M L 0 = 0 := by
  simp [multiLigandCriticalTime_def]

/-- Explicit power formula `multiLigandCriticalTime M L N = ((L * M) ^ (1 / N) - 1)⁻¹`. -/
theorem multiLigandCriticalTime_eq (M L N : ℕ) :
    multiLigandCriticalTime M L N = (((L : ℝ) * (M : ℝ)) ^ ((N : ℝ)⁻¹) - 1)⁻¹ := by
  rw [multiLigandCriticalTime_def, criticalTime_def, Nat.cast_mul, mul_comm]

/-- Exponential representation `τ_c(M, L, N) = (exp ((log M + log L) / N) - 1)⁻¹` for `M ≥ 1`
and `L ≥ 1`. -/
theorem multiLigandCriticalTime_eq_exp_inv {M L N : ℕ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    multiLigandCriticalTime M L N = (Real.exp ((Real.log M + Real.log L) / N) - 1)⁻¹ := by
  have hML : 1 ≤ M * L := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [multiLigandCriticalTime_def, criticalTime_eq_exp_inv hML, Nat.cast_mul,
    Real.log_mul hM0 hL0]

/-- Positivity of `multiLigandCriticalTime M L N` for `M > 1`, `L ≥ 1`, and `N ≥ 1`. -/
theorem multiLigandCriticalTime_pos {M L N : ℕ} (hM : 1 < M) (hL : 1 ≤ L) (hN : 1 ≤ N) :
    0 < multiLigandCriticalTime M L N := by
  have hML : 1 < M * L := by nlinarith
  rw [multiLigandCriticalTime_def]
  exact criticalTime_pos hML hN

/-- Defining equation `L * M * singleTrialProb (multiLigandCriticalTime M L N) N = 1` for
`M > 1`, `L ≥ 1`, and `N ≥ 1`. -/
theorem mul_mul_singleTrialProb_multiLigandCriticalTime_eq_one {M L N : ℕ}
    (hM : 1 < M) (hL : 1 ≤ L) (hN : 1 ≤ N) :
    (L : ℝ) * (M : ℝ) * singleTrialProb (multiLigandCriticalTime M L N) N = 1 := by
  have hML : 1 < M * L := by nlinarith
  have h := mul_singleTrialProb_criticalTime_eq_one hML hN
  rw [Nat.cast_mul, mul_comm (M : ℝ) (L : ℝ)] at h
  simpa [multiLigandCriticalTime_def] using h

/-- Uniqueness of the nonnegative solution `τ` to `L * M * singleTrialProb τ N = 1` for
`M > 1`, `L ≥ 1`, and `N ≥ 1`. -/
theorem multiLigandCriticalTime_unique {M L N : ℕ} (hM : 1 < M) (hL : 1 ≤ L) (hN : 1 ≤ N)
    {τ : ℝ} (hτ : 0 ≤ τ) (h : (L : ℝ) * (M : ℝ) * singleTrialProb τ N = 1) :
    τ = multiLigandCriticalTime M L N := by
  have hML : 1 < M * L := by nlinarith
  rw [multiLigandCriticalTime_def]
  refine criticalTime_unique hML hN hτ ?_
  rw [Nat.cast_mul, mul_comm (M : ℝ) (L : ℝ)]
  exact h

private lemma tendsto_multiLigandCriticalTime_mul_log_sum_div_of_tendsto_zero {M L : ℕ → ℕ}
    (hM : ∀ᶠ N : ℕ in atTop, 1 < M N) (hL : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 0))
    (hLlog : Tendsto (fun N : ℕ ↦ Real.log (L N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      multiLigandCriticalTime (M N) (L N) N *
        (Real.log (M N : ℝ) + Real.log (L N : ℝ)) / N) atTop (𝓝 1) := by
  have hK : ∀ᶠ N : ℕ in atTop, 1 < M N * L N := by
    filter_upwards [hM, hL] with N hMN hLN
    nlinarith
  have hsum_log : Tendsto (fun N : ℕ ↦ Real.log ((M N * L N : ℕ) : ℝ) / N) atTop (𝓝 0) := by
    have hadd : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N + Real.log (L N : ℝ) / N)
        atTop (𝓝 0) := by
      simpa using hMlog.add hLlog
    refine hadd.congr' ?_
    filter_upwards [hM, hL] with N hMN hLN
    have hM0 : (M N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL0 : (L N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Real.log_mul hM0 hL0, add_div]
  refine (tendsto_criticalTime_mul_log_div_of_tendsto_zero hK hsum_log).congr' ?_
  filter_upwards [hM, hL] with N hMN hLN
  have hM0 : (M N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL0 : (L N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [multiLigandCriticalTime_def, Nat.cast_mul, Real.log_mul hM0 hL0]

/-- Multi-ligand critical-time asymptotics when both `M > 1` and `L > 1` are constant:
`multiLigandCriticalTime M L N * (log M + log L) / N → 1`. -/
theorem tendsto_multiLigandCriticalTime_const {M L : ℕ} (hM : 1 < M) (hL : 1 < L) :
    Tendsto (fun N : ℕ ↦ multiLigandCriticalTime M L N * (Real.log M + Real.log L) / N)
      atTop (𝓝 1) := by
  have hMlog : Tendsto (fun N : ℕ ↦ Real.log (M : ℝ) / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log (M : ℝ))
  have hLlog : Tendsto (fun N : ℕ ↦ Real.log (L : ℝ) / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log (L : ℝ))
  exact tendsto_multiLigandCriticalTime_mul_log_sum_div_of_tendsto_zero
    (Eventually.of_forall fun _ ↦ hM) (Eventually.of_forall fun _ ↦ by omega) hMlog hLlog

/-- Multi-ligand critical-time asymptotics when `M > 1` is constant, `L_N → ∞`, and
`log (L_N) / N → 0`: `multiLigandCriticalTime M (L_N) N * log (L_N) / N → 1`. -/
theorem tendsto_multiLigandCriticalTime_const_trials_subexp_ligands {M : ℕ} {L : ℕ → ℕ}
    (hM : 1 < M) (hL : Tendsto (fun N : ℕ ↦ (L N : ℝ)) atTop atTop)
    (hLlog : Tendsto (fun N : ℕ ↦ Real.log (L N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ multiLigandCriticalTime M (L N) N * Real.log (L N : ℝ) / N)
      atTop (𝓝 1) := by
  have hMlog : Tendsto (fun N : ℕ ↦ Real.log (M : ℝ) / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log (M : ℝ))
  have hLgt : ∀ᶠ N : ℕ in atTop, 1 < L N := by
    filter_upwards [hL.eventually_gt_atTop 1] with N hLN
    exact_mod_cast hLN
  have hsum := tendsto_multiLigandCriticalTime_mul_log_sum_div_of_tendsto_zero
    (Eventually.of_forall fun _ ↦ hM) (hLgt.mono fun _ h ↦ h.le) hMlog hLlog
  have hrat : Tendsto (fun N : ℕ ↦ Real.log (M : ℝ) / Real.log (L N : ℝ) + 1) atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ ↦ Real.log (M : ℝ) / Real.log (L N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hL)).const_mul (Real.log (M : ℝ))
    simpa using h0.add_const 1
  have hdiv : Tendsto (fun N : ℕ ↦
      (multiLigandCriticalTime M (L N) N * (Real.log M + Real.log (L N : ℝ)) / N) /
        (Real.log M / Real.log (L N : ℝ) + 1)) atTop (𝓝 1) := by
    have h := hsum.div hrat one_ne_zero
    rwa [div_one] at h
  refine hdiv.congr' ?_
  filter_upwards [hLgt] with N hLN
  have hlogL : 0 < Real.log (L N : ℝ) := Real.log_pos (by exact_mod_cast hLN)
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
  have hden : Real.log (M : ℝ) / Real.log (L N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hlogL.ne', hden]

private lemma tendsto_multiLigandCriticalTime_subexp_sum {M L : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hL : ∀ᶠ N : ℕ in atTop, 1 < L N)
    (hLlog : Tendsto (fun N : ℕ ↦ Real.log (L N : ℝ) / N) atTop (𝓝 0))
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 0)) :
    (∀ᶠ N : ℕ in atTop, 1 < M N) ∧
      Tendsto (fun N : ℕ ↦
        multiLigandCriticalTime (M N) (L N) N *
          (Real.log (M N : ℝ) + Real.log (L N : ℝ)) / N) atTop (𝓝 1) := by
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN
    exact_mod_cast hMN
  exact ⟨hMgt, tendsto_multiLigandCriticalTime_mul_log_sum_div_of_tendsto_zero
    hMgt (hL.mono fun _ h ↦ h.le) hMlog hLlog⟩

/-- Sub-exponential multi-ligand critical-time asymptotics when `log (M_N) / log (L_N) → 0`:
`multiLigandCriticalTime (M_N) (L_N) N * log (L_N) / N → 1`. -/
theorem tendsto_multiLigandCriticalTime_subexp_log_ratio_zero {M L : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hL : ∀ᶠ N : ℕ in atTop, 1 < L N)
    (hLlog : Tendsto (fun N : ℕ ↦ Real.log (L N : ℝ) / N) atTop (𝓝 0))
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 0))
    (hrat : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ multiLigandCriticalTime (M N) (L N) N * Real.log (L N : ℝ) / N)
      atTop (𝓝 1) := by
  obtain ⟨hMgt, hsum⟩ := tendsto_multiLigandCriticalTime_subexp_sum hM hL hLlog hMlog
  have hden : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L N : ℝ) + 1) atTop (𝓝 1) := by
    simpa using hrat.add_const 1
  have hdiv : Tendsto (fun N : ℕ ↦
      (multiLigandCriticalTime (M N) (L N) N *
          (Real.log (M N : ℝ) + Real.log (L N : ℝ)) / N) /
        (Real.log (M N : ℝ) / Real.log (L N : ℝ) + 1)) atTop (𝓝 1) := by
    have h := hsum.div hden one_ne_zero
    rwa [div_one] at h
  refine hdiv.congr' ?_
  filter_upwards [hMgt, hL] with N hMN hLN
  have hlogM : 0 < Real.log (M N : ℝ) := Real.log_pos (by exact_mod_cast hMN)
  have hlogL : 0 < Real.log (L N : ℝ) := Real.log_pos (by exact_mod_cast hLN)
  have hden0 : Real.log (M N : ℝ) / Real.log (L N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hlogL.ne', hden0]

/-- Sub-exponential multi-ligand critical-time asymptotics when `log (M_N) / log (L_N) → c > 0`:
`(c + 1) * log (L_N) * multiLigandCriticalTime (M_N) (L_N) N / N → 1`. -/
theorem tendsto_multiLigandCriticalTime_subexp_log_ratio_pos {M L : ℕ → ℕ} {c : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hL : ∀ᶠ N : ℕ in atTop, 1 < L N)
    (hLlog : Tendsto (fun N : ℕ ↦ Real.log (L N : ℝ) / N) atTop (𝓝 0))
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 0))
    (hc : 0 < c)
    (hrat : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L N : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦
      (c + 1) * Real.log (L N : ℝ) * multiLigandCriticalTime (M N) (L N) N / N)
      atTop (𝓝 1) := by
  obtain ⟨hMgt, hsum⟩ := tendsto_multiLigandCriticalTime_subexp_sum hM hL hLlog hMlog
  have hc1 : c + 1 ≠ 0 := by linarith
  have hfac : Tendsto (fun N : ℕ ↦ (c + 1) / (Real.log (M N : ℝ) / Real.log (L N : ℝ) + 1))
      atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := c + 1) |>.div (hrat.add_const 1) hc1
    rwa [div_self hc1] at h
  have hmul : Tendsto (fun N : ℕ ↦
      (multiLigandCriticalTime (M N) (L N) N *
          (Real.log (M N : ℝ) + Real.log (L N : ℝ)) / N) *
        ((c + 1) / (Real.log (M N : ℝ) / Real.log (L N : ℝ) + 1))) atTop (𝓝 1) := by
    simpa using hsum.mul hfac
  refine hmul.congr' ?_
  filter_upwards [hMgt, hL] with N hMN hLN
  have hlogM : 0 < Real.log (M N : ℝ) := Real.log_pos (by exact_mod_cast hMN)
  have hlogL : 0 < Real.log (L N : ℝ) := Real.log_pos (by exact_mod_cast hLN)
  have hden0 : Real.log (M N : ℝ) / Real.log (L N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hlogL.ne', hden0]

/-- Sub-exponential multi-ligand critical-time asymptotics when `log (M_N) / log (L_N) → ∞`:
`log (M_N) * multiLigandCriticalTime (M_N) (L_N) N / N → 1`. -/
theorem tendsto_multiLigandCriticalTime_subexp_log_ratio_atTop {M L : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    (hL : ∀ᶠ N : ℕ in atTop, 1 < L N)
    (hLlog : Tendsto (fun N : ℕ ↦ Real.log (L N : ℝ) / N) atTop (𝓝 0))
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 0))
    (hrat : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L N : ℝ)) atTop atTop) :
    Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) * multiLigandCriticalTime (M N) (L N) N / N)
      atTop (𝓝 1) := by
  obtain ⟨hMgt, hsum⟩ := tendsto_multiLigandCriticalTime_subexp_sum hM hL hLlog hMlog
  have hinv_rat : Tendsto (fun N : ℕ ↦ Real.log (L N : ℝ) / Real.log (M N : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hrat).congr fun N ↦ ?_
    exact inv_div _ _
  have hden : Tendsto (fun N : ℕ ↦ 1 + Real.log (L N : ℝ) / Real.log (M N : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv_rat
  have hdiv : Tendsto (fun N : ℕ ↦
      (multiLigandCriticalTime (M N) (L N) N *
          (Real.log (M N : ℝ) + Real.log (L N : ℝ)) / N) /
        (1 + Real.log (L N : ℝ) / Real.log (M N : ℝ))) atTop (𝓝 1) := by
    have h := hsum.div hden one_ne_zero
    rwa [div_one] at h
  refine hdiv.congr' ?_
  filter_upwards [hMgt, hL] with N hMN hLN
  have hlogM : 0 < Real.log (M N : ℝ) := Real.log_pos (by exact_mod_cast hMN)
  have hlogL : 0 < Real.log (L N : ℝ) := Real.log_pos (by exact_mod_cast hLN)
  have hden0 : 1 + Real.log (L N : ℝ) / Real.log (M N : ℝ) ≠ 0 := by positivity
  field_simp [hlogM.ne', hden0]

/-- Exponential-regime sensitivity invariance: when `M_N → ∞`, `log (M_N) / N → b > 0`,
`1 ≤ L_N` eventually, and `log (L_N) / N → 0`, the multi-ligand critical time converges to
`(exp b - 1)⁻¹`, independent of `L_N`. -/
theorem tendsto_multiLigandCriticalTime_exp {M L : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b))
    (hL : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hLlog : Tendsto (fun N : ℕ ↦ Real.log (L N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ multiLigandCriticalTime (M N) (L N) N) atTop (𝓝 (Real.exp b - 1)⁻¹) := by
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN
    exact_mod_cast hMN
  have hK : ∀ᶠ N : ℕ in atTop, 1 ≤ M N * L N := by
    filter_upwards [hMgt, hL] with N hMN hLN
    nlinarith
  have hsum_log : Tendsto (fun N : ℕ ↦ Real.log ((M N * L N : ℕ) : ℝ) / N) atTop (𝓝 b) := by
    have hadd : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N + Real.log (L N : ℝ) / N)
        atTop (𝓝 b) := by
      simpa using hMlog.add hLlog
    refine hadd.congr' ?_
    filter_upwards [hMgt, hL] with N hMN hLN
    have hM0 : (M N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL0 : (L N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Real.log_mul hM0 hL0, add_div]
  exact tendsto_criticalTime_of_log_div_tendsto hb hK hsum_log

private lemma eventually_one_lt_of_log_div_atTop {M : ℕ → ℕ}
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop) :
    ∀ᶠ N : ℕ in atTop, 1 < M N := by
  filter_upwards [hMlog.eventually_gt_atTop 0] with N hpos
  by_contra hle
  have hlog0 : Real.log (M N : ℝ) = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (not_lt.mp hle) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hlog0, zero_div] at hpos
  exact lt_irrefl 0 hpos

/-- Repaired super-exponential multi-ligand critical-time asymptotics: whenever `1 ≤ L_N`
eventually and `log (M_N) / N → ∞`, `multiLigandCriticalTime (M_N) (L_N) N * (L_N * M_N)^(1/N)`
converges to `1`. -/
theorem tendsto_multiLigandCriticalTime_superexp_prod {M L : ℕ → ℕ}
    (hL : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop) :
    Tendsto (fun N : ℕ ↦
      multiLigandCriticalTime (M N) (L N) N * ((L N : ℝ) * (M N : ℝ)) ^ ((N : ℝ)⁻¹))
      atTop (𝓝 1) := by
  have hMgt := eventually_one_lt_of_log_div_atTop hMlog
  have hK : ∀ᶠ N : ℕ in atTop, 1 < M N * L N := by
    filter_upwards [hMgt, hL] with N hMN hLN
    nlinarith
  have hsum_log : Tendsto (fun N : ℕ ↦ Real.log ((M N * L N : ℕ) : ℝ) / N) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hMlog
    filter_upwards [hMgt, hL, eventually_gt_atTop 0] with N hMN hLN hN
    have hM0 : (M N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hL0 : (L N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlogL : 0 ≤ Real.log (L N : ℝ) := Real.log_nonneg (by exact_mod_cast hLN)
    rw [Nat.cast_mul, Real.log_mul hM0 hL0, add_div]
    linarith [div_nonneg hlogL (Nat.cast_nonneg N)]
  refine (tendsto_criticalTime_mul_rpow_of_log_div_atTop hK hsum_log).congr' ?_
  filter_upwards with N
  rw [multiLigandCriticalTime_def, Nat.cast_mul, mul_comm (M N : ℝ) (L N : ℝ)]

/-- Repaired first regime of the super-exponential multi-ligand proposition: whenever `1 ≤ L_N`
eventually and `log (M_N) / N → ∞`, `multiLigandCriticalTime (M_N) (L_N) N * L_N ^ (1 / N)`
converges to `0` (rather than `1`). -/
theorem tendsto_multiLigandCriticalTime_superexp_mul_ligands_rpow_zero {M L : ℕ → ℕ}
    (hL : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop) :
    Tendsto (fun N : ℕ ↦
      multiLigandCriticalTime (M N) (L N) N * (L N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 0) := by
  have hMgt := eventually_one_lt_of_log_div_atTop hMlog
  have hMrpow_inv : Tendsto (fun N : ℕ ↦ ((M N : ℝ) ^ ((N : ℝ)⁻¹))⁻¹) atTop (𝓝 0) := by
    have hexp : Tendsto (fun N : ℕ ↦ (Real.exp (Real.log (M N : ℝ) / N))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp hMlog)
    refine hexp.congr' ?_
    filter_upwards [hMgt] with N hMN
    have hMpos : (0 : ℝ) < M N := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_def_of_pos hMpos, div_eq_mul_inv]
  have hprod := tendsto_multiLigandCriticalTime_superexp_prod hL hMlog
  have hmul : Tendsto (fun N : ℕ ↦
      (multiLigandCriticalTime (M N) (L N) N * ((L N : ℝ) * (M N : ℝ)) ^ ((N : ℝ)⁻¹)) *
        ((M N : ℝ) ^ ((N : ℝ)⁻¹))⁻¹) atTop (𝓝 0) := by
    simpa using hprod.mul hMrpow_inv
  refine hmul.congr' ?_
  filter_upwards [hMgt] with N hMN
  have hMpos : (0 : ℝ) < M N := Nat.cast_pos.mpr (by omega)
  have hMrpow_ne : (M N : ℝ) ^ ((N : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hMpos _).ne'
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  field_simp [hMrpow_ne]

/-- Repaired second regime of the super-exponential multi-ligand proposition: for any `d : ℝ`,
whenever `1 ≤ L_N` eventually and `log (M_N) / N → ∞`,
`(d + 1) * L_N ^ (1 / N) * multiLigandCriticalTime (M_N) (L_N) N` converges to `0`
(rather than `1`). -/
theorem tendsto_multiLigandCriticalTime_superexp_case2_zero (d : ℝ) {M L : ℕ → ℕ}
    (hL : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop) :
    Tendsto (fun N : ℕ ↦
      (d + 1) * (L N : ℝ) ^ ((N : ℝ)⁻¹) * multiLigandCriticalTime (M N) (L N) N)
      atTop (𝓝 0) := by
  have hmul :=
    (tendsto_multiLigandCriticalTime_superexp_mul_ligands_rpow_zero hL hMlog).const_mul (d + 1)
  rw [mul_zero] at hmul
  exact hmul.congr fun N ↦ by ring

/-- In the super-exponential regime `log (M_N) / N → ∞` with `1 ≤ L_N` eventually,
`multiLigandCriticalTime (M_N) (L_N) N` converges to `0`. -/
theorem tendsto_multiLigandCriticalTime_superexp_zero {M L : ℕ → ℕ}
    (hL : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop) :
    Tendsto (fun N : ℕ ↦ multiLigandCriticalTime (M N) (L N) N) atTop (𝓝 0) := by
  have hMgt := eventually_one_lt_of_log_div_atTop hMlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_multiLigandCriticalTime_superexp_mul_ligands_rpow_zero hL hMlog) ?_ ?_
  · filter_upwards [hMgt, hL, eventually_gt_atTop 0] with N hMN hLN hN
    exact (criticalTime_pos (by nlinarith) hN).le
  · filter_upwards [hMgt, hL, eventually_gt_atTop 0] with N hMN hLN hN
    have hcrit_nn : 0 ≤ multiLigandCriticalTime (M N) (L N) N :=
      (criticalTime_pos (by nlinarith) hN).le
    have hL1 : (1 : ℝ) ≤ (L N : ℝ) ^ ((N : ℝ)⁻¹) :=
      Real.one_le_rpow (by exact_mod_cast hLN) (by positivity)
    calc multiLigandCriticalTime (M N) (L N) N
        = multiLigandCriticalTime (M N) (L N) N * 1 := (mul_one _).symm
      _ ≤ multiLigandCriticalTime (M N) (L N) N * (L N : ℝ) ^ ((N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hL1 hcrit_nn

/-- Repaired third regime of the super-exponential multi-ligand proposition: when
`log (M_N) / N → ∞`, `1 ≤ L_N` eventually, and `log (L_N) / N → 0`,
`multiLigandCriticalTime (M_N) (L_N) N * M_N ^ (1 / N) → 1`. -/
theorem tendsto_multiLigandCriticalTime_superexp_of_log_ligands_div_zero {M L : ℕ → ℕ}
    (hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop)
    (hL : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hLlog : Tendsto (fun N : ℕ ↦ Real.log (L N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ multiLigandCriticalTime (M N) (L N) N * (M N : ℝ) ^ ((N : ℝ)⁻¹))
      atTop (𝓝 1) := by
  have hprod := tendsto_multiLigandCriticalTime_superexp_prod hL hMlog
  have hLrpow : Tendsto (fun N : ℕ ↦ (L N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun N : ℕ ↦ Real.exp (Real.log (L N : ℝ) / N)) atTop (𝓝 1) := by
      have h := Real.continuous_exp.continuousAt.tendsto.comp hLlog
      rwa [Real.exp_zero] at h
    refine hexp.congr' ?_
    filter_upwards [hL] with N hLN
    have hLpos : (0 : ℝ) < L N := Nat.cast_pos.mpr hLN
    rw [Real.rpow_def_of_pos hLpos, div_eq_mul_inv]
  have hdiv : Tendsto (fun N : ℕ ↦
      (multiLigandCriticalTime (M N) (L N) N * ((L N : ℝ) * (M N : ℝ)) ^ ((N : ℝ)⁻¹)) /
        (L N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h := hprod.div hLrpow one_ne_zero
    rwa [div_one] at h
  refine hdiv.congr' ?_
  filter_upwards [hL] with N hLN
  have hLpos : (0 : ℝ) < L N := Nat.cast_pos.mpr hLN
  have hLrpow_ne : (L N : ℝ) ^ ((N : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  field_simp [hLrpow_ne]

/-- Counterexamples to all three literal claims of the super-exponential multi-ligand
critical-time proposition: with `M_N = ⌈exp (N^2)⌉` (so `log (M_N) / N → ∞`),
1. `L₁ N = ⌈exp (N^3)⌉` satisfies `log (M_N) / log (L₁ N) → 0`, yet
   `τ_c(L₁ N) * (L₁ N)^(1/N) → 0 ≠ 1`;
2. `L₂ N = ⌈exp (N^2)⌉` satisfies `log (M_N) / log (L₂ N) → 1 > 0`, yet
   `(1 + 1) * (L₂ N)^(1/N) * τ_c(L₂ N) → 0 ≠ 1`;
3. `L₃ N = ⌈exp N⌉` satisfies `log (M_N) / log (L₃ N) → ∞`, yet
   `(M_N)^(1/N) * τ_c(L₃ N) → exp (-1) ≠ 1`. -/
theorem prop_sensitivity_superexp_literal_counterexamples :
    let M : ℕ → ℕ := fun N ↦ Nat.ceil (Real.exp ((N : ℝ) ^ 2))
    let L₁ : ℕ → ℕ := fun N ↦ Nat.ceil (Real.exp ((N : ℝ) ^ 3))
    let L₂ : ℕ → ℕ := fun N ↦ Nat.ceil (Real.exp ((N : ℝ) ^ 2))
    let L₃ : ℕ → ℕ := fun N ↦ Nat.ceil (Real.exp (N : ℝ))
    Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop ∧
      ((∀ᶠ N : ℕ in atTop, 1 < L₁ N) ∧
        Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L₁ N : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ ↦ multiLigandCriticalTime (M N) (L₁ N) N * (L₁ N : ℝ) ^ ((N : ℝ)⁻¹))
          atTop (𝓝 0)) ∧
      ((∀ᶠ N : ℕ in atTop, 1 < L₂ N) ∧
        Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L₂ N : ℝ)) atTop (𝓝 1) ∧
        Tendsto (fun N : ℕ ↦
          ((1 : ℝ) + 1) * (L₂ N : ℝ) ^ ((N : ℝ)⁻¹) * multiLigandCriticalTime (M N) (L₂ N) N)
          atTop (𝓝 0)) ∧
      ((∀ᶠ N : ℕ in atTop, 1 < L₃ N) ∧
        Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L₃ N : ℝ)) atTop atTop ∧
        Tendsto (fun N : ℕ ↦ (M N : ℝ) ^ ((N : ℝ)⁻¹) * multiLigandCriticalTime (M N) (L₃ N) N)
          atTop (𝓝 (Real.exp (-1))) ∧
        Real.exp (-1) ≠ 1) := by
  dsimp only
  let M : ℕ → ℕ := fun N ↦ Nat.ceil (Real.exp ((N : ℝ) ^ 2))
  let L₁ : ℕ → ℕ := fun N ↦ Nat.ceil (Real.exp ((N : ℝ) ^ 3))
  let L₂ : ℕ → ℕ := fun N ↦ Nat.ceil (Real.exp ((N : ℝ) ^ 2))
  let L₃ : ℕ → ℕ := fun N ↦ Nat.ceil (Real.exp (N : ℝ))
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
    have h1 : (1 : ℝ) < (M N : ℝ) := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hNpos) (Nat.le_ceil _)
    exact_mod_cast h1
  have hL₁gt : ∀ᶠ N : ℕ in atTop, 1 < L₁ N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hN) 3
    have h1 : (1 : ℝ) < (L₁ N : ℝ) := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hNpos) (Nat.le_ceil _)
    exact_mod_cast h1
  have hL₃gt : ∀ᶠ N : ℕ in atTop, 1 < L₃ N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h1 : (1 : ℝ) < (L₃ N : ℝ) := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr hNpos) (Nat.le_ceil _)
    exact_mod_cast h1
  have hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlb := (log_ceil_exp_bounds (sq_nonneg (N : ℝ))).1
    have hdiv := div_le_div_of_nonneg_right hlb hNpos.le
    simpa [M, sq, mul_div_cancel_right₀ _ hNpos.ne'] using hdiv
  have hrat₁ : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L₁ N : ℝ)) atTop (𝓝 0) := by
    have hup : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹ + Real.log 2 / (N : ℝ) ^ 3) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun N : ℕ ↦ Real.log 2 / (N : ℝ) ^ 3) atTop (𝓝 0) := by
        have hp : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 3) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hp).const_mul (Real.log 2)
      simpa using h1.add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hMgt, hL₁gt] with N hMN hLN
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hMN.le))
        (Real.log_nonneg (by exact_mod_cast hLN.le))
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hNpos 3
      have hMub := (log_ceil_exp_bounds (sq_nonneg (N : ℝ))).2
      have hLlb := (log_ceil_exp_bounds (pow_nonneg (Nat.cast_nonneg N) 3)).1
      have hdiv : Real.log (M N : ℝ) / Real.log (L₁ N : ℝ) ≤
          ((N : ℝ) ^ 2 + Real.log 2) / (N : ℝ) ^ 3 :=
        div_le_div₀ (by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]) hMub hN3 hLlb
      have hrew : ((N : ℝ) ^ 2 + Real.log 2) / (N : ℝ) ^ 3 =
          ((N : ℝ))⁻¹ + Real.log 2 / (N : ℝ) ^ 3 := by
        field_simp [hNpos.ne']
      linarith
  have hlim₁ : Tendsto (fun N : ℕ ↦
      multiLigandCriticalTime (M N) (L₁ N) N * (L₁ N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_multiLigandCriticalTime_superexp_mul_ligands_rpow_zero
      (hL₁gt.mono fun _ h ↦ h.le) hMlog
  have hrat₂ : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L₂ N : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hMgt] with N hMN
    have hlogM : 0 < Real.log (M N : ℝ) := Real.log_pos (by exact_mod_cast hMN)
    exact (div_self hlogM.ne').symm
  have hlim₂ : Tendsto (fun N : ℕ ↦
      ((1 : ℝ) + 1) * (L₂ N : ℝ) ^ ((N : ℝ)⁻¹) * multiLigandCriticalTime (M N) (L₂ N) N)
      atTop (𝓝 0) :=
    tendsto_multiLigandCriticalTime_superexp_case2_zero 1 (hMgt.mono fun _ h ↦ h.le) hMlog
  have hL₃log : Tendsto (fun N : ℕ ↦ Real.log (L₃ N : ℝ) / N) atTop (𝓝 1) := by
    have hup : Tendsto (fun N : ℕ ↦ 1 + Real.log 2 / (N : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ ↦ Real.log 2 / (N : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log 2)
      simpa using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hlb := (log_ceil_exp_bounds (Nat.cast_nonneg N)).1
      simpa [L₃, div_self hNpos.ne'] using div_le_div_of_nonneg_right hlb hNpos.le
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hub := (log_ceil_exp_bounds (Nat.cast_nonneg N)).2
      have hdiv := div_le_div_of_nonneg_right hub hNpos.le
      simpa [L₃, add_div, div_self hNpos.ne'] using hdiv
  have hrat₃ : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / Real.log (L₃ N : ℝ)) atTop atTop := by
    have hdiv : Tendsto (fun N : ℕ ↦ (Real.log (M N : ℝ) / N) * (Real.log (L₃ N : ℝ) / N)⁻¹)
        atTop atTop :=
      hMlog.atTop_mul_pos zero_lt_one (by simpa using hL₃log.inv₀ one_ne_zero)
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN']
  have hlim₃ : Tendsto (fun N : ℕ ↦
      (M N : ℝ) ^ ((N : ℝ)⁻¹) * multiLigandCriticalTime (M N) (L₃ N) N)
      atTop (𝓝 (Real.exp (-1))) := by
    have hprod := tendsto_multiLigandCriticalTime_superexp_prod (hL₃gt.mono fun _ h ↦ h.le) hMlog
    have hL₃inv : Tendsto (fun N : ℕ ↦ ((L₃ N : ℝ) ^ ((N : ℝ)⁻¹))⁻¹) atTop (𝓝 (Real.exp (-1))) := by
      have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(Real.log (L₃ N : ℝ) / N))) atTop
          (𝓝 (Real.exp (-1))) :=
        Real.continuous_exp.continuousAt.tendsto.comp hL₃log.neg
      refine hexp.congr' ?_
      filter_upwards [hL₃gt] with N hLN
      have hLpos : (0 : ℝ) < L₃ N := Nat.cast_pos.mpr (by omega)
      rw [Real.exp_neg, Real.rpow_def_of_pos hLpos, div_eq_mul_inv]
    have hmul : Tendsto (fun N : ℕ ↦
        (multiLigandCriticalTime (M N) (L₃ N) N * ((L₃ N : ℝ) * (M N : ℝ)) ^ ((N : ℝ)⁻¹)) *
          ((L₃ N : ℝ) ^ ((N : ℝ)⁻¹))⁻¹) atTop (𝓝 (Real.exp (-1))) := by
      simpa using hprod.mul hL₃inv
    refine hmul.congr' ?_
    filter_upwards [hL₃gt] with N hLN
    have hLpos : (0 : ℝ) < L₃ N := Nat.cast_pos.mpr (by omega)
    have hLrpow_ne : (L₃ N : ℝ) ^ ((N : ℝ)⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hLpos _).ne'
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    field_simp [hLrpow_ne]
  have hexp_ne : Real.exp (-1) ≠ 1 := by
    intro h
    have := Real.exp_injective (h.trans Real.exp_zero.symm)
    norm_num at this
  exact ⟨hMlog, ⟨hL₁gt, hrat₁, hlim₁⟩, ⟨hMgt, hrat₂, hlim₂⟩, ⟨hL₃gt, hrat₃, hlim₃, hexp_ne⟩⟩

end Papers.arxiv_2405_10580
