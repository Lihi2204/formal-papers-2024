module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Eslava, Sergio I. López, Marco L.
   Ortiz, "A degree-biased cutting process for random recursive trees", arXiv:2408.05168,
   https://arxiv.org/abs/2408.05168. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.BarrierWalk.CauchyLimit
public import PaperLib.Probability.RandomWalk.BarrierWalk.SlowlyVaryingMean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2408_05168.Defs
public import Papers.arxiv_2408_05168.Domination

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Affine

/-!
# Asymptotic Mean, Weak Law, and Repaired Cauchy Limit for Harmonic Barrier Jumps

Formalizes Section 3.1 (the proof of Theorem 1.6, `\label{thm: J}`) of Laura Eslava,
Sergio I. López, and Marco L. Ortiz, *A degree-biased cutting process for random recursive trees*,
`arXiv:2408.05168v2` (`arXiv:2408.05168`, `Arxive2.tex:263-277, 500-539`), together with the
second-order centering repair and disproof of the unshifted literal claims in Theorem 1.6(3) and
Proposition 2.2 under standard Lean axioms:

1. **Tail of $\zeta$, exact tail-sum identity, and truncated-mean expansion**:
   - `\eqref{eq: tail xi}`: $\mathbf{P}(\zeta \ge n) = \frac{1}{n-1} + \frac{H_{n-2}}{n}$ for
     $n \ge 2$ (`harmonicWalkMeasure_real_tail_ge`) and $\mathbf{P}(\zeta \ge n) \sim \ln n / n$
     (`harmonicWalkMeasure_real_tail_equiv`).
   - Exact finite tail sum $\sum_{j=1}^k \mathbf{P}(\zeta \ge j) = \frac{1}{2}H_k^2 + H_{k-1} -
     \frac{1}{2}\sum_{j=1}^k j^{-2} + \frac{1}{k}$ (`sum_Icc_harmonicWalkMeasure_tail_eq`),
     asymptotic $\sim \frac{1}{2}(\ln n)^2$ (`sum_Icc_harmonicWalkMeasure_tail_equiv`), and
     $\mathbf{E}[\zeta] = \infty$ (`not_integrable_harmonicWalkStep_zero`).
   - Explicit $O(1)$ truncated-mean expansion
     $m^*(u) = \frac{1}{2}(\ln u)^2 + (\gamma + 1)\ln u + O(1)$
     (`abs_integral_harmonicWalk_tailLt_sub`).
2. **Theorem 1.6(1)–(2) (`\label{thm: J}`)**:
   Slow variation of $\ell_J(x) = \frac{1}{2}(\ln x)^2$ (`ℓ_J`, `ℓ_J_def`, `ℓ_J_apply`,
   `isSlowlyVarying_ℓ_J`), expectation asymptotic $\mathbf{E}[J_n] \sim 2n (\ln n)^{-2}$
   (`thm_J_mean_equiv`), and weak law $J_n / \mathbf{E}[J_n] \stackrel{p}{\longrightarrow} 1$
   (`thm_J_wlln`, `thm_J_wlln_abs`).
3. **Repaired Theorem 1.6(3)**:
   With second-order centering $b_{J,\mathrm{good}}(x) = \frac{2x}{(\ln x)^2} +
   \frac{4x \ln\ln x - 4(1 + \ln 2)x}{(\ln x)^3}$ and $a_J(x) = \frac{4x}{(\ln x)^3}$
   (for $x \ge e^4$), both $(J_n - b_{J,\mathrm{good}}(n))/a_J(n)$ and
   $(J_n / n)(\ln n)^3 - 2\ln n - 4\ln\ln n + 4(1 + \ln 2)$ converge in distribution and via
   characteristic functions to $X$ and $4X$, respectively, where $X$ is the canonical spectrally
   negative $1$-stable variable (`thm_J_norm_limit_repaired`, `thm_J_limit_repaired`,
   `thm_J_charFun_repaired`).
4. **Literal Theorem 1.6(3) and Proposition 2.2 disproof**:
   With the paper's first-order $b_{J,\mathrm{bad}}(x) = 2x(\ln x)^{-2}$ (for $x \ge e^4$), all
   literal hypotheses of Proposition 2.2 hold simultaneously, yet both the literal Theorem 1.6(3)
   expression $(J_n/n)(\ln n)^3 - 2\ln n$ (`thm_J_literal_disproof`) and
   $(M_n - b_{J,\mathrm{bad}}(n))/a_J(n)$ (`prop_conv_Mn_literal_counterexample_harmonic`) diverge
   to $+\infty$ in probability and fail to converge in distribution to any real law.

## Source correspondence

- `\label{eq: tail xi}` in `Arxive2.tex`:
  `harmonicWalkMeasure_real_tail_ge`, `harmonicWalkMeasure_real_tail_equiv`.
- Theorem 1.6 (`\label{thm: J}`) parts (1)–(2) in `Arxive2.tex`:
  `thm_J_mean_equiv`, `thm_J_wlln`, `thm_J_wlln_abs`.
- Theorem 1.6 (`\label{thm: J}`) part (3) (repaired) and literal disproof:
  `thm_J_norm_limit_repaired`, `thm_J_limit_repaired`, `thm_J_charFun_repaired`,
  `thm_J_literal_disproof`, `prop_conv_Mn_literal_counterexample_harmonic`.
-/

public section

namespace Papers.arxiv_2408_05168

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal Interval Topology

/-! ### 1. Tail of $\zeta$, Exact Tail-Sum Identity, and Truncated-Mean Expansion -/

section TailAndTruncatedMean

private lemma measureReal_le_one_local (s : Set HarmonicWalkSpace) :
    harmonicWalkMeasure.real s ≤ 1 := by
  rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one

private lemma equiv_div_one {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (h : u ~[l] v) (hv : ∀ᶠ i in l, v i ≠ 0) :
    Tendsto (fun i ↦ u i / v i) l (𝓝 1) :=
  (Asymptotics.isEquivalent_iff_tendsto_one hv).mp h

/-- Tail probability at `n = 0`: $\mathbf{P}(\zeta \ge 0) = 1$. -/
theorem harmonicWalkMeasure_real_tail_zero :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | 0 ≤ harmonicWalkStep 0 ω} = 1 := by
  rw [show {ω : HarmonicWalkSpace | 0 ≤ harmonicWalkStep 0 ω} = Set.univ by ext; simp,
    probReal_univ]

/-- Tail probability at `n = 1`: $\mathbf{P}(\zeta \ge 1) = 1$. -/
theorem harmonicWalkMeasure_real_tail_one :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | 1 ≤ harmonicWalkStep 0 ω} = 1 := by
  have hae : {ω : HarmonicWalkSpace | 1 ≤ harmonicWalkStep 0 ω} =ᵐ[harmonicWalkMeasure]
      Set.univ :=
    ae_one_le_harmonicWalkStep_zero.mono fun _ h ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ h⟩
  rw [measureReal_congr hae, probReal_univ]

/-- Exact tail formula `\eqref{eq: tail xi}` for `2 ≤ n`:
$\mathbf{P}(\zeta \ge n) = \frac{1}{n - 1} + \frac{H_{n - 2}}{n}$. -/
theorem harmonicWalkMeasure_real_tail_ge {n : ℕ} (hn : 2 ≤ n) :
    harmonicWalkMeasure.real {ω : HarmonicWalkSpace | n ≤ harmonicWalkStep 0 ω} =
      1 / ((n : ℝ) - 1) + (harmonic (n - 2) : ℝ) / (n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hae : {ω : HarmonicWalkSpace | 2 ≤ harmonicWalkStep 0 ω} =ᵐ[harmonicWalkMeasure]
        Set.univ :=
      ae_two_le_harmonicWalkStep_zero.mono fun _ h ↦ ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ h⟩
    rw [measureReal_congr hae, probReal_univ]
    norm_num [harmonic_zero]
  · have hpre : {ω : HarmonicWalkSpace | n ≤ harmonicWalkStep 0 ω} =
        harmonicWalkStep 0 ⁻¹' (Set.Iic (n - 1))ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Iic]
      omega
    rw [hpre, ← map_measureReal_apply (measurable_harmonicWalkStep 0) MeasurableSet.of_discrete,
      map_harmonicWalkStep 0, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      harmonicJumpMeasure_real_Iic (by omega : 2 ≤ n - 1)]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hn2 : n - 1 - 1 = n - 2 := by omega
    rw [hn1, hn2]; ring

private lemma tendsto_harmonic_div_log :
    Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) :=
    Real.tendsto_harmonic_sub_log.div_atTop hlog
  have h1 := hsub.add_const (1 : ℝ)
  rw [zero_add] at h1
  refine h1.congr' (hlog.eventually_gt_atTop 0 |>.mono fun n hn ↦ ?_)
  field_simp [hn.ne']; ring

private lemma harmonic_real_eq_pred_add {m : ℕ} (hm : 1 ≤ m) :
    (harmonic m : ℝ) = (harmonic (m - 1) : ℝ) + 1 / (m : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, harmonic_succ]; push_cast; simp only [one_div]

private lemma tendsto_harmonic_sub_two_div_log :
    Tendsto (fun n : ℕ ↦ (harmonic (n - 2) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) - 1)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).div_atTop hlog
  have hinv2 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_atTop hlog
  have hlim := (tendsto_harmonic_div_log.sub hinv1).sub hinv2
  rw [sub_zero, sub_zero] at hlim
  refine hlim.congr'
    ((eventually_ge_atTop 2).mp (hlog.eventually_gt_atTop 0 |>.mono fun n hn h2 ↦ ?_))
  have h1 := harmonic_real_eq_pred_add (by omega : 1 ≤ n - 1)
  have h2' := harmonic_real_eq_pred_add (by omega : 1 ≤ n)
  rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
  rw [h2', h1]; dsimp only; field_simp [hn.ne']; ring

/-- Tail asymptotic for $\zeta$ (`\eqref{eq: tail xi}`):
$\mathbf{P}(\zeta \ge n) \sim \ln n / n$ as $n \to \infty$. -/
theorem harmonicWalkMeasure_real_tail_equiv :
    (fun n : ℕ ↦ harmonicWalkMeasure.real {ω : HarmonicWalkSpace | n ≤ harmonicWalkStep 0 ω})
      ~[atTop] (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ≠ 0 :=
    (eventually_ge_atTop 2).mp (hlog.eventually_gt_atTop 0 |>.mono fun n hLn hn ↦
      div_ne_zero hLn.ne' (Nat.cast_ne_zero.mpr (by omega)))
  rw [Asymptotics.isEquivalent_iff_tendsto_one hv]
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hn1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
      refine h0.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
      field_simp [hn0, hn1]
    simpa using hn1.div_atTop hlog
  have hsum := hrat.add tendsto_harmonic_sub_two_div_log
  rw [zero_add] at hsum
  refine hsum.congr'
    ((eventually_ge_atTop 2).mp (hlog.eventually_gt_atTop 0 |>.mono fun n hLn hn ↦ ?_))
  dsimp only [Pi.div_apply]
  rw [harmonicWalkMeasure_real_tail_ge hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  field_simp [hn0, hn1, hLn.ne']

private lemma sum_Icc_inv_sq_le_two (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  have hle : ∀ m : ℕ, 1 ≤ m →
      ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [show 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
            1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) by push_cast; field_simp; ring]
        refine one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos) ?_
        push_cast; nlinarith
      linarith
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 := hle k (Nat.pos_of_ne_zero hk)
    have hinv : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    linarith

/-- Exact finite truncated tail-sum identity (`1 ≤ k`):
$\sum_{j=1}^k \mathbf{P}(\zeta \ge j) =
  \frac{H_k^2}{2} + H_{k-1} - \frac{1}{2}\sum_{j=1}^k \frac{1}{j^2} + \frac{1}{k}$. -/
theorem sum_Icc_harmonicWalkMeasure_tail_eq {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, harmonicWalkMeasure.real {ω | j ≤ harmonicWalkStep 0 ω} =
      (harmonic k : ℝ) ^ 2 / 2 + (harmonic (k - 1) : ℝ) -
        (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ) ^ 2) / 2 + 1 / (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, harmonicWalkMeasure_real_tail_one,
      Nat.sub_self, harmonic_zero, harmonic_succ, Rat.cast_add, Rat.cast_zero, Rat.cast_inv,
      Nat.cast_one]
    norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih,
      harmonicWalkMeasure_real_tail_ge (by omega : 2 ≤ k + 1), Nat.add_sub_cancel]
    have hHk := harmonic_real_eq_pred_add hk
    have hHk1 := harmonic_real_eq_pred_add (by omega : 1 ≤ k + 1)
    rw [Nat.add_sub_cancel] at hHk1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk10 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hHk1, hHk]; push_cast; simp only [one_div]; field_simp [hk0, hk10]; ring

/-- First-order asymptotic for the truncated tail sum of $\zeta$:
$\sum_{j=1}^n \mathbf{P}(\zeta \ge j) \sim \frac{1}{2}(\ln n)^2$ as $n \to \infty$. -/
theorem sum_Icc_harmonicWalkMeasure_tail_equiv :
    (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, harmonicWalkMeasure.real {ω | j ≤ harmonicWalkStep 0 ω})
      ~[atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / 2) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv : ∀ᶠ n : ℕ in atTop, (Real.log (n : ℝ)) ^ 2 / 2 ≠ 0 :=
    hlog.eventually_gt_atTop 0 |>.mono fun _ h ↦ by positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hv]
  have h1 : Tendsto (fun n : ℕ ↦ ((harmonic n : ℝ) / Real.log (n : ℝ)) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_harmonic_div_log.pow 2
  have hH_prev : Tendsto (fun n : ℕ ↦ (harmonic (n - 1) : ℝ) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_atTop hlog
    have hs := tendsto_harmonic_div_log.sub hinv
    rw [sub_zero] at hs
    refine hs.congr'
      ((eventually_ge_atTop 2).mp (hlog.eventually_gt_atTop 0 |>.mono fun n hLn hn ↦ ?_))
    rw [harmonic_real_eq_pred_add (by omega : 1 ≤ n)]; field_simp [hLn.ne']; ring
  have h2 : Tendsto (fun n : ℕ ↦ 2 * ((harmonic (n - 1) : ℝ) / Real.log (n : ℝ)) /
      Real.log (n : ℝ)) atTop (𝓝 0) := (hH_prev.const_mul 2).div_atTop hlog
  have h3 : Tendsto (fun n : ℕ ↦
      (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) / (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n : ℕ ↦ 2 / (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp hlog)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
      (Eventually.of_forall fun n ↦ div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (sq_nonneg _))
      (Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
        (sum_Icc_inv_sq_le_two n) (sq_nonneg _))
  have h4 : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀
      (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp hlog))
  have hsum := ((h1.add h2).sub h3).add h4
  simp only [add_zero, sub_zero] at hsum
  refine hsum.congr'
    ((eventually_ge_atTop 2).mp (hlog.eventually_gt_atTop 0 |>.mono fun n hLn hn ↦ ?_))
  dsimp only [Pi.div_apply]
  rw [sum_Icc_harmonicWalkMeasure_tail_eq (by omega : 1 ≤ n)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0, hLn.ne']

/-- The harmonic step variable $\zeta$ has infinite mean ($\mathbf{E}[\zeta] = \infty$). -/
theorem not_integrable_harmonicWalkStep_zero :
    ¬ Integrable (fun ω : HarmonicWalkSpace ↦ (harmonicWalkStep 0 ω : ℝ))
      harmonicWalkMeasure := by
  refine ProbabilityTheory.not_integrable_natCast_of_tendsto_tailSum_atTop
    (measurable_harmonicWalkStep 0) ?_
  have hlog2 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).atTop_div_const two_pos
  exact (Asymptotics.IsEquivalent.tendsto_atTop sum_Icc_harmonicWalkMeasure_tail_equiv.symm) hlog2

private lemma abs_sub_bound_ten {γ δ L lu sq_sum rem : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL0 : 0 ≤ L) (hδL : δ * L ≤ 1)
    (hlu0 : 0 ≤ lu - L) (hlu1 : lu - L ≤ 1) (hsq_diff0 : 0 ≤ lu ^ 2 / 2 - L ^ 2 / 2)
    (hsq_diff1 : lu ^ 2 / 2 - L ^ 2 / 2 ≤ 1) (hsq0 : 0 ≤ sq_sum) (hsq2 : sq_sum ≤ 2)
    (hrem0 : 0 ≤ rem) (hrem1 : rem ≤ 1) :
    |(γ ^ 2 / 2 + γ + δ * L + (γ + 1) * δ + δ ^ 2 / 2) -
      (lu ^ 2 / 2 - L ^ 2 / 2) - (γ + 1) * (lu - L) - sq_sum / 2 + rem| ≤ 10 := by
  have hpos : 0 ≤ γ ^ 2 / 2 + γ + δ * L + (γ + 1) * δ + δ ^ 2 / 2 := by positivity
  have h1 : δ ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have h2 : γ ^ 2 / 2 + γ ≤ 3 / 2 := by nlinarith
  have h3 : (γ + 1) * δ ≤ 2 := by nlinarith
  have h4 : (γ + 1) * (lu - L) ≤ 2 := by nlinarith
  have h5 : 0 ≤ (γ + 1) * (lu - L) := by nlinarith
  rw [abs_le]; constructor <;> linarith

private lemma abs_integral_harmonicWalk_tailLt_sub_ten {u : ℝ} (hu : 2 ≤ u) :
    |(∫ y in (0 : ℝ)..u, harmonicWalkMeasure.real {ω | y < (harmonicWalkStep 0 ω : ℝ)}) -
      ((Real.log u) ^ 2 / 2 + (Real.eulerMascheroniConstant + 1) * Real.log u)| ≤ 10 := by
  let k : ℕ := ⌊u⌋₊
  have hk2 : 2 ≤ k := Nat.le_floor (by exact_mod_cast hu)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_le : (k : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hu_lt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hu_pos : 0 < u := by linarith
  have hint := integral_tailLt_eq_floor_add harmonicWalkMeasure (harmonicWalkStep 0) (by linarith)
  have hsum := sum_Icc_harmonicWalkMeasure_tail_eq hk1
  have hHk_sub : (harmonic (k - 1) : ℝ) + 1 / (k : ℝ) = (harmonic k : ℝ) :=
    (harmonic_real_eq_pred_add hk1).symm
  let γ : ℝ := Real.eulerMascheroniConstant
  let L : ℝ := Real.log (k : ℝ)
  let δ : ℝ := (harmonic k : ℝ) - (L + γ)
  have hγ_lo : (harmonic k : ℝ) - Real.log ((k : ℝ) + 1) < γ := by
    simpa [Real.eulerMascheroniSeq] using Real.eulerMascheroniSeq_lt_eulerMascheroniConstant k
  have hγ_hi : γ < (harmonic k : ℝ) - L := by
    simpa [Real.eulerMascheroniSeq', Nat.ne_of_gt hk1, L] using
      Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  have hlog_step : Real.log ((k : ℝ) + 1) - L ≤ 1 / (k : ℝ) := by
    dsimp only [L]; rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    exact (Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)).trans_eq
      (by field_simp [hk_pos.ne']; ring)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 / (k : ℝ) := by dsimp only [δ]; linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hδ_le1 : δ ≤ 1 := hδ_le.trans (div_le_one hk_pos |>.mpr hk_ge1)
  have hL_nn : 0 ≤ L := Real.log_nonneg hk_ge1
  have hlog_k1_le : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) :=
    (Real.log_le_sub_one_of_pos hk1_pos).trans_eq (by ring)
  have hL_le : L ≤ (k : ℝ) :=
    (Real.log_le_log hk_pos (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)).trans hlog_k1_le
  have hδL : δ * L ≤ 1 :=
    (mul_le_mul hδ_le hL_le hL_nn (by positivity)).trans_eq (by field_simp [hk_pos.ne'])
  have hγ0 : 0 < γ := by linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hγ1 : γ < 1 := by linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have h_log_u_ge : L ≤ Real.log u := Real.log_le_log hk_pos hk_le
  have h_log_u_le : Real.log u ≤ Real.log ((k : ℝ) + 1) := Real.log_le_log hu_pos hu_lt.le
  have h_log_diff_le : Real.log u - L ≤ 1 / (k : ℝ) := by linarith
  have h_sq_diff : (Real.log u) ^ 2 / 2 - L ^ 2 / 2 =
      (Real.log u - L) * (Real.log u + L) / 2 := by ring
  have h_sq_diff_nn : 0 ≤ (Real.log u) ^ 2 / 2 - L ^ 2 / 2 := by
    rw [h_sq_diff]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h_log_u_ge) (by linarith)) two_pos.le
  have h_sq_diff_le : (Real.log u) ^ 2 / 2 - L ^ 2 / 2 ≤ 1 := by
    rw [h_sq_diff]
    calc (Real.log u - L) * (Real.log u + L) / 2
        ≤ (1 / (k : ℝ)) * (2 * (k : ℝ)) / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul h_log_diff_le (by linarith) (by linarith) (by positivity)) two_pos.le
      _ = 1 := by field_simp [hk_pos.ne']
  have hH_eq : (harmonic k : ℝ) = L + γ + δ := by dsimp only [δ]; ring
  have h_alg :
      (∫ y in (0 : ℝ)..u, harmonicWalkMeasure.real {ω | y < (harmonicWalkStep 0 ω : ℝ)}) -
        ((Real.log u) ^ 2 / 2 + (γ + 1) * Real.log u) =
      (γ ^ 2 / 2 + γ + δ * L + (γ + 1) * δ + δ ^ 2 / 2) -
        ((Real.log u) ^ 2 / 2 - L ^ 2 / 2) - (γ + 1) * (Real.log u - L) -
        (∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ) ^ 2) / 2 +
        (u - (k : ℝ)) * harmonicWalkMeasure.real {ω | k < harmonicWalkStep 0 ω} := by
    rw [hint]
    dsimp only [k] at hsum hHk_sub hH_eq ⊢
    rw [hsum, show (harmonic ⌊u⌋₊ : ℝ) ^ 2 / 2 + (harmonic (⌊u⌋₊ - 1) : ℝ) -
        (∑ j ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℝ) / (j : ℝ) ^ 2) / 2 + 1 / (⌊u⌋₊ : ℝ) =
      (L + γ + δ) ^ 2 / 2 + (L + γ + δ) -
        (∑ j ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℝ) / (j : ℝ) ^ 2) / 2 by
      rw [← hH_eq, ← hHk_sub]; ring]
    ring
  dsimp only [γ] at h_alg; rw [h_alg]
  exact abs_sub_bound_ten hγ0 hγ1 hδ_pos hδ_le1 hL_nn hδL (sub_nonneg.mpr h_log_u_ge)
    (h_log_diff_le.trans (div_le_one hk_pos |>.mpr hk_ge1)) h_sq_diff_nn h_sq_diff_le
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (sum_Icc_inv_sq_le_two k)
    (mul_nonneg (sub_nonneg.mpr hk_le) measureReal_nonneg)
    (by nlinarith [measureReal_le_one_local {ω | k < harmonicWalkStep 0 ω}])

/-- Sharp $O(1)$ truncated-mean expansion for $\zeta$:
$\int_0^u \mathbf{P}(\zeta > y)\,dy = \frac{1}{2}(\ln u)^2 + (\gamma + 1)\ln u + O(1)$
uniformly on $[2, \infty)$. -/
theorem abs_integral_harmonicWalk_tailLt_sub :
    ∃ C : ℝ, ∀ u : ℝ, 2 ≤ u →
      |(∫ y in (0 : ℝ)..u, harmonicWalkMeasure.real {ω | y < (harmonicWalkStep 0 ω : ℝ)}) -
        ((Real.log u) ^ 2 / 2 + (Real.eulerMascheroniConstant + 1) * Real.log u)| ≤ C :=
  ⟨10, fun _ hu ↦ abs_integral_harmonicWalk_tailLt_sub_ten hu⟩

end TailAndTruncatedMean

/-! ### 2. Theorem 1.6(1)–(2): Mean Asymptotics and Weak Law for $J_n$ -/

section MeanAndWLLN

/-- Slowly varying truncated-mean function $\ell_J(x) = \frac{1}{2}(\ln x)^2$. -/
noncomputable def ℓ_J (x : ℝ) : ℝ := (Real.log x) ^ 2 / 2
lemma ℓ_J_def : ℓ_J = fun x : ℝ ↦ (Real.log x) ^ 2 / 2 := by rfl
@[simp] lemma ℓ_J_apply (x : ℝ) : ℓ_J x = (Real.log x) ^ 2 / 2 := by rfl

/-- $\ell_J(x) = \frac{1}{2}(\ln x)^2$ is slowly varying at $+\infty$. -/
theorem isSlowlyVarying_ℓ_J : Asymptotics.IsSlowlyVarying ℓ_J := by
  have h := (Asymptotics.isSlowlyVarying_log.mul Asymptotics.isSlowlyVarying_log).const_mul
    (by norm_num : (0 : ℝ) < 1 / 2)
  exact h.congr (Eventually.of_forall fun x ↦ by rw [ℓ_J_apply]; ring)

/-- **Theorem 1.6(1) (`\label{thm: J}`)**:
$\mathbf{E}[J_n] \sim 2n (\ln n)^{-2}$ as $n \to \infty$. -/
theorem thm_J_mean_equiv :
    (fun n : ℕ ↦ ∫ ω, (harmonicBarrierJumps n ω : ℝ) ∂harmonicWalkMeasure) ~[atTop]
      (fun n : ℕ ↦ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
  have h_base := (ProbabilityTheory.integral_barrierJumpCount_isEquivalent
    measurable_harmonicWalkStep iIndepFun_harmonicWalkStep identDistrib_harmonicWalkStep
    ae_one_le_harmonicWalkStep_zero isSlowlyVarying_ℓ_J
    sum_Icc_harmonicWalkMeasure_tail_equiv).comp_tendsto (tendsto_add_atTop_nat 1)
  have h_simp : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ℓ_J ((n + 1 : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hv : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≠ 0 :=
      (eventually_ge_atTop 2).mp (hlog.eventually_gt_atTop 0 |>.mono fun n hLn hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        positivity)
    rw [Asymptotics.isEquivalent_iff_tendsto_one hv]
    have h_nr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    have h_lr : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 + (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) /
          Real.log (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (((Real.tendsto_log_comp_add_sub_log 1).comp
            tendsto_natCast_atTop_atTop).div_atTop hlog)
      refine h0.congr' (hlog.eventually_gt_atTop 0 |>.mono fun n hLn ↦ ?_)
      field_simp [hLn.ne']; ring
    have h_div := h_nr.div (h_lr.pow 2) (by norm_num)
    rw [one_pow, div_one] at h_div
    refine h_div.congr' ((eventually_ge_atTop 2).mp (hlog.eventually_gt_atTop 0 |>.mono
      fun n hLn hn ↦ ?_))
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hLn1 : Real.log ((n : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
    dsimp only [Pi.div_apply, ℓ_J]; push_cast
    field_simp [hn0, hLn.ne', hLn1]
  simpa [Function.comp_def, harmonicBarrierJumps_def] using h_base.trans h_simp

/-- **Theorem 1.6(2) (`\label{thm: J}`, tail-probability form)**:
for every $\varepsilon > 0$, $\mathbf{P}(|J_n / \mathbf{E}[J_n] - 1| \ge \varepsilon) \to 0$. -/
theorem thm_J_wlln_abs {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ harmonicWalkMeasure.real
      {ω : HarmonicWalkSpace |
        ε ≤ |(harmonicBarrierJumps n ω : ℝ) /
          (∫ ω', (harmonicBarrierJumps n ω' : ℝ) ∂harmonicWalkMeasure) - 1|})
      atTop (𝓝 0) := by
  have h := (ProbabilityTheory.tendsto_measureReal_abs_barrierJumpCount_div_integral_sub_one
    measurable_harmonicWalkStep iIndepFun_harmonicWalkStep identDistrib_harmonicWalkStep
    ae_one_le_harmonicWalkStep_zero isSlowlyVarying_ℓ_J sum_Icc_harmonicWalkMeasure_tail_equiv
    hε).comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def, harmonicBarrierJumps_def] using h

/-- **Theorem 1.6(2) (`\label{thm: J}`, weak law of large numbers)**:
$J_n / \mathbf{E}[J_n] \stackrel{p}{\longrightarrow} 1$ (`TendstoInMeasure`). -/
theorem thm_J_wlln :
    TendstoInMeasure harmonicWalkMeasure
      (fun (n : ℕ) (ω : HarmonicWalkSpace) ↦
        (harmonicBarrierJumps n ω : ℝ) /
          ∫ ω', (harmonicBarrierJumps n ω' : ℝ) ∂harmonicWalkMeasure)
      atTop (fun _ ↦ (1 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  simpa [Real.norm_eq_abs] using thm_J_wlln_abs hε

end MeanAndWLLN

/-! ### 3. Repaired Theorem 1.6(3): Second-Order Centering and Cauchy Limit -/

section RepairedLimit

/-- Positive spatial scale $c_J(x) = x \ln x$ (clamped at $x \ge e^4$ for global positivity). -/
noncomputable def c_J (x : ℝ) : ℝ := max x 1 * Real.log (max x (Real.exp 4))
lemma c_J_def : c_J = fun x : ℝ ↦ max x 1 * Real.log (max x (Real.exp 4)) := by rfl
@[simp] lemma c_J_apply (x : ℝ) : c_J x = max x 1 * Real.log (max x (Real.exp 4)) := by rfl

/-- Second-order centering function
$b_{J,\mathrm{good}}(x) = \frac{2x}{(\ln x)^2} + \frac{4x\ln\ln x - 4(1 + \ln 2)x}{(\ln x)^3}$
(clamped at $1$ below $e^4$). -/
noncomputable def b_J_good (x : ℝ) : ℝ :=
  max (2 * x / (Real.log (max x (Real.exp 4))) ^ 2 +
    (4 * x * Real.log (Real.log (max x (Real.exp 4))) - 4 * (1 + Real.log 2) * x) /
      (Real.log (max x (Real.exp 4))) ^ 3) 1
lemma b_J_good_def :
    b_J_good = fun x : ℝ ↦ max (2 * x / (Real.log (max x (Real.exp 4))) ^ 2 +
      (4 * x * Real.log (Real.log (max x (Real.exp 4))) - 4 * (1 + Real.log 2) * x) /
        (Real.log (max x (Real.exp 4))) ^ 3) 1 := by rfl
@[simp] lemma b_J_good_apply (x : ℝ) :
    b_J_good x = max (2 * x / (Real.log (max x (Real.exp 4))) ^ 2 +
      (4 * x * Real.log (Real.log (max x (Real.exp 4))) - 4 * (1 + Real.log 2) * x) /
        (Real.log (max x (Real.exp 4))) ^ 3) 1 := by rfl

/-- Norming function $a_J(x) = \frac{4x}{(\ln x)^3}$ (clamped at $1$ below $e^4$). -/
noncomputable def a_J (x : ℝ) : ℝ :=
  max (4 * x / (Real.log (max x (Real.exp 4))) ^ 3) 1
lemma a_J_def : a_J = fun x : ℝ ↦ max (4 * x / (Real.log (max x (Real.exp 4))) ^ 3) 1 := by rfl
@[simp] lemma a_J_apply (x : ℝ) :
    a_J x = max (4 * x / (Real.log (max x (Real.exp 4))) ^ 3) 1 := by rfl

/-- Shifted centering `b_tilde x = b_J_good (x - 1)` matching `J_n = M_{n+1}`. -/
noncomputable def b_tilde (x : ℝ) : ℝ := b_J_good (x - 1)
lemma b_tilde_def : b_tilde = fun x : ℝ ↦ b_J_good (x - 1) := by rfl
@[simp] lemma b_tilde_apply (x : ℝ) : b_tilde x = b_J_good (x - 1) := by rfl

/-- Shifted norming `a_tilde x = a_J (x - 1)` matching `J_n = M_{n+1}`. -/
noncomputable def a_tilde (x : ℝ) : ℝ := a_J (x - 1)
lemma a_tilde_def : a_tilde = fun x : ℝ ↦ a_J (x - 1) := by rfl
@[simp] lemma a_tilde_apply (x : ℝ) : a_tilde x = a_J (x - 1) := by rfl

/-- Global lower bound `4 ≤ c_J x` on all `ℝ`. -/
theorem four_le_c_J (x : ℝ) : 4 ≤ c_J x := by
  have hx1 : 1 ≤ max x 1 := le_max_right x 1
  have hL : 4 ≤ Real.log (max x (Real.exp 4)) := calc
    (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
    _ ≤ Real.log (max x (Real.exp 4)) := Real.log_le_log (Real.exp_pos 4) (le_max_right _ _)
  rw [c_J_apply]; nlinarith
/-- Strict positivity `0 < c_J x` on all `ℝ`. -/
theorem c_J_pos (x : ℝ) : 0 < c_J x := by linarith [four_le_c_J x]
/-- Global lower bound `1 ≤ b_J_good x` on all `ℝ`. -/
theorem one_le_b_J_good (x : ℝ) : 1 ≤ b_J_good x := by rw [b_J_good_apply]; exact le_max_right _ _
/-- Strict positivity `0 < b_J_good x` on all `ℝ`. -/
theorem b_J_good_pos (x : ℝ) : 0 < b_J_good x := zero_lt_one.trans_le (one_le_b_J_good x)
/-- Global lower bound `1 ≤ a_J x` on all `ℝ`. -/
theorem one_le_a_J (x : ℝ) : 1 ≤ a_J x := by rw [a_J_apply]; exact le_max_right _ _
/-- Strict positivity `0 < a_J x` on all `ℝ`. -/
theorem a_J_pos (x : ℝ) : 0 < a_J x := zero_lt_one.trans_le (one_le_a_J x)

private lemma one_lt_exp_four : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
private lemma c_J_eq_of_ge {x : ℝ} (hx : Real.exp 4 ≤ x) : c_J x = x * Real.log x := by
  rw [c_J_apply, max_eq_left (one_lt_exp_four.le.trans hx), max_eq_left hx]

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
  (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp
    Real.tendsto_log_atTop).congr fun _ ↦ by simp [Real.rpow_one]

private lemma tendsto_log_log_sq_div_log_atTop :
    Tendsto (fun x : ℝ ↦ (Real.log (Real.log x)) ^ 2 / Real.log x) atTop (𝓝 0) := by
  have h1 := ((isLittleO_log_rpow_atTop
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
  have hsq : Tendsto (fun x : ℝ ↦ (Real.log (Real.log x) / (Real.log x) ^ (1 / 2 : ℝ)) ^ 2)
      atTop (𝓝 0) := by simpa using h1.pow 2
  refine hsq.congr' (Real.tendsto_log_atTop.eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [div_pow, ← Real.rpow_natCast (Real.log x ^ (1 / 2 : ℝ)), ← Real.rpow_mul hx.le]; norm_num

private lemma tendsto_x_div_log_sq_atTop :
    Tendsto (fun x : ℝ ↦ x / (Real.log x) ^ 2) atTop atTop := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hsq : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using h1.pow 2
    refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)), ← Real.rpow_mul hx.le]; norm_num
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ 2 / x :=
    (eventually_gt_atTop (0 : ℝ)).mp (Real.tendsto_log_atTop.eventually_gt_atTop 0 |>.mono
      fun _ hL hx ↦ div_pos (sq_pos_of_pos hL) hx)
  exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsq, hpos⟩)).congr
    fun _ ↦ inv_div _ _

private noncomputable def epsJ (y : ℝ) : ℝ :=
  (2 * Real.log (Real.log y) - 2 * (1 + Real.log 2)) / Real.log y

private noncomputable def deltaJ (y : ℝ) : ℝ :=
  (-2 * Real.log (Real.log y) + Real.log 2 + Real.log (1 + epsJ y)) / Real.log y

private lemma tendsto_epsJ : Tendsto epsJ atTop (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ ↦
      2 * (Real.log (Real.log y) / Real.log y) - (2 * (1 + Real.log 2)) / Real.log y)
      atTop (𝓝 0) := by
    simpa using (tendsto_log_log_div_log_atTop.const_mul 2).sub
      ((tendsto_const_nhds (x := 2 * (1 + Real.log 2))).div_atTop Real.tendsto_log_atTop)
  refine h0.congr' (Real.tendsto_log_atTop.eventually_gt_atTop 0 |>.mono fun y hLy ↦ ?_)
  dsimp only [epsJ]; field_simp [hLy.ne']

private lemma tendsto_log_one_add_epsJ :
    Tendsto (fun y : ℝ ↦ Real.log (1 + epsJ y)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    ((Real.continuousAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)).tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_epsJ))

private lemma tendsto_deltaJ : Tendsto deltaJ atTop (𝓝 0) := by
  have h0 : Tendsto (fun y : ℝ ↦ (-2) * (Real.log (Real.log y) / Real.log y) +
      (Real.log 2 + Real.log (1 + epsJ y)) / Real.log y) atTop (𝓝 0) := by
    simpa using (tendsto_log_log_div_log_atTop.const_mul (-2)).add
      (((tendsto_const_nhds (x := Real.log 2)).add tendsto_log_one_add_epsJ).div_atTop
        Real.tendsto_log_atTop)
  refine h0.congr' (Real.tendsto_log_atTop.eventually_gt_atTop 0 |>.mono fun y hLy ↦ ?_)
  dsimp only [deltaJ]; field_simp [hLy.ne']; ring

private lemma tendsto_b_J_good_atTop : Tendsto b_J_good atTop atTop := by
  have hL_top := Real.tendsto_log_atTop
  refine tendsto_atTop_mono' atTop ?_ tendsto_x_div_log_sq_atTop
  filter_upwards [eventually_ge_atTop (Real.exp 4), hL_top.eventually_gt_atTop 0,
    tendsto_epsJ.eventually (lt_mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 0))] with x hx hLx hε
  have h_eq : 2 * x / (Real.log x) ^ 2 +
      (4 * x * Real.log (Real.log x) - 4 * (1 + Real.log 2) * x) / (Real.log x) ^ 3 =
      (2 * x / (Real.log x) ^ 2) * (1 + epsJ x) := by
    dsimp only [epsJ]; field_simp [hLx.ne']; ring
  rw [b_J_good_apply, max_eq_left hx]
  refine le_trans ?_ (le_max_left _ _)
  rw [h_eq]
  have hx0 : 0 ≤ x / (Real.log x) ^ 2 :=
    div_nonneg ((Real.exp_pos 4).le.trans hx) (sq_nonneg _)
  nlinarith [show 2 * x / (Real.log x) ^ 2 * (1 + epsJ x) =
    (x / (Real.log x) ^ 2) * (2 * (1 + epsJ x)) by ring]

private lemma eventually_b_J_good_eq :
    ∀ᶠ x : ℝ in atTop, b_J_good x = (2 * x / (Real.log x) ^ 2) * (1 + epsJ x) := by
  filter_upwards [eventually_ge_atTop (Real.exp 4),
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    tendsto_b_J_good_atTop.eventually_gt_atTop 1] with x hx hLx hb1
  have h_eq : 2 * x / (Real.log x) ^ 2 +
      (4 * x * Real.log (Real.log x) - 4 * (1 + Real.log 2) * x) / (Real.log x) ^ 3 =
      (2 * x / (Real.log x) ^ 2) * (1 + epsJ x) := by
    dsimp only [epsJ]; field_simp [hLx.ne']; ring
  rw [b_J_good_apply, max_eq_left hx] at hb1 ⊢
  rw [max_eq_left (lt_of_not_ge (fun hle ↦ by simp [max_eq_right hle] at hb1)).le, h_eq]

private lemma eventually_a_J_eq :
    ∀ᶠ x : ℝ in atTop, a_J x = 4 * x / (Real.log x) ^ 3 := by
  have hL_top := Real.tendsto_log_atTop
  have h_top : Tendsto (fun x : ℝ ↦ 4 * x / (Real.log x) ^ 3) atTop atTop := by
    have h_inv : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 3 / x) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
      have hc : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 3 : ℝ)) ^ 3) atTop (𝓝 0) := by
        simpa using h1.pow 3
      refine hc.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)), ← Real.rpow_mul hx.le]; norm_num
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ 3 / x :=
      (eventually_gt_atTop (0 : ℝ)).mp (hL_top.eventually_gt_atTop 0 |>.mono
        fun _ hL hx ↦ div_pos (pow_pos hL 3) hx)
    have h_div := (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨h_inv, hpos⟩)).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
    exact h_div.congr fun x ↦ by dsimp only [Function.comp_apply]; rw [inv_div]; ring
  filter_upwards [eventually_ge_atTop (Real.exp 4), h_top.eventually_ge_atTop 1] with x hx ha1
  rw [a_J_apply, max_eq_left hx, max_eq_left ha1]

private lemma eventually_log_b_J_good :
    (∀ᶠ y : ℝ in atTop, Real.log (b_J_good y) = Real.log y * (1 + deltaJ y)) ∧
    (∀ᶠ y : ℝ in atTop,
      Real.log (Real.log (b_J_good y)) = Real.log (Real.log y) + Real.log (1 + deltaJ y)) := by
  have hlog_eq : ∀ᶠ y : ℝ in atTop, Real.log (b_J_good y) = Real.log y * (1 + deltaJ y) := by
    filter_upwards [eventually_b_J_good_eq, eventually_gt_atTop (0 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop 0,
      tendsto_epsJ.eventually (lt_mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 0))] with
        y hby hy hLy hεy
    have h1ε : 0 < 1 + epsJ y := by linarith
    have h2y_ne : 2 * y / (Real.log y) ^ 2 ≠ 0 := by positivity
    rw [hby, Real.log_mul h2y_ne h1ε.ne', Real.log_div (by positivity) (sq_pos_of_pos hLy).ne',
      Real.log_mul (by norm_num) hy.ne', Real.log_pow, Nat.cast_ofNat]
    dsimp only [deltaJ]; field_simp [hLy.ne']; ring
  have hlog2_eq : ∀ᶠ y : ℝ in atTop,
      Real.log (Real.log (b_J_good y)) = Real.log (Real.log y) + Real.log (1 + deltaJ y) := by
    filter_upwards [hlog_eq, Real.tendsto_log_atTop.eventually_gt_atTop 0,
      tendsto_deltaJ.eventually (lt_mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 0))] with
        y hby hLy hδy
    have h1δ : 0 < 1 + deltaJ y := by linarith
    rw [hby, Real.log_mul hLy.ne' h1δ.ne']
  exact ⟨hlog_eq, hlog2_eq⟩

/-- First-order scale calibration for $c_J$:
$\lim_{x \to \infty} x \mathbf{P}(\zeta \ge c_J(x)) = 1$. -/
theorem tendsto_c_J_mul_tail_ge :
    Tendsto (fun x : ℝ ↦ x * harmonicWalkMeasure.real {ω | c_J x ≤ (harmonicWalkStep 0 ω : ℝ)})
      atTop (𝓝 1) := by
  have hc_top : Tendsto c_J atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (Real.exp 4)] with x hx
    have hx1 : 1 ≤ x := one_lt_exp_four.le.trans hx
    have hLx : 4 ≤ Real.log x := calc
      (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 4) hx
    dsimp only [id_eq]; rw [c_J_eq_of_ge hx]; nlinarith
  let m : ℝ → ℕ := fun x ↦ ⌈c_J x⌉₊
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_atTop.mpr fun N ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hc_top.eventually_ge_atTop (N : ℝ))
    exact ⟨M, fun x hx ↦ Nat.cast_le.mp ((hM x hx).trans (Nat.le_ceil _))⟩
  have hv_tail : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ≠ 0 :=
    (eventually_ge_atTop 2).mono fun n hn ↦
      div_ne_zero (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
        (Nat.cast_ne_zero.mpr (by omega))
  have htail := equiv_div_one (harmonicWalkMeasure_real_tail_equiv.comp_tendsto hm_top)
    (hm_top.eventually hv_tail)
  have h_cm : Tendsto (fun x : ℝ ↦ c_J x / (m x : ℝ)) atTop (𝓝 1) := by
    have h_lo : Tendsto (fun x : ℝ ↦ c_J x / (c_J x + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ ↦ (1 + (c_J x)⁻¹)⁻¹) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.comp hc_top)).inv₀ (by norm_num)
      refine h0.congr' (hc_top.eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_)
      field_simp [hx.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo tendsto_const_nhds
      (hc_top.eventually_gt_atTop 0 |>.mono fun x hx ↦
        div_le_div_of_nonneg_left hx.le (by positivity) (Nat.ceil_lt_add_one hx.le).le)
      (hc_top.eventually_gt_atTop 0 |>.mono fun x hx ↦
        (div_le_one (hx.trans_le (Nat.le_ceil _))).mpr (Nat.le_ceil _))
  have h_log_m : Tendsto (fun x : ℝ ↦ Real.log (m x : ℝ) / Real.log (c_J x)) atTop (𝓝 1) := by
    have h_hi : Tendsto (fun x : ℝ ↦ Real.log (c_J x + 1) / Real.log (c_J x)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ ↦ 1 + (Real.log (c_J x + 1) - Real.log (c_J x)) /
          Real.log (c_J x)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (((Real.tendsto_log_comp_add_sub_log 1).comp hc_top).div_atTop
            (Real.tendsto_log_atTop.comp hc_top))
      refine h0.congr' ((Real.tendsto_log_atTop.comp hc_top).eventually_gt_atTop 0 |>.mono
        fun x hx ↦ ?_)
      dsimp only [Function.comp_apply] at hx ⊢; field_simp [hx.ne']; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_hi
      (hc_top.eventually_gt_atTop 1 |>.mono fun x hx ↦ (one_le_div (Real.log_pos hx)).mpr
        (Real.log_le_log (zero_lt_one.trans hx) (Nat.le_ceil _)))
      (hc_top.eventually_gt_atTop 1 |>.mono fun x hx ↦ div_le_div_of_nonneg_right
        (Real.log_le_log (zero_lt_one.trans (hx.trans_le (Nat.le_ceil _)))
          (Nat.ceil_lt_add_one (zero_le_one.trans hx.le)).le) (Real.log_pos hx).le)
  have h_log_c : Tendsto (fun x : ℝ ↦ Real.log (c_J x) / Real.log x) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ 1 + Real.log (Real.log x) / Real.log x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_log_log_div_log_atTop
    refine h0.congr' (eventually_ge_atTop (Real.exp 4) |>.mp
      (Real.tendsto_log_atTop.eventually_gt_atTop 0 |>.mono fun x hLx hx ↦ ?_))
    dsimp only; rw [c_J_eq_of_ge hx, Real.log_mul ((Real.exp_pos 4).trans_le hx).ne' hLx.ne']
    field_simp [hLx.ne']
  have hprod := ((htail.mul h_cm).mul h_log_m).mul h_log_c
  rw [one_mul, one_mul, one_mul] at hprod
  refine hprod.congr' (eventually_ge_atTop (Real.exp 4) |>.mp
    (Real.tendsto_log_atTop.eventually_gt_atTop 0 |>.mp
      (hc_top.eventually_gt_atTop 1 |>.mono fun x hcx hLx hx ↦ ?_)))
  have hm_pos : (0 : ℝ) < (m x : ℝ) := zero_lt_one.trans (hcx.trans_le (Nat.le_ceil _))
  have hLm_ne : Real.log (m x : ℝ) ≠ 0 := (Real.log_pos (hcx.trans_le (Nat.le_ceil _))).ne'
  have hLc_ne : Real.log (c_J x) ≠ 0 := (Real.log_pos hcx).ne'
  have hset : {ω : HarmonicWalkSpace | c_J x ≤ (harmonicWalkStep 0 ω : ℝ)} =
      {ω : HarmonicWalkSpace | m x ≤ harmonicWalkStep 0 ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, m, Nat.ceil_le]
  dsimp only [Function.comp_apply, Pi.div_apply]; rw [hset]
  calc (harmonicWalkMeasure.real {ω | m x ≤ harmonicWalkStep 0 ω} /
        (Real.log (m x : ℝ) / (m x : ℝ))) * (c_J x / (m x : ℝ)) *
        (Real.log (m x : ℝ) / Real.log (c_J x)) * (Real.log (c_J x) / Real.log x)
      = harmonicWalkMeasure.real {ω | m x ≤ harmonicWalkStep 0 ω} * (c_J x / Real.log x) := by
        field_simp [hm_pos.ne', hLm_ne, hLc_ne, hLx.ne']
    _ = x * harmonicWalkMeasure.real {ω | m x ≤ harmonicWalkStep 0 ω} := by
        rw [c_J_eq_of_ge hx]; field_simp [hLx.ne']

/-- Second-order centering limit for `b_J_good` and `c_J`:
$(x - \varphi(b_{J,\mathrm{good}}(x)) + \gamma c_J(b_{J,\mathrm{good}}(x))) /
  c_J(b_{J,\mathrm{good}}(x)) \to 0$. -/
theorem tendsto_center_b_J_good :
    Tendsto (fun x : ℝ ↦
      (x - cauchyDrift harmonicWalkMeasure (harmonicWalkStep 0) c_J (b_J_good x) +
        Real.eulerMascheroniConstant * c_J (b_J_good x)) / c_J (b_J_good x))
      atTop (𝓝 0) := by
  let m_star : ℝ → ℝ := fun u ↦
    ∫ z in (0 : ℝ)..u, harmonicWalkMeasure.real {ω | z < (harmonicWalkStep 0 ω : ℝ)}
  obtain ⟨hlog_eq, hlog2_eq⟩ := eventually_log_b_J_good
  have hL_top := Real.tendsto_log_atTop
  have h_log1ε := tendsto_log_one_add_epsJ
  have h_log1δ : Tendsto (fun y : ℝ ↦ Real.log (1 + deltaJ y)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.continuousAt_log
      (by norm_num : (1 + (0 : ℝ)) ≠ 0)).tendsto.comp
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_deltaJ))
  have h_Lεδ : Tendsto (fun y : ℝ ↦ Real.log y * epsJ y * deltaJ y) atTop (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ -4 * ((Real.log (Real.log y)) ^ 2 / Real.log y) +
        2 * (Real.log 2 + Real.log (1 + epsJ y) + 2 * (1 + Real.log 2)) *
          (Real.log (Real.log y) / Real.log y) -
        2 * (1 + Real.log 2) * (Real.log 2 + Real.log (1 + epsJ y)) / Real.log y)
        atTop (𝓝 0) := by
      have t1 := tendsto_log_log_sq_div_log_atTop.const_mul (-4)
      have tc : Tendsto (fun y : ℝ ↦
            2 * (Real.log 2 + Real.log (1 + epsJ y) + 2 * (1 + Real.log 2)))
          atTop (𝓝 (2 * (Real.log 2 + 0 + 2 * (1 + Real.log 2)))) :=
        (((tendsto_const_nhds (x := Real.log 2)).add h_log1ε).add tendsto_const_nhds).const_mul 2
      have t3 := (((tendsto_const_nhds (x := Real.log 2)).add h_log1ε).const_mul
        (2 * (1 + Real.log 2))).div_atTop hL_top
      simpa using (t1.add (tc.mul tendsto_log_log_div_log_atTop)).sub t3
    refine h0.congr' (hL_top.eventually_gt_atTop 0 |>.mono fun y hLy ↦ ?_)
    dsimp only [epsJ, deltaJ]; field_simp [hLy.ne']; ring
  have h_pieceA : Tendsto (fun y : ℝ ↦
      y / (b_J_good y * Real.log (b_J_good y)) - (Real.log y / 2 + 1 + Real.log 2 / 2))
      atTop (𝓝 0) := by
    have h_num : Tendsto (fun y : ℝ ↦ -Real.log (1 + epsJ y) - Real.log y * epsJ y * deltaJ y -
        (2 + Real.log 2) * (epsJ y + deltaJ y + epsJ y * deltaJ y)) atTop (𝓝 0) := by
      have t3 := ((tendsto_epsJ.add tendsto_deltaJ).add
        (tendsto_epsJ.mul tendsto_deltaJ)).const_mul (2 + Real.log 2)
      simpa using (h_log1ε.neg.sub h_Lεδ).sub t3
    have h_den : Tendsto (fun y : ℝ ↦ 2 * (1 + epsJ y) * (1 + deltaJ y)) atTop (𝓝 2) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_epsJ).const_mul 2).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_deltaJ)
    have h_quot := h_num.div h_den (by norm_num)
    rw [zero_div] at h_quot
    refine h_quot.congr' (eventually_b_J_good_eq.mp (hlog_eq.mp
      (hL_top.eventually_gt_atTop 0 |>.mp
      (tendsto_epsJ.eventually (lt_mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 0)) |>.mp
      (tendsto_deltaJ.eventually (lt_mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 0)) |>.mono
        fun y hδy hεy hLy hlog hby ↦ ?_)))))
    have h1ε : 1 + epsJ y ≠ 0 := by linarith
    have h1δ : 1 + deltaJ y ≠ 0 := by linarith
    have h_y0 : y ≠ 0 := by by_contra hy0; rw [hy0, Real.log_zero] at hLy; linarith
    have hLεδ : Real.log y * (epsJ y + deltaJ y) = -2 - Real.log 2 + Real.log (1 + epsJ y) := by
      dsimp only [epsJ, deltaJ]; field_simp [hLy.ne']; ring
    dsimp only [Pi.div_apply]; rw [hlog, hby]
    have hlhs : y / (2 * y / Real.log y ^ 2 * (1 + epsJ y) * (Real.log y * (1 + deltaJ y))) -
        (Real.log y / 2 + 1 + Real.log 2 / 2) =
        (Real.log y - (Real.log y + 2 + Real.log 2) *
          (1 + (epsJ y + deltaJ y) + epsJ y * deltaJ y)) / (2 * (1 + epsJ y) * (1 + deltaJ y)) :=
      by field_simp [h_y0, hLy.ne', h1ε, h1δ]; ring
    rw [hlhs]; congr 1
    calc -Real.log (1 + epsJ y) - Real.log y * epsJ y * deltaJ y -
          (2 + Real.log 2) * (epsJ y + deltaJ y + epsJ y * deltaJ y)
        = Real.log y - (Real.log y + 2 + Real.log 2) - (-2 - Real.log 2 + Real.log (1 + epsJ y)) -
            Real.log y * epsJ y * deltaJ y -
            (2 + Real.log 2) * (epsJ y + deltaJ y + epsJ y * deltaJ y) := by ring
      _ = Real.log y - (Real.log y + 2 + Real.log 2) *
            (1 + (epsJ y + deltaJ y) + epsJ y * deltaJ y) := by rw [← hLεδ]; ring
  obtain ⟨C, hC⟩ := abs_integral_harmonicWalk_tailLt_sub
  have hb_top := tendsto_b_J_good_atTop
  have h_log_b_top := hL_top.comp hb_top
  have h_pieceB1 : Tendsto (fun y : ℝ ↦
      (m_star (c_J (b_J_good y)) - ((Real.log (c_J (b_J_good y))) ^ 2 / 2 +
        (Real.eulerMascheroniConstant + 1) * Real.log (c_J (b_J_good y)))) /
        Real.log (b_J_good y)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop h_log_b_top :
          Tendsto (fun y : ℝ ↦ |C| / Real.log (b_J_good y)) atTop (𝓝 0))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hb_top.eventually_ge_atTop (Real.exp 4),
      h_log_b_top.eventually_gt_atTop 0] with y hby hLby
    dsimp only [Function.comp_apply] at hLby
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLby]; dsimp only [m_star]
    exact div_le_div_of_nonneg_right
      ((hC _ (by linarith [four_le_c_J (b_J_good y)])).trans (le_abs_self C)) hLby.le
  have h_pieceB2 : Tendsto (fun y : ℝ ↦
      (((Real.log (c_J (b_J_good y))) ^ 2 / 2 +
        (Real.eulerMascheroniConstant + 1) * Real.log (c_J (b_J_good y))) -
        Real.eulerMascheroniConstant * Real.log (b_J_good y)) / Real.log (b_J_good y) -
        (Real.log y / 2 + 1 + Real.log 2 / 2)) atTop (𝓝 0) := by
    have h_rem : Tendsto (fun y : ℝ ↦
        ((Real.log (Real.log (b_J_good y))) ^ 2 / 2 +
          (Real.eulerMascheroniConstant + 1) * Real.log (Real.log (b_J_good y))) /
          Real.log (b_J_good y)) atTop (𝓝 0) := by
      have h0 := (tendsto_log_log_sq_div_log_atTop.div_const 2).add
        (tendsto_log_log_div_log_atTop.const_mul (Real.eulerMascheroniConstant + 1))
      simp only [zero_div, mul_zero, add_zero] at h0
      refine (h0.comp hb_top).congr' (h_log_b_top.eventually_gt_atTop 0 |>.mono fun y hLby ↦ ?_)
      dsimp only [Function.comp_apply] at hLby ⊢; field_simp [hLby.ne']
    have h_all := ((h_log1ε.div_const 2).add h_log1δ).add h_rem
    simp only [zero_div, add_zero] at h_all
    refine h_all.congr' (hb_top.eventually_ge_atTop (Real.exp 4) |>.mp
      (h_log_b_top.eventually_gt_atTop 0 |>.mp (hlog_eq.mp (hlog2_eq.mp
        (tendsto_epsJ.eventually (lt_mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 0)) |>.mp
        (hL_top.eventually_gt_atTop 0 |>.mono fun y hLy hεy hlog2 hlog1 hLby hby ↦ ?_))))))
    dsimp only [Function.comp_apply] at hLby
    have h_c_log : Real.log (c_J (b_J_good y)) =
        Real.log (b_J_good y) + Real.log (Real.log (b_J_good y)) := by
      rw [c_J_eq_of_ge hby, Real.log_mul (b_J_good_pos y).ne' hLby.ne']
    dsimp only; rw [h_c_log]
    have h_split : ((Real.log (b_J_good y) + Real.log (Real.log (b_J_good y))) ^ 2 / 2 +
        (Real.eulerMascheroniConstant + 1) *
          (Real.log (b_J_good y) + Real.log (Real.log (b_J_good y))) -
        Real.eulerMascheroniConstant * Real.log (b_J_good y)) / Real.log (b_J_good y) =
        Real.log (b_J_good y) / 2 + Real.log (Real.log (b_J_good y)) + 1 +
          ((Real.log (Real.log (b_J_good y))) ^ 2 / 2 +
            (Real.eulerMascheroniConstant + 1) * Real.log (Real.log (b_J_good y))) /
            Real.log (b_J_good y) := by field_simp [hLby.ne']; ring
    rw [h_split, hlog2, hlog1]
    have hLδ' : Real.log y * deltaJ y =
        -2 * Real.log (Real.log y) + Real.log 2 + Real.log (1 + epsJ y) := by
      dsimp only [deltaJ]; field_simp [hLy.ne']
    have h_Lδ : Real.log y * (1 + deltaJ y) / 2 +
        (Real.log (Real.log y) + Real.log (1 + deltaJ y)) + 1 -
        (Real.log y / 2 + 1 + Real.log 2 / 2) =
        Real.log (1 + epsJ y) / 2 + Real.log (1 + deltaJ y) := by
      linarith [show Real.log y * (1 + deltaJ y) / 2 =
        Real.log y / 2 + Real.log y * deltaJ y / 2 by ring]
    linarith
  have h_tot := h_pieceA.sub (h_pieceB1.add h_pieceB2)
  simp only [sub_zero, add_zero] at h_tot
  refine h_tot.congr' (hb_top.eventually_ge_atTop (Real.exp 4) |>.mp
    (h_log_b_top.eventually_gt_atTop 0 |>.mono fun y hLby hby ↦ ?_))
  dsimp only [Function.comp_apply] at hLby; dsimp only
  rw [cauchyDrift_apply, c_J_eq_of_ge hby]
  change _ = (y - b_J_good y * m_star (b_J_good y * Real.log (b_J_good y)) +
      Real.eulerMascheroniConstant * (b_J_good y * Real.log (b_J_good y))) /
    (b_J_good y * Real.log (b_J_good y))
  have hby_ne := (b_J_good_pos y).ne'
  field_simp [hby_ne, hLby.ne']; ring

private lemma tendsto_c_J_b_J_good_div_id :
    Tendsto (fun x : ℝ ↦ c_J (b_J_good x) / x) atTop (𝓝 0) := by
  have hnum : Tendsto (fun x : ℝ ↦ 2 * (1 + epsJ x) * (1 + deltaJ x)) atTop (𝓝 2) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_epsJ).const_mul 2).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_deltaJ)
  refine (hnum.div_atTop Real.tendsto_log_atTop).congr' (eventually_gt_atTop (0 : ℝ) |>.mp
    (Real.tendsto_log_atTop.eventually_gt_atTop 0 |>.mp
    (tendsto_b_J_good_atTop.eventually_ge_atTop (Real.exp 4) |>.mp (eventually_b_J_good_eq.mp
      (eventually_log_b_J_good.1.mono fun x hlog hby hb_ge hLx hx ↦ ?_)))))
  dsimp only; rw [c_J_eq_of_ge hb_ge, hlog, hby]; field_simp [hx.ne', hLx.ne']

/-- First-order drift equivalence for `b_J_good`:
$\varphi(b_{J,\mathrm{good}}(x)) \sim x$ as $x \to \infty$. -/
theorem cauchyDrift_b_J_good_isEquivalent :
    (fun x : ℝ ↦ cauchyDrift harmonicWalkMeasure (harmonicWalkStep 0) c_J (b_J_good x))
      ~[atTop] id := by
  change (fun x : ℝ ↦ cauchyDrift harmonicWalkMeasure (harmonicWalkStep 0) c_J (b_J_good x))
    ~[atTop] (fun x : ℝ ↦ x)
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')]
  have hlim : Tendsto (fun x : ℝ ↦ 1 + (c_J (b_J_good x) / x) *
      (Real.eulerMascheroniConstant -
        (x - cauchyDrift harmonicWalkMeasure (harmonicWalkStep 0) c_J (b_J_good x) +
          Real.eulerMascheroniConstant * c_J (b_J_good x)) / c_J (b_J_good x)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_c_J_b_J_good_div_id.mul (tendsto_const_nhds.sub tendsto_center_b_J_good))
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [Pi.div_apply]; have hc := (c_J_pos (b_J_good x)).ne'
  field_simp [hx.ne', hc]; ring

/-- Norming asymptotic for `a_J`:
$a_J(x) \sim x^{-1} b_{J,\mathrm{good}}(x) c_J(b_{J,\mathrm{good}}(x))$. -/
theorem a_J_isEquivalent :
    a_J ~[atTop] (fun x : ℝ ↦ x⁻¹ * b_J_good x * c_J (b_J_good x)) := by
  have hv : ∀ᶠ x : ℝ in atTop, x⁻¹ * b_J_good x * c_J (b_J_good x) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
      mul_ne_zero (mul_ne_zero (inv_ne_zero hx.ne') (b_J_good_pos x).ne') (c_J_pos _).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hv]
  have hlim : Tendsto (fun x : ℝ ↦ ((1 + epsJ x) ^ 2 * (1 + deltaJ x))⁻¹) atTop (𝓝 1) := by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_epsJ).pow 2).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_deltaJ)).inv₀ (by norm_num)
  refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mp
    (Real.tendsto_log_atTop.eventually_gt_atTop 0 |>.mp
    (tendsto_b_J_good_atTop.eventually_ge_atTop (Real.exp 4) |>.mp (eventually_b_J_good_eq.mp
      (eventually_a_J_eq.mp (eventually_log_b_J_good.1.mp
      (tendsto_epsJ.eventually (lt_mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 0)) |>.mp
      (tendsto_deltaJ.eventually (lt_mem_nhds (by norm_num : (-(1 / 2 : ℝ)) < 0)) |>.mono
        fun x hδx hεx hlog ha_eq hb_eq hb_ge hLx hx ↦ ?_))))))))
  have h1ε : 1 + epsJ x ≠ 0 := by linarith
  have h1δ : 1 + deltaJ x ≠ 0 := by linarith
  dsimp only [Pi.div_apply]; rw [ha_eq, c_J_eq_of_ge hb_ge, hlog, hb_eq]
  field_simp [hx.ne', hLx.ne', h1ε, h1δ]; ring

/-- Second-order centering limit for `b_tilde`:
$(x - \varphi(\tilde{b}(x)) + \gamma c_J(\tilde{b}(x))) / c_J(\tilde{b}(x)) \to 0$. -/
theorem tendsto_center_b_tilde :
    Tendsto (fun x : ℝ ↦
      (x - cauchyDrift harmonicWalkMeasure (harmonicWalkStep 0) c_J (b_tilde x) +
        Real.eulerMascheroniConstant * c_J (b_tilde x)) / c_J (b_tilde x))
      atTop (𝓝 0) := by
  have hsub : Tendsto (fun x : ℝ ↦ x - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  have hc_top : Tendsto (fun x : ℝ ↦ c_J (b_tilde x)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_b_J_good_atTop.comp hsub)
    filter_upwards [(tendsto_b_J_good_atTop.comp hsub).eventually_ge_atTop (Real.exp 4)] with x hx
    dsimp only [Function.comp_apply, b_tilde] at hx ⊢; rw [c_J_eq_of_ge hx]
    have hL : 4 ≤ Real.log (b_J_good (x - 1)) :=
      (Real.log_exp 4).symm.trans_le (Real.log_le_log (Real.exp_pos 4) hx)
    nlinarith [b_J_good_pos (x - 1)]
  have h1 := (tendsto_center_b_J_good.comp hsub).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hc_top)
  rw [add_zero] at h1
  refine h1.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply, b_tilde]; field_simp [(c_J_pos (b_J_good (x - 1))).ne']; ring

/-- First-order drift equivalence for `b_tilde`:
$\varphi(\tilde{b}(x)) \sim x$ as $x \to \infty$. -/
theorem cauchyDrift_b_tilde_isEquivalent :
    (fun x : ℝ ↦ cauchyDrift harmonicWalkMeasure (harmonicWalkStep 0) c_J (b_tilde x))
      ~[atTop] id := by
  have hsub : Tendsto (fun x : ℝ ↦ x - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  refine (cauchyDrift_b_J_good_isEquivalent.comp_tendsto hsub).trans ?_
  change (fun x : ℝ ↦ x - 1) ~[atTop] (fun x : ℝ ↦ x)
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')]
  have h0 : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  exact h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
    dsimp only [Pi.div_apply]; field_simp [hx.ne'])

/-- Norming asymptotic for `a_tilde`:
$\tilde{a}(x) \sim x^{-1} \tilde{b}(x) c_J(\tilde{b}(x))$ as $x \to \infty$. -/
theorem a_tilde_isEquivalent :
    a_tilde ~[atTop] (fun x : ℝ ↦ x⁻¹ * b_tilde x * c_J (b_tilde x)) := by
  have hsub : Tendsto (fun x : ℝ ↦ x - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  refine (a_J_isEquivalent.comp_tendsto hsub).trans ?_
  have hv : ∀ᶠ x : ℝ in atTop, x⁻¹ * b_tilde x * c_J (b_tilde x) ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      rw [b_tilde_apply]
      exact mul_ne_zero (mul_ne_zero (inv_ne_zero hx.ne') (b_J_good_pos _).ne') (c_J_pos _).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hv]
  have h0 : Tendsto (fun x : ℝ ↦ (1 - x⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).inv₀ (by norm_num)
  refine h0.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only [Function.comp_apply, Pi.div_apply, b_tilde]
  have hb := (b_J_good_pos (x - 1)).ne'
  have hc := (c_J_pos (b_J_good (x - 1))).ne'
  field_simp [show x ≠ 0 by linarith, show x - 1 ≠ 0 by linarith, hb, hc]

/-- **Repaired Theorem 1.6(3) (canonical normalized form)**:
$(J_n - b_{J,\mathrm{good}}(n)) / a_J(n) \stackrel{d}{\longrightarrow} X$, where $X$ has law
`spectrallyNegOneStableMeasure`. -/
theorem thm_J_norm_limit_repaired :
    TendstoInDistribution
      (fun (n : ℕ) (ω : HarmonicWalkSpace) ↦
        ((harmonicBarrierJumps n ω : ℝ) - b_J_good (n : ℝ)) / a_J (n : ℝ))
      atTop id (fun _ ↦ harmonicWalkMeasure) spectrallyNegOneStableMeasure := by
  have h := ProbabilityTheory.tendstoInDistribution_barrierJumpCount_cauchyDomain
    measurable_harmonicWalkStep iIndepFun_harmonicWalkStep identDistrib_harmonicWalkStep
    ae_one_le_harmonicWalkStep_zero Asymptotics.isSlowlyVarying_log
    harmonicWalkMeasure_real_tail_equiv (Eventually.of_forall fun x ↦ b_J_good_pos (x - 1))
    tendsto_c_J_mul_tail_ge cauchyDrift_b_tilde_isEquivalent a_tilde_isEquivalent
    (tendsto_center_b_tilde.comp tendsto_natCast_atTop_atTop)
  have hcomp : TendstoInDistribution
      (fun (n : ℕ) (ω : HarmonicWalkSpace) ↦
        ((barrierJumpCount harmonicWalkStep (n + 1) ω : ℝ) - b_tilde ((n + 1 : ℕ) : ℝ)) /
          a_tilde ((n + 1 : ℕ) : ℝ))
      atTop id (fun _ ↦ harmonicWalkMeasure) spectrallyNegOneStableMeasure :=
    { forall_aemeasurable := fun n ↦ h.forall_aemeasurable (n + 1)
      aemeasurable_limit := h.aemeasurable_limit
      tendsto := h.tendsto.comp (tendsto_add_atTop_nat 1) }
  refine hcomp.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp [harmonicBarrierJumps_def, b_tilde_apply, a_tilde_apply]

/-- **Repaired Theorem 1.6(3) (rearranged form, `\label{thm: J}`)**:
$\frac{J_n}{n}(\ln n)^3 - 2\ln n - 4\ln\ln n + 4(1 + \ln 2) \stackrel{d}{\longrightarrow} 4X$,
where $X$ has law `spectrallyNegOneStableMeasure`. -/
theorem thm_J_limit_repaired :
    TendstoInDistribution
      (fun (n : ℕ) (ω : HarmonicWalkSpace) ↦
        ((harmonicBarrierJumps n ω : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 3 -
          2 * Real.log (n : ℝ) - 4 * Real.log (Real.log (n : ℝ)) + 4 * (1 + Real.log 2))
      atTop (fun x : ℝ ↦ 4 * x) (fun _ ↦ harmonicWalkMeasure) spectrallyNegOneStableMeasure := by
  have h4 := thm_J_norm_limit_repaired.continuous_comp (continuous_const_mul (4 : ℝ))
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω : HarmonicWalkSpace ↦
      ((harmonicBarrierJumps n ω : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 3 -
        2 * Real.log (n : ℝ) - 4 * Real.log (Real.log (n : ℝ)) + 4 * (1 + Real.log 2))
      harmonicWalkMeasure := fun n ↦
    ((((((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_harmonicBarrierJumps n)).div_const _).mul_const _).sub_const
        _).sub_const _).add_const _ |>.aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h4 ?_ hmeas
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually eventually_b_J_good_eq,
    tendsto_natCast_atTop_atTop.eventually eventually_a_J_eq] with n hn hLn hb_eq ha_eq
  dsimp only [Function.comp_apply] at hLn
  have hemp : {ω : HarmonicWalkSpace | ε ≤
      ‖(((harmonicBarrierJumps n ω : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 3 -
          2 * Real.log (n : ℝ) - 4 * Real.log (Real.log (n : ℝ)) + 4 * (1 + Real.log 2)) -
        4 * (((harmonicBarrierJumps n ω : ℝ) - b_J_good (n : ℝ)) / a_J (n : ℝ)) - 0‖} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have heq : ((harmonicBarrierJumps n ω : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 3 -
        2 * Real.log (n : ℝ) - 4 * Real.log (Real.log (n : ℝ)) + 4 * (1 + Real.log 2) =
        4 * (((harmonicBarrierJumps n ω : ℝ) - b_J_good (n : ℝ)) / a_J (n : ℝ)) := by
      rw [hb_eq, ha_eq]; dsimp only [epsJ]
      field_simp [Nat.cast_ne_zero.mpr hn.ne', hLn.ne']; ring
    rw [heq, sub_self, sub_zero, norm_zero]; exact hε
  change (0 : ℝ) = harmonicWalkMeasure.real _
  dsimp only [Function.comp_apply, Pi.sub_apply, Pi.zero_apply]; rw [hemp, measureReal_empty]

/-- **Repaired Theorem 1.6(3) (pushforward law form)**:
the law of $(J_n / n)(\ln n)^3 - 2\ln n - 4\ln\ln n + 4(1 + \ln 2)$ converges weakly to
`spectrallyNegOneStableMeasure.map (4 * ·)`. -/
theorem thm_J_law_tendsto_repaired :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ ↦
      ⟨harmonicWalkMeasure.map (fun ω : HarmonicWalkSpace ↦
          ((harmonicBarrierJumps n ω : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 3 -
            2 * Real.log (n : ℝ) - 4 * Real.log (Real.log (n : ℝ)) + 4 * (1 + Real.log 2)),
        (Measure.isProbabilityMeasure_map_iff (thm_J_limit_repaired.forall_aemeasurable n)).mpr
          inferInstance⟩)
      atTop
      (𝓝 ⟨spectrallyNegOneStableMeasure.map (4 * ·),
        (Measure.isProbabilityMeasure_map_iff
          (continuous_const_mul (4 : ℝ)).measurable.aemeasurable).mpr
          inferInstance⟩) :=
  thm_J_limit_repaired.tendsto

/-- **Repaired Theorem 1.6(3) (characteristic function for canonical normalization)**:
for all $t \in \mathbb{R}$,
$\mathbf{E}[\exp(it (J_n - b_{J,\mathrm{good}}(n))/a_J(n))] \to
  \exp(it\ln|t| - \frac{\pi}{2}|t|)$. -/
theorem thm_J_norm_charFun_repaired (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (harmonicWalkMeasure.map (fun ω : HarmonicWalkSpace ↦
        ((harmonicBarrierJumps n ω : ℝ) - b_J_good (n : ℝ)) / a_J (n : ℝ))) t)
      atTop (𝓝 (Complex.exp (Complex.I * t * Real.log |t| - (Real.pi / 2 : ℝ) * |t|))) := by
  simpa [Measure.map_id, ProbabilityTheory.charFun_spectrallyNegOneStableMeasure] using
    thm_J_norm_limit_repaired.tendsto_charFun t

/-- **Repaired Theorem 1.6(3) (characteristic function for $4X$ limit)**:
for all $t \in \mathbb{R}$, the characteristic function of
$(J_n/n)(\ln n)^3 - 2\ln n - 4\ln\ln n + 4(1 + \ln 2)$ converges to
$\exp(i (4t)\ln|4t| - \frac{\pi}{2}|4t|)$. -/
theorem thm_J_charFun_repaired (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (harmonicWalkMeasure.map (fun ω : HarmonicWalkSpace ↦
        ((harmonicBarrierJumps n ω : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 3 -
          2 * Real.log (n : ℝ) - 4 * Real.log (Real.log (n : ℝ)) + 4 * (1 + Real.log 2))) t)
      atTop
      (𝓝 (Complex.exp (Complex.I * (4 * t) * Real.log |4 * t| -
        (Real.pi / 2 : ℝ) * |4 * t|))) := by
  have hcf := thm_J_limit_repaired.tendsto_charFun t
  have hlim : charFun (spectrallyNegOneStableMeasure.map (fun x : ℝ ↦ 4 * x)) t =
      Complex.exp (Complex.I * (4 * t) * Real.log |4 * t| - (Real.pi / 2 : ℝ) * |4 * t|) := by
    have h4 : (fun x : ℝ ↦ (4 : ℝ) * x) = fun x : ℝ ↦ (0 : ℝ) + (4 : ℝ) * x := by ext x; ring
    rw [h4, TauCeti.Probability.charFun_map_affine, Complex.ofReal_zero, zero_mul, zero_mul,
      Complex.exp_zero, one_mul, ProbabilityTheory.charFun_spectrallyNegOneStableMeasure]
    push_cast; rfl
  rwa [hlim] at hcf

end RepairedLimit

/-! ### 4. Literal Theorem 1.6(3) Disproof and Proposition 2.2 Counterexample -/

section LiteralDisproof

/-- Literal first-order centering function $b_{J,\mathrm{bad}}(x) = 2x (\ln x)^{-2}$ from
`Arxive2.tex:512` (clamped at $1$ below $e^4$). -/
noncomputable def b_J_bad (x : ℝ) : ℝ :=
  max (2 * x / (Real.log (max x (Real.exp 4))) ^ 2) 1

lemma b_J_bad_def :
    b_J_bad = fun x : ℝ ↦ max (2 * x / (Real.log (max x (Real.exp 4))) ^ 2) 1 := by rfl

@[simp] lemma b_J_bad_apply (x : ℝ) :
    b_J_bad x = max (2 * x / (Real.log (max x (Real.exp 4))) ^ 2) 1 := by rfl

/-- Global lower bound `1 ≤ b_J_bad x` on all `ℝ`. -/
theorem one_le_b_J_bad (x : ℝ) : 1 ≤ b_J_bad x := by rw [b_J_bad_apply]; exact le_max_right _ _
/-- Strict positivity `0 < b_J_bad x` on all `ℝ`. -/
theorem b_J_bad_pos (x : ℝ) : 0 < b_J_bad x := zero_lt_one.trans_le (one_le_b_J_bad x)

private lemma eventually_b_J_bad_eq :
    ∀ᶠ x : ℝ in atTop, b_J_bad x = 2 * x / (Real.log x) ^ 2 := by
  filter_upwards [eventually_ge_atTop (Real.exp 4),
    tendsto_x_div_log_sq_atTop.eventually_ge_atTop 1] with x hx hx1
  have hx2 : 1 ≤ 2 * x / (Real.log x) ^ 2 := by
    linarith [show 2 * x / (Real.log x) ^ 2 = 2 * (x / (Real.log x) ^ 2) by ring]
  rw [b_J_bad_apply, max_eq_left hx, max_eq_left hx2]

private lemma tendsto_b_J_bad_atTop : Tendsto b_J_bad atTop atTop :=
  (tendsto_x_div_log_sq_atTop.const_mul_atTop two_pos).congr'
    (eventually_b_J_bad_eq.mono fun _ h ↦ by rw [h]; ring)

private lemma tendsto_no_dist_of_tail_zero {X : ℕ → HarmonicWalkSpace → ℝ}
    (hX_meas : ∀ n : ℕ, Measurable (X n))
    (htail_zero : ∀ K : ℝ,
      Tendsto (fun n : ℕ ↦ harmonicWalkMeasure.real {ω | X n ω ≤ K}) atTop (𝓝 0)) :
    ∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      (Z : Ω' → ℝ), ¬ TendstoInDistribution X atTop Z (fun _ ↦ harmonicWalkMeasure) P' := by
  intro Ω' _ P' _ Z hconv
  obtain ⟨K₀, hK₀⟩ := ((tendsto_cdf_atTop (P'.map Z)).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  obtain ⟨K, hK_cont, hK_gt⟩ :=
    (((cdf (P'.map Z)).mono.countable_not_continuousAt).dense_compl ℝ).exists_mem_open
      isOpen_Ioi ⟨K₀ + 1, lt_add_one K₀⟩
  have hK_cdf : (1 / 2 : ℝ) < cdf (P'.map Z) K :=
    lt_of_lt_of_le hK₀ ((monotone_cdf (P'.map Z)) hK_gt.le)
  have h_eq_lim : Tendsto (fun n : ℕ ↦ harmonicWalkMeasure.real {ω | X n ω ≤ K})
      atTop (𝓝 (cdf (P'.map Z) K)) :=
    (hconv.tendsto_cdf_of_continuousAt (not_not.mp hK_cont)).congr'
      (Eventually.of_forall fun n ↦ by
        rw [Measure.cdf_map harmonicWalkMeasure _ (hX_meas n).aemeasurable K]; rfl)
  linarith [tendsto_nhds_unique h_eq_lim (htail_zero K)]

private lemma tendsto_tail_le_zero_of_shift {X Y : ℕ → HarmonicWalkSpace → ℝ} {c : ℝ}
    (hc : 0 < c) (hY_meas : ∀ n : ℕ, Measurable (Y n))
    (hY_dist : TendstoInDistribution Y atTop id (fun _ ↦ harmonicWalkMeasure)
      spectrallyNegOneStableMeasure)
    {s : ℕ → ℝ} (hs_top : Tendsto s atTop atTop)
    (h_eq : ∀ᶠ n : ℕ in atTop, ∀ ω : HarmonicWalkSpace, X n ω = c * Y n ω + s n) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ harmonicWalkMeasure.real {ω | X n ω ≤ K}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨C₀, hC₀⟩ := ((tendsto_cdf_atBot spectrallyNegOneStableMeasure).eventually
    (gt_mem_nhds (half_pos hε))).exists
  have h_cdf_lim : Tendsto (fun n : ℕ ↦ cdf (harmonicWalkMeasure.map (Y n)) C₀)
      atTop (𝓝 (cdf spectrallyNegOneStableMeasure C₀)) := by
    have h1 := hY_dist.tendsto_cdf_of_continuousAt
      (by simpa [Measure.map_id] using
        continuous_cdf_spectrallyNegOneStableMeasure.continuousAt (x := C₀))
    simpa [Measure.map_id] using h1
  filter_upwards [h_eq, hs_top.eventually_ge_atTop (K - c * C₀),
    h_cdf_lim.eventually (gt_mem_nhds (lt_trans hC₀ (half_lt_self hε)))]
    with n hn_eq h_shift h_cdf_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ?_ h_cdf_lt
  rw [Measure.cdf_map harmonicWalkMeasure _ (hY_meas n).aemeasurable C₀]
  refine measureReal_mono fun ω hω ↦ ?_
  change X n ω ≤ K at hω; change Y n ω ≤ C₀
  have := hn_eq ω; nlinarith

/-- **Literal Theorem 1.6(3) disproof**:
the unshifted literal Theorem 1.6(3) sequence $\frac{J_n}{n}(\ln n)^3 - 2\ln n$ diverges to
$+\infty$ in probability and fails to converge in distribution to any real probability law. -/
theorem thm_J_literal_disproof :
    (∀ K : ℝ, Tendsto (fun n : ℕ ↦ harmonicWalkMeasure.real
      {ω : HarmonicWalkSpace |
        ((harmonicBarrierJumps n ω : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 3 -
          2 * Real.log (n : ℝ) ≤ K}) atTop (𝓝 0)) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      (Z : Ω' → ℝ), ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : HarmonicWalkSpace) ↦
          ((harmonicBarrierJumps n ω : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 3 -
            2 * Real.log (n : ℝ))
        atTop Z (fun _ ↦ harmonicWalkMeasure) P') := by
  let X_lit : ℕ → HarmonicWalkSpace → ℝ := fun n ω ↦
    ((harmonicBarrierJumps n ω : ℝ) / (n : ℝ)) * (Real.log (n : ℝ)) ^ 3 - 2 * Real.log (n : ℝ)
  let X_norm : ℕ → HarmonicWalkSpace → ℝ := fun n ω ↦
    ((harmonicBarrierJumps n ω : ℝ) - b_J_good (n : ℝ)) / a_J (n : ℝ)
  have hX_meas : ∀ n : ℕ, Measurable (X_lit n) := fun n ↦
    ((((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_harmonicBarrierJumps n)).div_const _).mul_const _).sub_const _
  have h_norm_meas : ∀ n : ℕ, Measurable (X_norm n) := fun n ↦
    (((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_harmonicBarrierJumps n)).sub_const _).div_const _
  have hL2_top : Tendsto (fun n : ℕ ↦
      4 * Real.log (Real.log (n : ℝ)) - 4 * (1 + Real.log 2)) atTop atTop :=
    (((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
      tendsto_const_nhds
  have h_eq : ∀ᶠ n : ℕ in atTop, ∀ ω : HarmonicWalkSpace,
      X_lit n ω = 4 * X_norm n ω + (4 * Real.log (Real.log (n : ℝ)) - 4 * (1 + Real.log 2)) := by
    filter_upwards [eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually eventually_b_J_good_eq,
      tendsto_natCast_atTop_atTop.eventually eventually_a_J_eq] with n hn hLn hb_eq ha_eq ω
    dsimp only [Function.comp_apply] at hLn; dsimp only [X_lit, X_norm]
    rw [hb_eq, ha_eq]; dsimp only [epsJ]
    field_simp [Nat.cast_ne_zero.mpr hn.ne', hLn.ne']; ring
  have h_zero : ∀ K : ℝ,
      Tendsto (fun n : ℕ ↦ harmonicWalkMeasure.real {ω | X_lit n ω ≤ K}) atTop (𝓝 0) :=
    tendsto_tail_le_zero_of_shift (by norm_num) h_norm_meas thm_J_norm_limit_repaired hL2_top h_eq
  exact ⟨h_zero, tendsto_no_dist_of_tail_zero hX_meas h_zero⟩

private lemma tendsto_mStar_c_J_div_log_sq :
    let m_star : ℝ → ℝ := fun u ↦
      ∫ z in (0 : ℝ)..u, harmonicWalkMeasure.real {ω | z < (harmonicWalkStep 0 ω : ℝ)}
    Tendsto (fun u : ℝ ↦ m_star (c_J u) / ((Real.log u) ^ 2 / 2)) atTop (𝓝 1) := by
  intro m_star
  obtain ⟨C, hC⟩ := abs_integral_harmonicWalk_tailLt_sub
  have hL_top := Real.tendsto_log_atTop
  have h_log_c : Tendsto (fun u : ℝ ↦ Real.log (c_J u) / Real.log u) atTop (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ 1 + Real.log (Real.log u) / Real.log u) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_log_log_div_log_atTop
    refine h0.congr' (eventually_ge_atTop (Real.exp 4) |>.mp
      (hL_top.eventually_gt_atTop 0 |>.mono fun u hLu hu ↦ ?_))
    dsimp only; rw [c_J_eq_of_ge hu, Real.log_mul ((Real.exp_pos 4).trans_le hu).ne' hLu.ne']
    field_simp [hLu.ne']
  have h_main : Tendsto (fun u : ℝ ↦
      ((Real.log (c_J u)) ^ 2 / 2 +
        (Real.eulerMascheroniConstant + 1) * Real.log (c_J u)) / ((Real.log u) ^ 2 / 2))
      atTop (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ (Real.log (c_J u) / Real.log u) ^ 2 +
        2 * (Real.eulerMascheroniConstant + 1) * (Real.log (c_J u) / Real.log u) / Real.log u)
        atTop (𝓝 1) := by
      have h1 := (h_log_c.pow 2).add
        ((h_log_c.const_mul (2 * (Real.eulerMascheroniConstant + 1))).div_atTop hL_top)
      rwa [one_pow, add_zero] at h1
    refine h0.congr' (hL_top.eventually_gt_atTop 0 |>.mono fun u hLu ↦ ?_)
    field_simp [hLu.ne']
  have h_err : Tendsto (fun u : ℝ ↦
      (m_star (c_J u) - ((Real.log (c_J u)) ^ 2 / 2 +
        (Real.eulerMascheroniConstant + 1) * Real.log (c_J u))) / ((Real.log u) ^ 2 / 2))
      atTop (𝓝 0) := by
    have hbd : Tendsto (fun u : ℝ ↦ |C| / ((Real.log u) ^ 2 / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hL_top).atTop_div_const two_pos)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hL_top.eventually_gt_atTop 0] with u hLu
    have hc2 : 2 ≤ c_J u := by linarith [four_le_c_J u]
    have hden : 0 < (Real.log u) ^ 2 / 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]; dsimp only [m_star]
    exact div_le_div_of_nonneg_right ((hC _ hc2).trans (le_abs_self C)) hden.le
  have hsum := h_main.add h_err
  rw [add_zero] at hsum
  refine hsum.congr' (hL_top.eventually_gt_atTop 0 |>.mono fun u hLu ↦ ?_)
  have hden : (Real.log u) ^ 2 / 2 ≠ 0 := by positivity
  dsimp only [Pi.add_apply]; field_simp [hden]; ring

/-- **Literal Proposition 2.2 counterexample for the harmonic jump distribution $\zeta$**:
with $a_J(x) = 4x(\ln x)^{-3}$, $b_{J,\mathrm{bad}}(x) = 2x(\ln x)^{-2}$, and $c_J(x) = x\ln x$
(clamped for global positivity), ALL literal hypotheses of Proposition 2.2 (`Arxive2.tex:316-324`)
hold simultaneously, yet $(M_n - b_{J,\mathrm{bad}}(n))/a_J(n) \stackrel{p}{\longrightarrow}
+\infty$ and fails to converge in distribution to any real probability law. -/
theorem prop_conv_Mn_literal_counterexample_harmonic :
    let φ : ℝ → ℝ := cauchyDrift harmonicWalkMeasure (harmonicWalkStep 0) c_J
    (∀ x : ℝ, 0 < a_J x) ∧
    (∀ x : ℝ, 0 < b_J_bad x) ∧
    (∀ x : ℝ, 0 < c_J x) ∧
    ¬ Integrable (fun ω : HarmonicWalkSpace ↦ (harmonicWalkStep 0 ω : ℝ)) harmonicWalkMeasure ∧
    ((fun n : ℕ ↦ harmonicWalkMeasure.real {ω | n ≤ harmonicWalkStep 0 ω}) ~[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ))) ∧
    Tendsto (fun x : ℝ ↦ x * harmonicWalkMeasure.real {ω | c_J x ≤ (harmonicWalkStep 0 ω : ℝ)})
      atTop (𝓝 1) ∧
    ((fun x : ℝ ↦ φ (b_J_bad x)) ~[atTop] id) ∧
    ((fun x : ℝ ↦ b_J_bad (φ x)) ~[atTop] id) ∧
    (a_J ~[atTop] (fun x : ℝ ↦ x⁻¹ * b_J_bad x * c_J (b_J_bad x))) ∧
    (∀ K : ℝ, Tendsto (fun n : ℕ ↦ harmonicWalkMeasure.real
      {ω : HarmonicWalkSpace |
        ((barrierJumpCount harmonicWalkStep n ω : ℝ) - b_J_bad (n : ℝ)) / a_J (n : ℝ) ≤ K})
      atTop (𝓝 0)) ∧
    (∀ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      (Z : Ω' → ℝ), ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : HarmonicWalkSpace) ↦
          ((barrierJumpCount harmonicWalkStep n ω : ℝ) - b_J_bad (n : ℝ)) / a_J (n : ℝ))
        atTop Z (fun _ ↦ harmonicWalkMeasure) P') := by
  intro φ
  let m_star : ℝ → ℝ := fun u ↦
    ∫ z in (0 : ℝ)..u, harmonicWalkMeasure.real {ω | z < (harmonicWalkStep 0 ω : ℝ)}
  have hm_rat := tendsto_mStar_c_J_div_log_sq
  change Tendsto (fun u : ℝ ↦ m_star (c_J u) / ((Real.log u) ^ 2 / 2)) atTop (𝓝 1) at hm_rat
  have hL_top := Real.tendsto_log_atTop
  have h_log_bad : Tendsto (fun x : ℝ ↦ Real.log (b_J_bad x) / Real.log x) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ 1 + Real.log 2 / Real.log x -
        2 * (Real.log (Real.log x) / Real.log x)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop hL_top)).sub
        (tendsto_log_log_div_log_atTop.const_mul 2)
    refine h0.congr' (eventually_b_J_bad_eq.mp (eventually_gt_atTop (0 : ℝ) |>.mp
      (hL_top.eventually_gt_atTop 0 |>.mono fun x hLx hx hb_eq ↦ ?_)))
    dsimp only
    rw [hb_eq, Real.log_div (by positivity) (sq_pos_of_pos hLx).ne',
      Real.log_mul (by norm_num) hx.ne', Real.log_pow, Nat.cast_ofNat]
    field_simp [hLx.ne']; ring
  have h_φ_bad : (fun x : ℝ ↦ φ (b_J_bad x)) ~[atTop] id := by
    change (fun x : ℝ ↦ φ (b_J_bad x)) ~[atTop] (fun x : ℝ ↦ x)
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')]
    have hprod := (hm_rat.comp tendsto_b_J_bad_atTop).mul (h_log_bad.pow 2)
    rw [one_pow, mul_one] at hprod
    refine hprod.congr' (eventually_b_J_bad_eq.mp (eventually_gt_atTop (0 : ℝ) |>.mp
      (hL_top.eventually_gt_atTop 0 |>.mp
      ((hL_top.comp tendsto_b_J_bad_atTop).eventually_gt_atTop 0 |>.mono
        fun x hLb hLx hx hb_eq ↦ ?_))))
    dsimp only [Function.comp_apply] at hLb; dsimp only [Pi.div_apply, φ]
    rw [cauchyDrift_apply]
    calc (m_star (c_J (b_J_bad x)) / ((Real.log (b_J_bad x)) ^ 2 / 2)) *
        (Real.log (b_J_bad x) / Real.log x) ^ 2
      = (2 * x / (Real.log x) ^ 2) * m_star (c_J (b_J_bad x)) / x := by
          field_simp [hx.ne', hLx.ne', hLb.ne']
    _ = b_J_bad x * m_star (c_J (b_J_bad x)) / x := by rw [hb_eq]
  have h_φ_eq : φ ~[atTop] (fun x : ℝ ↦ x * (Real.log x) ^ 2 / 2) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one (eventually_gt_atTop (0 : ℝ) |>.mp
      (hL_top.eventually_gt_atTop 0 |>.mono fun _ hL hx ↦ by positivity))]
    refine hm_rat.congr' (eventually_gt_atTop (0 : ℝ) |>.mp
      (hL_top.eventually_gt_atTop 0 |>.mono fun x hL hx ↦ ?_))
    dsimp only [Pi.div_apply, φ]; rw [cauchyDrift_apply]
    change m_star (c_J x) / ((Real.log x) ^ 2 / 2) =
      x * m_star (c_J x) / (x * (Real.log x) ^ 2 / 2)
    field_simp [hx.ne', hL.ne']
  have h_φ_top : Tendsto φ atTop atTop :=
    (Asymptotics.IsEquivalent.tendsto_atTop h_φ_eq.symm)
      ((tendsto_id.atTop_mul_atTop₀
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hL_top)).atTop_div_const two_pos)
  have h_log_φ : Tendsto (fun x : ℝ ↦ Real.log (φ x) / Real.log x) atTop (𝓝 1) := by
    have h_log_m : Tendsto (fun x : ℝ ↦ Real.log (m_star (c_J x) / ((Real.log x) ^ 2 / 2)))
        atTop (𝓝 0) :=
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hm_rat).trans (by rw [Real.log_one])
    have h0 : Tendsto (fun x : ℝ ↦ 1 + (2 * Real.log (Real.log x) - Real.log 2 +
        Real.log (m_star (c_J x) / ((Real.log x) ^ 2 / 2))) / Real.log x) atTop (𝓝 1) := by
      have hadd := ((tendsto_log_log_div_log_atTop.const_mul 2).sub
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop hL_top)).add (h_log_m.div_atTop hL_top)
      rw [mul_zero, sub_zero, add_zero] at hadd
      have h1 : Tendsto (fun x : ℝ ↦ 1 + (2 * Real.log (Real.log x) - Real.log 2 +
          Real.log (m_star (c_J x) / ((Real.log x) ^ 2 / 2))) / Real.log x)
          atTop (𝓝 (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add (hadd.congr'
          (hL_top.eventually_gt_atTop 0 |>.mono fun x hLx ↦ by
            dsimp only; field_simp [hLx.ne']))
      rwa [add_zero] at h1
    refine h0.congr' (eventually_gt_atTop (0 : ℝ) |>.mp (hL_top.eventually_gt_atTop 0 |>.mp
      (hm_rat.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)) |>.mono
        fun x hm_pos hLx hx ↦ ?_)))
    have hm_pos' : 0 < m_star (c_J x) / ((Real.log x) ^ 2 / 2) := by linarith
    have hφ_eq' : φ x =
        x * ((Real.log x) ^ 2 / 2) * (m_star (c_J x) / ((Real.log x) ^ 2 / 2)) := by
      dsimp only [φ]; rw [cauchyDrift_apply]; change x * m_star (c_J x) = _; field_simp [hLx.ne']
    dsimp only
    rw [hφ_eq', Real.log_mul (by positivity) hm_pos'.ne',
      Real.log_mul hx.ne' (by positivity), Real.log_div (sq_pos_of_pos hLx).ne' (by norm_num),
      Real.log_pow, Nat.cast_ofNat]
    field_simp [hLx.ne']; ring
  have h_bad_φ : (fun x : ℝ ↦ b_J_bad (φ x)) ~[atTop] id := by
    change (fun x : ℝ ↦ b_J_bad (φ x)) ~[atTop] (fun x : ℝ ↦ x)
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ h.ne')]
    have hq := hm_rat.div (h_log_φ.pow 2) (by norm_num)
    rw [one_pow, div_one] at hq
    refine hq.congr' (eventually_gt_atTop (0 : ℝ) |>.mp (hL_top.eventually_gt_atTop 0 |>.mp
      ((hL_top.comp h_φ_top).eventually_gt_atTop 0 |>.mp
        ((h_φ_top.eventually eventually_b_J_bad_eq).mono fun x hbφ hLφ hLx hx ↦ ?_))))
    dsimp only [Function.comp_apply, Pi.div_apply, φ] at hbφ hLφ ⊢
    rw [hbφ, cauchyDrift_apply]
    change m_star (c_J x) / ((Real.log x) ^ 2 / 2) /
        (Real.log (x * m_star (c_J x)) / Real.log x) ^ 2 =
      2 * (x * m_star (c_J x)) / (Real.log (x * m_star (c_J x))) ^ 2 / x
    field_simp [hx.ne', hLx.ne', hLφ.ne']
  have ha_bad : a_J ~[atTop] (fun x : ℝ ↦ x⁻¹ * b_J_bad x * c_J (b_J_bad x)) := by
    have hv : ∀ᶠ x : ℝ in atTop, x⁻¹ * b_J_bad x * c_J (b_J_bad x) ≠ 0 :=
      (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
        mul_ne_zero (mul_ne_zero (inv_ne_zero hx.ne') (b_J_bad_pos x).ne') (c_J_pos _).ne'
    rw [Asymptotics.isEquivalent_iff_tendsto_one hv]
    have hinv := h_log_bad.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' (eventually_a_J_eq.mp (eventually_b_J_bad_eq.mp
      (tendsto_b_J_bad_atTop.eventually_ge_atTop (Real.exp 4) |>.mp
        (eventually_gt_atTop (0 : ℝ) |>.mp (hL_top.eventually_gt_atTop 0 |>.mp
          ((hL_top.comp tendsto_b_J_bad_atTop).eventually_gt_atTop 0 |>.mono
            fun x hLb hLx hx hb_ge hb_eq ha_eq ↦ ?_))))))
    dsimp only [Function.comp_apply, Pi.div_apply] at hLb ⊢
    rw [ha_eq, c_J_eq_of_ge hb_ge, hb_eq]
    field_simp [hx.ne', hLx.ne', hLb.ne']; ring
  have hY_good := ProbabilityTheory.tendstoInDistribution_barrierJumpCount_cauchyDomain
    measurable_harmonicWalkStep iIndepFun_harmonicWalkStep identDistrib_harmonicWalkStep
    ae_one_le_harmonicWalkStep_zero Asymptotics.isSlowlyVarying_log
    harmonicWalkMeasure_real_tail_equiv (Eventually.of_forall b_J_good_pos)
    tendsto_c_J_mul_tail_ge cauchyDrift_b_J_good_isEquivalent a_J_isEquivalent
    (tendsto_center_b_J_good.comp tendsto_natCast_atTop_atTop)
  let Y_bad : ℕ → HarmonicWalkSpace → ℝ := fun n ω ↦
    ((barrierJumpCount harmonicWalkStep n ω : ℝ) - b_J_bad (n : ℝ)) / a_J (n : ℝ)
  let Y_good : ℕ → HarmonicWalkSpace → ℝ := fun n ω ↦
    ((barrierJumpCount harmonicWalkStep n ω : ℝ) - b_J_good (n : ℝ)) / a_J (n : ℝ)
  have hY_bad_meas : ∀ n : ℕ, Measurable (Y_bad n) := fun n ↦
    (((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_barrierJumpCount measurable_harmonicWalkStep n)).sub_const _).div_const _
  have hY_good_meas : ∀ n : ℕ, Measurable (Y_good n) := fun n ↦
    (((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_barrierJumpCount measurable_harmonicWalkStep n)).sub_const _).div_const _
  have hL2_top : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (n : ℝ)) - (1 + Real.log 2)) atTop atTop :=
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
      tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  have h_eq : ∀ᶠ n : ℕ in atTop, ∀ ω : HarmonicWalkSpace,
      Y_bad n ω = Y_good n ω + (Real.log (Real.log (n : ℝ)) - (1 + Real.log 2)) := by
    filter_upwards [eventually_gt_atTop 0,
      (hL_top.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually eventually_b_J_good_eq,
      tendsto_natCast_atTop_atTop.eventually eventually_b_J_bad_eq,
      tendsto_natCast_atTop_atTop.eventually eventually_a_J_eq] with n hn hLn hb_g hb_b ha_eq ω
    dsimp only [Function.comp_apply] at hLn; dsimp only [Y_bad, Y_good]
    rw [hb_b, hb_g, ha_eq]; dsimp only [epsJ]
    field_simp [Nat.cast_ne_zero.mpr hn.ne', hLn.ne']; ring
  have h_zero : ∀ K : ℝ,
      Tendsto (fun n : ℕ ↦ harmonicWalkMeasure.real {ω | Y_bad n ω ≤ K}) atTop (𝓝 0) :=
    tendsto_tail_le_zero_of_shift zero_lt_one hY_good_meas hY_good hL2_top
      (h_eq.mono fun n hn ω ↦ by rw [one_mul]; exact hn ω)
  exact ⟨a_J_pos, b_J_bad_pos, c_J_pos, not_integrable_harmonicWalkStep_zero,
    harmonicWalkMeasure_real_tail_equiv, tendsto_c_J_mul_tail_ge, h_φ_bad, h_bad_φ, ha_bad,
    h_zero, tendsto_no_dist_of_tail_zero hY_bad_meas h_zero⟩

end LiteralDisproof

end Papers.arxiv_2408_05168
