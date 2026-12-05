/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Karine Fouchet, Rachid
   Zarouf, "On the Fourier coefficients of powers of a finite Blaschke product",
   arXiv:2401.17520 (v1), https://arxiv.org/abs/2401.17520. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2401_17520.Defs

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Van der Corput Lemmas and Oscillatory Upper Bounds for Finite Blaschke Products

Establishes the first- and second-derivative van der Corput oscillatory integral estimates, the
local and global curvature lower bounds for $\psi_B''$ away from its zeros on $[0, 2\pi]$, the
uniform upper bound $\|\widehat{B^n}\|_{\ell^\infty} \lesssim n^{-1/N}$ for powers of a finite
Blaschke product, and the weighted upper bound for the shifted Cauchy-weighted Fourier coefficients
of $B^n(e^{\mathrm{i}\theta}) / (e^{\mathrm{i}\theta} - w)$.

## Main declarations

* `Papers.arxiv_2401_17520.vanDerCorput_order_one`: first-derivative van der Corput oscillatory
  integral bound $\|\int_a^b e^{\mathrm{i} g(t)}\,dt\| \le 2/|g'(a)| + 2/|g'(b)|$.
* `Papers.arxiv_2401_17520.vanDerCorput_order_two`: second-derivative van der Corput oscillatory
  integral bound with a bounded nonnegative monotone weight
  $\|\int_a^b G(x) e^{\mathrm{i} F(x)}\,dx\| \le 8 M / \sqrt{\mu}$.
* `Papers.arxiv_2401_17520.exists_local_lower_bound_abs_iteratedDeriv_two`,
  `Papers.arxiv_2401_17520.exists_lower_bound_abs_iteratedDeriv_two`: local Taylor lower bound
  $|\psi_B''(\theta)| \ge c |\theta - \xi|^{N(\xi) - 2}$ near any point $\xi$ and global lower
  bound $|\psi_B''(\theta)| \ge c \varepsilon^{N - 2}$ on $[0, 2\pi]$ outside $\varepsilon$-balls
  around the zeros of $\psi_B''$.
* `Papers.arxiv_2401_17520.blaschkeFourierLinfty_upper_bound`: upper bound half of the main
  theorem, $\|\widehat{B^n}\|_{\ell^\infty} \le C n^{-1/N}$ for all $n \ge 1$.
* `Papers.arxiv_2401_17520.weighted_blaschkeFourier_upper_bound`: uniform $O(n^{-1/N})$ upper
  bound for the weighted Fourier coefficients of
  $B^n(e^{\mathrm{i}\theta}) / (e^{\mathrm{i}\theta} - w)$ with $w \in \mathbb{D}$.

## Source correspondence

Corresponds to `main.tex`:
- Section 4, Lemma 4: `vanDerCorput_order_one`.
- Section 4, Lemma 5: `vanDerCorput_order_two`.
- Section 4, eq. (4.2) and proof of the upper bound of Theorem 1:
  `exists_local_lower_bound_abs_iteratedDeriv_two`,
  `exists_lower_bound_abs_iteratedDeriv_two`,
  `blaschkeFourierLinfty_upper_bound`.
- Section 6, eq. (6.2) and the $O(n^{-1/N})$ estimate on
  $\|\widehat{e_{nm}}\|_{\ell^\infty}$: `weighted_blaschkeFourier_upper_bound`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Nat Real

namespace Papers.arxiv_2401_17520

/-! ### Section 1: Van der Corput Oscillatory Integral Lemmas -/

/-- First-derivative van der Corput oscillatory integral bound: if $a \le b$ and
$g : \mathbb{R} \to \mathbb{R}$ is differentiable on $[a, b]$ with continuous, nonvanishing,
monotone or antitone derivative $g'$, then
$\|\int_a^b e^{\mathrm{i} g(t)}\,dt\| \le 2/|g'(a)| + 2/|g'(b)|$. -/
theorem vanDerCorput_order_one {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hg'_mono : MonotoneOn g' (Set.Icc a b) ∨ AntitoneOn g' (Set.Icc a b))
    (hg'_ne : ∀ x ∈ Set.Icc a b, g' x ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (g t : ℂ))‖ ≤ 2 / |g' a| + 2 / |g' b| :=
  MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv hab hg hg'_cont hg'_mono hg'_ne

/-- Second-derivative van der Corput oscillatory integral bound with a bounded nonnegative
monotone weight: if $a \le b$, $\mu > 0$, $M \ge 0$, $F$ is twice differentiable on $[a, b]$ with
$F'' \ge \mu$ or $F'' \le -\mu$ on $[a, b]$, and $G : \mathbb{R} \to \mathbb{R}$ is nonnegative,
bounded above by $M$, and monotone or antitone on $[a, b]$, then
$\|\int_a^b G(x) e^{\mathrm{i} F(x)}\,dx\| \le 8 M / \sqrt{\mu}$. -/
theorem vanDerCorput_order_two {F F' F'' G : ℝ → ℝ} {a b μ M : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hM : 0 ≤ M)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Icc a b, HasDerivAt F' (F'' x) x)
    (hcurv : (∀ x ∈ Set.Icc a b, μ ≤ F'' x) ∨ (∀ x ∈ Set.Icc a b, F'' x ≤ -μ))
    (hG_nn : ∀ x ∈ Set.Icc a b, 0 ≤ G x)
    (hG_le : ∀ x ∈ Set.Icc a b, G x ≤ M)
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b)) :
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 8 * M / Real.sqrt μ :=
  MeasureTheory.norm_integral_mul_exp_I_le_of_deriv2_ge hab hμ hM hF hF' hcurv hG_nn hG_le hG_mono

/-! ### Section 2: Local and Global Curvature Lower Bounds for $\psi_B''$ -/

private lemma iteratedDeriv_add_two (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (iteratedDeriv 2 f) x = iteratedDeriv (j + 2) f x := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply]

/-- Local curvature lower bound near any point $\xi \in \mathbb{R}$: by Taylor expansion of
$\psi_B''$ of order $N(\xi) - 2$, there exist $c > 0$ and $r > 0$ such that
$c |\theta - \xi|^{N(\xi) - 2} \le |\psi_B''(\theta)|$ whenever $|\theta - \xi| \le r$. -/
theorem exists_local_lower_bound_abs_iteratedDeriv_two {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) (ξ : ℝ) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ θ : ℝ, |θ - ξ| ≤ r →
      c * |θ - ξ| ^ (blaschkeOrderAt σ ξ - 2) ≤ |iteratedDeriv 2 (blaschkeArg σ) θ| := by
  let f : ℝ → ℝ := iteratedDeriv 2 (blaschkeArg σ)
  let k : ℕ := blaschkeOrderAt σ ξ - 2
  have hk2 : k + 2 = blaschkeOrderAt σ ξ := Nat.sub_add_cancel (two_le_blaschkeOrderAt hσ hne ξ)
  have hf_smooth : ContDiff ℝ ⊤ f := by
    rw [show f = deriv (blaschkeArgDeriv σ) by
      dsimp only [f]; rw [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one]]
    exact (analyticOnNhd_blaschkeArgDeriv hσ).deriv.contDiff
  have htaylor : ∀ θ : ℝ, taylorWithinEval f k univ ξ θ =
      ((k ! : ℝ)⁻¹ * (θ - ξ) ^ k) * iteratedDeriv (blaschkeOrderAt σ ξ) (blaschkeArg σ) ξ := by
    intro θ; rw [taylor_within_apply, Finset.sum_eq_single k]
    · rw [iteratedDerivWithin_univ, iteratedDeriv_add_two, hk2, smul_eq_mul]
    · intro j hj hjk
      have hj_lt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
      rw [iteratedDerivWithin_univ, iteratedDeriv_add_two,
        iteratedDeriv_eq_zero_of_lt_blaschkeOrderAt (by omega) (by omega), smul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
  set a : ℝ := |iteratedDeriv (blaschkeOrderAt σ ξ) (blaschkeArg σ) ξ| / (k ! : ℝ)
  have ha_pos : 0 < a := div_pos (abs_pos.mpr (iteratedDeriv_blaschkeOrderAt_ne_zero hσ hne ξ))
    (Nat.cast_pos.mpr (Nat.factorial_pos k))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp <| (taylor_isLittleO_univ (n := k)
    (x₀ := ξ) (hf_smooth.of_le (le_top : (k : WithTop ℕ∞) ≤ ⊤))).bound (half_pos ha_pos)
  refine ⟨a / 2, δ / 2, half_pos ha_pos, half_pos hδ_pos, fun θ hθ ↦ ?_⟩
  have hrem := hδ (by rw [Real.dist_eq]; linarith : dist θ ξ < δ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow] at hrem
  have hmain : |taylorWithinEval f k univ ξ θ| = a * |θ - ξ| ^ k := by
    rw [htaylor θ, abs_mul, abs_mul, abs_inv, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
      abs_pow]; simp only [a, div_eq_mul_inv]; ring
  linarith [abs_sub_abs_le_abs_sub (taylorWithinEval f k univ ξ θ) (f θ),
    abs_sub_comm (f θ) (taylorWithinEval f k univ ξ θ)]

private lemma continuous_iteratedDeriv_two_blaschkeArg {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) : Continuous (iteratedDeriv 2 (blaschkeArg σ)) := by
  rw [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one]
  exact continuousOn_univ.mp (analyticOnNhd_blaschkeArgDeriv hσ).deriv.continuousOn

/-- Global curvature lower bound away from the zeros of $\psi_B''$: if $\psi_B''(0) \ne 0$ and
$\xi : \mathrm{Fin}\, s \to \mathbb{R}$ enumerates all zeros of $\psi_B''$ in $[0, 2\pi)$, then
there exist $c > 0$ and $\varepsilon_0 > 0$ such that
$c \varepsilon^{N - 2} \le |\psi_B''(\theta)|$ for all $0 < \varepsilon \le \varepsilon_0$ and all
$\theta \in [0, 2\pi]$ at distance at least $\varepsilon$ from every $\xi_\ell$. -/
theorem exists_lower_bound_abs_iteratedDeriv_two {m s : ℕ} {σ : Fin m → ℂ} {ξ : Fin s → ℝ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0)
    (h0 : iteratedDeriv 2 (blaschkeArg σ) 0 ≠ 0)
    (hξ_zeros : {x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 (blaschkeArg σ) x = 0} =
      Set.range ξ) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), (∀ l : Fin s, ε ≤ |θ - ξ l|) →
        c * ε ^ (blaschkeMaxOrder σ - 2) ≤ |iteratedDeriv 2 (blaschkeArg σ) θ| := by
  choose cl rl hcl_pos hrl_pos hcl_bd using
    fun l : Fin s ↦ exists_local_lower_bound_abs_iteratedDeriv_two hσ hne (ξ l)
  let r' : Fin s → ℝ := fun l ↦ min (rl l) 1
  let U : Set ℝ := ⋃ l : Fin s, Metric.ball (ξ l) (r' l)
  let K : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi) \ U
  have hf_cont : Continuous (fun θ : ℝ ↦ |iteratedDeriv 2 (blaschkeArg σ) θ|) :=
    (continuous_iteratedDeriv_two_blaschkeArg hσ).abs
  have hK_pos : ∀ θ ∈ K, 0 < |iteratedDeriv 2 (blaschkeArg σ) θ| := by
    intro θ ⟨hθ_Icc, hθ_notU⟩
    refine abs_pos.mpr fun hzero ↦ ?_
    rcases hθ_Icc.2.eq_or_lt with rfl | hlt
    · have hper := iteratedDeriv_blaschkeArg_periodic hσ (by omega : 1 ≤ 2) 0
      rw [zero_add] at hper; exact h0 (hper.symm.trans hzero)
    · obtain ⟨l, rfl⟩ : θ ∈ Set.range ξ := by rw [← hξ_zeros]; exact ⟨⟨hθ_Icc.1, hlt⟩, hzero⟩
      exact hθ_notU (Set.mem_iUnion.mpr ⟨l, Metric.mem_ball_self (lt_min (hrl_pos l) zero_lt_one)⟩)
  have hex_out : ∃ c_out : ℝ, 0 < c_out ∧
      ∀ θ ∈ K, c_out ≤ |iteratedDeriv 2 (blaschkeArg σ) θ| := by
    by_cases hKne : K.Nonempty
    · obtain ⟨θ₀, hθ₀_K, hθ₀_min⟩ :=
        (isCompact_Icc.diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)).exists_isMinOn
          hKne hf_cont.continuousOn
      exact ⟨|iteratedDeriv 2 (blaschkeArg σ) θ₀|, hK_pos θ₀ hθ₀_K, fun θ hθ ↦ hθ₀_min hθ⟩
    · exact ⟨1, zero_lt_one, fun θ hθ ↦ (hKne ⟨θ, hθ⟩).elim⟩
  obtain ⟨c_out, hc_out_pos, hc_out_bd⟩ := hex_out
  have hFin_ne : (Finset.univ : Finset (Fin s)).Nonempty := by
    obtain ⟨ξ₀, hξ₀⟩ := nonempty_zeros_iteratedDeriv_two hσ
    obtain ⟨l₀, _⟩ : ξ₀ ∈ Set.range ξ := by rw [← hξ_zeros]; exact hξ₀
    exact ⟨l₀, Finset.mem_univ l₀⟩
  let c_loc : ℝ := Finset.univ.inf' hFin_ne cl
  let c : ℝ := min c_out c_loc
  have hc_pos : 0 < c :=
    lt_min hc_out_pos ((Finset.lt_inf'_iff hFin_ne).mpr fun l _ ↦ hcl_pos l)
  refine ⟨c, 1, hc_pos, zero_lt_one, fun ε hε_pos hε_le θ hθ_Icc hθ_far ↦ ?_⟩
  by_cases hmemU : θ ∈ U
  · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmemU
    have hdist_rl : |θ - ξ l| ≤ rl l :=
      (by simpa [Real.dist_eq] using hl : |θ - ξ l| < r' l).le.trans (min_le_left _ _)
    have hpow : ε ^ (blaschkeMaxOrder σ - 2) ≤ |θ - ξ l| ^ (blaschkeOrderAt σ (ξ l) - 2) :=
      (pow_le_pow_of_le_one hε_pos.le hε_le
        (Nat.sub_le_sub_right (blaschkeOrderAt_le_blaschkeMaxOrder hσ hne (ξ l)) 2)).trans
        (pow_le_pow_left₀ hε_pos.le (hθ_far l) _)
    have hc_le : c ≤ cl l := (min_le_right _ _).trans (Finset.inf'_le cl (Finset.mem_univ l))
    exact (mul_le_mul hc_le hpow (pow_nonneg hε_pos.le _) (hcl_pos l).le).trans
      (hcl_bd l θ hdist_rl)
  · calc c * ε ^ (blaschkeMaxOrder σ - 2)
        ≤ c * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε_pos.le hε_le) hc_pos.le
      _ ≤ c_out := by rw [mul_one]; exact min_le_left _ _
      _ ≤ |iteratedDeriv 2 (blaschkeArg σ) θ| := hc_out_bd θ ⟨hθ_Icc, hmemU⟩

/-! ### Section 3: Partition Geometry and $C^1$-Weighted Oscillatory Integral Bound -/

private lemma const_sign_of_continuousOn_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hne : ∀ x ∈ Set.Icc a b, f x ≠ 0) :
    (∀ x ∈ Set.Icc a b, 0 < f x) ∨ (∀ x ∈ Set.Icc a b, f x < 0) := by
  rcases lt_or_gt_of_ne (hne a ⟨le_rfl, hab⟩) with ha | ha
  · right; intro x hx; refine (lt_or_gt_of_ne (hne x hx)).resolve_right fun hx' ↦ ?_
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hx.1 (hf.mono (Set.Icc_subset_Icc_right hx.2))
      (⟨ha.le, hx'.le⟩ : (0 : ℝ) ∈ Set.Icc (f a) (f x))
    exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hc0
  · left; intro x hx; refine (lt_or_gt_of_ne (hne x hx)).resolve_left fun hx' ↦ ?_
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1 (hf.mono (Set.Icc_subset_Icc_right hx.2))
      (⟨hx'.le, ha.le⟩ : (0 : ℝ) ∈ Set.Icc (f x) (f a))
    exact hne c ⟨hc.1, hc.2.trans hx.2⟩ hc0

/-- Partition endpoints $0 = p_0 < \xi_0 - \varepsilon < \xi_0 + \varepsilon < \cdots <
\xi_{s-1} + \varepsilon < 2\pi = p_{2s+1}$. -/
private def splitPt {s : ℕ} (ξ : Fin s → ℝ) (ε : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if h : j - 1 < 2 * s then
    if (j - 1) % 2 = 0 then ξ ⟨(j - 1) / 2, by omega⟩ - ε
    else ξ ⟨(j - 1) / 2, by omega⟩ + ε
  else 2 * Real.pi

private lemma splitPt_zero {s : ℕ} (ξ : Fin s → ℝ) (ε : ℝ) : splitPt ξ ε 0 = 0 := by simp [splitPt]

private lemma splitPt_end {s : ℕ} (ξ : Fin s → ℝ) (ε : ℝ) :
    splitPt ξ ε (2 * s + 1) = 2 * Real.pi := by simp [splitPt]

private lemma splitPt_odd {s : ℕ} (ξ : Fin s → ℝ) (ε : ℝ) {l : ℕ} (hl : l < s) :
    splitPt ξ ε (2 * l + 1) = ξ ⟨l, hl⟩ - ε := by
  simp only [splitPt, show 2 * l + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel,
    show 2 * l < 2 * s by omega, ↓reduceDIte, show (2 * l) % 2 = 0 by omega,
    show (2 * l) / 2 = l by omega]

private lemma splitPt_even_succ {s : ℕ} (ξ : Fin s → ℝ) (ε : ℝ) {l : ℕ} (hl : l < s) :
    splitPt ξ ε (2 * l + 2) = ξ ⟨l, hl⟩ + ε := by
  simp only [splitPt, show 2 * l + 2 ≠ 0 by omega, ↓reduceIte,
    show 2 * l + 2 - 1 = 2 * l + 1 by omega, show 2 * l + 1 < 2 * s by omega, ↓reduceDIte,
    show (2 * l + 1) % 2 ≠ 0 by omega, show (2 * l + 1) / 2 = l by omega]

private lemma splitPt_bounds {s : ℕ} (hs : 0 < s) {ξ : Fin s → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hleft : ε < ξ ⟨0, hs⟩) (hright : ξ ⟨s - 1, by omega⟩ + ε < 2 * Real.pi)
    (hgap : ∀ l₁ l₂ : Fin s, l₁ < l₂ → 2 * ε < ξ l₂ - ξ l₁) :
    (∀ j < 2 * s + 1, splitPt ξ ε j ≤ splitPt ξ ε (j + 1)) ∧
      (∀ j ≤ 2 * s + 1, splitPt ξ ε j ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have hstep : ∀ j < 2 * s + 1, splitPt ξ ε j ≤ splitPt ξ ε (j + 1) := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [splitPt_zero, show (1 : ℕ) = 2 * 0 + 1 from rfl, splitPt_odd ξ ε hs]; linarith
    · rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [show j = 2 * (r - 1) + 2 by omega, splitPt_even_succ ξ ε (by omega : r - 1 < s)]
        by_cases hrs : r = s
        · rw [show 2 * (r - 1) + 2 + 1 = 2 * s + 1 by omega, splitPt_end,
            show (⟨r - 1, by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ by ext; simp [hrs]]; linarith
        · have hr_lt : r < s := by omega
          rw [show 2 * (r - 1) + 2 + 1 = 2 * r + 1 by omega, splitPt_odd ξ ε hr_lt]
          linarith [hgap ⟨r - 1, by omega⟩ ⟨r, hr_lt⟩ (by change r - 1 < r; omega)]
      · have hr_lt : r < s := by omega
        rw [hr, splitPt_odd ξ ε hr_lt, show 2 * r + 1 + 1 = 2 * r + 2 by omega,
          splitPt_even_succ ξ ε hr_lt]; linarith
  have hmono : ∀ a b, a ≤ b → b ≤ 2 * s + 1 → splitPt ξ ε a ≤ splitPt ξ ε b := fun a b hab hb ↦ by
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hstep b (by omega))
  exact ⟨hstep, fun j hj ↦ ⟨splitPt_zero ξ ε ▸ hmono 0 j (Nat.zero_le j) hj,
    splitPt_end ξ ε ▸ hmono j (2 * s + 1) hj le_rfl⟩⟩

private lemma splitPt_even_far {s : ℕ} (hs : 0 < s) {ξ : Fin s → ℝ} (hξ_mono : StrictMono ξ)
    {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : j < 2 * s + 1) (heven : Even j)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (splitPt ξ ε j) (splitPt ξ ε (j + 1))) :
    ∀ l : Fin s, ε ≤ |θ - ξ l| := by
  obtain ⟨r, rfl⟩ := heven; intro l
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have h1 := hθ.2; rw [show 0 + 0 + 1 = 2 * 0 + 1 from rfl, splitPt_odd ξ ε hs] at h1
    have hle : ξ ⟨0, hs⟩ ≤ ξ l := hξ_mono.monotone (by change 0 ≤ l.val; omega)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · have h1 := hθ.1
    rw [show r + r = 2 * (r - 1) + 2 by omega, splitPt_even_succ ξ ε (by omega : r - 1 < s)] at h1
    by_cases hlr : l.val < r
    · have hle : ξ l ≤ ξ ⟨r - 1, by omega⟩ := hξ_mono.monotone (by change l.val ≤ r - 1; omega)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hr_lt : r < s := by omega
      have h2 := hθ.2; rw [show r + r + 1 = 2 * r + 1 by omega, splitPt_odd ξ ε hr_lt] at h2
      have hle : ξ ⟨r, hr_lt⟩ ≤ ξ l := hξ_mono.monotone (by change r ≤ l.val; omega)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

private lemma exists_split_margin {s : ℕ} (hs : 0 < s) {ξ : Fin s → ℝ}
    (hξ_mono : StrictMono ξ) (hξ_pos : 0 < ξ ⟨0, hs⟩)
    (hξ_lt : ξ ⟨s - 1, by omega⟩ < 2 * Real.pi) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        ε < ξ ⟨0, hs⟩ ∧ ξ ⟨s - 1, by omega⟩ + ε < 2 * Real.pi ∧
          ∀ l₁ l₂ : Fin s, l₁ < l₂ → 2 * ε < ξ l₂ - ξ l₁ := by
  classical
  let gap : Fin s × Fin s → ℝ := fun p ↦ if p.1 < p.2 then (ξ p.2 - ξ p.1) / 3 else ε₀
  have hne2 : (Finset.univ : Finset (Fin s × Fin s)).Nonempty :=
    ⟨(⟨0, hs⟩, ⟨0, hs⟩), Finset.mem_univ _⟩
  let g₁ : ℝ := Finset.univ.inf' hne2 gap
  have hg₁ : 0 < g₁ := (Finset.lt_inf'_iff hne2).mpr fun p _ ↦ by
    dsimp only [gap]; split_ifs with hlt
    · exact div_pos (sub_pos.mpr (hξ_mono hlt)) (by norm_num)
    · exact hε₀
  refine ⟨min (min ε₀ g₁) (min (ξ ⟨0, hs⟩ / 2) ((2 * Real.pi - ξ ⟨s - 1, by omega⟩) / 2)),
    lt_min (lt_min hε₀ hg₁) (lt_min (half_pos hξ_pos) (half_pos (sub_pos.mpr hξ_lt))),
    (min_le_left _ _).trans (min_le_left _ _), fun ε _ hε ↦ ⟨?_, ?_, fun l₁ l₂ hlt ↦ ?_⟩⟩
  · linarith [hε.trans ((min_le_right _ _).trans (min_le_left _ _))]
  · linarith [hε.trans ((min_le_right _ _).trans (min_le_right _ _))]
  · have h1 : ε ≤ g₁ := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : g₁ ≤ (ξ l₂ - ξ l₁) / 3 := by
      simpa [gap, hlt] using Finset.inf'_le gap (Finset.mem_univ (l₁, l₂))
    linarith [hξ_mono hlt]

private lemma rpow_curv_sqrt_inv {c : ℝ} (hc : 0 < c) {n N : ℕ} (hn : 1 ≤ n) (hN : 3 ≤ N) :
    (Real.sqrt ((n : ℝ) * (c * ((n : ℝ) ^ (-(1 : ℝ) / (N : ℝ))) ^ (N - 2))))⁻¹ =
      (Real.sqrt c)⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / (N : ℝ))) ^ (N - 2) =
      (n : ℝ) ^ ((2 : ℝ) / (N : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_sub (by omega : 2 ≤ N),
      Nat.cast_ofNat, ← Real.rpow_one_add' hn_pos.le]
    · congr 1; field_simp [hN_pos.ne']; ring
    · have : 1 + -(1 : ℝ) / (N : ℝ) * ((N : ℝ) - 2) = 2 / (N : ℝ) := by
        field_simp [hN_pos.ne']; ring
      rw [this]; positivity
  rw [show (n : ℝ) * (c * ((n : ℝ) ^ (-(1 : ℝ) / (N : ℝ))) ^ (N - 2)) =
      c * (n : ℝ) ^ ((2 : ℝ) / (N : ℝ)) by rw [← mul_assoc, mul_comm (n : ℝ) c, mul_assoc, hpow],
    Real.sqrt_mul hc.le, Real.sqrt_eq_rpow (x := (n : ℝ) ^ ((2 : ℝ) / (N : ℝ))),
    ← Real.rpow_mul hn_pos.le,
    show (2 : ℝ) / (N : ℝ) * (1 / 2 : ℝ) = (1 : ℝ) / (N : ℝ) by ring, mul_inv,
    ← Real.rpow_neg hn_pos.le, neg_div]

private lemma norm_integral_subinterval_of_curv {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) {ψ ψ' : ℝ → ℂ} {a b μ₀ M₀ M₁ : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) (2 * Real.pi))
    (hμ₀ : 0 < μ₀) (hM₁ : 0 ≤ M₁)
    (hψ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt ψ (ψ' θ) θ)
    (hψ'_cont : ContinuousOn ψ' (Set.Icc (0 : ℝ) (2 * Real.pi)))
    (hψ_bd : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖ψ θ‖ ≤ M₀)
    (hψ'_bd : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖ψ' θ‖ ≤ M₁)
    (hcurv : ∀ θ ∈ Set.Icc a b, μ₀ ≤ |iteratedDeriv 2 (blaschkeArg σ) θ|)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ‖∫ θ in a..b,
        ψ θ * Complex.exp (Complex.I * (((n : ℝ) * blaschkeArg σ θ - (k : ℝ) * θ : ℝ) : ℂ))‖ ≤
      4 * Real.sqrt 2 / Real.sqrt ((n : ℝ) * μ₀) * (M₀ + M₁ * (2 * Real.pi)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsign := const_sign_of_continuousOn_ne_zero hab
    (continuous_iteratedDeriv_two_blaschkeArg hσ).continuousOn fun θ hθ hzero ↦ by
      have := hcurv θ hθ; rw [hzero, abs_zero] at this; linarith
  have hF_curv : (∀ θ ∈ Set.Icc a b, (n : ℝ) * μ₀ ≤ (n : ℝ) * iteratedDeriv 2 (blaschkeArg σ) θ) ∨
      (∀ θ ∈ Set.Icc a b, (n : ℝ) * iteratedDeriv 2 (blaschkeArg σ) θ ≤ -((n : ℝ) * μ₀)) :=
    hsign.imp (fun hpos θ hθ ↦ by
        have h1 := hcurv θ hθ; rw [abs_of_pos (hpos θ hθ)] at h1
        exact mul_le_mul_of_nonneg_left h1 hn_pos.le)
      (fun hneg θ hθ ↦ by
        have h1 := hcurv θ hθ; rw [abs_of_neg (hneg θ hθ)] at h1; nlinarith)
  have hvdc := MeasureTheory.norm_integral_mul_exp_I_le_of_deriv2_ge_c1 hab (mul_pos hn_pos hμ₀)
    (fun θ _ ↦ ((hasDerivAt_blaschkeArg hσ θ).const_mul (n : ℝ)).sub
      (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ)))
    (fun θ _ ↦ by
      have hd : HasDerivAt (blaschkeArgDeriv σ) (iteratedDeriv 2 (blaschkeArg σ) θ) θ := by
        rw [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one]
        exact ((analyticOnNhd_blaschkeArgDeriv hσ) θ trivial).differentiableAt.hasDerivAt
      exact (hd.const_mul (n : ℝ)).sub_const (k : ℝ))
    hF_curv (fun θ hθ ↦ hψ θ (hsub hθ)) (hψ'_cont.mono hsub)
  have hint_bd : ∫ θ in a..b, ‖ψ' θ‖ ≤ M₁ * (2 * Real.pi) := by
    have h1 := intervalIntegral.integral_mono_on hab
      ((hψ'_cont.mono hsub).norm.intervalIntegrable_of_Icc hab)
      (intervalIntegrable_const (μ := volume)) (fun θ hθ ↦ hψ'_bd θ (hsub hθ))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : b - a ≤ 2 * Real.pi := by linarith [(hsub ⟨le_rfl, hab⟩).1, (hsub ⟨hab, le_rfl⟩).2]
    exact h1.trans (by rw [mul_comm M₁]; exact mul_le_mul_of_nonneg_right hlen hM₁)
  have hψb_bd : ‖ψ b‖ ≤ M₀ := hψ_bd b (hsub ⟨hab, le_rfl⟩)
  exact hvdc.trans (by gcongr)

private lemma exists_weighted_oscillatory_upper_bound_of_deriv2_zero_ne_zero
    {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0)
    (h0 : iteratedDeriv 2 (blaschkeArg σ) 0 ≠ 0)
    {ψ ψ' : ℝ → ℂ}
    (hψ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt ψ (ψ' θ) θ)
    (hψ'_cont : ContinuousOn ψ' (Set.Icc (0 : ℝ) (2 * Real.pi))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        ψ θ * Complex.exp (Complex.I * (((n : ℝ) * blaschkeArg σ θ - (k : ℝ) * θ : ℝ) : ℂ))‖ ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder σ : ℝ)) := by
  obtain ⟨s, hs, ξ, _, hξ_mono, hξ_mem, hξ_zeros, _, _⟩ :=
    exists_strictMono_zeros_blaschkeArg hσ hne
  obtain ⟨c, ε₀, hc_pos, hε₀_pos, hcurv_bd⟩ :=
    exists_lower_bound_abs_iteratedDeriv_two hσ hne h0 hξ_zeros
  have hN3 : 3 ≤ blaschkeMaxOrder σ := three_le_blaschkeMaxOrder hσ hne
  let N : ℕ := blaschkeMaxOrder σ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hξ0_pos : 0 < ξ ⟨0, hs⟩ := lt_of_le_of_ne (hξ_mem ⟨0, hs⟩).1 fun heq ↦
    h0 ((by rw [hξ_zeros]; exact ⟨⟨0, hs⟩, heq.symm⟩ :
      (0 : ℝ) ∈ {x ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | iteratedDeriv 2 (blaschkeArg σ) x = 0}).2)
  obtain ⟨ε₁, hε₁_pos, hε₁_le_ε₀, hmargin⟩ :=
    exists_split_margin hs hξ_mono hξ0_pos (hξ_mem ⟨s - 1, by omega⟩).2 hε₀_pos
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    fun θ hθ ↦ (hψ θ hθ).continuousAt.continuousWithinAt
  obtain ⟨M₀', hM₀'⟩ := isCompact_Icc.bddAbove_image hψ_cont.norm
  obtain ⟨M₁', hM₁'⟩ := isCompact_Icc.bddAbove_image hψ'_cont.norm
  let M₀ : ℝ := max 0 M₀'; let M₁ : ℝ := max 0 M₁'
  have hM₀_nn : 0 ≤ M₀ := le_max_left _ _; have hM₁_nn : 0 ≤ M₁ := le_max_left _ _
  have hψ_bd : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖ψ θ‖ ≤ M₀ :=
    fun θ hθ ↦ (hM₀' ⟨θ, hθ, rfl⟩).trans (le_max_right _ _)
  have hψ'_bd : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖ψ' θ‖ ≤ M₁ :=
    fun θ hθ ↦ (hM₁' ⟨θ, hθ, rfl⟩).trans (le_max_right _ _)
  let B_even : ℝ := 4 * Real.sqrt 2 / Real.sqrt c * (M₀ + M₁ * (2 * Real.pi))
  let B_step : ℝ := max (2 * M₀) B_even
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max (1 : ℝ) (ε₁⁻¹ ^ N))
  let C_large : ℝ := ((2 * s + 1 : ℕ) : ℝ) * B_step
  let C_small : ℝ := M₀ * (2 * Real.pi) * (N₀ : ℝ) ^ ((1 : ℝ) / (N : ℝ))
  let C : ℝ := max C_large C_small + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ C_large := mul_nonneg (Nat.cast_nonneg _)
      ((mul_nonneg zero_le_two hM₀_nn).trans (le_max_left _ _))
    linarith [le_max_left C_large C_small]
  refine ⟨C, hC_pos, fun n hn k ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let G : ℝ → ℂ := fun θ ↦
    ψ θ * Complex.exp (Complex.I * (((n : ℝ) * blaschkeArg σ θ - (k : ℝ) * θ : ℝ) : ℂ))
  have harg_cont : Continuous (blaschkeArg σ) :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_blaschkeArg hσ θ).continuousAt
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    hψ_cont.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_const.mul harg_cont).sub
          (continuous_const.mul continuous_id)).continuousOn)))
  have htriv_Icc : ∀ {u v : ℝ}, u ≤ v → Set.Icc u v ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) →
      ‖∫ θ in u..v, G θ‖ ≤ M₀ * (v - u) := fun {u v} huv hsub ↦ by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₀) (a := u) (b := v)
      (f := G) fun θ hθ ↦ by
        rw [Set.uIoc_of_le huv] at hθ; dsimp only [G]
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hψ_bd θ (hsub (Set.Ioc_subset_Icc_self hθ))
    rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at hbd
  by_cases hn_ge : N₀ ≤ n
  · let ε : ℝ := (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ))
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
    have hε_le_ε₁ : ε ≤ ε₁ := by
      have h1 : ε₁⁻¹ ^ N ≤ (n : ℝ) :=
        ((le_max_right (1 : ℝ) _).trans hN₀).trans (Nat.cast_le.mpr hn_ge)
      have h2 : ε₁⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
        calc ε₁⁻¹ = (ε₁⁻¹ ^ N) ^ ((1 : ℝ) / (N : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hε₁_pos.le),
                mul_one_div_cancel hN_pos.ne', Real.rpow_one]
          _ ≤ (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
              Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr hε₁_pos.le) N) h1 (by positivity)
      simpa [ε, neg_div, Real.rpow_neg hn_pos.le] using
        (by simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hε₁_pos) h2 :
          ((n : ℝ) ^ ((1 : ℝ) / (N : ℝ)))⁻¹ ≤ ε₁)
    obtain ⟨hleft, hright, hgap⟩ := hmargin ε hε_pos hε_le_ε₁
    obtain ⟨hstep, hmem⟩ := splitPt_bounds hs hε_pos hleft hright hgap
    have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), G θ =
        ∑ j ∈ Finset.range (2 * s + 1), ∫ θ in splitPt ξ ε j..splitPt ξ ε (j + 1), G θ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (a := splitPt ξ ε)
        (n := 2 * s + 1) (f := G) (μ := volume) fun j hj ↦
          (hG_cont.mono (by rw [Set.uIcc_of_le (hstep j hj)]
                            exact Set.Icc_subset_Icc (hmem j (by omega)).1
                              (hmem (j + 1) (by omega)).2)).intervalIntegrable
      rw [splitPt_zero, splitPt_end] at h; exact h.symm
    have hterm_bd : ∀ j ∈ Finset.range (2 * s + 1),
        ‖∫ θ in splitPt ξ ε j..splitPt ξ ε (j + 1), G θ‖ ≤ B_step * ε := fun j hj ↦ by
      have hj_lt : j < 2 * s + 1 := Finset.mem_range.mp hj
      have hab : splitPt ξ ε j ≤ splitPt ξ ε (j + 1) := hstep j hj_lt
      have hsub : Set.Icc (splitPt ξ ε j) (splitPt ξ ε (j + 1)) ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
        Set.Icc_subset_Icc (hmem j (by omega)).1 (hmem (j + 1) (by omega)).2
      rcases Nat.even_or_odd j with heven | ⟨r, rfl⟩
      · have hbd := norm_integral_subinterval_of_curv hσ hab hsub
          (mul_pos hc_pos (pow_pos hε_pos (N - 2))) hM₁_nn hψ hψ'_cont hψ_bd hψ'_bd
          (fun θ hθ ↦ hcurv_bd ε hε_pos (hε_le_ε₁.trans hε₁_le_ε₀) θ (hsub hθ)
            (splitPt_even_far hs hξ_mono hε_pos.le hj_lt heven hθ)) hn k
        calc ‖∫ θ in splitPt ξ ε j..splitPt ξ ε (j + 1), G θ‖
            ≤ B_even * ε := hbd.trans_eq (by
              dsimp only [B_even]
              rw [div_eq_mul_inv, div_eq_mul_inv, rpow_curv_sqrt_inv hc_pos hn hN3]; ring)
          _ ≤ B_step * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le
      · have hr_lt : r < s := by omega
        have hlen : splitPt ξ ε (2 * r + 1 + 1) - splitPt ξ ε (2 * r + 1) = 2 * ε := by
          rw [splitPt_odd ξ ε hr_lt, show 2 * r + 1 + 1 = 2 * r + 2 by omega,
            splitPt_even_succ ξ ε hr_lt]; ring
        have htriv := htriv_Icc hab hsub; rw [hlen] at htriv
        calc ‖∫ θ in splitPt ξ ε (2 * r + 1)..splitPt ξ ε (2 * r + 1 + 1), G θ‖
            ≤ 2 * M₀ * ε := by linarith
          _ ≤ B_step * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi), G θ‖
        ≤ ∑ j ∈ Finset.range (2 * s + 1), ‖∫ θ in splitPt ξ ε j..splitPt ξ ε (j + 1), G θ‖ := by
          rw [hsplit]; exact norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range (2 * s + 1), B_step * ε := Finset.sum_le_sum hterm_bd
      _ = C_large * ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ C * ε := mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith [le_max_left C_large C_small]) hε_pos.le
  · have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (le_of_not_ge hn_ge)
    have htriv : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), G θ‖ ≤ M₀ * (2 * Real.pi) := by
      simpa only [sub_zero] using htriv_Icc (by positivity) Subset.rfl
    have h1 : (1 : ℝ) ≤ (N₀ : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) := by
      have hmul : (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) = 1 := by
        rw [← Real.rpow_add hn_pos, neg_div, add_neg_cancel, Real.rpow_zero]
      exact hmul.symm.le.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hn_pos.le hn_le (by positivity)) (Real.rpow_nonneg hn_pos.le _))
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi), G θ‖
        ≤ M₀ * (2 * Real.pi) *
            ((N₀ : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ))) :=
          htriv.trans (by simpa only [mul_one] using
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hM₀_nn (by positivity)))
      _ = C_small * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) := by dsimp only [C_small]; ring
      _ ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_right
          (by dsimp only [C]; linarith [le_max_right C_large C_small])
          (Real.rpow_nonneg hn_pos.le _)

/-! ### Section 4: Upper Bound for $\|\widehat{B^n}\|_{\ell^\infty}$ and Weighted Coefficients -/

private lemma norm_two_mul_pi_complex : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
  rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]

/-- Upper bound half of the main theorem: for any finite Blaschke product $B_\sigma$ with all zeros
in $\mathbb{D}$ and at least one nonzero zero, there exists $C > 0$ such that
$\|\widehat{B_\sigma^n}\|_{\ell^\infty} \le C n^{-1/N}$ for all $n \ge 1$, where
$N = \mathrm{blaschkeMaxOrder}\,\sigma$. -/
theorem blaschkeFourierLinfty_upper_bound {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      blaschkeFourierLinfty σ n ≤ C * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder σ : ℝ)) := by
  obtain ⟨α, hα⟩ := exists_rotateZeros_deriv2_zero_ne_zero hσ hne
  let σ' := rotateZeros α σ
  have hσ' : ∀ j, σ' j ∈ Metric.ball (0 : ℂ) 1 := rotateZeros_mem_ball α hσ
  have hne' : ∃ j, σ' j ≠ 0 := hne.imp fun _ hj ↦ mul_ne_zero (Complex.exp_ne_zero _) hj
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_weighted_oscillatory_upper_bound_of_deriv2_zero_ne_zero
    hσ' hne' hα (ψ := fun _ ↦ (1 : ℂ)) (ψ' := fun _ ↦ (0 : ℂ))
    (fun _ _ ↦ hasDerivAt_const _ _) continuousOn_const
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨C / (2 * Real.pi), div_pos hC_pos hpi_pos, fun n hn ↦ ?_⟩
  rw [← blaschkeFourierLinfty_rotateZeros α σ n, ← blaschkeMaxOrder_rotateZeros α hσ hne,
    blaschkeFourierLinfty_def]
  refine ciSup_le fun k ↦ ?_
  rw [blaschkeFourierCoeff_eq_exp_arg hσ' n k, norm_mul, norm_inv, norm_two_mul_pi_complex]
  have hk := hC_bd n hn k; simp only [one_mul] at hk
  exact (mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hpi_pos.le)).trans_eq (by ring)

/-- Uniform $O(n^{-1/N})$ upper bound for the weighted Fourier coefficients of
$B_\sigma^n(e^{\mathrm{i}\theta}) / (e^{\mathrm{i}\theta} - w)$ with $w \in \mathbb{D}$. -/
theorem weighted_blaschkeFourier_upper_bound {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ Metric.ball (0 : ℂ) 1) (hne : ∃ j, σ j ≠ 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
      ‖(2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (θ : ℂ)))) ^ n /
          (Complex.exp (Complex.I * (θ : ℂ)) - w)) *
          Complex.exp (-(Complex.I * (k : ℂ) * (θ : ℂ)))‖ ≤
        C * (n : ℝ) ^ (-(1 : ℝ) / (blaschkeMaxOrder σ : ℝ)) := by
  obtain ⟨α, hα⟩ := exists_rotateZeros_deriv2_zero_ne_zero hσ hne
  let σ' := rotateZeros α σ
  have hσ' : ∀ j, σ' j ∈ Metric.ball (0 : ℂ) 1 := rotateZeros_mem_ball α hσ
  have hne' : ∃ j, σ' j ≠ 0 := hne.imp fun _ hj ↦ mul_ne_zero (Complex.exp_ne_zero _) hj
  let c₀ : ℝ := blaschkeArg σ α - blaschkeArg σ' 0
  have harg_shift : ∀ θ : ℝ, blaschkeArg σ (θ + α) = blaschkeArg σ' θ + c₀ := by
    have hdiff : ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ ↦ blaschkeArg σ (t + α) - blaschkeArg σ' t) 0 θ := fun θ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ blaschkeArg σ (t + α)) (blaschkeArgDeriv σ (θ + α)) θ := by
        have h := (hasDerivAt_blaschkeArg hσ (θ + α)).comp θ ((hasDerivAt_id θ).add_const α)
        rw [mul_one] at h; exact h
      have h2 : HasDerivAt (blaschkeArg σ') (blaschkeArgDeriv σ (θ + α)) θ := by
        rw [← blaschkeArgDeriv_rotateZeros α σ θ]; exact hasDerivAt_blaschkeArg hσ' θ
      simpa only [sub_self] using h1.fun_sub h2
    intro θ
    have hconst := is_const_of_deriv_eq_zero
      (fun t ↦ (hdiff t).differentiableAt) (fun t ↦ (hdiff t).deriv) θ 0
    simp only [zero_add] at hconst; linarith
  have hden_ne : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) - w ≠ 0 := fun t h0 ↦ by
    have h1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = ‖w‖ := by rw [sub_eq_zero.mp h0]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I] at h1; linarith [mem_ball_zero_iff.mp hw]
  let ψ : ℝ → ℂ := fun θ ↦ (Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) - w)⁻¹
  let ψ' : ℝ → ℂ := fun θ ↦
    -(Complex.I * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ))) /
      (Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) - w) ^ 2
  have hψ_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), HasDerivAt ψ (ψ' θ) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * ((t + α : ℝ) : ℂ)) Complex.I θ := by
      simpa using (((hasDerivAt_id θ).add_const α).ofReal_comp).const_mul Complex.I
    have hinner : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((t + α : ℝ) : ℂ)) - w)
        (Complex.I * Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ))) θ := by
      simpa [mul_comm] using (h1.cexp).sub_const w
    exact hinner.inv (hden_ne (θ + α))
  have hψ'_cont : ContinuousOn ψ' (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (Continuous.div (by fun_prop) (by fun_prop)
      (fun θ ↦ pow_ne_zero 2 (hden_ne (θ + α)))).continuousOn
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_weighted_oscillatory_upper_bound_of_deriv2_zero_ne_zero
    hσ' hne' hα hψ_deriv hψ'_cont
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨C / (2 * Real.pi), div_pos hC_pos hpi_pos, fun n hn k ↦ ?_⟩
  rw [← blaschkeMaxOrder_rotateZeros α hσ hne]
  let g : ℝ → ℂ := fun t ↦
    ((Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * (t : ℂ)))) ^ n /
      (Complex.exp (Complex.I * (t : ℂ)) - w)) * Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ)))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    dsimp only [g]
    have h1 : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) := by
      rw [show Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_periodic]
    have h2 : Complex.exp (-(Complex.I * (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ))) := by
      rw [show -(Complex.I * (k : ℂ) * ((t + 2 * Real.pi : ℝ) : ℂ)) =
        -(Complex.I * (k : ℂ) * (t : ℂ)) + (((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-(k : ℤ)), mul_one]
    rw [h1, h2]
  have hshift : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + α) := by
    rw [intervalIntegral.integral_comp_add_right g α, zero_add, add_comm (2 * Real.pi) α]
    simpa using (hg_per.intervalIntegral_add_eq α 0).symm
  let u : ℂ := Complex.exp (Complex.I * (((n : ℝ) * c₀ - (k : ℝ) * α : ℝ) : ℂ))
  have hu : ‖u‖ = 1 := by dsimp only [u]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hfn : (fun θ : ℝ ↦ g (θ + α)) = fun θ : ℝ ↦ u * (ψ θ *
      Complex.exp (Complex.I * (((n : ℝ) * blaschkeArg σ' θ - (k : ℝ) * θ : ℝ) : ℂ))) := by
    ext θ; dsimp only [g, u, ψ]
    rw [← exp_I_blaschkeArg_eq hσ (θ + α), harg_shift θ, ← Complex.exp_nat_mul, div_eq_mul_inv]
    have hexp : Complex.exp ((n : ℂ) * (Complex.I * ((blaschkeArg σ' θ + c₀ : ℝ) : ℂ))) *
        Complex.exp (-(Complex.I * (k : ℂ) * ((θ + α : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (((n : ℝ) * c₀ - (k : ℝ) * α : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((n : ℝ) * blaschkeArg σ' θ - (k : ℝ) * θ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) - w)⁻¹ * hexp
  change ‖(2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g t‖ ≤ _
  rw [hshift, hfn, intervalIntegral.integral_const_mul, norm_mul, norm_inv,
    norm_two_mul_pi_complex, norm_mul, hu, one_mul]
  exact (mul_le_mul_of_nonneg_left (hC_bd n hn k) (inv_nonneg.mpr hpi_pos.le)).trans_eq (by ring)

end Papers.arxiv_2401_17520
