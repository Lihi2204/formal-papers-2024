module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12152.Defs

import Papers.arxiv_2406_12152.UnimodalIntegral

/-!
# Stieltjes Partial Error, Structural Decomposition, and Riemann-Sum Bounds

This module formalizes the structural decomposition of the Stieltjes approximation error
$\varepsilon(x)$ (`arXiv:2406.12152v4`) into discrete errors $\varepsilon_k$ and partial error
increments $\Delta(x)$ and $\Delta_k$, strict decreasingness of $\varepsilon(x)$ on
$[e, \infty)$, unimodality of the integral kernel $f_k(u)$ on $[0, 1]$, and uniform-partition
Riemann-sum bounds for $\Delta_k$ and $\varepsilon_n$:

- **Positivity and local monotonicity of $\Delta(x)$ (`stieltjesPartialError_pos`,
  `stieltjesPartialSeqError_pos`, `stieltjesPartialError_strictMono_and_le`,
  `stieltjesPartialError_le_seq`)**: strict positivity of $\Delta(x)$ for $x > e$ and of
  $\Delta_k$ for $k \ge 2$, together with $0 < \Delta(x) < \Delta(y) \le \Delta_{n+1}$ on each
  exponential interval $(e^n, e^{n+1}]$.
- **Structural decomposition and monotonicity of $\varepsilon(x)$
  (`stieltjesApproxError_eq_seq_sub_partialError`, `stieltjesSeqError_succ`,
  `stieltjesSeqError_eq_sub_sum`, `stieltjesApproxError_eq_seq_sub_sum_sub_partialError`,
  `stieltjesApproxError_strictAnti`, `strictAntiOn_stieltjesApproxError`,
  `stieltjesApproxError_mem_Ioc_seq`)**: telescopic identities relating $\varepsilon(x)$,
  $\varepsilon_k$, $\Delta_k$, and $\Delta(x)$, strict antitonicity of $\varepsilon(x)$ on
  $[e, \infty)$, and the discrete bracketing
  $\varepsilon_{\lfloor \log x \rfloor_+ + 1} < \varepsilon(x) \le
  \varepsilon_{\lfloor \log x \rfloor_+}$.
- **Kernel unimodality and Riemann-sum bounds (`existsUnique_maximizer_stieltjesKernel`,
  `stieltjesKernelMaximizer`, `stieltjesRiemannSum`, `stieltjesRiemannLower`,
  `stieltjesRiemannUpper`, `stieltjesRiemannLocalError`,
  `stieltjesRiemannAccumError`, `stieltjesPartialSeqError_riemann_bounds`,
  `stieltjesSeqError_riemann_bounds`)**: unique interior global maximizer $u_k^* \in (0, 1)$
  of $f_k$, strict unimodality on $[0, u_k^*]$ and $[u_k^*, 1]$, and uniform-partition lower and
  upper Riemann-sum bounds for $\Delta_k$ and $\varepsilon_n$.

## Main declarations

- `stieltjesPartialError_pos`, `stieltjesPartialSeqError_pos`,
  `stieltjesPartialError_strictMono_and_le`, `stieltjesPartialError_le_seq`: positivity
  and local monotonicity of $\Delta(x)$ and $\Delta_k$.
- `stieltjesApproxError_eq_seq_sub_partialError`, `stieltjesSeqError_succ`,
  `stieltjesSeqError_eq_sub_sum`, `stieltjesSeqError_eq_sub_sum_Icc`,
  `stieltjesSeqError_eq_one_sub_sum`,
  `stieltjesApproxError_eq_seq_sub_sum_sub_partialError`: exact decompositions of
  $\varepsilon(x)$ and $\varepsilon_n$ via $\Delta_k$ and $\Delta(x)$.
- `stieltjesApproxError_strictAnti`, `strictAntiOn_stieltjesApproxError`,
  `stieltjesApproxError_mem_Ioc_seq`: strict antitonicity of $\varepsilon$ on $[e, \infty)$
  and discrete bracketing by $\varepsilon_{\lfloor \log x \rfloor_+}$ and
  $\varepsilon_{\lfloor \log x \rfloor_+ + 1}$.
- `existsUnique_maximizer_stieltjesKernel`, `stieltjesKernelMaximizer`,
  `stieltjesKernelMaximizer_def`, `stieltjesKernelMaximizer_mem_Ioo`,
  `strictMonoOn_stieltjesKernel_maximizer`, `strictAntiOn_stieltjesKernel_maximizer`,
  `stieltjesKernel_lt_maximizer`, `stieltjesKernel_le_maximizer`,
  `eq_stieltjesKernelMaximizer_of_max`: existence, uniqueness, and monotonicity properties of
  the maximizer $u_k^* \in (0, 1)$ of $f_k$.
- `stieltjesRiemannSum`, `stieltjesRiemannSum_def`, `stieltjesRiemannLower`,
  `stieltjesRiemannLower_def`, `stieltjesRiemannUpper`, `stieltjesRiemannUpper_def`,
  `stieltjesRiemannLocalError`, `stieltjesRiemannLocalError_def`,
  `stieltjesRiemannLocalError_eq`, `stieltjesRiemannAccumError`,
  `stieltjesRiemannAccumError_def`: uniform-grid Riemann sums and local/accumulated error
  quantities.
- `stieltjesPartialSeqError_riemann_bounds`, `stieltjesSeqError_riemann_bounds`,
  `stieltjesSeqError_riemann_gap_eq_accumError`: unconditional Riemann-sum bounds for
  $\Delta_k$ and $\varepsilon_n$ and accumulated gap identity.

## Source correspondence

- `section3.tex`:
  - `\label{prop:varepsilon(x)-delta(x)}`:
    `stieltjesApproxError_eq_seq_sub_partialError`,
    `stieltjesApproxError_eq_seq_sub_sum_sub_partialError`.
  - `\label{prop:Delta(x)order}`:
    `stieltjesPartialError_pos`, `stieltjesPartialSeqError_pos`,
    `stieltjesPartialError_strictMono_and_le`, `stieltjesPartialError_le_seq`.
- `section6.tex`:
  - `\label{thm:sv_main}`: `stieltjesSeqError_succ`,
    `stieltjesSeqError_eq_sub_sum`, `stieltjesSeqError_eq_sub_sum_Icc`,
    `stieltjesSeqError_eq_one_sub_sum`, `stieltjesApproxError_strictAnti`,
    `strictAntiOn_stieltjesApproxError`, `stieltjesApproxError_mem_Ioc_seq`.
- Auxiliary Riemann-sum and kernel-unimodality results:
  `existsUnique_maximizer_stieltjesKernel`, `stieltjesKernelMaximizer`,
  `stieltjesRiemannSum`, `stieltjesPartialSeqError_riemann_bounds`,
  `stieltjesSeqError_riemann_bounds`, `stieltjesSeqError_riemann_gap_eq_accumError`.
-/

public section

namespace Papers.arxiv_2406_12152

open MeasureTheory Real Set

/-! ### 1. Positivity and local monotonicity of the partial error $\Delta(x)$ -/

private lemma integral_stieltjesKernel_pos {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < ∫ u in a..b, stieltjesKernel n u := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc ha hb
  have hcont : ContinuousOn (stieltjesKernel n) (Set.Icc a b) :=
    (continuousOn_stieltjesKernel hn).mono hsub
  have hnonneg : ∀ u ∈ Set.Ioc a b, 0 ≤ stieltjesKernel n u := fun u hu ↦
    stieltjesKernel_nonneg hn (hsub (Set.Ioc_subset_Icc_self hu))
  have hmid_ab : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  have hmid_01 : (a + b) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact intervalIntegral.integral_pos hab hcont hnonneg
    ⟨(a + b) / 2, hmid_ab, stieltjesKernel_pos hn hmid_01⟩

private lemma integral_stieltjesKernel_le_one {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ u in (0 : ℝ)..a, stieltjesKernel n u) ≤ ∫ u in (0 : ℝ)..1, stieltjesKernel n u := by
  have hcont := continuousOn_stieltjesKernel hn
  have hint1 : IntervalIntegrable (stieltjesKernel n) volume 0 a :=
    (hcont.mono (by rw [uIcc_of_le ha0]; exact Set.Icc_subset_Icc_right ha1)).intervalIntegrable
  have hint2 : IntervalIntegrable (stieltjesKernel n) volume a 1 :=
    (hcont.mono (by rw [uIcc_of_le ha1]; exact Set.Icc_subset_Icc_left ha0)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hrem_nonneg : 0 ≤ ∫ u in a..1, stieltjesKernel n u :=
    intervalIntegral.integral_nonneg ha1 fun u hu ↦
      stieltjesKernel_nonneg hn ⟨ha0.trans hu.1, hu.2⟩
  linarith

/-- Strict positivity of the Stieltjes partial approximation error $\Delta(x)$ for all $x > e$. -/
theorem stieltjesPartialError_pos {x : ℝ} (hx : exp 1 < x) :
    0 < stieltjesPartialError x := by
  set n := stieltjesCeilIndex x
  have hn1 : 1 ≤ n := one_le_stieltjesCeilIndex hx
  have hx_pos : 0 < x := (exp_pos 1).trans hx
  have hmem := mem_Ioc_exp_stieltjesCeilIndex hx
  have hα_pos : 0 < log x - (n : ℝ) := by
    have hlt : (n : ℝ) < log x := by
      rw [← log_exp (n : ℝ)]
      exact log_lt_log (exp_pos (n : ℝ)) hmem.1
    linarith
  have hα_le : log x - (n : ℝ) ≤ 1 := by
    have hle : log x ≤ (n : ℝ) + 1 := by
      rw [← log_exp ((n : ℝ) + 1)]
      exact log_le_log hx_pos hmem.2
    linarith
  rw [stieltjesPartialError_eq_integral_kernel hx]
  exact integral_stieltjesKernel_pos hn1 le_rfl hα_pos hα_le

/-- Strict positivity of the discrete Stieltjes partial approximation error $\Delta_k$ for all
$k \ge 2$. -/
theorem stieltjesPartialSeqError_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < stieltjesPartialSeqError k := by
  rw [stieltjesPartialSeqError_apply]
  exact stieltjesPartialError_pos (exp_lt_exp.mpr (by exact_mod_cast hk))

/-- On each half-open exponential interval $(e^n, e^{n+1}]$ with $n \ge 1$, the partial error
satisfies $0 < \Delta(x) < \Delta(y) \le \Delta_{n+1}$ whenever $e^n < x < y \le e^{n+1}$. -/
theorem stieltjesPartialError_strictMono_and_le {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx : exp (n : ℝ) < x) (hxy : x < y) (hy : y ≤ exp ((n : ℝ) + 1)) :
    0 < stieltjesPartialError x ∧
      stieltjesPartialError x < stieltjesPartialError y ∧
      stieltjesPartialError y ≤ stieltjesPartialSeqError (n + 1) := by
  have hexp1_le : exp 1 ≤ exp (n : ℝ) := exp_le_exp.mpr (by exact_mod_cast hn)
  have hx_gt_e : exp 1 < x := lt_of_le_of_lt hexp1_le hx
  have hy_gt_e : exp 1 < y := hx_gt_e.trans hxy
  have hx_pos : 0 < x := (exp_pos 1).trans hx_gt_e
  have hy_pos : 0 < y := (exp_pos 1).trans hy_gt_e
  have hnx : stieltjesCeilIndex x = n :=
    stieltjesCeilIndex_eq_of_mem_Ioc ⟨hx, hxy.le.trans hy⟩
  have hny : stieltjesCeilIndex y = n :=
    stieltjesCeilIndex_eq_of_mem_Ioc ⟨hx.trans hxy, hy⟩
  have hα_pos : 0 < log x - (n : ℝ) := by
    have hlt : (n : ℝ) < log x := by
      rw [← log_exp (n : ℝ)]
      exact log_lt_log (exp_pos (n : ℝ)) hx
    linarith
  have hαβ : log x - (n : ℝ) < log y - (n : ℝ) := by
    linarith [log_lt_log hx_pos hxy]
  have hβ_le : log y - (n : ℝ) ≤ 1 := by
    have hle : log y ≤ (n : ℝ) + 1 := by
      rw [← log_exp ((n : ℝ) + 1)]
      exact log_le_log hy_pos hy
    linarith
  refine ⟨stieltjesPartialError_pos hx_gt_e, ?_, ?_⟩
  · rw [stieltjesPartialError_eq_integral_kernel hx_gt_e,
      stieltjesPartialError_eq_integral_kernel hy_gt_e, hnx, hny]
    have hcont := continuousOn_stieltjesKernel hn
    have hint1 : IntervalIntegrable (stieltjesKernel n) volume 0 (log x - (n : ℝ)) :=
      (hcont.mono (by
        rw [uIcc_of_le hα_pos.le]
        exact Set.Icc_subset_Icc_right (hαβ.le.trans hβ_le))).intervalIntegrable
    have hint2 : IntervalIntegrable (stieltjesKernel n) volume
        (log x - (n : ℝ)) (log y - (n : ℝ)) :=
      (hcont.mono (by
        rw [uIcc_of_le hαβ.le]
        exact Set.Icc_subset_Icc hα_pos.le hβ_le)).intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hdiff_pos := integral_stieltjesKernel_pos hn hα_pos.le hαβ hβ_le
    linarith
  · rw [stieltjesPartialError_eq_integral_kernel hy_gt_e, hny,
      stieltjesPartialSeqError_succ_eq_integral_kernel hn]
    exact integral_stieltjesKernel_le_one hn (hα_pos.trans hαβ).le hβ_le

/-- Upper bound $\Delta(x) \le \Delta_{n_x + 1}$ for all $x > e$, where
$n_x = \lceil \log x \rceil_+ - 1$. -/
theorem stieltjesPartialError_le_seq {x : ℝ} (hx : exp 1 < x) :
    stieltjesPartialError x ≤ stieltjesPartialSeqError (stieltjesCeilIndex x + 1) := by
  set n := stieltjesCeilIndex x
  have hn1 : 1 ≤ n := one_le_stieltjesCeilIndex hx
  have hx_pos : 0 < x := (exp_pos 1).trans hx
  have hmem := mem_Ioc_exp_stieltjesCeilIndex hx
  have hα_nonneg : 0 ≤ log x - (n : ℝ) := by
    have hlt : (n : ℝ) < log x := by
      rw [← log_exp (n : ℝ)]
      exact log_lt_log (exp_pos (n : ℝ)) hmem.1
    linarith
  have hα_le : log x - (n : ℝ) ≤ 1 := by
    have hle : log x ≤ (n : ℝ) + 1 := by
      rw [← log_exp ((n : ℝ) + 1)]
      exact log_le_log hx_pos hmem.2
    linarith
  rw [stieltjesPartialError_eq_integral_kernel hx,
    stieltjesPartialSeqError_succ_eq_integral_kernel hn1]
  exact integral_stieltjesKernel_le_one hn1 hα_nonneg hα_le

/-! ### 2. Structural decomposition and strict antitonicity of $\varepsilon(x)$ -/

/-- One-interval decomposition $\varepsilon(x) = \varepsilon_{n_x} - \Delta(x)$ for $x > e$, where
$n_x = \lceil \log x \rceil_+ - 1$. -/
theorem stieltjesApproxError_eq_seq_sub_partialError {x : ℝ} (hx : exp 1 < x) :
    stieltjesApproxError x =
      stieltjesSeqError (stieltjesCeilIndex x) - stieltjesPartialError x := by
  set n := stieltjesCeilIndex x
  have hn1 : 1 ≤ n := one_le_stieltjesCeilIndex hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hexp_gt_one : 1 < exp (n : ℝ) := one_lt_exp_iff.mpr hn_pos
  have hmem := mem_Ioc_exp_stieltjesCeilIndex hx
  have hx_gt_one : 1 < x := hexp_gt_one.trans hmem.1
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt_one
  have hpv := pvLogIntegral_sub_eq_logIntegralTrunc_sub_add_integral hexp_gt_one hx_gt_one n
  have hexp_st := stieltjesLogIntegral_exp_nat hn1
  have hst : stieltjesLogIntegral x =
      (log x - (n : ℝ)) * x * (n.factorial : ℝ) / (log x) ^ (n + 1) +
        logIntegralTrunc n x := by
    rcases lt_or_eq_of_le hmem.2 with hxl | hxe
    · have hlog_lo : (n : ℝ) < log x := by
        rw [← log_exp (n : ℝ)]
        exact log_lt_log (exp_pos (n : ℝ)) hmem.1
      have hlog_hi : log x < (n : ℝ) + 1 := by
        rw [← log_exp ((n : ℝ) + 1)]
        exact log_lt_log hx_pos hxl
      have hfloor : ⌊log x⌋₊ = n :=
        (Nat.floor_eq_iff (log_nonneg hx_gt_one.le)).mpr ⟨hlog_lo.le, hlog_hi⟩
      rw [stieltjesLogIntegral_def, hfloor]
    · have hxe_cast : x = exp ((n + 1 : ℕ) : ℝ) := by
        rw [hxe]
        push_cast
        rfl
      have hlog_eq : log x = (n : ℝ) + 1 := by
        rw [hxe, log_exp]
      rw [hxe_cast, stieltjesLogIntegral_exp_nat (by omega), ← hxe_cast, logIntegralTrunc_succ,
        hlog_eq]
      ring
  rw [stieltjesApproxError_def, stieltjesSeqError_apply, stieltjesApproxError_def,
    stieltjesPartialError_def, hst, hexp_st]
  linarith

/-- Discrete one-step recurrence $\varepsilon_{k+1} = \varepsilon_k - \Delta_{k+1}$ for
$k \ge 1$. -/
theorem stieltjesSeqError_succ {k : ℕ} (hk : 1 ≤ k) :
    stieltjesSeqError (k + 1) = stieltjesSeqError k - stieltjesPartialSeqError (k + 1) := by
  have hexp : exp 1 < exp ((k + 1 : ℕ) : ℝ) :=
    exp_lt_exp.mpr (by exact_mod_cast Nat.lt_succ_of_le hk)
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  rw [stieltjesSeqError_apply (k + 1), stieltjesPartialSeqError_apply (k + 1),
    stieltjesApproxError_eq_seq_sub_partialError hexp, hcast, stieltjesCeilIndex_exp_nat_succ]

/-- Telescopic decomposition $\varepsilon_m = \varepsilon_s - \sum_{k=s}^{m-1} \Delta_{k+1}$ over
`Finset.Ico s m` for $1 \le s \le m$. -/
theorem stieltjesSeqError_eq_sub_sum {s m : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) :
    stieltjesSeqError m =
      stieltjesSeqError s - ∑ k ∈ Finset.Ico s m, stieltjesPartialSeqError (k + 1) := by
  induction m, hsm using Nat.le_induction with
  | base => simp
  | succ m hsm ih =>
    rw [stieltjesSeqError_succ (hs.trans hsm), ih, Finset.sum_Ico_succ_top hsm]
    ring

/-- Telescopic decomposition $\varepsilon_m = \varepsilon_s - \sum_{k=s}^{m-1} \Delta_{k+1}$
indexed over `Finset.Icc s (m - 1)` for $1 \le s \le m$. -/
theorem stieltjesSeqError_eq_sub_sum_Icc {s m : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) :
    stieltjesSeqError m =
      stieltjesSeqError s - ∑ k ∈ Finset.Icc s (m - 1), stieltjesPartialSeqError (k + 1) := by
  have hfin : Finset.Icc s (m - 1) = Finset.Ico s m := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hfin]
  exact stieltjesSeqError_eq_sub_sum hs hsm

/-- Telescopic decomposition from $s = 1$:
$\varepsilon_n = \varepsilon_1 - \sum_{k=1}^{n-1} \Delta_{k+1}$ for $n \ge 1$. -/
theorem stieltjesSeqError_eq_one_sub_sum {n : ℕ} (hn : 1 ≤ n) :
    stieltjesSeqError n =
      stieltjesSeqError 1 - ∑ k ∈ Finset.Ico 1 n, stieltjesPartialSeqError (k + 1) :=
  stieltjesSeqError_eq_sub_sum le_rfl hn

/-- General structural decomposition
$\varepsilon(x) = \varepsilon_s - \sum_{k=s+1}^{n_x} \Delta_k - \Delta(x)$ for $x > e$ and
$1 \le s \le n_x$, where $n_x = \lceil \log x \rceil_+ - 1$. -/
theorem stieltjesApproxError_eq_seq_sub_sum_sub_partialError {x : ℝ} (hx : exp 1 < x) {s : ℕ}
    (hs : 1 ≤ s) (hsn : s ≤ stieltjesCeilIndex x) :
    stieltjesApproxError x =
      stieltjesSeqError s -
        (∑ k ∈ Finset.Icc (s + 1) (stieltjesCeilIndex x), stieltjesPartialSeqError k) -
        stieltjesPartialError x := by
  rw [stieltjesApproxError_eq_seq_sub_partialError hx, stieltjesSeqError_eq_sub_sum hs hsn]
  have hshift :
      (∑ k ∈ Finset.Ico s (stieltjesCeilIndex x), stieltjesPartialSeqError (k + 1)) =
        ∑ k ∈ Finset.Icc (s + 1) (stieltjesCeilIndex x), stieltjesPartialSeqError k :=
    Finset.sum_Ico_add' stieltjesPartialSeqError s (stieltjesCeilIndex x) 1
  rw [hshift]

/-- Strict decreasingness of the Stieltjes approximation error: $\varepsilon(y) < \varepsilon(x)$
for all $e \le x < y$. -/
theorem stieltjesApproxError_strictAnti {x y : ℝ} (hx : exp 1 ≤ x) (hxy : x < y) :
    stieltjesApproxError y < stieltjesApproxError x := by
  rcases eq_or_lt_of_le hx with rfl | hx_gt
  · have hy_eq := stieltjesApproxError_eq_seq_sub_sum_sub_partialError hxy le_rfl
      (one_le_stieltjesCeilIndex hxy)
    rw [stieltjesSeqError_apply, Nat.cast_one] at hy_eq
    have hsum_nonneg :
        0 ≤ ∑ k ∈ Finset.Icc 2 (stieltjesCeilIndex y), stieltjesPartialSeqError k :=
      Finset.sum_nonneg fun k hk ↦
        (stieltjesPartialSeqError_pos (Finset.mem_Icc.mp hk).1).le
    have hΔy_pos := stieltjesPartialError_pos hxy
    linarith
  · have hy_gt : exp 1 < y := hx_gt.trans hxy
    have hx_pos : 0 < x := (exp_pos 1).trans hx_gt
    set nx := stieltjesCeilIndex x
    set ny := stieltjesCeilIndex y
    have hnx1 : 1 ≤ nx := one_le_stieltjesCeilIndex hx_gt
    have hnx_le_ny : nx ≤ ny := by
      dsimp [nx, ny]
      rw [stieltjesCeilIndex_def, stieltjesCeilIndex_def]
      exact Nat.sub_le_sub_right (Nat.ceil_mono (log_le_log hx_pos hxy.le)) 1
    have hx_eq := stieltjesApproxError_eq_seq_sub_partialError hx_gt
    have hy_eq := stieltjesApproxError_eq_seq_sub_sum_sub_partialError hy_gt hnx1 hnx_le_ny
    rcases eq_or_lt_of_le hnx_le_ny with hnxy | hnxy
    · have hempty : Finset.Icc (nx + 1) ny = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, sub_zero] at hy_eq
      have hx_mem := mem_Ioc_exp_stieltjesCeilIndex hx_gt
      have hy_mem := mem_Ioc_exp_stieltjesCeilIndex hy_gt
      have hy_hi : y ≤ exp ((nx : ℝ) + 1) := by
        simpa [hnxy] using hy_mem.2
      have hlt := (stieltjesPartialError_strictMono_and_le hnx1 hx_mem.1 hxy hy_hi).2.1
      linarith
    · have hmem_nx1 : nx + 1 ∈ Finset.Icc (nx + 1) ny :=
        Finset.mem_Icc.mpr ⟨le_rfl, hnxy⟩
      have hsingle_le :
          stieltjesPartialSeqError (nx + 1) ≤
            ∑ k ∈ Finset.Icc (nx + 1) ny, stieltjesPartialSeqError k :=
        Finset.single_le_sum
          (fun k hk ↦ (stieltjesPartialSeqError_pos
            ((Nat.succ_le_succ hnx1).trans (Finset.mem_Icc.mp hk).1)).le)
          hmem_nx1
      have hΔx_le := stieltjesPartialError_le_seq hx_gt
      have hΔy_pos := stieltjesPartialError_pos hy_gt
      linarith

/-- `stieltjesApproxError` is strictly antitone on $[e, \infty)$. -/
theorem strictAntiOn_stieltjesApproxError :
    StrictAntiOn stieltjesApproxError (Set.Ici (exp 1)) := fun _ hx _ _ hxy ↦
  stieltjesApproxError_strictAnti hx hxy

/-- Discrete bracketing $\varepsilon_{\lfloor \log x \rfloor_+ + 1} < \varepsilon(x) \le
\varepsilon_{\lfloor \log x \rfloor_+}$ for all $x \ge e$. -/
theorem stieltjesApproxError_mem_Ioc_seq {x : ℝ} (hx : exp 1 ≤ x) :
    stieltjesSeqError (⌊log x⌋₊ + 1) < stieltjesApproxError x ∧
      stieltjesApproxError x ≤ stieltjesSeqError ⌊log x⌋₊ := by
  have hx_pos : 0 < x := (exp_pos 1).trans_le hx
  have hlog_ge_one : (1 : ℝ) ≤ log x := by
    rw [← log_exp 1]
    exact log_le_log (exp_pos 1) hx
  have hk1 : 1 ≤ ⌊log x⌋₊ := Nat.le_floor (by exact_mod_cast hlog_ge_one)
  have hexp_floor_le : exp (⌊log x⌋₊ : ℝ) ≤ x := by
    calc exp (⌊log x⌋₊ : ℝ) ≤ exp (log x) := exp_le_exp.mpr (Nat.floor_le (by linarith))
      _ = x := exp_log hx_pos
  have hx_lt_exp_succ : x < exp ((⌊log x⌋₊ + 1 : ℕ) : ℝ) := by
    calc x = exp (log x) := (exp_log hx_pos).symm
      _ < exp ((⌊log x⌋₊ : ℝ) + 1) := exp_lt_exp.mpr (Nat.lt_floor_add_one (log x))
      _ = exp ((⌊log x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
  refine ⟨?_, ?_⟩
  · rw [stieltjesSeqError_apply]
    exact stieltjesApproxError_strictAnti hx hx_lt_exp_succ
  · rw [stieltjesSeqError_apply]
    rcases eq_or_lt_of_le hexp_floor_le with h_eq | h_lt
    · rw [h_eq]
    · exact (stieltjesApproxError_strictAnti
        (exp_le_exp.mpr (by exact_mod_cast hk1)) h_lt).le

/-! ### 3. Unimodality of $f_k$ and Riemann-sum bounds -/

private def stieltjesKernelCubic (k : ℕ) (u : ℝ) : ℝ :=
  u ^ 3 - u ^ 2 + (1 + 2 * (k : ℝ)) * u - (k : ℝ)

private lemma strictMono_stieltjesKernelCubic (k : ℕ) :
    StrictMono (stieltjesKernelCubic k) := by
  intro u v huv
  have hdiff : stieltjesKernelCubic k v - stieltjesKernelCubic k u =
      (v - u) * ((v + u / 2 - 1 / 2) ^ 2 + 3 / 4 * (u - 1 / 3) ^ 2 + 2 / 3 + 2 * (k : ℝ)) := by
    unfold stieltjesKernelCubic
    ring
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hquad : 0 < (v + u / 2 - 1 / 2) ^ 2 + 3 / 4 * (u - 1 / 3) ^ 2 + 2 / 3 + 2 * (k : ℝ) := by
    positivity
  linarith [mul_pos hvu hquad]

private lemma hasDerivAt_stieltjesKernel {k : ℕ} {u : ℝ} (hw : 0 < (k : ℝ) + u) :
    HasDerivAt (stieltjesKernel k)
      (-stieltjesKernelCubic k u * exp ((k : ℝ) + u) * (k.factorial : ℝ) /
        ((k : ℝ) + u) ^ (k + 3)) u := by
  have hfun : stieltjesKernel k = fun s : ℝ ↦
      s * (1 - s) * exp ((k : ℝ) + s) * (k.factorial : ℝ) / ((k : ℝ) + s) ^ (k + 2) :=
    funext (stieltjesKernel_def k)
  rw [hfun]
  have hpoly : HasDerivAt (fun s : ℝ ↦ s * (1 - s)) (1 * (1 - u) + u * (0 - 1)) u :=
    (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
  have hexp : HasDerivAt (fun s : ℝ ↦ exp ((k : ℝ) + s)) (exp ((k : ℝ) + u)) u :=
    (((hasDerivAt_id u).const_add (k : ℝ)).exp).congr_deriv (mul_one _)
  have hnum : HasDerivAt (fun s : ℝ ↦ s * (1 - s) * exp ((k : ℝ) + s) * (k.factorial : ℝ))
      (((1 * (1 - u) + u * (0 - 1)) * exp ((k : ℝ) + u) +
        u * (1 - u) * exp ((k : ℝ) + u)) * (k.factorial : ℝ)) u :=
    (hpoly.mul hexp).mul_const (k.factorial : ℝ)
  have hden : HasDerivAt (fun s : ℝ ↦ ((k : ℝ) + s) ^ (k + 2))
      (((k + 2 : ℕ) : ℝ) * ((k : ℝ) + u) ^ (k + 1) * 1) u :=
    ((hasDerivAt_id u).const_add (k : ℝ)).pow (k + 2)
  refine (hnum.div hden (pow_ne_zero _ hw.ne')).congr_deriv ?_
  unfold stieltjesKernelCubic
  push_cast
  have hw_ne : (k : ℝ) + u ≠ 0 := hw.ne'
  field_simp [hw_ne]
  ring

/-- For every $k \ge 1$, the kernel $f_k(u) = \frac{u(1 - u) e^{k + u} k!}{(k + u)^{k + 2}}$ admits
a unique global maximizer $u_k^* \in (0, 1)$ on $[0, 1]$, is strictly increasing on $[0, u_k^*]$,
and is strictly decreasing on $[u_k^*, 1]$. -/
theorem existsUnique_maximizer_stieltjesKernel {k : ℕ} (hk : 1 ≤ k) :
    ∃! ustar : ℝ, ustar ∈ Set.Ioo (0 : ℝ) 1 ∧
      StrictMonoOn (stieltjesKernel k) (Set.Icc 0 ustar) ∧
      StrictAntiOn (stieltjesKernel k) (Set.Icc ustar 1) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, u ≠ ustar → stieltjesKernel k u < stieltjesKernel k ustar := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hP0 : stieltjesKernelCubic k 0 < 0 := by
    unfold stieltjesKernelCubic
    linarith
  have hP1 : 0 < stieltjesKernelCubic k 1 := by
    unfold stieltjesKernelCubic
    linarith
  have hP_cont : Continuous (stieltjesKernelCubic k) := by
    unfold stieltjesKernelCubic
    fun_prop
  obtain ⟨ustar, hustar_Icc, hustar_root⟩ :=
    intermediate_value_Icc zero_le_one hP_cont.continuousOn ⟨hP0.le, hP1.le⟩
  have hustar_gt0 : 0 < ustar := by
    rcases eq_or_lt_of_le hustar_Icc.1 with rfl | hpos
    · linarith
    · exact hpos
  have hustar_lt1 : ustar < 1 := by
    rcases eq_or_lt_of_le hustar_Icc.2 with rfl | hlt
    · linarith
    · exact hlt
  have hustar_Ioo : ustar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hustar_gt0, hustar_lt1⟩
  have hdiff : DifferentiableOn ℝ (stieltjesKernel k) (Set.Ioo 0 1) := fun u hu ↦
    (hasDerivAt_stieltjesKernel (add_pos hk_pos hu.1)).differentiableAt.differentiableWithinAt
  have hderiv_pos : ∀ u ∈ Set.Ioo 0 ustar, 0 < deriv (stieltjesKernel k) u := by
    intro u hu
    have hw : 0 < (k : ℝ) + u := add_pos hk_pos hu.1
    rw [(hasDerivAt_stieltjesKernel hw).deriv]
    have hPu_neg : stieltjesKernelCubic k u < 0 := by
      rw [← hustar_root]
      exact strictMono_stieltjesKernelCubic k hu.2
    have hneg_pos : 0 < -stieltjesKernelCubic k u := neg_pos.mpr hPu_neg
    positivity
  have hderiv_neg : ∀ u ∈ Set.Ioo ustar 1, deriv (stieltjesKernel k) u < 0 := by
    intro u hu
    have hw : 0 < (k : ℝ) + u := add_pos hk_pos (hustar_gt0.trans hu.1)
    rw [(hasDerivAt_stieltjesKernel hw).deriv]
    have hPu_pos : 0 < stieltjesKernelCubic k u := by
      rw [← hustar_root]
      exact strictMono_stieltjesKernelCubic k hu.1
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hPu_pos) (exp_pos _)) hfac_pos)
      (pow_pos hw _)
  have hunim := strictMonoOn_and_strictAntiOn_of_deriv_sign hustar_Ioo
    (continuousOn_stieltjesKernel hk) hdiff hderiv_pos hderiv_neg
  refine ⟨ustar, ⟨hustar_Ioo, hunim⟩, ?_⟩
  rintro v ⟨hv_Ioo, -, -, hv_max⟩
  by_contra hv_ne
  have h1 := hunim.2.2 v (Set.Ioo_subset_Icc_self hv_Ioo) hv_ne
  have h2 := hv_max ustar (Set.Ioo_subset_Icc_self hustar_Ioo) (Ne.symm hv_ne)
  exact lt_asymm h1 h2

/-- Unique interior maximizer $u_k^* \in (0, 1)$ of `stieltjesKernel k` on $[0, 1]$ for
$k \ge 1$ (defaulting to $1 / 2$ when $k = 0$). -/
noncomputable def stieltjesKernelMaximizer (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then Classical.choose (existsUnique_maximizer_stieltjesKernel hk).exists else 1 / 2

/-- Definitional unfolding lemma for `stieltjesKernelMaximizer`. -/
theorem stieltjesKernelMaximizer_def (k : ℕ) :
    stieltjesKernelMaximizer k =
      if hk : 1 ≤ k then Classical.choose (existsUnique_maximizer_stieltjesKernel hk).exists
      else 1 / 2 := by
  rfl

private lemma stieltjesKernelMaximizer_spec {k : ℕ} (hk : 1 ≤ k) :
    stieltjesKernelMaximizer k ∈ Set.Ioo (0 : ℝ) 1 ∧
      StrictMonoOn (stieltjesKernel k) (Set.Icc 0 (stieltjesKernelMaximizer k)) ∧
      StrictAntiOn (stieltjesKernel k) (Set.Icc (stieltjesKernelMaximizer k) 1) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, u ≠ stieltjesKernelMaximizer k →
        stieltjesKernel k u < stieltjesKernel k (stieltjesKernelMaximizer k) := by
  rw [stieltjesKernelMaximizer_def]
  simp only [hk, ↓reduceDIte]
  exact Classical.choose_spec (existsUnique_maximizer_stieltjesKernel hk).exists

/-- For $k \ge 1$, the maximizer `stieltjesKernelMaximizer k` lies strictly inside $(0, 1)$. -/
theorem stieltjesKernelMaximizer_mem_Ioo {k : ℕ} (hk : 1 ≤ k) :
    stieltjesKernelMaximizer k ∈ Set.Ioo (0 : ℝ) 1 :=
  (stieltjesKernelMaximizer_spec hk).1

/-- For $k \ge 1$, `stieltjesKernel k` is strictly increasing on
$[0, u_k^*]$. -/
theorem strictMonoOn_stieltjesKernel_maximizer {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (stieltjesKernel k) (Set.Icc 0 (stieltjesKernelMaximizer k)) :=
  (stieltjesKernelMaximizer_spec hk).2.1

/-- For $k \ge 1$, `stieltjesKernel k` is strictly decreasing on
$[u_k^*, 1]$. -/
theorem strictAntiOn_stieltjesKernel_maximizer {k : ℕ} (hk : 1 ≤ k) :
    StrictAntiOn (stieltjesKernel k) (Set.Icc (stieltjesKernelMaximizer k) 1) :=
  (stieltjesKernelMaximizer_spec hk).2.2.1

/-- Strict global optimality of `stieltjesKernelMaximizer k` on $[0, 1]$ for $k \ge 1$. -/
theorem stieltjesKernel_lt_maximizer {k : ℕ} (hk : 1 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hne : u ≠ stieltjesKernelMaximizer k) :
    stieltjesKernel k u < stieltjesKernel k (stieltjesKernelMaximizer k) :=
  (stieltjesKernelMaximizer_spec hk).2.2.2 u hu hne

/-- Non-strict global optimality of `stieltjesKernelMaximizer k` on $[0, 1]$ for $k \ge 1$. -/
theorem stieltjesKernel_le_maximizer {k : ℕ} (hk : 1 ≤ k) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    stieltjesKernel k u ≤ stieltjesKernel k (stieltjesKernelMaximizer k) := by
  rcases eq_or_ne u (stieltjesKernelMaximizer k) with rfl | hne
  · exact le_rfl
  · exact (stieltjesKernel_lt_maximizer hk hu hne).le

/-- Any global maximizer $v \in [0, 1]$ of `stieltjesKernel k` ($k \ge 1$) equals
`stieltjesKernelMaximizer k`. -/
theorem eq_stieltjesKernelMaximizer_of_max {k : ℕ} (hk : 1 ≤ k) {v : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ u ∈ Set.Icc (0 : ℝ) 1, stieltjesKernel k u ≤ stieltjesKernel k v) :
    v = stieltjesKernelMaximizer k := by
  by_contra hne
  have hlt := stieltjesKernel_lt_maximizer hk hv hne
  have hle := hmax (stieltjesKernelMaximizer k)
    (Set.Ioo_subset_Icc_self (stieltjesKernelMaximizer_mem_Ioo hk))
  linarith

/-- Interior uniform-grid Riemann sum $S_k^M = \sum_{i=1}^{M-1} f_{k-1}(i / M)$. -/
noncomputable def stieltjesRiemannSum (k M : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 M, stieltjesKernel (k - 1) ((i : ℝ) / (M : ℝ))

/-- Definitional unfolding lemma for `stieltjesRiemannSum`. -/
theorem stieltjesRiemannSum_def (k M : ℕ) :
    stieltjesRiemannSum k M =
      ∑ i ∈ Finset.Ico 1 M, stieltjesKernel (k - 1) ((i : ℝ) / (M : ℝ)) := by
  rfl

/-- Lower uniform-partition Riemann bound
$\underline{S_k^M} = \frac{S_k^M - f_{k-1}(u_{k-1}^*)}{M}$ for $\Delta_k$. -/
noncomputable def stieltjesRiemannLower (k M : ℕ) : ℝ :=
  (stieltjesRiemannSum k M - stieltjesKernel (k - 1) (stieltjesKernelMaximizer (k - 1))) / (M : ℝ)

/-- Definitional unfolding lemma for `stieltjesRiemannLower`. -/
theorem stieltjesRiemannLower_def (k M : ℕ) :
    stieltjesRiemannLower k M =
      (stieltjesRiemannSum k M -
        stieltjesKernel (k - 1) (stieltjesKernelMaximizer (k - 1))) / (M : ℝ) := by
  rfl

/-- Upper uniform-partition Riemann bound
$\overline{S_k^M} = \frac{S_k^M + f_{k-1}(u_{k-1}^*)}{M}$ for $\Delta_k$. -/
noncomputable def stieltjesRiemannUpper (k M : ℕ) : ℝ :=
  (stieltjesRiemannSum k M + stieltjesKernel (k - 1) (stieltjesKernelMaximizer (k - 1))) / (M : ℝ)

/-- Definitional unfolding lemma for `stieltjesRiemannUpper`. -/
theorem stieltjesRiemannUpper_def (k M : ℕ) :
    stieltjesRiemannUpper k M =
      (stieltjesRiemannSum k M +
        stieltjesKernel (k - 1) (stieltjesKernelMaximizer (k - 1))) / (M : ℝ) := by
  rfl

/-- Local Riemann-sum enclosure width $\delta_k = \overline{S_k^M} - \underline{S_k^M}$. -/
noncomputable def stieltjesRiemannLocalError (k M : ℕ) : ℝ :=
  stieltjesRiemannUpper k M - stieltjesRiemannLower k M

/-- Definitional unfolding lemma for `stieltjesRiemannLocalError`. -/
theorem stieltjesRiemannLocalError_def (k M : ℕ) :
    stieltjesRiemannLocalError k M =
      stieltjesRiemannUpper k M - stieltjesRiemannLower k M := by
  rfl

/-- Closed-form identity $\delta_k = \frac{2 f_{k-1}(u_{k-1}^*)}{M}$ for the local Riemann-sum
error width. -/
theorem stieltjesRiemannLocalError_eq (k M : ℕ) :
    stieltjesRiemannLocalError k M =
      2 * stieltjesKernel (k - 1) (stieltjesKernelMaximizer (k - 1)) / (M : ℝ) := by
  rw [stieltjesRiemannLocalError_def, stieltjesRiemannUpper_def, stieltjesRiemannLower_def]
  ring

/-- Accumulated Riemann-sum error $\delta = \sum_{k=2}^n \delta_k$ up to index $n$. -/
noncomputable def stieltjesRiemannAccumError (n M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 n, stieltjesRiemannLocalError k M

/-- Definitional unfolding lemma for `stieltjesRiemannAccumError`. -/
theorem stieltjesRiemannAccumError_def (n M : ℕ) :
    stieltjesRiemannAccumError n M =
      ∑ k ∈ Finset.Icc 2 n, stieltjesRiemannLocalError k M := by
  rfl

/-- Unconditional uniform-partition Riemann-sum bounds
$\underline{S_k^M} \le \Delta_k \le \overline{S_k^M}$ for $k \ge 2$ and $M \ge 1$. -/
theorem stieltjesPartialSeqError_riemann_bounds {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) :
    stieltjesRiemannLower k M ≤ stieltjesPartialSeqError k ∧
      stieltjesPartialSeqError k ≤ stieltjesRiemannUpper k M := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hbounds := unimodal_riemann_sum_bounds_of_monotoneOn_of_endpoints_zero
    (f := stieltjesKernel (k - 1)) (a := 0) (b := 1)
    (xstar := stieltjesKernelMaximizer (k - 1)) zero_lt_one
    (Set.Ioo_subset_Icc_self (stieltjesKernelMaximizer_mem_Ioo hk1))
    (strictMonoOn_stieltjesKernel_maximizer hk1).monotoneOn
    (strictAntiOn_stieltjesKernel_maximizer hk1).antitoneOn
    (stieltjesKernel_zero (k - 1)) (stieltjesKernel_one (k - 1)) hM
  dsimp only at hbounds
  have hsum : (∑ i ∈ Finset.Ico 1 M,
      stieltjesKernel (k - 1) (0 + (i : ℝ) * ((1 - 0) / (M : ℝ)))) =
        stieltjesRiemannSum k M := by
    rw [stieltjesRiemannSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ring
  rw [hsum] at hbounds
  rw [stieltjesPartialSeqError_eq_integral_kernel hk, stieltjesRiemannLower_def,
    stieltjesRiemannUpper_def]
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hbounds.1
    exact le_of_eq (by ring)
  · refine hbounds.2.trans ?_
    exact le_of_eq (by ring)

/-- Unconditional Riemann-sum bounds for the discrete Stieltjes approximation error $\varepsilon_n$
($n \ge 1$, $M \ge 1$):
$\varepsilon_1 - \sum_{k=1}^{n-1} \overline{S_{k+1}^M} \le \varepsilon_n \le
\varepsilon_1 - \sum_{k=1}^{n-1} \underline{S_{k+1}^M}$. -/
theorem stieltjesSeqError_riemann_bounds {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) :
    stieltjesSeqError 1 - (∑ k ∈ Finset.Ico 1 n, stieltjesRiemannUpper (k + 1) M) ≤
        stieltjesSeqError n ∧
      stieltjesSeqError n ≤
        stieltjesSeqError 1 - ∑ k ∈ Finset.Ico 1 n, stieltjesRiemannLower (k + 1) M := by
  rw [stieltjesSeqError_eq_one_sub_sum hn]
  have hlow : (∑ k ∈ Finset.Ico 1 n, stieltjesRiemannLower (k + 1) M) ≤
      ∑ k ∈ Finset.Ico 1 n, stieltjesPartialSeqError (k + 1) :=
    Finset.sum_le_sum fun k hk ↦
      (stieltjesPartialSeqError_riemann_bounds
        (by have := (Finset.mem_Ico.mp hk).1; omega) hM).1
  have hhigh : (∑ k ∈ Finset.Ico 1 n, stieltjesPartialSeqError (k + 1)) ≤
      ∑ k ∈ Finset.Ico 1 n, stieltjesRiemannUpper (k + 1) M :=
    Finset.sum_le_sum fun k hk ↦
      (stieltjesPartialSeqError_riemann_bounds
        (by have := (Finset.mem_Ico.mp hk).1; omega) hM).2
  exact ⟨by linarith, by linarith⟩

/-- The gap between the upper and lower Riemann-sum bounds for $\varepsilon_n$ in
`stieltjesSeqError_riemann_bounds` equals `stieltjesRiemannAccumError n M`. -/
theorem stieltjesSeqError_riemann_gap_eq_accumError (n M : ℕ) :
    (stieltjesSeqError 1 - ∑ k ∈ Finset.Ico 1 n, stieltjesRiemannLower (k + 1) M) -
      (stieltjesSeqError 1 - ∑ k ∈ Finset.Ico 1 n, stieltjesRiemannUpper (k + 1) M) =
      stieltjesRiemannAccumError n M := by
  have hsub :
      (stieltjesSeqError 1 - ∑ k ∈ Finset.Ico 1 n, stieltjesRiemannLower (k + 1) M) -
        (stieltjesSeqError 1 - ∑ k ∈ Finset.Ico 1 n, stieltjesRiemannUpper (k + 1) M) =
        ∑ k ∈ Finset.Ico 1 n, stieltjesRiemannLocalError (k + 1) M := by
    have hdiff :
        (∑ k ∈ Finset.Ico 1 n, stieltjesRiemannUpper (k + 1) M) -
          (∑ k ∈ Finset.Ico 1 n, stieltjesRiemannLower (k + 1) M) =
          ∑ k ∈ Finset.Ico 1 n, stieltjesRiemannLocalError (k + 1) M := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (stieltjesRiemannLocalError_def (k + 1) M).symm
    linarith
  rw [hsub, stieltjesRiemannAccumError_def]
  exact Finset.sum_Ico_add' (fun k ↦ stieltjesRiemannLocalError k M) 1 n 1

end Papers.arxiv_2406_12152
end
