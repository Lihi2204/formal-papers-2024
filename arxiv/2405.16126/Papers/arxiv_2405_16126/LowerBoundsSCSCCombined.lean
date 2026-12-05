module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.LowerBoundsSCSCComm

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SCSC Combined Local-Gradient and Simultaneous Lower Bounds (Theorem 7, Appendix F)

Formalization of the combined SCSC local-gradient lower bound (`thm_lowerboundGscsc`, combining
`\label{thm:lowerboundVG1scsc}` and `\label{lem:lowerboundG2scsc}`) and Theorem 7
(`\label{thm:lowerboundGG2scsc}`, `thm_lowerboundGG2scsc`) for distributed strongly-convex-
strongly-concave minimax optimization.

## Main declarations

- `Papers.arxiv_2405_16126.thm_lowerboundGscsc`: expected local gradient-call lower bound
  $\Omega((n + (\sqrt{n}\delta + L)/\mu)\log(1 / (8\varepsilon)))$ under componentwise
  $\delta$-second-order similarity (`IsSecondOrderSimilar f δ`) for all $n \ge 2$, $\mu > 0$,
  $\delta \ge 0$, $L \ge 2\mu$, $n\mu + \sqrt{n}\delta \le 63 L$, and $0 < \varepsilon < 1/8$,
  covering both `BatchDFOExecution` and `BatchDFOTrace` on a differentiable instance via
  `scscGrad_instance_full` and `scscGrad_param_bound` (without requiring $\delta \ge \sqrt{n}\mu$
  or $L \ge \mu + \sqrt{n}\delta / 2$).
- `Papers.arxiv_2405_16126.thm_lowerboundGG2scsc`: Theorem 7,
  simultaneous single-instance lower bounds on total communication
  $\Omega((n + \sqrt{n}\delta / \mu)\log(1 / (16\varepsilon)))$ and expected local gradient calls
  $\Omega((n + (\sqrt{n}\delta + L)/\mu)\log(1 / (16\varepsilon)))$ on a differentiable,
  $\delta$-mean-squared-similar (`IsMeanSquaredSimilar`) instance under
  $L \ge \mu + \sqrt{n}\delta / 2$, $\delta \ge \sqrt{n}\mu$, and
  $0 < \varepsilon \le e^{-16} / 16$, proved via `scsc_directSum_instance` and
  `scsc_param_bounds`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 5.2 (`\label{thm:lowerboundGG2scsc}`, lines 607–609).
- Appendix F (`\label{thm:lowerboundGscsc}`, lines 1724–1726) and Appendix F.3 (lines 1803–1811).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 6–7):
- `thm_lowerboundGscsc` uses `scscGrad_instance_full` and `scscGrad_param_bound`, so it requires
  only $L \ge 2\mu$, $n\mu + \sqrt{n}\delta \le 63 L$, and $0 < \varepsilon < 1/8$ (dropping the
  communication-side assumptions $\delta \ge \sqrt{n}\mu$ and $L \ge \mu + \sqrt{n}\delta / 2$).
- For the simultaneous bound `thm_lowerboundGG2scsc`, 0-indexed clients $i \ge 1$ ($i > 2$ omitted
  $i = 2$), parity-split at $n = 2$, and cyclic row-split for $n \ge 3$ require
  `IsMeanSquaredSimilar` (`erratum6a_scsc_rowSplit_fails_componentwise_SS`),
  $L \ge \mu + \sqrt{n}\delta / 2$ (`erratum6e_rowSplit_fails_smoothness_cc_and_scsc`), and
  $\delta \ge \sqrt{n}\mu$ (`erratum7b_appendixF_exponent_fails_large_alpha`,
  `erratum7f_scsc_small_delta_beats_n_log_inv_eps`), with direct-sum splitting (`directSumObj`)
  eliminating any $V \le \mathbb{E}[C]$ coupling hypothesis.
-/

public section

namespace Papers.arxiv_2405_16126

open scoped BigOperators

/-! ### Combined Local Gradient Lower Bound & Theorem 7 -/

section Theorem7Combined

/-- **Theorem**: Combining `\label{thm:lowerboundVG1scsc}` and
`\label{lem:lowerboundG2scsc}`, for $n \ge 2$, $\mu > 0$, $\delta \ge 0$, $L \ge 2\mu$ with
$n\mu + \sqrt{n}\delta \le 63 L$, and $0 < \varepsilon < 1/8$, there exist $d \ge 1$,
differentiable (`Differentiable ℝ (f i)`), $L$-smooth convex-concave $f_1, \dots, f_n$ with
$\delta$-second-order similarity (`IsSecondOrderSimilar`) whose average is $\mu$-SCSC with nonzero
saddle point $z^*$, such that any randomized batch DFO execution (`BatchDFOExecution`) or coupled
trace (`BatchDFOTrace`) achieving $\mathbb{E}[\|z - z^*\|^2] \le \varepsilon$ needs expected local
gradient calls $\mathbb{E}[C] \ge \frac{n + (\sqrt{n}\delta + L)/\mu}{2048}\log(1/(8\varepsilon))$.
-/
theorem thm_lowerboundGscsc {n : ℕ} (hn : 2 ≤ n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hδ : 0 ≤ δ) (hL : 2 * μ ≤ L)
    (hregime : (n : ℝ) * μ + Real.sqrt n * δ ≤ 63 * L)
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ (d : ℕ) (_ : 0 < d) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (zStar : SaddleSpace (Vec d) (Vec d)),
      (∀ i, Differentiable ℝ (f i)) ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
      IsSecondOrderSimilar f δ ∧
      canonicalSaddleOp (avgObjective f) zStar = 0 ∧ zStar ≠ 0 ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        (exec : BatchDFOExecution (by omega : 0 < n) bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
        (out : BatchDFOOutcome (by omega : 0 < n) bs → SaddleSpace (Vec d) (Vec d)),
        (∀ ω, (out ω).fst ∈ (exec.mem R le_rfl ω).memX ⟨0, by omega⟩) →
        (∀ ω, (out ω).snd ∈ (exec.mem R le_rfl ω).memY ⟨0, by omega⟩) →
        batchDFOExp (by omega : 0 < n) bs (fun ω ↦ ‖out ω - zStar‖ ^ 2) ≤ ε →
        (((n : ℝ) + (Real.sqrt n * δ + L) / μ) / 2048) * Real.log (1 / (8 * ε)) ≤
          batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (exec.totalGrads ω : ℝ))) ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        {M : BatchDFOOutcome (by omega : 0 < n) bs → DFOMemory n d}
        {comm grads : BatchDFOOutcome (by omega : 0 < n) bs → ℕ}
        (_htr : ∀ ω, BatchDFOTrace (by omega : 0 < n) bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω (M ω) R le_rfl (comm ω) (grads ω))
        {xHat yHat : BatchDFOOutcome (by omega : 0 < n) bs → Vec d}
        (_hx : ∀ ω, xHat ω ∈ (M ω).memX ⟨0, by omega⟩)
        (_hy : ∀ ω, yHat ω ∈ (M ω).memY ⟨0, by omega⟩),
        batchDFOExp (by omega : 0 < n) bs (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) ≤ ε →
        (((n : ℝ) + (Real.sqrt n * δ + L) / μ) / 2048) * Real.log (1 / (8 * ε)) ≤
          batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (grads ω : ℝ))) := by
  have hlog8 : 0 ≤ Real.log (1 / (8 * ε)) :=
    (Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))).le
  have hcoeff := scscGrad_param_bound hμ hregime
  obtain ⟨d, hd, f, zStar, hdiff, hsm, hcc, hsc, hss, hstat, hne, hexec, htrace⟩ :=
    scscGrad_instance_full (n := n) (by omega) hμ hδ hL hε0 hε8
  refine ⟨d, hd, f, zStar, hdiff, hsm, hcc, hsc, hss, hstat, hne, ?_, ?_⟩
  · intro R bs exec out hx hy herr
    exact le_trans (mul_le_mul_of_nonneg_right hcoeff hlog8) (hexec bs exec out hx hy herr)
  · intro R bs M comm grads htr xHat yHat hx hy herr
    exact le_trans (mul_le_mul_of_nonneg_right hcoeff hlog8) (htrace bs htr hx hy herr)

/-- **Theorem 7**: Combined SCSC lower bounds on a single
differentiable (`Differentiable ℝ (f i)`), $L$-smooth, convex-concave, $\delta$-mean-squared-similar
hard instance with $\mu$-SCSC average and nonzero saddle point $z^*$: any randomized batch DFO
protocol achieving $\mathbb{E}[\|z - z^*\|^2] \le \varepsilon$ simultaneously requires total
communication $V \ge \frac{n + \sqrt{n}\delta / \mu}{1024}\log\bigl(\frac{1}{16\varepsilon}\bigr)$
and expected local gradient calls
$\mathbb{E}[C] \ge \frac{n + (\sqrt{n}\delta + L) / \mu}{2048}
\log\bigl(\frac{1}{16\varepsilon}\bigr)$.
`IsMeanSquaredSimilar` (rather than componentwise `IsSecondOrderSimilar`),
$L \ge \mu + \sqrt{n}\delta / 2$, and $\delta \ge \sqrt{n}\mu$ are necessary by
`erratum6a_scsc_rowSplit_fails_componentwise_SS`,
`erratum6e_rowSplit_fails_smoothness_cc_and_scsc`,
`erratum7b_appendixF_exponent_fails_large_alpha`, and
`erratum7f_scsc_small_delta_beats_n_log_inv_eps`. -/
theorem thm_lowerboundGG2scsc {n : ℕ} (hn : 2 ≤ n) {μ δ L ε : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hL : μ + Real.sqrt n * δ / 2 ≤ L)
    (hδ_ge : Real.sqrt n * μ ≤ δ) (hε0 : 0 < ε) (hε : ε ≤ Real.exp (-16) / 16) :
    ∃ (d : ℕ) (_ : 0 < d) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (zStar : SaddleSpace (Vec d) (Vec d)),
      (∀ i, Differentiable ℝ (f i)) ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsStronglyConvexConcave (avgObjective f) (canonicalSaddleOp (avgObjective f)) μ ∧
      IsMeanSquaredSimilar (fun i ↦ canonicalSaddleOp (f i)) δ ∧
      canonicalSaddleOp (avgObjective f) zStar = 0 ∧ zStar ≠ 0 ∧
      ∀ {R : ℕ} (bs : Fin R → ℕ) (_hbs1 : ∀ r, 1 ≤ bs r) (_hbsn : ∀ r, bs r ≤ n)
        {M : BatchDFOOutcome (by omega : 0 < n) bs → DFOMemory n d}
        {comm grads : BatchDFOOutcome (by omega : 0 < n) bs → ℕ}
        (_htr : ∀ ω, BatchDFOTrace (by omega : 0 < n) bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd) ω (M ω) R le_rfl (comm ω) (grads ω))
        {xHat yHat : BatchDFOOutcome (by omega : 0 < n) bs → Vec d}
        (_hx : ∀ ω, xHat ω ∈ (M ω).memX ⟨0, by omega⟩)
        (_hy : ∀ ω, yHat ω ∈ (M ω).memY ⟨0, by omega⟩),
        batchDFOExp (by omega : 0 < n) bs (fun ω ↦ ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2) ≤ ε →
        (((n : ℝ) + Real.sqrt n * δ / μ) / 1024) * Real.log (1 / (16 * ε)) ≤
          ∑ r : Fin R, (bs r : ℝ) ∧
        (((n : ℝ) + (Real.sqrt n * δ + L) / μ) / 2048) * Real.log (1 / (16 * ε)) ≤
          batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (grads ω : ℝ)) := by
  obtain ⟨d, hd, f, zStar, hdiff, hsm, hcc, hsc, hms, hstat, hne, hboth⟩ :=
    scsc_directSum_instance hn hμ hδ hL hδ_ge hε0 hε
  obtain ⟨-, hlog16, -, hcoeff⟩ := scsc_param_bounds hn hμ hL hδ_ge hε0 hε
  refine ⟨d, hd, f, zStar, hdiff, hsm, hcc, hsc, hms, hstat, hne,
    fun {R} bs hbs1 hbsn {M comm grads} htr {xHat yHat} hx hy herr ↦ ?_⟩
  obtain ⟨hV, hG⟩ := hboth bs hbs1 hbsn htr hx hy herr
  exact ⟨hV, le_trans (mul_le_mul_of_nonneg_right hcoeff hlog16) hG⟩

end Theorem7Combined

end Papers.arxiv_2405_16126
