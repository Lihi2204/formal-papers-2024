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

public import Papers.arxiv_2405_16126.LowerBoundsCCGrad

/-!
# Convex-Concave Combined Local-Gradient Lower Bound (Theorem 5, Appendix E.4)

Formalization of Theorem 5 (`\label{thm:lowerboundGcc}`, `thm_lowerboundGcc`) for distributed
convex-concave minimax optimization under componentwise $\delta$-second-order similarity
(`IsSecondOrderSimilar f δ`, Assumption 6) for all $\varepsilon > 0$ (and hence in particular
for $0 < \varepsilon \le \delta D^2 / (16\sqrt{2 n})$):
$\Omega(n + (\sqrt{n}\delta + L) D^2 / \varepsilon)$ expected local gradient calls, proved
unconditionally without any $V \le \mathbb{E}[\mathrm{totalGrads}]$ coupling hypothesis via
`lem_lowerboundG2cc_batch` (for $\varepsilon \le L D^2 / (64\sqrt{2})$) and
`coordLin_batchDFO_grad_lowerbound` (for large $\varepsilon$ with
$L D^2 / (64\sqrt{2}) < \varepsilon$).

## Main declarations

- `Papers.arxiv_2405_16126.thm_lowerboundGcc`: Theorem `\label{thm:lowerboundGcc}`
  establishing the unconditional $\Omega(n + (\sqrt{n}\delta + L) D^2 / \varepsilon)$ expected
  local-gradient lower bound under $L \ge \sqrt{n}\delta / 4$ and componentwise
  $\delta$-second-order similarity (`IsSecondOrderSimilar f δ`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 5.1 (`\label{thm:lowerboundGcc}`, lines 584–587).
- Appendix E.4 (`\label{appendix:lower-bound-SCSC}`, lines 1703–1710).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 3, 4, and 6):
`thm_lowerboundGcc` repairs the smoothness threshold to $L \ge \sqrt{n}\delta / 4$ (matching
Proposition 3, `main.tex:1612`), establishes componentwise `IsSecondOrderSimilar f δ` directly,
avoids any $V \le \mathbb{E}[\mathrm{totalGrads}]$ communication-vs.-gradient coupling hypothesis,
and generalizes from $\varepsilon \le \delta D^2 / (16\sqrt{2n})$ to all $\varepsilon > 0$.
-/

public section

namespace Papers.arxiv_2405_16126

/-! ### Theorem 5 (Combined Local Gradient Lower Bound) -/
section Theorem5Combined

/-- **Theorem 5**: For $n \ge 2$, $\delta > 0$,
$L \ge \sqrt{n}\delta / 4$, $D > 0$, and $\varepsilon > 0$ (in particular
$0 < \varepsilon \le \delta D^2 / (16\sqrt{2 n})$),
there exists an $L$-smooth, convex-concave, componentwise $\delta$-second-order similar hard
instance (`IsSecondOrderSimilar f δ`, Assumption 6) of diameter $\le D$ on which any randomized
batch DFO execution with batch sizes $1 \le b_r \le n$ (without any
$V \le \mathbb{E}[\mathrm{totalGrads}]$ coupling hypothesis) and expected local gradient calls at
most $n/16 + (\sqrt{n}\delta + L) D^2 / (6144\sqrt{2}\varepsilon) =
\Omega(n + (\sqrt{n}\delta + L) D^2 / \varepsilon)$ incurs expected duality gap at least
$\varepsilon$. Small-$\varepsilon$ ($\varepsilon \le L D^2 / (64\sqrt{2})$) uses
`lem_lowerboundG2cc_batch`, while large-$\varepsilon$ ($L D^2 / (64\sqrt{2}) < \varepsilon$)
is handled via `coordLin_batchDFO_grad_lowerbound`. -/
theorem thm_lowerboundGcc {n : ℕ} (hn : 2 ≤ n) {δ L D ε : ℝ}
    (hδ : 0 < δ) (hL : Real.sqrt n * δ / 4 ≤ L) (hD : 0 < D) (hε : 0 < ε) :
    ∃ (d : ℕ) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (Xset Yset : Set (Vec d)),
      3 ≤ d ∧
      Xset.Nonempty ∧ IsClosed Xset ∧ Convex ℝ Xset ∧
      Yset.Nonempty ∧ IsClosed Yset ∧ Convex ℝ Yset ∧
      HasDiameterBound (prodConstraint Xset Yset) D ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsSecondOrderSimilar f δ ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ), (∀ r, 1 ≤ bs r) → (∀ r, bs r ≤ n) →
        ∀ (exec : BatchDFOExecution (by omega : 0 < n) bs
            (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
            (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
          (out : BatchDFOOutcome (by omega : 0 < n) bs → SaddleSpace (Vec d) (Vec d)),
          (∀ ω, out ω ∈ prodConstraint Xset Yset) →
          (∀ ω, (out ω).fst ∈ (exec.mem R le_rfl ω).memX ⟨0, by omega⟩) →
          (∀ ω, (out ω).snd ∈ (exec.mem R le_rfl ω).memY ⟨0, by omega⟩) →
          batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (exec.totalGrads ω : ℝ)) ≤
            (n : ℝ) / 16 + (Real.sqrt n * δ + L) * D ^ 2 / (6144 * Real.sqrt 2 * ε) →
          ε ≤ batchDFOExp (by omega : 0 < n) bs
            (fun ω ↦ dualityGap Xset Yset (avgObjective f) (out ω))) := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hsumL : Real.sqrt n * δ + L ≤ 5 * L := by linarith
  by_cases hε_L : ε ≤ L * D ^ 2 / (64 * Real.sqrt 2)
  · obtain ⟨d, f, X, Y, hd, hXne, hXcl, hXcv, hYne, hYcl, hYcv, hdiam, hsm, hcc, hss, hmain⟩ :=
      lem_lowerboundG2cc_batch (by omega : 0 < n) hL_pos hδ.le hD hε hε_L
    have hnum : (Real.sqrt n * δ + L) * D ^ 2 / (6144 * Real.sqrt 2 * ε) ≤
        L * D ^ 2 / (384 * Real.sqrt 2 * ε) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 0 ≤ D ^ 2 * Real.sqrt 2 * ε by positivity]
    have hT_le : (n : ℝ) / 16 + (Real.sqrt n * δ + L) * D ^ 2 / (6144 * Real.sqrt 2 * ε) ≤
        (n : ℝ) / 4 + L * D ^ 2 / (384 * Real.sqrt 2 * ε) := by
      linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    exact ⟨d, f, X, Y, hd, hXne, hXcl, hXcv, hYne, hYcl, hYcv, hdiam, hsm, hcc, hss,
      fun bs _ _ exec out hout houtX houtY hC ↦
        hmain bs exec out hout houtX houtY (le_trans hC hT_le)⟩
  · push Not at hε_L
    obtain ⟨d, f, X, Y, hd, hXne, hXcl, hXcv, hYne, hYcl, hYcv, hdiam, hsm, hcc, hss, hmain⟩ :=
      coordLin_batchDFO_grad_lowerbound (by omega : 0 < n) hL_pos.le hδ.le hD hε
    have hLD : L * D ^ 2 ≤ 64 * Real.sqrt 2 * ε := by
      calc L * D ^ 2 ≤ ε * (64 * Real.sqrt 2) :=
            ((div_lt_iff₀ (by positivity : (0 : ℝ) < 64 * Real.sqrt 2)).mp hε_L).le
        _ = 64 * Real.sqrt 2 * ε := by ring
    have hfrac : (Real.sqrt n * δ + L) * D ^ 2 / (6144 * Real.sqrt 2 * ε) ≤ 5 / 96 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (Real.sqrt n * δ + L) * D ^ 2 * 96
          ≤ (5 * L) * D ^ 2 * 96 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsumL (sq_nonneg D)) (by norm_num)
        _ = 480 * (L * D ^ 2) := by ring
        _ ≤ 480 * (64 * Real.sqrt 2 * ε) := mul_le_mul_of_nonneg_left hLD (by norm_num)
        _ = 5 * (6144 * Real.sqrt 2 * ε) := by ring
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hT_le : (n : ℝ) / 16 + (Real.sqrt n * δ + L) * D ^ 2 / (6144 * Real.sqrt 2 * ε) ≤
        (n : ℝ) / 2 := by
      linarith
    exact ⟨d, f, X, Y, hd, hXne, hXcl, hXcv, hYne, hYcl, hYcv, hdiam, hsm, hcc, hss,
      fun bs _ _ exec out hout houtX houtY hC ↦
        hmain bs exec out hout houtX houtY (le_trans hC hT_le)⟩

end Theorem5Combined

end Papers.arxiv_2405_16126
