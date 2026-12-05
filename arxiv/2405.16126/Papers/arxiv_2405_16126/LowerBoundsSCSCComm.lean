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

public import Papers.arxiv_2405_16126.LowerBoundsSCSCCommCore
public import Papers.arxiv_2405_16126.LowerBoundsSCSCCommInstances
public import Papers.arxiv_2405_16126.LowerBoundsSCSCCommTwoNode
public import Papers.arxiv_2405_16126.LowerBoundsDirectSum

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# SCSC Direct-Sum and Communication Lower Bounds (Appendix F)

First-principles formalization of the direct-sum SCSC construction (`scsc_directSum_instance`) and
Theorem `\label{thm:lowerboundVG1scsc}` (`thm_lowerboundVG1scsc`) from Appendix F (`main.tex`,
`arXiv:2405.16126`, lines 1716–1718 and 1729–1765), built on `LowerBoundsSCSCCommCore`,
`LowerBoundsSCSCCommTwoNode`, and `LowerBoundsSCSCCommInstances`. The combined local-gradient lower
bound `thm_lowerboundGscsc` and Theorem 7 (`thm_lowerboundGG2scsc`) live in
`Papers.arxiv_2405_16126.LowerBoundsSCSCCombined`.

## Main declarations

- `Papers.arxiv_2405_16126.scsc_directSum_instance`: orthogonal direct-sum hard instance
  combining `scscComm_instance` and `scscGrad_instance` via `directSumObj`, yielding
  differentiable (`Differentiable ℝ (f i)`), $L$-smooth convex-concave functions with
  $\delta$-mean-squared similarity and simultaneous lower bounds
  $\Omega((n + \sqrt{n}\delta / \mu)\log(1 / (16\varepsilon)))$ on total communication and
  $\Omega((L / \mu)\log(1 / (16\varepsilon)))$ on expected local gradient calls.
- `Papers.arxiv_2405_16126.thm_lowerboundVG1scsc`: unconditional lower bound
  $\Omega((n + \sqrt{n}\delta / \mu)\log(1 / (16\varepsilon)))$ on both total communication and
  expected local gradient calls under $L \ge \mu + \sqrt{n}\delta / 2$, $\delta \ge \sqrt{n}\mu$,
  and $\delta$-mean-squared similarity (`IsMeanSquaredSimilar`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Appendix F (`\label{thm:lowerboundVG1scsc}`, lines 1716–1718).
- Appendix F.1 (`\label{eq121-badfi}`–`\label{lem:lower-scsc-001}`, lines 1729–1765).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 6–7):
- 0-indexed clients $i \ge 1$ ($i > 2$ omitted $i = 2$), parity-split construction at $n = 2$
  (`twoSCSCObj`), and cyclic row-split for $n \ge 3$ (`scscCommObj`).
- `IsMeanSquaredSimilar` is required instead of componentwise `IsSecondOrderSimilar` because the
  row-split operators scale by $\Theta(\sqrt{n}\,\delta)$ and violate componentwise similarity for
  large $n$ (`erratum6a_scsc_rowSplit_fails_componentwise_SS`).
- $L \ge \mu + \sqrt{n}\delta / 2$ is required because each node's operator combines the $\mu$
  quadratic curvature with a $\sqrt{n}\delta / 4$ row-split block, so $L = \max\{\mu, \delta\}$
  violates local $L$-smoothness (`erratum6e_rowSplit_fails_smoothness_cc_and_scsc`).
- $\delta \ge \sqrt{n}\mu$ ($\alpha = 16 n \mu^2 / \delta^2 \le 16$) is required both for the
  Appendix F decay-rate exponent in `\label{lem:lower-scsc-001}`, which fails for large $\alpha$
  (`erratum7b_appendixF_exponent_fails_large_alpha`), and because when $\delta < \sqrt{n}\mu$ the
  $\Omega(n\log(1/\varepsilon))$ bound can be beaten
  (`erratum7f_scsc_small_delta_beats_n_log_inv_eps`).
- Orthogonal direct-sum splitting (`directSumObj`) yields simultaneous communication and local
  gradient-call lower bounds without any $V \le \mathbb{E}[C]$ coupling hypothesis; see
  `LowerBoundsSCSCCombined` for `thm_lowerboundGscsc` and Theorem 7 (`thm_lowerboundGG2scsc`).
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Direct-Sum SCSC Construction and Theorem `\label{thm:lowerboundVG1scsc}` -/

section BatchDFOAndVG1

/-- Direct-sum SCSC hard instance combining `scscComm_instance` and `scscGrad_instance` via
`directSumObj`. For $n \ge 2$, $\mu, \delta, L > 0$ with $L \ge \mu + \sqrt{n}\delta / 2$ and
$\delta \ge \sqrt{n}\mu$, and $0 < \varepsilon \le e^{-16} / 16$, there exist $d \ge 1$,
differentiable (`Differentiable ℝ (f i)`), $L$-smooth convex-concave $f_1, \dots, f_n$ with
$\delta$-mean-squared similarity whose average is $\mu$-SCSC with nonzero saddle point $z^*$,
such that any randomized batch DFO protocol achieving $\mathbb{E}[\|z - z^*\|^2] \le \varepsilon$
simultaneously requires total communication
$V \ge \frac{n + \sqrt{n}\delta / \mu}{1024}\log\bigl(\frac{1}{16\varepsilon}\bigr)$ and
expected local gradient calls
$\mathbb{E}[C] \ge \frac{L}{32\mu}\log\bigl(\frac{1}{16\varepsilon}\bigr)$.
`IsMeanSquaredSimilar` (rather than componentwise `IsSecondOrderSimilar`),
$L \ge \mu + \sqrt{n}\delta / 2$, and $\delta \ge \sqrt{n}\mu$ are all necessary by
`erratum6a_scsc_rowSplit_fails_componentwise_SS`,
`erratum6e_rowSplit_fails_smoothness_cc_and_scsc`,
`erratum7b_appendixF_exponent_fails_large_alpha`, and
`erratum7f_scsc_small_delta_beats_n_log_inv_eps`. -/
theorem scsc_directSum_instance {n : ℕ} (hn : 2 ≤ n) {μ δ L ε : ℝ}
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
        (L / (32 * μ)) * Real.log (1 / (16 * ε)) ≤
          batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (grads ω : ℝ)) := by
  have hn0 : 0 < n := (by omega)
  obtain ⟨hL2, -, -, -⟩ := scsc_param_bounds hn hμ hL hδ_ge hε0 hε
  obtain ⟨d₁, hd₁, f₁, z₁Star, hf₁_diff, hsm₁, hcc₁, hsc₁, hms₁, hstat₁, hne₁, hcomm₁⟩ :=
    scscComm_instance hn hμ hδ hL hδ_ge hε0 hε
  obtain ⟨d₂, hd₂, f₂, z₂Star, hsm₂, hcc₂, hsc₂, hss₂, hstat₂, hne₂, hgrad₂⟩ :=
    scscGrad_instance hn0 hμ le_rfl hL2 hε0 hε
  set d : ℕ := d₁ + d₂
  set f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ := fun i ↦ directSumObj (f₁ i) (f₂ i)
  set zStar : SaddleSpace (Vec d) (Vec d) :=
    saddleEmbedFst d₁ d₂ z₁Star + saddleEmbedSnd d₁ d₂ z₂Star
  have havg₁_diff : Differentiable ℝ (avgObjective f₁) := by
    rw [show avgObjective f₁ = fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f₁ i z from
      funext (avgObjective_def f₁)]
    exact (Differentiable.fun_sum fun i _ ↦ hf₁_diff i).const_mul (n : ℝ)⁻¹
  have havg₂_diff : Differentiable ℝ (avgObjective f₂) := by
    rw [show avgObjective f₂ = fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f₂ i z from
      funext (avgObjective_def f₂)]
    exact (Differentiable.fun_sum fun i _ ↦ hss₂.1 i).const_mul (n : ℝ)⁻¹
  have havg_eq : avgObjective f = directSumObj (avgObjective f₁) (avgObjective f₂) :=
    funext (avgObjective_directSumObj f₁ f₂)
  have hz_fst : saddleSplitFst d₁ d₂ zStar = z₁Star := by
    simp only [zStar, map_add, saddleSplitFst_saddleEmbedFst, saddleSplitFst_saddleEmbedSnd,
      add_zero]
  have hz_snd : saddleSplitSnd d₁ d₂ zStar = z₂Star := by
    simp only [zStar, map_add, saddleSplitSnd_saddleEmbedFst, saddleSplitSnd_saddleEmbedSnd,
      zero_add]
  have hstat : canonicalSaddleOp (avgObjective f) zStar = 0 := by
    rw [havg_eq, canonicalSaddleOp_directSumObj havg₁_diff havg₂_diff, hz_fst, hz_snd,
      hstat₁, hstat₂, map_zero, map_zero, add_zero]
  have hne : zStar ≠ 0 := fun h0 ↦ hne₁ (by
    have h := congrArg (saddleSplitFst d₁ d₂) h0; rwa [hz_fst, map_zero] at h)
  have hg : ∀ (i : Fin n) (x y : Vec d), gradient (f i) (mkZ x y) =
      saddleEmbedFst d₁ d₂ (gradient (f₁ i) (mkZ (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))) +
      saddleEmbedSnd d₁ d₂ (gradient (f₂ i) (mkZ (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))) :=
    fun i x y ↦ by
      have h := gradient_directSumObj (hf₁_diff i) (hss₂.1 i) (mkZ x y)
      rwa [saddleSplitFst_mkZ, saddleSplitSnd_mkZ] at h
  refine ⟨d, by omega, f, zStar,
    fun i ↦ ((hf₁_diff i).comp (saddleSplitFst d₁ d₂).differentiable).add
      ((hss₂.1 i).comp (saddleSplitSnd d₁ d₂).differentiable),
    fun i ↦ isSmoothOp_directSumObj (hf₁_diff i) (hss₂.1 i) (hsm₁ i) (hsm₂ i),
    fun i ↦ isConvexConcave_directSumObj (hf₁_diff i) (hss₂.1 i) (hcc₁ i) (hcc₂ i),
    havg_eq ▸ isStronglyConvexConcave_directSumObj havg₁_diff havg₂_diff hsc₁ hsc₂,
    (max_eq_left hδ.le) ▸ isMeanSquaredSimilar_directSumObj hf₁_diff hss₂.1 hms₁
      (isMeanSquaredSimilar_of_secondOrderSimilar hn0 hss₂) hδ.le le_rfl,
    hstat, hne, ?_⟩
  intro R bs hbs1 hbsn M comm grads htr xHat yHat hx hy herr
  have hX₁ : ∀ (i : Fin n) (x y : Vec d), splitFst d₁ d₂ (gradient (f i) (mkZ x y)).fst =
      (gradient (f₁ i) (mkZ (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))).fst := fun i x y ↦ by
    rw [show (gradient (f i) (mkZ x y)).fst =
        (saddleEmbedFst d₁ d₂ _).fst + (saddleEmbedSnd d₁ d₂ _).fst from
      congrArg WithLp.fst (hg i x y)]
    simp only [saddleEmbedFst_fst, saddleEmbedSnd_fst, map_add, splitFst_embedFst,
      splitFst_embedSnd, add_zero]
  have hY₁ : ∀ (i : Fin n) (x y : Vec d), splitFst d₁ d₂ (gradient (f i) (mkZ x y)).snd =
      (gradient (f₁ i) (mkZ (splitFst d₁ d₂ x) (splitFst d₁ d₂ y))).snd := fun i x y ↦ by
    rw [show (gradient (f i) (mkZ x y)).snd =
        (saddleEmbedFst d₁ d₂ _).snd + (saddleEmbedSnd d₁ d₂ _).snd from
      congrArg WithLp.snd (hg i x y)]
    simp only [saddleEmbedFst_snd, saddleEmbedSnd_snd, map_add, splitFst_embedFst,
      splitFst_embedSnd, add_zero]
  have hX₂ : ∀ (i : Fin n) (x y : Vec d), splitSnd d₁ d₂ (gradient (f i) (mkZ x y)).fst =
      (gradient (f₂ i) (mkZ (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))).fst := fun i x y ↦ by
    rw [show (gradient (f i) (mkZ x y)).fst =
        (saddleEmbedFst d₁ d₂ _).fst + (saddleEmbedSnd d₁ d₂ _).fst from
      congrArg WithLp.fst (hg i x y)]
    simp only [saddleEmbedFst_fst, saddleEmbedSnd_fst, map_add, splitSnd_embedFst,
      splitSnd_embedSnd, zero_add]
  have hY₂ : ∀ (i : Fin n) (x y : Vec d), splitSnd d₁ d₂ (gradient (f i) (mkZ x y)).snd =
      (gradient (f₂ i) (mkZ (splitSnd d₁ d₂ x) (splitSnd d₁ d₂ y))).snd := fun i x y ↦ by
    rw [show (gradient (f i) (mkZ x y)).snd =
        (saddleEmbedFst d₁ d₂ _).snd + (saddleEmbedSnd d₁ d₂ _).snd from
      congrArg WithLp.snd (hg i x y)]
    simp only [saddleEmbedFst_snd, saddleEmbedSnd_snd, map_add, splitSnd_embedFst,
      splitSnd_embedSnd, zero_add]
  have herr_split : ∀ ω, ‖mkZ (xHat ω) (yHat ω) - zStar‖ ^ 2 =
      ‖mkZ (splitFst d₁ d₂ (xHat ω)) (splitFst d₁ d₂ (yHat ω)) - z₁Star‖ ^ 2 +
      ‖mkZ (splitSnd d₁ d₂ (xHat ω)) (splitSnd d₁ d₂ (yHat ω)) - z₂Star‖ ^ 2 := fun ω ↦ by
    rw [norm_sq_saddleSplit_eq d₁ d₂, map_sub, map_sub, saddleSplitFst_mkZ,
      saddleSplitSnd_mkZ, hz_fst, hz_snd]
  have hprod_nn : 0 ≤ (∏ r : Fin R, ((batchSampleSpace hn0 (bs r)).card : ℝ))⁻¹ :=
    inv_nonneg.mpr (Finset.prod_pos fun r _ ↦
      Nat.cast_pos.mpr (batchSampleSpace_card_pos hn0)).le
  have herr₁ : batchDFOExp hn0 bs (fun ω ↦
      ‖mkZ (splitFst d₁ d₂ (xHat ω)) (splitFst d₁ d₂ (yHat ω)) - z₁Star‖ ^ 2) ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ ?_) hprod_nn) herr
    rw [herr_split ω]; linarith [sq_nonneg
      ‖mkZ (splitSnd d₁ d₂ (xHat ω)) (splitSnd d₁ d₂ (yHat ω)) - z₂Star‖]
  have herr₂ : batchDFOExp hn0 bs (fun ω ↦
      ‖mkZ (splitSnd d₁ d₂ (xHat ω)) (splitSnd d₁ d₂ (yHat ω)) - z₂Star‖ ^ 2) ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ ?_) hprod_nn) herr
    rw [herr_split ω]; linarith [sq_nonneg
      ‖mkZ (splitFst d₁ d₂ (xHat ω)) (splitFst d₁ d₂ (yHat ω)) - z₁Star‖]
  exact ⟨hcomm₁ bs hbs1 hbsn (fun ω ↦ (htr ω).mapSplitFst hX₁ hY₁)
      (fun ω ↦ by rw [DFOMemory.mapSplitFst_memX]; exact Submodule.mem_map_of_mem (hx ω))
      (fun ω ↦ by rw [DFOMemory.mapSplitFst_memY]; exact Submodule.mem_map_of_mem (hy ω)) herr₁,
    hgrad₂ bs (fun ω ↦ (htr ω).mapSplitSnd hX₂ hY₂)
      (fun ω ↦ by rw [DFOMemory.mapSplitSnd_memX]; exact Submodule.mem_map_of_mem (hx ω))
      (fun ω ↦ by rw [DFOMemory.mapSplitSnd_memY]; exact Submodule.mem_map_of_mem (hy ω)) herr₂⟩

/-- **Theorem**: For $n \ge 2$, $\mu, \delta, L > 0$ with
$L \ge \mu + \sqrt{n}\delta / 2$ and $\delta \ge \sqrt{n}\mu$, and $0 < \varepsilon \le e^{-16}/16$,
there exist $d \ge 1$, differentiable (`Differentiable ℝ (f i)`), $L$-smooth convex-concave
$f_1, \dots, f_n$ with $\delta$-mean-squared similarity whose average is $\mu$-SCSC with nonzero
saddle point $z^*$, such that any randomized batch DFO protocol achieving
$\mathbb{E}[\|z - z^*\|^2] \le \varepsilon$ needs both total communication
$V \ge \frac{n + \sqrt{n}\delta / \mu}{1024} \log\bigl(\frac{1}{16\varepsilon}\bigr)$ and
expected local gradient calls
$\mathbb{E}[C] \ge \frac{n + \sqrt{n}\delta / \mu}{1024} \log\bigl(\frac{1}{16\varepsilon}\bigr)$.
Here `IsMeanSquaredSimilar` (rather than componentwise `IsSecondOrderSimilar`),
$L \ge \mu + \sqrt{n}\delta / 2$, and $\delta \ge \sqrt{n}\mu$ are necessary by
`erratum6a_scsc_rowSplit_fails_componentwise_SS`,
`erratum6e_rowSplit_fails_smoothness_cc_and_scsc`,
`erratum7b_appendixF_exponent_fails_large_alpha`, and
`erratum7f_scsc_small_delta_beats_n_log_inv_eps`. -/
theorem thm_lowerboundVG1scsc {n : ℕ} (hn : 2 ≤ n) {μ δ L ε : ℝ}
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
        (((n : ℝ) + Real.sqrt n * δ / μ) / 1024) * Real.log (1 / (16 * ε)) ≤
          batchDFOExp (by omega : 0 < n) bs (fun ω ↦ (grads ω : ℝ)) := by
  obtain ⟨d, hd, f, zStar, hdiff, hsm, hcc, hsc, hms, hstat, hne, hboth⟩ :=
    scsc_directSum_instance hn hμ hδ hL hδ_ge hε0 hε
  obtain ⟨-, hlog16, hcoeff, -⟩ := scsc_param_bounds hn hμ hL hδ_ge hε0 hε
  refine ⟨d, hd, f, zStar, hdiff, hsm, hcc, hsc, hms, hstat, hne,
    fun {R} bs hbs1 hbsn {M comm grads} htr {xHat yHat} hx hy herr ↦ ?_⟩
  obtain ⟨hV, hG⟩ := hboth bs hbs1 hbsn htr hx hy herr
  exact ⟨hV, le_trans (mul_le_mul_of_nonneg_right hcoeff hlog16) hG⟩

end BatchDFOAndVG1

end Papers.arxiv_2405_16126
