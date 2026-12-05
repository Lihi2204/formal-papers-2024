module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13564.Case1Contraction
public import Papers.arxiv_2407_13564.QuadraticProps
public import Papers.arxiv_2407_13564.SpectralMixing

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Fixed-Point Distance Estimates to the Minimizer (Section 5 and Theorem 2.6)

Formalizes Section 5 and Theorem 2.6 of
`Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- **Lemma 5.1**: triangle-inequality splitting
  $\|w - n \pi \otimes x_*\|_{\pi \otimes \mathbf{1}_d}
  \le \|w - n \pi \otimes \bar{w}\|_{\pi \otimes \mathbf{1}_d} + n \|\bar{w} - x_*\|$
  (`piVecNorm_sub_kronVec_le`).
- Aggregate strong convexity and smoothness (`strongConvexOn_and_hasLipschitzGrad_avg`), and
  unconditional $n = 1$ fixed-point optimality (`blockAvg_sub_opt_eq_zero_of_subsingleton`).
- **Lemma 5.3**: aggregate optimality estimate
  $\|\bar{w}^\alpha - x_*\| \le \frac{L_{\max}}{\gamma}
  \sum_{i=1}^n \bigl\|\bar{w}^\alpha - \frac{w_i^\alpha}{n \pi_i}\bigr\|$
  (`blockAvg_sub_opt_le`, plus Case 1 `blockAvg_sub_opt_le_case1` and Case 2
  `blockAvg_sub_opt_le_case2` with zero smuggled stepsize binders).
- **Lemma 5.4**: Cauchy–Schwarz consensus bound (`sum_blockAvg_sub_scaled_le`).
- **Proposition 5.5**: weighted consensus error bound for $w^\alpha$
  (`fixedPoint_consensus_error_le`).
- **Theorem 2.6**: $O(\alpha)$ distance estimate
  $\|w^\alpha - n \pi \otimes x_*\|_{\pi \otimes \mathbf{1}_d} \le \alpha K_{\mathrm{neigh}}$
  (`piVecNorm_fixedPoint_sub_kronVec_opt_le`, `piVecNorm_fixedPoint_sub_kronVec_opt_le_case1`,
  `piVecNorm_fixedPoint_sub_kronVec_opt_le_case2`).

## Main declarations

- `Papers.arxiv_2407_13564.piVecNorm_sub_kronVec_le` (Lemma `\label{lem-5-1}`)
- `Papers.arxiv_2407_13564.strongConvexOn_and_hasLipschitzGrad_avg`
- `Papers.arxiv_2407_13564.blockAvg_sub_opt_eq_zero_of_subsingleton`
- `Papers.arxiv_2407_13564.blockAvg_sub_opt_le`,
  `Papers.arxiv_2407_13564.blockAvg_sub_opt_le_case1`,
  `Papers.arxiv_2407_13564.blockAvg_sub_opt_le_case2` (Lemma `\label{lem-5-3}`)
- `Papers.arxiv_2407_13564.sum_blockAvg_sub_scaled_le` (Lemma `\label{lem-5-4}`)
- `Papers.arxiv_2407_13564.fixedPoint_consensus_error_le` (Proposition `\label{pro-5-5}`)
- `Papers.arxiv_2407_13564.piVecNorm_fixedPoint_sub_kronVec_opt_le`,
  `Papers.arxiv_2407_13564.piVecNorm_fixedPoint_sub_kronVec_opt_le_case1`,
  `Papers.arxiv_2407_13564.piVecNorm_fixedPoint_sub_kronVec_opt_le_case2`
  (Theorem `\label{thm-2-6}`)

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 2.
- Section 5 (`\label{lem-5-1}`,
  proof of `\label{thm-2-6}`).

## Formalization Notes

Theorem `\label{thm-2-6}` (line 468) prints the lower index `k = 0` inside
$\sqrt{\sum_{k=0}^n \frac{1}{\pi_k}}$ where `1 ≤ k ≤ n` is intended, and Lemma `\label{lem-5-3}`
applies `\label{lem-3-2}` with step size $\alpha / n$ requiring $\alpha / n \le 2 / (\mu + \bar{L})$
(automatic for Case 1 and for Case 2 when $n \ge 2$, while for $n = 1$ we obtain
$\bar{w}^\alpha = x_*$ directly by `blockAvg_sub_opt_eq_zero_of_subsingleton`).
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section DistanceEstimates

variable {n d : ℕ}

/-- Triangle-inequality decomposition around the block average: for any positive vector `π`
summing to `1`,
$\|w - n \pi \otimes x_*\|_{\pi \otimes \mathbf{1}_d}
\le \|w - n \pi \otimes \bar{w}\|_{\pi \otimes \mathbf{1}_d} + n \|\bar{w} - x_*\|$. -/
theorem piVecNorm_sub_kronVec_le {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    (hsum : ∑ k : Fin n, π k = 1)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (xStar : EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (w - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      piVecNorm π (w - kronVec (fun i ↦ (n : ℝ) * π i) (blockAvg w)) +
        (n : ℝ) * ‖blockAvg w - xStar‖ := by
  have hsplit : w - kronVec (fun i ↦ (n : ℝ) * π i) xStar =
      (w - kronVec (fun i ↦ (n : ℝ) * π i) (blockAvg w)) +
        kronVec (fun i ↦ (n : ℝ) * π i) (blockAvg w - xStar) := by
    ext i k
    simp only [Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply, kronVec_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have htri := hsplit ▸ piVecNorm_add_le hπ _ _
  have hkron_norm : piVecNorm π (kronVec (fun i ↦ (n : ℝ) * π i) (blockAvg w - xStar)) =
      (n : ℝ) * ‖blockAvg w - xStar‖ := by
    rw [piVecNorm_def]
    have hsum_eq : ∑ j : Fin n, (1 / π j) * ‖((n : ℝ) * π j) • (blockAvg w - xStar)‖ ^ 2 =
        ((n : ℝ) * ‖blockAvg w - xStar‖) ^ 2 := by
      have hterm : ∀ j : Fin n,
          (1 / π j) * ‖((n : ℝ) * π j) • (blockAvg w - xStar)‖ ^ 2 =
            π j * ((n : ℝ) ^ 2 * ‖blockAvg w - xStar‖ ^ 2) := fun j ↦ by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (hπ j).le), mul_pow]
        have hπj : π j ≠ 0 := (hπ j).ne'
        field_simp
      simp_rw [hterm, ← Finset.sum_mul, hsum, one_mul]
      ring
    simp only [kronVec_apply]
    rw [hsum_eq, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _))]
  rwa [hkron_norm] at htri

/-- Aggregate strong convexity and smoothness from local strong convexity and smoothness:
if each `f k` is `μ k`-strongly convex and `L k`-smooth with gradient `g k`, then
`fAvg(x) = (1/n) ∑_k f_k(x)` is `(1/n) ∑_k μ_k`-strongly convex and `(1/n) ∑_k L_k`-smooth. -/
theorem strongConvexOn_and_hasLipschitzGrad_avg [NeZero n]
    {μ L : Fin n → ℝ} (hL : ∀ k, 0 ≤ L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k)) :
    StrongConvexOn Set.univ (((n : ℝ)⁻¹) * ∑ k : Fin n, μ k)
        (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, f k x) ∧
      TauCeti.HasLipschitzGrad (((n : ℝ)⁻¹) * ∑ k : Fin n, L k)
        (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, f k x)
        (fun x ↦ ((n : ℝ)⁻¹) • ∑ k : Fin n, g k x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  refine ⟨?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
      (hf_sc k).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp_rw [smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.sum_div] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    refine hmul.trans_eq ?_
    ring
  · refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun k _ ↦ hL k),
      fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hder : HasFDerivAt (fun z ↦ ∑ k : Fin n, f k z)
          (∑ k : Fin n, innerSL ℝ (g k x)) x :=
        HasFDerivAt.fun_sum fun k _ ↦ (hf_sm k).hasFDerivAt x
      have hsc := hder.const_mul ((n : ℝ)⁻¹)
      refine hsc.congr_fderiv ?_
      ext v
      simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
        sum_inner, RCLike.conj_to_real]
    · calc ‖((n : ℝ)⁻¹) • ∑ k : Fin n, g k x - ((n : ℝ)⁻¹) • ∑ k : Fin n, g k y‖
          = (n : ℝ)⁻¹ * ‖∑ k : Fin n, (g k x - g k y)‖ := by
              rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, ‖g k x - g k y‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, L k * ‖x - y‖ := by
              gcongr with k _
              exact (hf_sm k).lipschitz x y
        _ = ((n : ℝ)⁻¹ * ∑ k : Fin n, L k) * ‖x - y‖ := by
              rw [← Finset.sum_mul]
              ring

/-- Helper: fixed-point gradient sum vanishes,
`∑ i, g i (((n : ℝ) * π i)⁻¹ • wStar i) = 0`. -/
private lemma sum_scaledBlockGrad_eq_zero_of_fp {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n)) (π : Fin n → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {α : ℝ} (hα : α ≠ 0) {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar) :
    ∑ i : Fin n, g i (((n : ℝ) * π i)⁻¹ • wStar i) = 0 := by
  have hsum_fp : ∑ k : Fin n, wStar k =
      ∑ k : Fin n, ∑ j : Fin n,
        W k j • (wStar j - α • g j (((n : ℝ) * π j)⁻¹ • wStar j)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun hwStar_fp k
    simpa [gradPushOp_apply] using hk.symm
  rw [Finset.sum_comm] at hsum_fp
  have hcol : ∀ j : Fin n, ∑ k : Fin n, W k j •
      (wStar j - α • g j (((n : ℝ) * π j)⁻¹ • wStar j)) =
      wStar j - α • g j (((n : ℝ) * π j)⁻¹ • wStar j) := fun j ↦ by
    rw [← Finset.sum_smul, Matrix.sum_col_of_mem_colStochastic hW j, one_smul]
  simp_rw [hcol, Finset.sum_sub_distrib, ← Finset.smul_sum] at hsum_fp
  have hαsum : α • ∑ j : Fin n, g j (((n : ℝ) * π j)⁻¹ • wStar j) = 0 := by
    have := congrArg (fun u ↦ ∑ j : Fin n, wStar j - u) hsum_fp
    simpa using this.symm
  exact (smul_eq_zero.mp hαsum).resolve_left hα

/-- Unconditional single-agent (`n = 1`) optimality of `blockAvg wStar`:
when `Subsingleton (Fin n)`, `wStar` is a fixed point of `gradPushOp W π g α` (`α ≠ 0`), and
`∑ k, π k = 1`, we have `blockAvg wStar = xStar` directly without any average stepsize
assumption. -/
theorem blockAvg_sub_opt_eq_zero_of_subsingleton [NeZero n] [Subsingleton (Fin n)]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    {π : Fin n → ℝ} (hsum : ∑ k : Fin n, π k = 1)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ Lbar α : ℝ} (hμ : 0 < μ) (hα : α ≠ 0)
    (hf_sc : StrongConvexOn Set.univ μ (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x))
    (hf_sm : TauCeti.HasLipschitzGrad Lbar (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x)
      (fun x ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, g i x))
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x) Set.univ xStar) :
    blockAvg wStar = xStar := by
  have hn1 : n = 1 := by
    have hcard : Fintype.card (Fin n) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ Subsingleton.elim x 0⟩
    simpa using hcard
  have hn1_real : (n : ℝ) = 1 := by exact_mod_cast hn1
  have hπ0 : π 0 = 1 := by
    rw [← hsum, Finset.sum_eq_single (0 : Fin n)]
    · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
    · intro h; exact absurd (Finset.mem_univ 0) h
  have havg_eq : blockAvg wStar = wStar 0 := by
    rw [blockAvg_def, Finset.sum_eq_single (0 : Fin n), hn1_real]
    · simp
    · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hgrad0 : g 0 (wStar 0) = 0 := by
    have hsum_g := sum_scaledBlockGrad_eq_zero_of_fp hW π g hα hwStar_fp
    rw [Finset.sum_eq_single (0 : Fin n)] at hsum_g
    · simpa [hn1_real, hπ0] using hsum_g
    · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hgAvg_w : ((n : ℝ)⁻¹ • ∑ i : Fin n, g i (blockAvg wStar)) = 0 := by
    rw [Finset.sum_eq_single (0 : Fin n)]
    · rw [havg_eq, hgrad0, smul_zero]
    · intro j _ hj; exact absurd (Subsingleton.elim j 0) hj
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hgAvg_x : ((n : ℝ)⁻¹ • ∑ i : Fin n, g i xStar) = 0 :=
    hf_sm.grad_eq_zero_of_isMin hxStar_min
  have hsc := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf_sc hf_sm.hasFDerivAt
    (blockAvg wStar) xStar
  rw [hgAvg_w, hgAvg_x, sub_zero, inner_zero_left] at hsc
  have hnorm0 : ‖blockAvg wStar - xStar‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖blockAvg wStar - xStar‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Aggregate optimality estimate for fixed points: if `wStar` is a fixed point of
`gradPushOp W π g α` with `W` column-stochastic, `α > 0`, `fAvg(x) = (1/n) ∑_i f_i(x)` is
`μ`-strongly convex and `Lbar`-smooth with minimizer `xStar`, each `g i` is `Lmax`-Lipschitz,
and `α / n ≤ 2 / (μ + Lbar)`, then
$\|\bar{w}^\alpha - x_*\| \le \frac{L_{\max}}{\gamma}
\sum_{i=1}^n \bigl\|\bar{w}^\alpha - \frac{w_i^\alpha}{n \pi_i}\bigr\|$,
where $\gamma = \frac{\mu \bar{L}}{\mu + \bar{L}}$. -/
theorem blockAvg_sub_opt_le [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n)) {π : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ Lbar Lmax α : ℝ} (hμ : 0 < μ) (hLbar : 0 < Lbar) (hα : 0 < α)
    (hα_bd : α / (n : ℝ) ≤ 2 / (μ + Lbar))
    (hf_sc : StrongConvexOn Set.univ μ (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x))
    (hf_sm : TauCeti.HasLipschitzGrad Lbar (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x)
      (fun x ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, g i x))
    (hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x) Set.univ xStar) :
    ‖blockAvg wStar - xStar‖ ≤
      (Lmax / (μ * Lbar / (μ + Lbar))) *
        ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let gAvg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, g i x
  have hgAvg_opt : gAvg xStar = 0 := hf_sm.grad_eq_zero_of_isMin hxStar_min
  have hsum_grad_zero : ∑ i : Fin n, g i (((n : ℝ) * π i)⁻¹ • wStar i) = 0 :=
    sum_scaledBlockGrad_eq_zero_of_fp hW π g hα.ne' hwStar_fp
  have hid : blockAvg wStar - xStar =
      ((blockAvg wStar - xStar) - (α / (n : ℝ)) • (gAvg (blockAvg wStar) - gAvg xStar)) +
        (α / (n : ℝ)) • ((n : ℝ)⁻¹ •
          ∑ i : Fin n, (g i (blockAvg wStar) - g i (((n : ℝ) * π i)⁻¹ • wStar i))) := by
    rw [hgAvg_opt, sub_zero]
    simp only [gAvg, Finset.sum_sub_distrib, hsum_grad_zero, sub_zero, smul_smul]
    abel
  have htri : ‖blockAvg wStar - xStar‖ ≤
      ‖(blockAvg wStar - xStar) - (α / (n : ℝ)) • (gAvg (blockAvg wStar) - gAvg xStar)‖ +
        ‖(α / (n : ℝ)) • ((n : ℝ)⁻¹ •
          ∑ i : Fin n, (g i (blockAvg wStar) - g i (((n : ℝ) * π i)⁻¹ • wStar i)))‖ := by
    calc ‖blockAvg wStar - xStar‖
        = ‖((blockAvg wStar - xStar) - (α / (n : ℝ)) • (gAvg (blockAvg wStar) - gAvg xStar)) +
            (α / (n : ℝ)) • ((n : ℝ)⁻¹ •
              ∑ i : Fin n, (g i (blockAvg wStar) - g i (((n : ℝ) * π i)⁻¹ • wStar i)))‖ := by
            rw [← hid]
      _ ≤ _ := norm_add_le _ _
  have hcontr : ‖(blockAvg wStar - xStar) - (α / (n : ℝ)) • (gAvg (blockAvg wStar) - gAvg xStar)‖ ≤
      (1 - (μ * Lbar / (μ + Lbar)) * (α / (n : ℝ))) * ‖blockAvg wStar - xStar‖ :=
    gradStep_contraction_nesterov hμ hLbar hf_sc hf_sm (div_nonneg hα.le hn_pos.le) hα_bd
      (blockAvg wStar) xStar
  have hpert : ‖(α / (n : ℝ)) • ((n : ℝ)⁻¹ •
      ∑ i : Fin n, (g i (blockAvg wStar) - g i (((n : ℝ) * π i)⁻¹ • wStar i)))‖ ≤
      (α / (n : ℝ)) * Lmax *
        ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hα.le hn_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hsum_bd : ‖∑ i : Fin n, (g i (blockAvg wStar) - g i (((n : ℝ) * π i)⁻¹ • wStar i))‖ ≤
        Lmax * ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖ := by
      calc ‖∑ i : Fin n, (g i (blockAvg wStar) - g i (((n : ℝ) * π i)⁻¹ • wStar i))‖
          ≤ ∑ i : Fin n, ‖g i (blockAvg wStar) - g i (((n : ℝ) * π i)⁻¹ • wStar i)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i : Fin n, Lmax * ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖ :=
            Finset.sum_le_sum fun i _ ↦ hg_lip i _ _
        _ = Lmax * ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖ :=
            (Finset.mul_sum _ _ _).symm
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
    have hinv_le_one : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn_ge_one
    have h1 : (n : ℝ)⁻¹ * ‖∑ i : Fin n,
        (g i (blockAvg wStar) - g i (((n : ℝ) * π i)⁻¹ • wStar i))‖ ≤
        1 * (Lmax * ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖) :=
      mul_le_mul hinv_le_one hsum_bd (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hα.le hn_pos.le)
    refine h2.trans_eq ?_
    ring
  have hγ_pos : 0 < μ * Lbar / (μ + Lbar) := div_pos (mul_pos hμ hLbar) (add_pos hμ hLbar)
  have hcomb : (μ * Lbar / (μ + Lbar)) * (α / (n : ℝ)) * ‖blockAvg wStar - xStar‖ ≤
      (α / (n : ℝ)) * Lmax * ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖ := by
    linarith [htri, hcontr, hpert]
  have hαn_pos : 0 < α / (n : ℝ) := div_pos hα hn_pos
  have hdiv : (μ * Lbar / (μ + Lbar)) * ‖blockAvg wStar - xStar‖ ≤
      Lmax * ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖ := by
    have hmul : (α / (n : ℝ)) * ((μ * Lbar / (μ + Lbar)) * ‖blockAvg wStar - xStar‖) ≤
        (α / (n : ℝ)) * (Lmax * ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖) := by
      linarith [hcomb]
    exact le_of_mul_le_mul_left hmul hαn_pos
  rw [div_mul_eq_mul_div, le_div_iff₀' hγ_pos]
  linarith

/-- Aggregate optimality estimate for strongly convex smooth local costs (`α ≤ case1StepBound`
and `∑ k, π k = 1`), requiring no additional average step-size assumption. -/
theorem blockAvg_sub_opt_le_case1 [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n)) {π : Fin n → ℝ} (hsum : ∑ k : Fin n, π k = 1)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {α : ℝ} (hα : 0 < α) (hα_le : α ≤ case1StepBound π μ L)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x) Set.univ xStar) :
    let μbar := (n : ℝ)⁻¹ * ∑ k : Fin n, μ k
    let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, L k
    let Lmax := Finset.univ.sup' Finset.univ_nonempty L
    ‖blockAvg wStar - xStar‖ ≤
      (Lmax / (μbar * Lbar / (μbar + Lbar))) *
        ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hμbar : 0 < (n : ℝ)⁻¹ * ∑ k : Fin n, μ k :=
    mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun k _ ↦ hμ k) Finset.univ_nonempty)
  have hLbar : 0 < (n : ℝ)⁻¹ * ∑ k : Fin n, L k :=
    mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun k _ ↦ hL k) Finset.univ_nonempty)
  obtain ⟨havg_sc, havg_sm⟩ :=
    strongConvexOn_and_hasLipschitzGrad_avg (fun k ↦ (hL k).le) hf_sc hf_sm
  have hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤
      Finset.univ.sup' Finset.univ_nonempty L * ‖x - y‖ := fun i x y ↦
    ((hf_sm i).lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (norm_nonneg _))
  exact blockAvg_sub_opt_le hW hμbar hLbar hα
    (case1StepBound_div_n_le_avg hsum hμ hL hα_le) havg_sc havg_sm hg_lip hwStar_fp hxStar_min

/-- Aggregate optimality estimate for convex quadratic local costs (`α ≤ quadStepBound` and
`∑ k, π k = 1`), holding for all `n ≥ 1`, `d ≥ 1` (via `quadStepBound_div_n_le_avg` when `n ≥ 2`
and `blockAvg_sub_opt_eq_zero_of_subsingleton` when `n = 1`). -/
theorem blockAvg_sub_opt_le_case2 [NeZero n] [NeZero d] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n)) {π : Fin n → ℝ} (hsum : ∑ k : Fin n, π k = 1)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    {α : ℝ} (hα : 0 < α) (hα_le : α ≤ quadStepBound π A hA ε)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π (fun k x ↦ quadGrad (A k) (b k) x) α wStar = wStar)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x)
      Set.univ xStar) :
    let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)
    let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
    ‖blockAvg wStar - xStar‖ ≤
      (Lmax / (μ * Lbar / (μ + Lbar))) *
        ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖ := by
  intro Lbar Lmax
  have havg_sm := hasLipschitzGrad_avg_quadCost hA b
  have hμ_le_Lbar : μ ≤ Lbar := hf_sc.le_of_hasLipschitzGrad havg_sm
  have hLbar_pos : 0 < Lbar := hμ.trans_le hμ_le_Lbar
  have hLmax_nn : 0 ≤ Lmax :=
    (quadHessianMaxEig_nonneg (hA 0)).trans
      (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ 0))
  have hγ_pos : 0 < μ * Lbar / (μ + Lbar) := div_pos (mul_pos hμ hLbar_pos) (add_pos hμ hLbar_pos)
  by_cases hn2 : 2 ≤ n
  · have hg_lip : ∀ i x y, ‖quadGrad (A i) (b i) x - quadGrad (A i) (b i) y‖ ≤
        Lmax * ‖x - y‖ := fun i x y ↦
      ((convexOn_and_hasLipschitzGrad_quadCost (hA i) (b i)).2.lipschitz x y).trans
        (mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ i))
          (norm_nonneg _))
    exact blockAvg_sub_opt_le hW hμ hLbar_pos hα
      (quadStepBound_div_n_le_avg hsum hA b hμ hε hn2 hf_sc hα_le)
      hf_sc havg_sm hg_lip hwStar_fp hxStar_min
  · have hn_eq1 : n = 1 := by
      have hn_pos := NeZero.pos n
      omega
    have : Subsingleton (Fin n) := by
      refine ⟨fun x y ↦ Fin.ext ?_⟩
      omega
    have h0 := blockAvg_sub_opt_eq_zero_of_subsingleton hW hsum hμ hα.ne' hf_sc havg_sm
      hwStar_fp hxStar_min
    rw [h0, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg hLmax_nn hγ_pos.le) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Cauchy–Schwarz weighted consensus bound: for any positive vector `π` and `w`,
$\sum_{i=1}^n \bigl\|\bar{w} - \frac{w_i}{n \pi_i}\bigr\|
\le \frac{\sqrt{\sum_{k=1}^n \frac{1}{\pi_k}}}{n}
\|w - (W^\infty \otimes I_d) w\|_{\pi \otimes \mathbf{1}_d}$. -/
theorem sum_blockAvg_sub_scaled_le [NeZero n] {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, ‖blockAvg w - ((n : ℝ) * π i)⁻¹ • w i‖ ≤
      (Real.sqrt (∑ k : Fin n, 1 / π k) / (n : ℝ)) *
        piVecNorm π (w - mixOp (wInfty π) w) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [mixOp_wInfty_eq_kronVec (NeZero.pos n) π w]
  have hrew : ∑ i : Fin n, ‖blockAvg w - ((n : ℝ) * π i)⁻¹ • w i‖ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        Real.sqrt (1 / π i) * (Real.sqrt (1 / π i) * ‖w i - ((n : ℝ) * π i) • blockAvg w‖) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hπi_pos : 0 < π i := hπ i
    have hnπ_pos : 0 < (n : ℝ) * π i := mul_pos hn_pos hπi_pos
    have hvec_eq : blockAvg w - ((n : ℝ) * π i)⁻¹ • w i =
        (-(((n : ℝ) * π i)⁻¹)) • (w i - ((n : ℝ) * π i) • blockAvg w) := by
      rw [smul_sub, neg_smul, neg_smul, smul_smul, inv_mul_cancel₀ hnπ_pos.ne', one_smul]
      abel
    rw [hvec_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hnπ_pos)]
    have hsq : Real.sqrt (1 / π i) * Real.sqrt (1 / π i) = 1 / π i :=
      Real.mul_self_sqrt (div_nonneg zero_le_one hπi_pos.le)
    rw [← mul_assoc (Real.sqrt (1 / π i)), hsq]
    field_simp [hn_pos.ne', hπi_pos.ne']
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun i : Fin n ↦ Real.sqrt (1 / π i))
    (g := fun i : Fin n ↦ Real.sqrt (1 / π i) * ‖w i - ((n : ℝ) * π i) • blockAvg w‖)
  have hf2 : ∑ i : Fin n, (Real.sqrt (1 / π i)) ^ 2 = ∑ k : Fin n, 1 / π k := by
    refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (div_nonneg zero_le_one (hπ i).le)
  have hg2 : ∑ i : Fin n, (Real.sqrt (1 / π i) * ‖w i - ((n : ℝ) * π i) • blockAvg w‖) ^ 2 =
      (piVecNorm π (w - kronVec (fun i ↦ (n : ℝ) * π i) (blockAvg w))) ^ 2 := by
    rw [piVecNorm_sq hπ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_one (hπ i).le)]
    rfl
  rw [hf2, hg2] at hcs
  have hsum_nn : 0 ≤ ∑ i : Fin n, Real.sqrt (1 / π i) *
      (Real.sqrt (1 / π i) * ‖w i - ((n : ℝ) * π i) • blockAvg w‖) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hrhs_nn : 0 ≤ Real.sqrt (∑ k : Fin n, 1 / π k) *
      piVecNorm π (w - kronVec (fun i ↦ (n : ℝ) * π i) (blockAvg w)) :=
    mul_nonneg (Real.sqrt_nonneg _) (piVecNorm_nonneg _ _)
  have hle_sqrt : ∑ i : Fin n, Real.sqrt (1 / π i) *
      (Real.sqrt (1 / π i) * ‖w i - ((n : ℝ) * π i) • blockAvg w‖) ≤
      Real.sqrt (∑ k : Fin n, 1 / π k) *
        piVecNorm π (w - kronVec (fun i ↦ (n : ℝ) * π i) (blockAvg w)) := by
    rw [← sq_le_sq₀ hsum_nn hrhs_nn, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ div_nonneg zero_le_one (hπ k).le)]
    exact hcs
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hle_sqrt (inv_nonneg.mpr hn_pos.le)
  refine hmul.trans_eq ?_
  ring

/-- Weighted consensus residual bound for any fixed point `wStar` of `T_α` satisfying
`‖wStar‖_{π⊗1} ≤ R`:
$\|w^\alpha - (W^\infty \otimes I_d) w^\alpha\|_{\pi \otimes \mathbf{1}_d}
\le \frac{\alpha \rho}{1 - \rho} \bigl(\frac{L_{\max} R}{n \pi_{\min}} + Q\bigr)$,
where $\rho = |||W - W^\infty|||_\pi \in [0, 1)$, $\pi_{\min} = \min_k \pi_k$, and
$Q = \|\nabla F(0)\|_{\pi \otimes \mathbf{1}_d}$. -/
theorem fixedPoint_consensus_error_le [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k) (hsum : ∑ k : Fin n, π k = 1) (hWπ : W *ᵥ π = π)
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax R α : ℝ} (hLmax : 0 ≤ Lmax) (hα : 0 ≤ α)
    (hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R) :
    let ρ := piOpNorm π (W - wInfty π)
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let Q := piVecNorm π (fun j ↦ g j 0)
    ρ < 1 →
      piVecNorm π (wStar - mixOp (wInfty π) wStar) ≤
        α * ((ρ / (1 - ρ)) * (Lmax * R / ((n : ℝ) * πmin) + Q)) := by
  intro ρ πmin Q hρ_lt
  have hρ_nn : 0 ≤ ρ := piOpNorm_nonneg _
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hπmin_pos : 0 < πmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hπ k
  have hid : wStar - mixOp (wInfty π) wStar =
      mixOp (W - wInfty π)
        ((wStar - mixOp (wInfty π) wStar) - α • scaledBlockGrad π g wStar) := by
    have hmat : (1 - wInfty π) * W = (W - wInfty π) * (1 - wInfty π) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, wInfty_mul_of_colStochastic hW π,
        sub_mul, mul_wInfty_of_mulVec_eq hWπ, wInfty_mul_wInfty hsum, sub_self, sub_zero]
    have hzero :
        mixOp (W - wInfty π) (mixOp (wInfty π) (α • scaledBlockGrad π g wStar)) = 0 := by
      rw [← mixOp_mul, sub_mul, mul_wInfty_of_mulVec_eq hWπ, wInfty_mul_wInfty hsum, sub_self]
      ext i k; simp [mixOp_apply]
    have hstep1 : wStar - mixOp (wInfty π) wStar =
        mixOp ((W - wInfty π) * (1 - wInfty π)) (wStar - α • scaledBlockGrad π g wStar) := by
      calc wStar - mixOp (wInfty π) wStar
          = mixOp (1 - wInfty π) wStar := by rw [mixOp_sub_matrix, mixOp_one]
        _ = mixOp (1 - wInfty π) (mixOp W (wStar - α • scaledBlockGrad π g wStar)) := by
            conv_lhs => rw [← hwStar_fp, gradPushOp_def]
        _ = mixOp ((1 - wInfty π) * W) (wStar - α • scaledBlockGrad π g wStar) :=
            (mixOp_mul _ _ _).symm
        _ = mixOp ((W - wInfty π) * (1 - wInfty π)) (wStar - α • scaledBlockGrad π g wStar) := by
            rw [hmat]
    have h1mw : mixOp (1 - wInfty π) (wStar - α • scaledBlockGrad π g wStar) =
        (wStar - mixOp (wInfty π) wStar) - α • scaledBlockGrad π g wStar +
          mixOp (wInfty π) (α • scaledBlockGrad π g wStar) := by
      rw [mixOp_sub_matrix, mixOp_one, mixOp_sub]
      abel
    calc wStar - mixOp (wInfty π) wStar
        = mixOp ((W - wInfty π) * (1 - wInfty π)) (wStar - α • scaledBlockGrad π g wStar) :=
          hstep1
      _ = mixOp (W - wInfty π) (mixOp (1 - wInfty π) (wStar - α • scaledBlockGrad π g wStar)) :=
          mixOp_mul _ _ _
      _ = mixOp (W - wInfty π)
            ((wStar - mixOp (wInfty π) wStar) - α • scaledBlockGrad π g wStar) := by
          rw [h1mw, mixOp_add, hzero, add_zero]
  have hnorm_step : piVecNorm π (wStar - mixOp (wInfty π) wStar) ≤
      ρ * (piVecNorm π (wStar - mixOp (wInfty π) wStar) +
        α * piVecNorm π (scaledBlockGrad π g wStar)) := by
    calc piVecNorm π (wStar - mixOp (wInfty π) wStar)
        = piVecNorm π (mixOp (W - wInfty π)
            ((wStar - mixOp (wInfty π) wStar) - α • scaledBlockGrad π g wStar)) := by
            rw [← hid]
      _ ≤ ρ * piVecNorm π ((wStar - mixOp (wInfty π) wStar) - α • scaledBlockGrad π g wStar) :=
            piVecNorm_mixOp_le_piOpNorm hπ (W - wInfty π) _
      _ ≤ ρ * (piVecNorm π (wStar - mixOp (wInfty π) wStar) +
            piVecNorm π (-(α • scaledBlockGrad π g wStar))) := by
            gcongr
            rw [sub_eq_add_neg]
            exact piVecNorm_add_le hπ _ _
      _ = ρ * (piVecNorm π (wStar - mixOp (wInfty π) wStar) +
            α * piVecNorm π (scaledBlockGrad π g wStar)) := by
            rw [piVecNorm_neg, piVecNorm_smul, abs_of_nonneg hα]
  have hgrad_bd : piVecNorm π (scaledBlockGrad π g wStar) ≤ Lmax * R / ((n : ℝ) * πmin) + Q := by
    have hsplit : scaledBlockGrad π g wStar =
        (fun j ↦ g j (((n : ℝ) * π j)⁻¹ • wStar j) - g j 0) + (fun j ↦ g j 0) := by
      ext j k; simp
    have htri := hsplit ▸ piVecNorm_add_le hπ _ _
    have hlip_norm : piVecNorm π (fun j ↦ g j (((n : ℝ) * π j)⁻¹ • wStar j) - g j 0) ≤
        Lmax * R / ((n : ℝ) * πmin) := by
      have hterm : piVecNorm π (fun j ↦ g j (((n : ℝ) * π j)⁻¹ • wStar j) - g j 0) ≤
          (Lmax / ((n : ℝ) * πmin)) * piVecNorm π wStar := by
        rw [← sq_le_sq₀ (piVecNorm_nonneg _ _)
          (mul_nonneg (div_nonneg hLmax (mul_pos hn_pos hπmin_pos).le) (piVecNorm_nonneg _ _)),
          mul_pow, piVecNorm_sq hπ, piVecNorm_sq hπ, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hnπ_pos : 0 < (n : ℝ) * π j := mul_pos hn_pos (hπ j)
        have hnπmin_le : (n : ℝ) * πmin ≤ (n : ℝ) * π j :=
          mul_le_mul_of_nonneg_left (Finset.inf'_le π (Finset.mem_univ j)) hn_pos.le
        have h1 : ‖g j (((n : ℝ) * π j)⁻¹ • wStar j) - g j 0‖ ≤
            (Lmax / ((n : ℝ) * πmin)) * ‖wStar j‖ := by
          calc ‖g j (((n : ℝ) * π j)⁻¹ • wStar j) - g j 0‖
              ≤ Lmax * ‖((n : ℝ) * π j)⁻¹ • wStar j - 0‖ := hg_lip j _ 0
            _ = (Lmax / ((n : ℝ) * π j)) * ‖wStar j‖ := by
                rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnπ_pos.le)]
                ring
            _ ≤ (Lmax / ((n : ℝ) * πmin)) * ‖wStar j‖ := by gcongr
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow] at hsq
        have hmul := mul_le_mul_of_nonneg_left hsq (div_nonneg zero_le_one (hπ j).le)
        refine hmul.trans_eq ?_
        ring
      exact hterm.trans (by
        have h1 := mul_le_mul_of_nonneg_left hwStar_norm
          (div_nonneg hLmax (mul_pos hn_pos hπmin_pos).le)
        exact h1.trans_eq (by ring))
    exact htri.trans (add_le_add hlip_norm le_rfl)
  have hmul_1ρ : (1 - ρ) * piVecNorm π (wStar - mixOp (wInfty π) wStar) ≤
      α * ρ * (Lmax * R / ((n : ℝ) * πmin) + Q) := by
    have h1 : (1 - ρ) * piVecNorm π (wStar - mixOp (wInfty π) wStar) ≤
        ρ * (α * piVecNorm π (scaledBlockGrad π g wStar)) := by linarith
    have h2 : ρ * (α * piVecNorm π (scaledBlockGrad π g wStar)) ≤
        ρ * (α * (Lmax * R / ((n : ℝ) * πmin) + Q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_bd hα) hρ_nn
    linarith [h1.trans h2]
  rw [← le_div_iff₀' h1ρ_pos] at hmul_1ρ
  exact hmul_1ρ.trans_eq (by ring)

/-- Helper combining the triangle splitting, weighted consensus estimate, residual bound, and
any `‖blockAvg wStar - xStar‖` bound of the form
`(Lmax / γ) * ∑ i, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖`. -/
private lemma piVecNorm_fixedPoint_sub_kronVec_opt_of_avg_bd [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k) (hsum : ∑ k : Fin n, π k = 1) (hWπ : W *ᵥ π = π)
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ Lbar Lmax R α : ℝ} (hμ : 0 < μ) (hLbar : 0 < Lbar) (hLmax : 0 ≤ Lmax) (hα : 0 < α)
    (hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    (xStar : EuclideanSpace ℝ (Fin d))
    (havg_bd : ‖blockAvg wStar - xStar‖ ≤
      (Lmax / (μ * Lbar / (μ + Lbar))) *
        ∑ i : Fin n, ‖blockAvg wStar - ((n : ℝ) * π i)⁻¹ • wStar i‖)
    (hρ_lt : piOpNorm π (W - wInfty π) < 1) :
    let ρ := piOpNorm π (W - wInfty π)
    let γ := μ * Lbar / (μ + Lbar)
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let Q := piVecNorm π (fun j ↦ g j 0)
    piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      α * ((ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
        (Lmax * R / ((n : ℝ) * πmin) + Q)) := by
  intro ρ γ πmin Q
  have h51 := piVecNorm_sub_kronVec_le hπ hsum wStar xStar
  have h54 := sum_blockAvg_sub_scaled_le hπ wStar
  have h55 := fixedPoint_consensus_error_le hW hπ hsum hWπ hLmax hα.le hg_lip hwStar_fp
    hwStar_norm hρ_lt
  rw [← mixOp_wInfty_eq_kronVec (NeZero.pos n) π wStar] at h51
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hγ_pos : 0 < γ := div_pos (mul_pos hμ hLbar) (add_pos hμ hLbar)
  have hn_mul_h53 : (n : ℝ) * ‖blockAvg wStar - xStar‖ ≤
      (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k) *
        piVecNorm π (wStar - mixOp (wInfty π) wStar) := by
    have h1 : (n : ℝ) * ‖blockAvg wStar - xStar‖ ≤
        (n : ℝ) * ((Lmax / γ) * ((Real.sqrt (∑ k : Fin n, 1 / π k) / (n : ℝ)) *
          piVecNorm π (wStar - mixOp (wInfty π) wStar))) := by
      refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
      exact havg_bd.trans (mul_le_mul_of_nonneg_left h54 (div_nonneg hLmax hγ_pos.le))
    refine h1.trans_eq ?_
    field_simp [hn_pos.ne']
  have hcomb : piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
        piVecNorm π (wStar - mixOp (wInfty π) wStar) := by
    have h := h51.trans (add_le_add le_rfl hn_mul_h53)
    linarith [h]
  have hcoef_nn : 0 ≤ 1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k) := by positivity
  exact hcomb.trans ((mul_le_mul_of_nonneg_left h55 hcoef_nn).trans_eq (by ring))

/-- General $O(\alpha)$ distance estimate between a fixed point $w^\alpha$ of $T_\alpha$ and
$n \pi \otimes x_*$:
$\|w^\alpha - n \pi \otimes x_*\|_{\pi \otimes \mathbf{1}_d}
\le \alpha \cdot \frac{\rho}{1 - \rho}
\bigl(1 + \frac{L_{\max}}{\gamma} \sqrt{\sum_{k=1}^n \frac{1}{\pi_k}}\bigr)
\bigl(\frac{L_{\max} R}{n \pi_{\min}} + Q\bigr)$. -/
theorem piVecNorm_fixedPoint_sub_kronVec_opt_le [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.colStochastic ℝ (Fin n))
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k) (hsum : ∑ k : Fin n, π k = 1) (hWπ : W *ᵥ π = π)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ Lbar Lmax R α : ℝ} (hμ : 0 < μ) (hLbar : 0 < Lbar) (hLmax : 0 ≤ Lmax) (hα : 0 < α)
    (hα_bd : α / (n : ℝ) ≤ 2 / (μ + Lbar))
    (hf_sc : StrongConvexOn Set.univ μ (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x))
    (hf_sm : TauCeti.HasLipschitzGrad Lbar (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x)
      (fun x ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, g i x))
    (hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W π g α wStar = wStar)
    (hwStar_norm : piVecNorm π wStar ≤ R)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x) Set.univ xStar)
    (hρ_lt : piOpNorm π (W - wInfty π) < 1) :
    let ρ := piOpNorm π (W - wInfty π)
    let γ := μ * Lbar / (μ + Lbar)
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let Q := piVecNorm π (fun j ↦ g j 0)
    piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      α * ((ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
        (Lmax * R / ((n : ℝ) * πmin) + Q)) :=
  piVecNorm_fixedPoint_sub_kronVec_opt_of_avg_bd hW hπ hsum hWπ hμ hLbar hLmax hα hg_lip
    hwStar_fp hwStar_norm xStar
    (blockAvg_sub_opt_le hW hμ hLbar hα hα_bd hf_sc hf_sm hg_lip hwStar_fp hxStar_min)
    hρ_lt

/-- Parameterized $O(\alpha)$ fixed-point distance bound for strongly convex smooth local costs
under `IsMixingMatrix W` and `α ≤ case1StepBound`. -/
theorem piVecNorm_fixedPoint_sub_kronVec_opt_le_case1 [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {μ L : Fin n → ℝ} (hμ : ∀ k, 0 < μ k) (hL : ∀ k, 0 < L k)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf_sc : ∀ k, StrongConvexOn Set.univ (μ k) (f k))
    (hf_sm : ∀ k, TauCeti.HasLipschitzGrad (L k) (f k) (g k))
    {R α : ℝ} (hα : 0 < α) (hα_le : α ≤ case1StepBound hW.perronVec μ L)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W hW.perronVec g α wStar = wStar)
    (hwStar_norm : piVecNorm hW.perronVec wStar ≤ R)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ((n : ℝ)⁻¹) * ∑ i : Fin n, f i x) Set.univ xStar) :
    let π := hW.perronVec
    let ρ := piOpNorm π (W - wInfty π)
    let μbar := (n : ℝ)⁻¹ * ∑ k : Fin n, μ k
    let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, L k
    let Lmax := Finset.univ.sup' Finset.univ_nonempty L
    let γ := μbar * Lbar / (μbar + Lbar)
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let Q := piVecNorm π (fun j ↦ g j 0)
    piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      α * ((ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
        (Lmax * R / ((n : ℝ) * πmin) + Q)) := by
  intro π ρ μbar Lbar Lmax γ πmin Q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hμbar : 0 < μbar :=
    mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun k _ ↦ hμ k) Finset.univ_nonempty)
  have hLbar : 0 < Lbar :=
    mul_pos (inv_pos.mpr hn_pos) (Finset.sum_pos (fun k _ ↦ hL k) Finset.univ_nonempty)
  have hLmax : 0 ≤ Lmax := (hL 0).le.trans (Finset.le_sup' L (Finset.mem_univ 0))
  have hg_lip : ∀ i x y, ‖g i x - g i y‖ ≤ Lmax * ‖x - y‖ := fun i x y ↦
    ((hf_sm i).lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' L (Finset.mem_univ i)) (norm_nonneg _))
  exact piVecNorm_fixedPoint_sub_kronVec_opt_of_avg_bd hW.mem_colStochastic hW.perronVec_pos
    hW.sum_perronVec hW.mulVec_perronVec hμbar hLbar hLmax hα hg_lip hwStar_fp hwStar_norm xStar
    (blockAvg_sub_opt_le_case1 hW.mem_colStochastic hW.sum_perronVec hμ hL hf_sc hf_sm hα hα_le
      hwStar_fp hxStar_min)
    (piOpNorm_sub_wInfty_lt_one hW)

/-- Parameterized $O(\alpha)$ fixed-point distance bound for convex quadratic local costs under
`IsMixingMatrix W` and `α ≤ quadStepBound`, holding for all `n ≥ 1`, `d ≥ 1`. -/
theorem piVecNorm_fixedPoint_sub_kronVec_opt_le_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε R α : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hα : 0 < α) (hα_le : α ≤ quadStepBound hW.perronVec A hA ε)
    {wStar : Fin n → EuclideanSpace ℝ (Fin d)}
    (hwStar_fp : gradPushOp W hW.perronVec (fun k x ↦ quadGrad (A k) (b k) x) α wStar = wStar)
    (hwStar_norm : piVecNorm hW.perronVec wStar ≤ R)
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_min : IsMinOn (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x)
      Set.univ xStar) :
    let π := hW.perronVec
    let ρ := piOpNorm π (W - wInfty π)
    let Lbar := (n : ℝ)⁻¹ * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)
    let Lmax := Finset.univ.sup' Finset.univ_nonempty (fun k ↦ quadHessianMaxEig (A k) (hA k))
    let γ := μ * Lbar / (μ + Lbar)
    let πmin := Finset.univ.inf' Finset.univ_nonempty π
    let Q := piVecNorm π (fun j ↦ quadGrad (A j) (b j) 0)
    piVecNorm π (wStar - kronVec (fun i ↦ (n : ℝ) * π i) xStar) ≤
      α * ((ρ / (1 - ρ)) * (1 + (Lmax / γ) * Real.sqrt (∑ k : Fin n, 1 / π k)) *
        (Lmax * R / ((n : ℝ) * πmin) + Q)) := by
  intro π ρ Lbar Lmax γ πmin Q
  have havg_sm := hasLipschitzGrad_avg_quadCost hA b
  have hLbar : 0 < Lbar := hμ.trans_le (hf_sc.le_of_hasLipschitzGrad havg_sm)
  have hLmax : 0 ≤ Lmax :=
    (quadHessianMaxEig_nonneg (hA 0)).trans
      (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ 0))
  have hg_lip : ∀ i x y, ‖quadGrad (A i) (b i) x - quadGrad (A i) (b i) y‖ ≤
      Lmax * ‖x - y‖ := fun i x y ↦
    ((convexOn_and_hasLipschitzGrad_quadCost (hA i) (b i)).2.lipschitz x y).trans
      (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun k ↦ quadHessianMaxEig (A k) (hA k)) (Finset.mem_univ i))
        (norm_nonneg _))
  exact piVecNorm_fixedPoint_sub_kronVec_opt_of_avg_bd hW.mem_colStochastic hW.perronVec_pos
    hW.sum_perronVec hW.mulVec_perronVec hμ hLbar hLmax hα hg_lip hwStar_fp hwStar_norm xStar
    (blockAvg_sub_opt_le_case2 hW.mem_colStochastic hW.sum_perronVec hA b hμ hε hf_sc hα hα_le
      hwStar_fp hxStar_min)
    (piOpNorm_sub_wInfty_lt_one hW)

end DistanceEstimates

end Papers.arxiv_2407_13564
