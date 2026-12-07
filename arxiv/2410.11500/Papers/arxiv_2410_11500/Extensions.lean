module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "On Generalization Error
   Bounds for Transformers" ("On Generalisation Error Bounds for Transformers"),
   arXiv:2410.11500v2 (IT2026_Transformerv6.tex),
   https://arxiv.org/abs/2410.11500. Original paper copyright (c) 2026 Lan V. Truong,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2410_11500.TransformerRademacher

/-!
# Spectral Truncation, Multi-Head Scaling, Multi-Layer Extensions, and Asymptotic Comparison

Formalization of the norm-only specializations, Section V-A remarks, Section V-B multi-head
Rademacher bound, Section V-C multi-layer/residual/vector-valued covering extensions, and Section
VI comparison with Trauger and Tewari in Lan V. Truong,
*"On Generalization Error Bounds for Transformers"* (`arXiv:2410.11500v2`,
`IT2026_Transformerv6.tex`), under standard Lean axioms:

1. **Norm-only specializations ($V_W = \mathbb{R}^k$ and $r_w = k$) and Section VI comparison**:
   exact specializations of `thm_main0`, `lem_aux2`, `lem_aux2_quadratic`, `thm_main0b`,
   `lem_aux2b`, and `lem_aux2b_quadratic` when the subspace constraint $V_W = \top$ or rank
   constraint $r_w = k$ is vacuous, together with explicit $O(1/\sqrt{n})$ sample-size decay
   (`cor_18_explicit_rate`, `cor_18b_explicit_rate`) and asymptotic dominance $O(1/\sqrt{n})$ vs
   $O((\log n)/\sqrt{n})$ (`tendsto_inv_sqrt_div_log_div_sqrt`).
2. **Spectral rank-$r$ truncation (`spectral_truncation_rank_le`,
   `spectral_truncation_l2OpNorm_eq`, `spectral_truncation_vecL2_error_le`)**: effective-rank
   interpretation via `Matrix.truncatedSVD`, establishing
   $\|W - W_{\le r}\|_{2 \to 2} = \sigma_r(W)$ (the $(r+1)$-th singular value in $1$-based
   indexing) and $\|(W - W_{\le r}) x\|_2 \le B_x \sigma_r(W)$ for $\|x\|_2 \le B_x$.
3. **Single-layer multi-head Rademacher scaling (`multiHeadTransformerClass`,
   `multiHead_rademacher_le_sum`, `multiHead_rademacher_le_H_mul`)**: linear $H$-dependence of the
   empirical Rademacher complexity for $H$-head `[CLS]` sum architectures.
4. **Multi-layer Lipschitz composition, residual blocks, and vector-valued covering
   (`composedLipClass`, `log_empSupCoveringNumber_composed_le`,
   `log_empSupCoveringNumber_composed_le_of_empSupCoveringNumber`,
   `log_empSupCoveringNumber_composed_le_of_normBall`, `residual_lipschitzWith`,
   `log_empSupCoveringNumber_vec_le_sum_coords`)**: Section V-C (`sec:extension`) covering
   number propagation across $L$ Lipschitz layers over reachable intermediate samples (and
   norm-bounded intermediate domains), residual Lipschitz bound
   $\mathrm{Lip}(I + f_\ell) \le 1 + \mathrm{Lip}(f_\ell)$, and Euclidean $\mathbb{R}^m$
   coordinatewise covering inequality
   $\log N_\infty(\mathcal{F}, \varepsilon, x) \le
   \sum_{j=1}^m \log N_\infty(\mathcal{F}_j, \varepsilon/\sqrt{m}, x)$.

## Main declarations

- `Papers.arxiv_2410_11500.thm_main0_top`
- `Papers.arxiv_2410_11500.lem_aux2_top`
- `Papers.arxiv_2410_11500.lem_aux2_quadratic_top`
- `Papers.arxiv_2410_11500.thm_main0b_fullRank`
- `Papers.arxiv_2410_11500.lem_aux2b_fullRank`
- `Papers.arxiv_2410_11500.lem_aux2b_quadratic_fullRank`
- `Papers.arxiv_2410_11500.spectral_truncation_rank_le`
- `Papers.arxiv_2410_11500.spectral_truncation_l2OpNorm_eq`
- `Papers.arxiv_2410_11500.spectral_truncation_vecL2_error_le`
- `Papers.arxiv_2410_11500.cor_18_explicit_rate`
- `Papers.arxiv_2410_11500.cor_18b_explicit_rate`
- `Papers.arxiv_2410_11500.tendsto_inv_sqrt_div_log_div_sqrt`
- `Papers.arxiv_2410_11500.multiHeadTransformerClass`
- `Papers.arxiv_2410_11500.multiHead_rademacher_le_sum`
- `Papers.arxiv_2410_11500.multiHead_rademacher_le_H_mul`
- `Papers.arxiv_2410_11500.multiHead_singleHeadTransformer_rademacher_le`
- `Papers.arxiv_2410_11500.finSeqComp`
- `Papers.arxiv_2410_11500.composedLipClass`
- `Papers.arxiv_2410_11500.log_empSupCoveringNumber_composed_le`
- `Papers.arxiv_2410_11500.log_empSupCoveringNumber_composed_le_of_empSupCoveringNumber`
- `Papers.arxiv_2410_11500.log_empSupCoveringNumber_composed_le_of_normBall`
- `Papers.arxiv_2410_11500.residual_lipschitzWith`
- `Papers.arxiv_2410_11500.log_empSupCoveringNumber_vec_le_sum_coords`

## Source correspondence

- `IT2026_Transformerv6.tex`:
  - Section III-A Remarks & Section VI (`askme`, `askmey`, lines 316–322,
    607–609, 1725–1776): `thm_main0_top`, `lem_aux2_top`, `lem_aux2_quadratic_top`.
  - Section III-B Remarks & Section VI (`askmeb`, lines 718–724, 1174–1176, 1725–1776):
    `thm_main0b_fullRank`, `lem_aux2b_fullRank`, `lem_aux2b_quadratic_fullRank`.
  - Section V-A Remark item 2 (lines 1583–1607): `spectral_truncation_rank_le`,
    `spectral_truncation_l2OpNorm_eq`, `spectral_truncation_vecL2_error_le`.
  - Section V-A Remark item 3 & Section VI Comparison (lines 1609–1630, 1777–1847):
    `cor_18_explicit_rate`, `cor_18b_explicit_rate`, `tendsto_inv_sqrt_div_log_div_sqrt`.
  - Section V-B (`Single Layer Multiple Heads`, lines 1634–1639): `multiHeadTransformerClass`,
    `multiHead_rademacher_le_sum`, `multiHead_rademacher_le_H_mul`,
    `multiHead_singleHeadTransformer_rademacher_le`.
  - Section V-C (`sec:extension`, lines 1640–1724): `finSeqComp`, `composedLipClass`,
    `log_empSupCoveringNumber_composed_le`,
    `log_empSupCoveringNumber_composed_le_of_empSupCoveringNumber`,
    `log_empSupCoveringNumber_composed_le_of_normBall`,
    `residual_lipschitzWith`, `log_empSupCoveringNumber_vec_le_sum_coords`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for compiled-source discrepancies documented with
counterexamples and sharp repaired statements.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_11500

/-! ### 1. Norm-Only Specializations (`V = ⊤`, `r_w = k`) and Section VI Equations -/

section NormOnlySpecializations

/-- Unconstrained column-subspace specialization ($V_W = \mathbb{R}^k$) of `thm_main0`,
corresponding to Section III-A Remark and Section VI (`askmey`). -/
theorem thm_main0_top {k d : ℕ} {Bw Bx ε : ℝ} (hBw : 0 ≤ Bw) (hBx : 0 ≤ Bx) (hε : 0 < ε)
    (n : ℕ) :
    Real.log (worstCaseEmpSupCoveringNumber
      (subspaceOpLinearClass k d (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) Bw)
      ε Bx n : ℝ≥0∞).toReal ≤ (k * d : ℝ) * Real.log (1 + 2 * Bw * Bx / ε) :=
  thm_main0 (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (by simp) hBw hBx hε n

/-- Unconstrained column-subspace specialization ($V_W = \mathbb{R}^k$) of `lem_aux2`,
corresponding to Section III-A Remark and Section VI (`askme`). -/
theorem lem_aux2_top {k d n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε) (hε_le : ε ≤ 2 * Bx * Bw) :
    Real.log (worstCaseEmpSupL1CoveringNumber
      (subspaceL21LinearClass k d (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) Bw)
      ε Bx n : ℝ≥0∞).toReal ≤
      min (((k * d : ℝ) / 2) * Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε ^ 2))
        (((Nat.floor (2 * (k : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 * Real.log (2 * (k * n : ℝ)) /
          ε ^ 2) + 1 : ℕ) : ℝ) * Real.log (2 * (k * d : ℝ) + 1)) :=
  lem_aux2 (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (by simp) hk hn hBw hBx hε hε_le

/-- Quadratic-scale unconstrained column-subspace specialization ($V_W = \mathbb{R}^k$) of
`lem_aux2_quadratic`, matching Section VI (`askme`). -/
theorem lem_aux2_quadratic_top {k d n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε) (hε_le : ε ≤ 2 * Bx * Bw) :
    Real.log (worstCaseEmpSupL1CoveringNumber
      (subspaceL21LinearClass k d (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) Bw)
      ε Bx n : ℝ≥0∞).toReal ≤
      min (((k * d : ℝ) / 2) * Real.log (16 * Bx ^ 2 * Bw ^ 2 / ε ^ 2))
        ((Bw * Bx * Real.sqrt ((2 * (k : ℝ) ^ 2 * Real.log (2 * (k * n : ℝ)) + 4) *
          Real.log (2 * (k * d : ℝ) + 1))) ^ 2 / ε ^ 2) :=
  lem_aux2_quadratic (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (by simp) hk hn
    hBw hBx hε hε_le

/-- Unconstrained rank specialization ($r_w = k \le d$) of `thm_main0b`, corresponding to
Section III-B Remark and Section VI. -/
theorem thm_main0b_fullRank {k d : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 ≤ Bx) (hε : 0 < ε) (hε_le : ε ≤ Bx * Bw) (n : ℕ) :
    Real.log (worstCaseEmpSupCoveringNumber (rankOpLinearClass k d k Bw) ε Bx n :
      ℝ≥0∞).toReal ≤ (k * d : ℝ) * Real.log (1331 * Bx * Bw / ε) := by
  have h := thm_main0b hk hkd le_rfl hBw hBx hε hε_le n
  simpa only [add_sub_cancel_right] using h

/-- Unconstrained rank specialization ($r_w = k \le d$) of `lem_aux2b`, corresponding to
Section III-B Remark (`askmeb`). -/
theorem lem_aux2b_fullRank {k d n : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (hn : 1 ≤ n)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε) (hε_le : ε ≤ Bx * Bw) :
    Real.log (worstCaseEmpSupL1CoveringNumber (rankL21LinearClass k d k Bw) ε Bx n :
      ℝ≥0∞).toReal ≤
      min (((k * d : ℝ) / 2) * Real.log (1331 ^ 2 * Bx ^ 2 * Bw ^ 2 / ε ^ 2))
        (((Nat.floor (2 * (k : ℝ) ^ 2 * Bw ^ 2 * Bx ^ 2 * Real.log (2 * (k * n : ℝ)) /
          ε ^ 2) + 1 : ℕ) : ℝ) * Real.log (2 * (k * d : ℝ) + 1)) := by
  have h := lem_aux2b hk hkd le_rfl hn hBw hBx hε hε_le
  simpa only [add_sub_cancel_right] using h

/-- Quadratic-scale unconstrained rank specialization ($r_w = k \le d$) of
`lem_aux2b_quadratic`. -/
theorem lem_aux2b_quadratic_fullRank {k d n : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (hn : 1 ≤ n)
    {Bw Bx ε : ℝ} (hBw : 0 < Bw) (hBx : 0 < Bx) (hε : 0 < ε) (hε_le : ε ≤ Bx * Bw) :
    Real.log (worstCaseEmpSupL1CoveringNumber (rankL21LinearClass k d k Bw) ε Bx n :
      ℝ≥0∞).toReal ≤
      min (((k * d : ℝ) / 2) * Real.log (1331 ^ 2 * Bx ^ 2 * Bw ^ 2 / ε ^ 2))
        ((Bw * Bx * Real.sqrt ((2 * (k : ℝ) ^ 2 * Real.log (2 * (k * n : ℝ)) + 1) *
          Real.log (2 * (k * d : ℝ) + 1))) ^ 2 / ε ^ 2) := by
  have h := lem_aux2b_quadratic hk hkd le_rfl hn hBw hBx hε hε_le
  simpa only [add_sub_cancel_right] using h

end NormOnlySpecializations

/-! ### 2. Spectral Truncation and $O(1/\sqrt{n})$ vs $O((\log n)/\sqrt{n})$ Rate -/

section SpectralTruncationAndRates

/-- Rank bound for the spectral rank-$r$ truncation `W.truncatedSVD r`. -/
theorem spectral_truncation_rank_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    (W.truncatedSVD r).rank ≤ r :=
  W.rank_truncatedSVD_le r

/-- **Spectral truncation operator-norm identity (Section V-A Remark, item 2)**: for any
$W \in \mathbb{R}^{m \times n}$ and $r \in \mathbb{N}$,
$\|W - W_{\le r}\|_{2 \to 2} = \sigma_r(W)$ (the $(r+1)$-th singular value in $1$-based
indexing). -/
theorem spectral_truncation_l2OpNorm_eq {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    l2OpNorm (W - W.truncatedSVD r) = (Matrix.toEuclideanLin W).singularValues r := by
  open scoped Matrix.Norms.L2Operator in
  rw [l2OpNorm_def]
  exact W.l2_opNorm_sub_truncatedSVD r

/-- **Effective-rank truncation vector error bound (Section V-A Remark, item 2)**: for any
$W \in \mathbb{R}^{m \times n}$, $r \in \mathbb{N}$, and $\|x\|_2 \le B_x$,
$\|(W - W_{\le r}) x\|_2 \le B_x \sigma_r(W)$. -/
theorem spectral_truncation_vecL2_error_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (r : ℕ)
    {x : Fin n → ℝ} {Bx : ℝ} (hx : vecL2Norm x ≤ Bx) :
    vecL2Norm ((W - W.truncatedSVD r) *ᵥ x) ≤ Bx * (Matrix.toEuclideanLin W).singularValues r := by
  open scoped Matrix.Norms.L2Operator in
  rw [vecL2Norm_def]
  calc ‖WithLp.toLp 2 ((W - W.truncatedSVD r) *ᵥ x)‖
      ≤ ‖W - W.truncatedSVD r‖ * ‖WithLp.toLp 2 x‖ :=
        Matrix.l2_opNorm_mulVec (W - W.truncatedSVD r) (WithLp.toLp 2 x)
    _ = (Matrix.toEuclideanLin W).singularValues r * vecL2Norm x := by
        rw [W.l2_opNorm_sub_truncatedSVD r, vecL2Norm_def]
    _ ≤ (Matrix.toEuclideanLin W).singularValues r * Bx :=
        mul_le_mul_of_nonneg_left hx ((Matrix.toEuclideanLin W).singularValues_nonneg r)
    _ = Bx * (Matrix.toEuclideanLin W).singularValues r := mul_comm _ _

/-- **Explicit $O(1/\sqrt{n})$ decay rate for `cor_18` (Section V-A Remark, item 3 & Section VI)**:
there exists a constant $C \ge 0$ independent of $n$ and the sample $\{X_{(i)}\}_{i=1}^n$ such
that for every $n \ge 1$ and every bounded sample, the empirical Rademacher complexity under the
subspace-constrained $(2,1)$ query-key class is at most $C / \sqrt{n}$. -/
theorem cor_18_explicit_rate {T d k r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d) (hT : 0 < T)
    {Bw BWc BWv L_σ Bx : ℝ}
    (hBw : 0 < Bw) (hBWc : 0 < BWc) (hBWv : 0 < BWv) (hL : 0 < L_σ) (hBx : 0 < Bx)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hr : Module.finrank ℝ V = r_w)
    (σ : ℝ → ℝ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0)
    (x_cls : Fin d → ℝ) (hx_cls : vecL1Norm x_cls ≤ Bx) :
    let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (X : Fin n → Matrix (Fin T) (Fin d) ℝ), (∀ i : Fin n, rowL1LInfNorm (X i) ≤ Bx) →
        paperEmpiricalRademacher (singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls) X ≤
          C / Real.sqrt (n : ℝ) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (hrw.trans hrd)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let a : ℝ := (r_w * d : ℝ) / 2
  let b : ℝ := max (64 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
  let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
  let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := subspaceL21MatrixClass d d V Bw
  have ha_pos : 0 < a := by
    dsimp only [a]; have : (0 : ℝ) < r_w := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hrw)
    positivity
  have hb_pos : 0 < b := lt_of_lt_of_le (sq_pos_of_pos hBx) (le_max_right _ _)
  have hlog_pos : 0 < Real.log (2 * (d : ℝ) + 1) := Real.log_pos (by linarith)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hcut⟩ :=
    lem_small_epsilon_cutoff ha_pos hb_pos hq_pos (half_pos hBx)
  obtain ⟨hfin, hcov⟩ := cor_18_covering_hyp hrw hrd hBw hBx V hr x_cls hx_cls
  let C : ℝ :=
    (24 * Bw * BWc * L_σ * BWv) *
      (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
        Real.sqrt (a * Real.log 4) * ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
      q * Real.log (Bx / ε₀)) +
    12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ)))
  have hlog_bx_nn : 0 ≤ Real.log (Bx / ε₀) :=
    Real.log_nonneg ((one_le_div hε₀_pos).mpr (by linarith))
  have hlog_b_nn : 0 ≤ Real.log (b / Bx ^ 2) :=
    Real.log_nonneg ((one_le_div (sq_pos_of_pos hBx)).mpr (le_max_right _ _))
  have hlog_2d_nn : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by linarith)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have h𝒲_ne : 𝒲_qk.Nonempty := ⟨0, by
    dsimp only [𝒲_qk]
    rw [subspaceL21MatrixClass_def]
    exact ⟨fun _ ↦ by
      have h0 : WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) = (0 : EuclideanSpace ℝ (Fin d)) := rfl
      simp [h0], by rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]; exact hBw.le⟩⟩
  refine ⟨C, hC_nn, fun {n} hn X hX ↦ ?_⟩
  have hthm := thm_main (k := k) hT hd hn hBw hBWc hBWv hL hBx ha_pos.le
    (Or.inr (le_max_right _ _)) hq_pos.le hε₀_pos hε₀_le σ hσ hσ0 𝒲_qk h𝒲_ne x_cls X hX
    hfin hcov (fun ε hε0 hε ↦ (hcut ε hε0 hε).le)
  exact hthm.trans_eq (by dsimp only [C]; ring)

/-- **Explicit $O(1/\sqrt{n})$ decay rate for `cor_18b` (Section V-A Remark, item 3 & Section VI)**:
there exists a constant $C \ge 0$ independent of $n$ and the sample $\{X_{(i)}\}_{i=1}^n$ such
that for every $n \ge 1$ and every bounded sample, the empirical Rademacher complexity under the
matrix-rank $(2,1)$ query-key class is at most $C / \sqrt{n}$. -/
theorem cor_18b_explicit_rate {T d k r_w : ℕ} (hrw : 1 ≤ r_w) (hrd : r_w ≤ d) (hT : 0 < T)
    {Bw BWc BWv L_σ Bx : ℝ}
    (hBw : 0 < Bw) (hBWc : 0 < BWc) (hBWv : 0 < BWv) (hL : 0 < L_σ) (hBx : 0 < Bx)
    (σ : ℝ → ℝ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0)
    (x_cls : Fin d → ℝ) (hx_cls : vecL1Norm x_cls ≤ Bx) :
    let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (X : Fin n → Matrix (Fin T) (Fin d) ℝ), (∀ i : Fin n, rowL1LInfNorm (X i) ≤ Bx) →
        paperEmpiricalRademacher (singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls) X ≤
          C / Real.sqrt (n : ℝ) := by
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (hrw.trans hrd)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  let a : ℝ := (r_w * (2 * d - r_w) : ℝ) / 2
  let b : ℝ := max (4 * 1331 ^ 2 * Bx ^ 6 * Bw ^ 2) (Bx ^ 2)
  let q : ℝ := 2 * Bw * Bx ^ 3 * Real.sqrt (2 * Real.log (2 * (d : ℝ) + 1))
  let 𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ) := rankL21MatrixClass d d r_w Bw
  have hdim_pos : (0 : ℝ) < 2 * (d : ℝ) - (r_w : ℝ) := by
    have : (r_w : ℝ) ≤ d := Nat.cast_le.mpr hrd; linarith
  have ha_pos : 0 < a := by
    dsimp only [a]; have : (0 : ℝ) < r_w := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hrw)
    positivity
  have hb_pos : 0 < b := lt_of_lt_of_le (sq_pos_of_pos hBx) (le_max_right _ _)
  have hlog_pos : 0 < Real.log (2 * (d : ℝ) + 1) := Real.log_pos (by linarith)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hcut⟩ :=
    lem_small_epsilon_cutoff ha_pos hb_pos hq_pos (half_pos hBx)
  obtain ⟨hfin, hcov⟩ := cor_18b_covering_hyp hrw hrd hBw hBx x_cls hx_cls
  let C : ℝ :=
    (24 * Bw * BWc * L_σ * BWv) *
      (ε₀ * (Real.sqrt (a * Real.log (b / Bx ^ 2)) +
        Real.sqrt (a * Real.log 4) * ((Nat.ceil (Real.log (Bx / ε₀) / Real.log 2) : ℝ) + 1)) +
      q * Real.log (Bx / ε₀)) +
    12 * Bw * BWc * L_σ * BWv * Bx * Real.sqrt (Real.log (2 * (d : ℝ)))
  have hlog_bx_nn : 0 ≤ Real.log (Bx / ε₀) :=
    Real.log_nonneg ((one_le_div hε₀_pos).mpr (by linarith))
  have hlog_b_nn : 0 ≤ Real.log (b / Bx ^ 2) :=
    Real.log_nonneg ((one_le_div (sq_pos_of_pos hBx)).mpr (le_max_right _ _))
  have hlog_2d_nn : 0 ≤ Real.log (2 * (d : ℝ)) := Real.log_nonneg (by linarith)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have h𝒲_ne : 𝒲_qk.Nonempty := ⟨0, by
    dsimp only [𝒲_qk]
    rw [rankL21MatrixClass_def]
    exact ⟨by simp, by rw [colL2L1Norm_def, Matrix.colL2L1Norm_zero]; exact hBw.le⟩⟩
  refine ⟨C, hC_nn, fun {n} hn X hX ↦ ?_⟩
  have hthm := thm_main (k := k) hT hd hn hBw hBWc hBWv hL hBx ha_pos.le
    (Or.inr (le_max_right _ _)) hq_pos.le hε₀_pos hε₀_le σ hσ hσ0 𝒲_qk h𝒲_ne x_cls X hX
    hfin hcov (fun ε hε0 hε ↦ (hcut ε hε0 hε).le)
  exact hthm.trans_eq (by dsimp only [C]; ring)

/-- **Asymptotic rate separation $O(1/\sqrt{n})$ vs $O((\log n)/\sqrt{n})$ (Section VI)**: the
ratio between `1 / √n` and `log n / √n` tends to `0` as `n → ∞`. -/
theorem tendsto_inv_sqrt_div_log_div_sqrt :
    Tendsto (fun n : ℕ ↦ (1 / Real.sqrt (n : ℝ)) / (Real.log (n : ℝ) / Real.sqrt (n : ℝ)))
      atTop (𝓝 0) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (1 / Real.sqrt (n : ℝ)) / (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) =
        (Real.log (n : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))).ne'
    field_simp [hsqrt_ne]
  rw [tendsto_congr' hev]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

end SpectralTruncationAndRates

/-! ### 3. Single-Layer Multi-Head Rademacher Scaling (Section V-B) -/

section MultiHeadScaling

private lemma expect_fin_units_classical {n : ℕ} (f : (Fin n → ℤˣ) → ℝ) :
    (let _ := Classical.decEq (Fin n); 𝔼 ε : Fin n → ℤˣ, f ε) = 𝔼 ε : Fin n → ℤˣ, f ε :=
  congrArg (fun s : Finset (Fin n → ℤˣ) ↦ s.expect f) (by ext; simp)

/-- Single-layer $H$-head `[CLS]` Transformer hypothesis class
$\mathcal{F}_{\mathrm{MH}} = \{X \mapsto \sum_{h=1}^H f_h(X) : f_h \in \mathcal{F}_h\}$
with per-head classes `ℱ h : Set (α → ℝ)`. -/
def multiHeadTransformerClass {α : Type*} {H : ℕ} (ℱ : Fin H → Set (α → ℝ)) :
    Set (α → ℝ) :=
  {f | ∃ heads : Fin H → (α → ℝ), (∀ h : Fin H, heads h ∈ ℱ h) ∧
    f = fun x ↦ ∑ h : Fin H, heads h x}

/-- Definitional expansion of `multiHeadTransformerClass`. -/
lemma multiHeadTransformerClass_def {α : Type*} {H : ℕ} (ℱ : Fin H → Set (α → ℝ)) :
    multiHeadTransformerClass ℱ =
      {f | ∃ heads : Fin H → (α → ℝ), (∀ h : Fin H, heads h ∈ ℱ h) ∧
        f = fun x ↦ ∑ h : Fin H, heads h x} := by rfl

/-- **Subadditivity of empirical Rademacher complexity across $H$ attention heads (Section V-B)**:
for arbitrary bounded per-head classes `ℱ h`, the empirical Rademacher complexity of the $H$-head
sum class `multiHeadTransformerClass ℱ` is at most $\sum_{h=1}^H \mathcal{R}_n(\mathcal{F}_h)$.
-/
theorem multiHead_rademacher_le_sum {α : Type*} {H n : ℕ} (hn : 0 < n)
    (ℱ : Fin H → Set (α → ℝ)) (hℱ_ne : ∀ h : Fin H, (ℱ h).Nonempty)
    (x : Fin n → α) {M : ℝ} (hℱ_bdd : ∀ h : Fin H, ∀ f ∈ ℱ h, ∀ i : Fin n, |f (x i)| ≤ M) :
    paperEmpiricalRademacher (multiHeadTransformerClass ℱ) x ≤
      ∑ h : Fin H, paperEmpiricalRademacher (ℱ h) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_nn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
  rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def,
    expect_fin_units_classical]
  simp_rw [paperEmpiricalRademacher_def, ProbabilityTheory.empiricalRademacherComplexity_def,
    expect_fin_units_classical, Fintype.card_fin]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun ε _ ↦ ?_
  choose f₀ hf₀ using hℱ_ne
  have hne_tot :
      ((fun f : α → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)) ''
        multiHeadTransformerClass ℱ).Nonempty :=
    Set.image_nonempty.mpr ⟨_, fun h ↦ f₀ h, hf₀, rfl⟩
  have hb_head : ∀ h : Fin H, BddAbove
      ((fun f : α → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)) '' ℱ h) :=
    fun h ↦ ⟨M, by
      rintro _ ⟨f, hf, rfl⟩
      refine (le_abs_self _).trans ?_
      calc |(n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)|
          = (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * f (x i)| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * f (x i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nn
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, M := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by
              rcases Int.units_eq_one_or (ε i) with hs | hs <;> simp [hs, hℱ_bdd h f hf i])
            hinv_nn
        _ = M := by simp [hn_pos.ne']⟩
  refine (csSup_le hne_tot ?_).trans_eq (Finset.sum_congr rfl fun _ _ ↦ rfl)
  rintro _ ⟨f, ⟨heads, hheads, rfl⟩, rfl⟩
  change (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ∑ h : Fin H, heads h (x i) ≤
    ∑ h : Fin H, sSup
      ((fun a : α → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * a (x i)) '' ℱ h)
  have hswap : (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ∑ h : Fin H, heads h (x i) =
      ∑ h : Fin H, (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * heads h (x i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  exact Finset.sum_le_sum fun h _ ↦
    le_csSup (hb_head h) (Set.mem_image_of_mem _ (hheads h))

/-- **Linear $H$-head Rademacher bound (Section V-B)**: when $H$ attention heads share a common
per-head hypothesis class $\mathcal{F}_0$ (e.g., `singleHeadTransformerClass`), the empirical
Rademacher complexity scales linearly as $H \cdot \mathcal{R}_n(\mathcal{F}_0, \{x_i\})$. -/
theorem multiHead_rademacher_le_H_mul {α : Type*} {H n : ℕ} (hn : 0 < n)
    (ℱ₀ : Set (α → ℝ)) (hℱ_ne : ℱ₀.Nonempty)
    (x : Fin n → α) {M : ℝ} (hℱ_bdd : ∀ f ∈ ℱ₀, ∀ i : Fin n, |f (x i)| ≤ M) :
    paperEmpiricalRademacher (multiHeadTransformerClass (fun _ : Fin H ↦ ℱ₀)) x ≤
      (H : ℝ) * paperEmpiricalRademacher ℱ₀ x := by
  refine (multiHead_rademacher_le_sum hn (fun _ : Fin H ↦ ℱ₀)
    (fun _ ↦ hℱ_ne) x (fun _ ↦ hℱ_bdd)).trans_eq ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Direct instantiation of `multiHead_rademacher_le_H_mul` to $H$ heads of
`singleHeadTransformerClass` on any bounded $n$-point matrix sample `X`. -/
theorem multiHead_singleHeadTransformer_rademacher_le {T d k H n : ℕ}
    (hT : 0 < T) (hn : 0 < n)
    {Bw BWc BWv L_σ Bx : ℝ} (hBw : 0 ≤ Bw) (hBWc : 0 ≤ BWc) (hBWv : 0 ≤ BWv) (hL : 0 ≤ L_σ)
    (σ : ℝ → ℝ) (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0)
    (𝒲_qk : Set (Matrix (Fin d) (Fin d) ℝ)) (h𝒲_ne : 𝒲_qk.Nonempty)
    (x_cls : Fin d → ℝ) (X : Fin n → Matrix (Fin T) (Fin d) ℝ)
    (hX : ∀ i : Fin n, rowL1LInfNorm (X i) ≤ Bx) :
    let ℱ₀ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
    paperEmpiricalRademacher (multiHeadTransformerClass (fun _ : Fin H ↦ ℱ₀)) X ≤
      (H : ℝ) * paperEmpiricalRademacher ℱ₀ X := by
  dsimp only
  obtain ⟨W_qk0, hW_qk0⟩ := h𝒲_ne
  let ℱ₀ := singleHeadTransformerClass T d k σ Bw BWc BWv 𝒲_qk x_cls
  have hℱ_ne : ℱ₀.Nonempty := ⟨clsScalarOutput σ 0 0 0 W_qk0 x_cls, by
    dsimp only [ℱ₀]
    rw [singleHeadTransformerClass_def]
    exact ⟨0, 0, 0, W_qk0, by rw [vecL1Norm_def]; simp [hBw],
      by rw [Matrix.transpose_zero, rowL1LInfNorm_zero]; exact hBWc,
      by rw [Matrix.transpose_zero, rowL1LInfNorm_zero]; exact hBWv,
      hW_qk0, rfl⟩⟩
  have hℱ_bdd : ∀ f ∈ ℱ₀, ∀ i : Fin n, |f (X i)| ≤ Bw * BWc * L_σ * BWv * Bx := by
    rintro f hf i
    dsimp only [ℱ₀] at hf
    rw [singleHeadTransformerClass_def] at hf
    obtain ⟨w, W_c, W_v, W_qk, hw, hWc, hWv, _, rfl⟩ := hf
    exact abs_clsScalarOutput_le hT hw hWc hWv (hX i) hL hσ hσ0
  exact multiHead_rademacher_le_H_mul hn ℱ₀ hℱ_ne X hℱ_bdd

end MultiHeadScaling

/-! ### 4. Multi-Layer Lipschitz Composition, Residuals, and Vector Outputs (Section V-C) -/

section MultilayerAndVectorExtensions

/-- Sequential composition of $L$ layer maps $f_L \circ \dots \circ f_1 : E_0 \to E_L$. -/
@[expose] def finSeqComp {E : ℕ → Type*} : (L : ℕ) → (∀ ℓ : Fin L, E ℓ.1 → E (ℓ.1 + 1)) →
    E 0 → E L
  | 0, _, x => x
  | L + 1, fs, x =>
      fs ⟨L, Nat.lt_succ_self L⟩ (finSeqComp L (fun ℓ ↦ fs ℓ.castSucc) x)

/-- Base case of `finSeqComp` for $L = 0$. -/
@[simp]
lemma finSeqComp_zero {E : ℕ → Type*} (fs : ∀ ℓ : Fin 0, E ℓ.1 → E (ℓ.1 + 1)) (x : E 0) :
    finSeqComp 0 fs x = x := rfl

/-- Step equation of `finSeqComp` for $L + 1$ layers. -/
@[simp]
lemma finSeqComp_succ {E : ℕ → Type*} {L : ℕ}
    (fs : ∀ ℓ : Fin (L + 1), E ℓ.1 → E (ℓ.1 + 1)) (x : E 0) :
    finSeqComp (L + 1) fs x =
      fs ⟨L, Nat.lt_succ_self L⟩ (finSeqComp L (fun ℓ ↦ fs ℓ.castSucc) x) := rfl

/-- Composed $L$-layer function class $\{f_L \circ \dots \circ f_1 : f_\ell \in \mathcal{F}_\ell\}$
over layer spaces `E 0 → E 1 → ... → E L`. -/
def composedLipClass (L : ℕ) (E : ℕ → Type*)
    (ℱ : ∀ ℓ : Fin L, Set (E ℓ.1 → E (ℓ.1 + 1))) : Set (E 0 → E L) :=
  {g | ∃ fs : ∀ ℓ : Fin L, E ℓ.1 → E (ℓ.1 + 1),
    (∀ ℓ : Fin L, fs ℓ ∈ ℱ ℓ) ∧ g = finSeqComp L fs}

/-- Definitional expansion of `composedLipClass`. -/
lemma composedLipClass_def (L : ℕ) (E : ℕ → Type*)
    (ℱ : ∀ ℓ : Fin L, Set (E ℓ.1 → E (ℓ.1 + 1))) :
    composedLipClass L E ℱ =
      {g | ∃ fs : ∀ ℓ : Fin L, E ℓ.1 → E (ℓ.1 + 1),
        (∀ ℓ : Fin L, fs ℓ ∈ ℱ ℓ) ∧ g = finSeqComp L fs} := by rfl

/-- **Multi-layer Lipschitz composition covering number bound (Section V-C, `sec:extension`)**:
given $L$ function classes $\mathcal{F}_\ell$ of $K_\ell$-Lipschitz maps and layer-wise
covering radii $\varepsilon_\ell \in \mathbb{R}$ satisfying
$\sum_{\ell=1}^L \varepsilon_\ell \prod_{j=\ell+1}^L K_j \le \varepsilon$ together with
$n$-point empirical $\varepsilon_\ell$-nets of cardinality at most $N_\ell$ on every layer
input sample reachable within the propagated error from preceding layers, the metric entropy of
the composed class satisfies
$\log N_\infty(\mathcal{F}_L \circ \dots \circ \mathcal{F}_1, \varepsilon, x) \le
\sum_{\ell=1}^L \log N_\ell$. -/
theorem log_empSupCoveringNumber_composed_le
    {L n : ℕ} {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)]
    (ℱ : ∀ ℓ : Fin L, Set (E ℓ.1 → E (ℓ.1 + 1)))
    (K : Fin L → ℝ≥0)
    (hℱ_lip : ∀ (ℓ : Fin L), ∀ f ∈ ℱ ℓ, LipschitzWith (K ℓ) f)
    (x : Fin n → E 0)
    {ε : ℝ} (hε : 0 < ε) (ε_layer : Fin L → ℝ)
    (hprop : ∑ ℓ : Fin L, ε_layer ℓ *
      ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ ℓ.1 < j.1), (K j : ℝ) ≤ ε)
    (N_layer : Fin L → ℕ) (hN_pos : ∀ ℓ : Fin L, 0 < N_layer ℓ)
    (hcov_layer : ∀ (ℓ : Fin L) (z : Fin n → E ℓ.1),
      (∃ fs : ∀ j : Fin ℓ.1, E j.1 → E (j.1 + 1),
        (∀ j : Fin ℓ.1, fs j ∈ ℱ ⟨j.1, lt_trans j.isLt ℓ.isLt⟩) ∧
        ∀ i : Fin n, ‖finSeqComp ℓ.1 fs (x i) - z i‖ ≤
          ∑ j : Fin ℓ.1, ε_layer ⟨j.1, lt_trans j.isLt ℓ.isLt⟩ *
            ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ.1 ↦ j.1 < r.1),
              (K ⟨r.1, lt_trans r.isLt ℓ.isLt⟩ : ℝ)) →
      ∃ C : Finset (E ℓ.1 → E (ℓ.1 + 1)), C.card ≤ N_layer ℓ ∧
        ∀ f ∈ ℱ ℓ, ∃ g ∈ C, ∀ i : Fin n, ‖f (z i) - g (z i)‖ ≤ ε_layer ℓ) :
    (composedLipClass L E ℱ).Nonempty →
    Real.log (ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x :
      ℝ≥0∞).toReal ≤ ∑ ℓ : Fin L, Real.log (N_layer ℓ : ℝ) := by
  classical
  rintro ⟨g₀, hg₀⟩
  have htree : ∀ (m : ℕ) (hm : m ≤ L),
      ∃ Net : Finset (Fin n → E m),
        (Net.card : ℕ) ≤ ∏ ℓ : Fin m, N_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩ ∧
        (∀ z ∈ Net, ∃ fs : ∀ ℓ : Fin m, E ℓ.1 → E (ℓ.1 + 1),
          (∀ ℓ : Fin m, fs ℓ ∈ ℱ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩) ∧
          ∀ i : Fin n,
            ‖finSeqComp m fs (x i) - z i‖ ≤
              ∑ ℓ : Fin m, ε_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩ *
                ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ℓ.1 < j.1),
                  (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ)) ∧
        ∀ fs : ∀ ℓ : Fin m, E ℓ.1 → E (ℓ.1 + 1),
          (∀ ℓ : Fin m, fs ℓ ∈ ℱ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩) →
          ∃ z ∈ Net, ∀ i : Fin n,
            ‖finSeqComp m fs (x i) - z i‖ ≤
              ∑ ℓ : Fin m, ε_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩ *
                ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ℓ.1 < j.1),
                  (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨{x}, by simp, ?_, fun fs _ ↦ ⟨x, Finset.mem_singleton_self x, fun i ↦ by
        simp [finSeqComp_zero]⟩⟩
      intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact ⟨fun ℓ ↦ Fin.elim0 ℓ, fun ℓ ↦ Fin.elim0 ℓ, fun i ↦ by simp [finSeqComp_zero]⟩
    | succ m ih =>
      intro hm
      obtain ⟨Net_prev, hcard_prev, hreach_prev, hcov_prev⟩ := ih (Nat.le_of_succ_le hm)
      let ℓ₀ : Fin L := ⟨m, hm⟩
      let layerCover (z : Fin n → E m) : Finset (E m → E (m + 1)) :=
        if hz : ∃ fs : ∀ j : Fin m, E j.1 → E (j.1 + 1),
            (∀ j : Fin m, fs j ∈ ℱ ⟨j.1, lt_trans j.isLt ℓ₀.isLt⟩) ∧
            ∀ i : Fin n, ‖finSeqComp m fs (x i) - z i‖ ≤
              ∑ j : Fin m, ε_layer ⟨j.1, lt_trans j.isLt ℓ₀.isLt⟩ *
                ∏ r ∈ Finset.univ.filter (fun r : Fin m ↦ j.1 < r.1),
                  (K ⟨r.1, lt_trans r.isLt ℓ₀.isLt⟩ : ℝ)
        then (hcov_layer ℓ₀ z hz).choose
        else ∅
      have hlayer_card : ∀ z : Fin n → E m, (layerCover z).card ≤ N_layer ℓ₀ := fun z ↦ by
        dsimp only [layerCover]
        split_ifs with hz
        · exact (hcov_layer ℓ₀ z hz).choose_spec.1
        · simp
      have hlayer_cov : ∀ (z : Fin n → E m), z ∈ Net_prev →
          ∀ (f : E m → E (m + 1)), f ∈ ℱ ℓ₀ →
            ∃ g ∈ layerCover z, ∀ i : Fin n, ‖f (z i) - g (z i)‖ ≤ ε_layer ℓ₀ := by
        intro z hz_mem f hf
        have hz : ∃ fs : ∀ j : Fin m, E j.1 → E (j.1 + 1),
            (∀ j : Fin m, fs j ∈ ℱ ⟨j.1, lt_trans j.isLt ℓ₀.isLt⟩) ∧
            ∀ i : Fin n, ‖finSeqComp m fs (x i) - z i‖ ≤
              ∑ j : Fin m, ε_layer ⟨j.1, lt_trans j.isLt ℓ₀.isLt⟩ *
                ∏ r ∈ Finset.univ.filter (fun r : Fin m ↦ j.1 < r.1),
                  (K ⟨r.1, lt_trans r.isLt ℓ₀.isLt⟩ : ℝ) :=
          hreach_prev z hz_mem
        dsimp only [layerCover]
        simp only [hz, ↓reduceDIte]
        exact (hcov_layer ℓ₀ z hz).choose_spec.2 f hf
      let Net_raw : Finset (Fin n → E (m + 1)) :=
        Net_prev.biUnion fun z ↦ (layerCover z).image (fun g i ↦ g (z i))
      let Net : Finset (Fin n → E (m + 1)) :=
        Net_raw.filter fun y ↦
          ∃ fs : ∀ ℓ : Fin (m + 1), E ℓ.1 → E (ℓ.1 + 1),
            (∀ ℓ : Fin (m + 1), fs ℓ ∈ ℱ ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩) ∧
            ∀ i : Fin n, ‖finSeqComp (m + 1) fs (x i) - y i‖ ≤
              ∑ ℓ : Fin (m + 1), ε_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩ *
                ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ℓ.1 < j.1),
                  (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ)
      refine ⟨Net, ?_, fun y hy ↦ (Finset.mem_filter.mp hy).2, ?_⟩
      · calc Net.card
            ≤ Net_raw.card := Finset.card_filter_le _ _
          _ ≤ ∑ z ∈ Net_prev, ((layerCover z).image (fun g i ↦ g (z i))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ z ∈ Net_prev, (layerCover z).card :=
              Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ ≤ ∑ _z ∈ Net_prev, N_layer ℓ₀ :=
              Finset.sum_le_sum fun z _ ↦ hlayer_card z
          _ = Net_prev.card * N_layer ℓ₀ := by simp
          _ ≤ (∏ ℓ : Fin m, N_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt (Nat.le_of_succ_le hm)⟩) *
                N_layer ℓ₀ := Nat.mul_le_mul_right _ hcard_prev
          _ = ∏ ℓ : Fin (m + 1), N_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩ := by
              rw [Fin.prod_univ_castSucc]
              rfl
      · intro fs hfs
        let fs' : ∀ ℓ : Fin m, E ℓ.1 → E (ℓ.1 + 1) := fun ℓ ↦ fs ℓ.castSucc
        obtain ⟨z, hz_mem, hz_dist⟩ := hcov_prev fs' fun ℓ ↦ hfs ℓ.castSucc
        let f_last : E m → E (m + 1) := fs ⟨m, Nat.lt_succ_self m⟩
        obtain ⟨g, hg_mem, hg_dist⟩ := hlayer_cov z hz_mem f_last (hfs ⟨m, Nat.lt_succ_self m⟩)
        have htri_bd : ∀ i : Fin n,
            ‖finSeqComp (m + 1) fs (x i) - g (z i)‖ ≤
              ∑ ℓ : Fin (m + 1), ε_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩ *
                ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ℓ.1 < j.1),
                  (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ) := by
          intro i
          have htri : ‖f_last (finSeqComp m fs' (x i)) - g (z i)‖ ≤
              ‖f_last (finSeqComp m fs' (x i)) - f_last (z i)‖ +
                ‖f_last (z i) - g (z i)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have hlip : ‖f_last (finSeqComp m fs' (x i)) - f_last (z i)‖ ≤
              (K ℓ₀ : ℝ) * ‖finSeqComp m fs' (x i) - z i‖ := by
            simpa [dist_eq_norm] using
              (hℱ_lip ℓ₀ f_last (hfs ⟨m, Nat.lt_succ_self m⟩)).dist_le_mul
                (finSeqComp m fs' (x i)) (z i)
          have hprod_split : (K ℓ₀ : ℝ) *
              (∑ ℓ : Fin m, ε_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt (Nat.le_of_succ_le hm)⟩ *
                ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ℓ.1 < j.1),
                  (K ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ : ℝ)) =
              ∑ ℓ : Fin m, ε_layer ⟨ℓ.castSucc.1, lt_of_lt_of_le ℓ.castSucc.isLt hm⟩ *
                ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ℓ.castSucc.1 < j.1),
                  (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            rw [show (K ℓ₀ : ℝ) *
                (ε_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt (Nat.le_of_succ_le hm)⟩ *
                  ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ℓ.1 < j.1),
                    (K ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ : ℝ)) =
                ε_layer ⟨ℓ.castSucc.1, lt_of_lt_of_le ℓ.castSucc.isLt hm⟩ *
                  ((K ℓ₀ : ℝ) * ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ℓ.1 < j.1),
                    (K ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ : ℝ)) by
              simp only [Fin.val_castSucc]; ring]
            congr 1
            let s₀ : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ ℓ.1 < j.1)
            let s₁ : Finset (Fin (m + 1)) :=
              Finset.univ.filter (fun j : Fin (m + 1) ↦ ℓ.castSucc.1 < j.1)
            have hs₁_eq : s₁ = insert (Fin.last m) (s₀.image Fin.castSucc) := by
              ext j
              refine Fin.lastCases ?_ (fun k ↦ ?_) j
              · simp [s₁]
              · simp [s₁, s₀, Fin.val_castSucc]
            have hnot : Fin.last m ∉ s₀.image Fin.castSucc := by
              simp only [Finset.mem_image, not_exists, not_and]
              intro j _ hj
              exact Fin.castSucc_ne_last j hj
            change (K ℓ₀ : ℝ) *
                ∏ j ∈ s₀, (K ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ : ℝ) =
              ∏ j ∈ s₁, (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ)
            rw [hs₁_eq, Finset.prod_insert hnot,
              Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_injective m h)]
            rfl
          have hlast_prod :
              ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (Fin.last m).1 < j.1),
                (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ) = 1 := by
            have hemp : Finset.univ.filter (fun j : Fin (m + 1) ↦ (Fin.last m).1 < j.1) = ∅ := by
              ext j; simp [Fin.val_last, not_lt.mpr (Nat.le_of_lt_succ j.isLt)]
            rw [hemp, Finset.prod_empty]
          have hsum_succ : ∑ ℓ : Fin (m + 1), ε_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩ *
              ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ℓ.1 < j.1),
                (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ) =
              (∑ ℓ : Fin m, ε_layer ⟨ℓ.castSucc.1, lt_of_lt_of_le ℓ.castSucc.isLt hm⟩ *
                ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ℓ.castSucc.1 < j.1),
                  (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ)) + ε_layer ℓ₀ := by
            rw [Fin.sum_univ_castSucc, hlast_prod, mul_one]
            rfl
          calc ‖finSeqComp (m + 1) fs (x i) - g (z i)‖
              = ‖f_last (finSeqComp m fs' (x i)) - g (z i)‖ := by
                  rw [finSeqComp_succ]
            _ ≤ ‖f_last (finSeqComp m fs' (x i)) - f_last (z i)‖ +
                  ‖f_last (z i) - g (z i)‖ := htri
            _ ≤ (K ℓ₀ : ℝ) * ‖finSeqComp m fs' (x i) - z i‖ + ε_layer ℓ₀ :=
                add_le_add hlip (hg_dist i)
            _ ≤ (K ℓ₀ : ℝ) *
                  (∑ ℓ : Fin m, ε_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt (Nat.le_of_succ_le hm)⟩ *
                    ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ ℓ.1 < j.1),
                      (K ⟨j.1, lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩ : ℝ)) +
                  ε_layer ℓ₀ :=
                add_le_add (mul_le_mul_of_nonneg_left (hz_dist i) (K ℓ₀).coe_nonneg) le_rfl
            _ = ∑ ℓ : Fin (m + 1), ε_layer ⟨ℓ.1, lt_of_lt_of_le ℓ.isLt hm⟩ *
                  ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ ℓ.1 < j.1),
                    (K ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : ℝ) := by
                rw [hprod_split, ← hsum_succ]
        refine ⟨fun i ↦ g (z i), Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨z, hz_mem,
          Finset.mem_image_of_mem _ hg_mem⟩, ⟨fs, hfs, htri_bd⟩⟩, htri_bd⟩
  obtain ⟨Net, hNet_card, _, hNet_cov⟩ := htree L le_rfl
  have hcov_num : ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x ≤
      ((∏ ℓ : Fin L, N_layer ℓ : ℕ) : ℕ∞) := by
    refine (ProbabilityTheory.empSupCoveringNumber_le_of_net Net ?_).trans
      (ENat.natCast_le_natCast.mpr hNet_card)
    rw [composedLipClass_def]
    rintro _ ⟨fs, hfs, rfl⟩
    obtain ⟨z, hz_mem, hz_dist⟩ := hNet_cov fs hfs
    exact ⟨z, hz_mem, fun i ↦ by rw [max_eq_left hε.le]; exact (hz_dist i).trans hprop⟩
  have hpos : 0 < ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x :=
    (ProbabilityTheory.empSupCoveringNumber_pos_iff _ ε x).mpr ⟨g₀, hg₀⟩
  have hlt : ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x < ⊤ :=
    hcov_num.trans_lt (ENat.natCast_lt_top _)
  have hN_coe : (((ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x).toNat :
      ℕ) : ℕ∞) = ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x :=
    ENat.natCast_toNat hlt.ne
  have htoNat_pos :
      0 < (ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x).toNat := by
    by_contra h0
    have hz : (ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x).toNat = 0 := by
      omega
    rw [hz, Nat.cast_zero] at hN_coe
    exact hpos.ne hN_coe
  have htoNat_le : (ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x).toNat ≤
      ∏ ℓ : Fin L, N_layer ℓ :=
    ENat.natCast_le_natCast.mp (hN_coe.trans_le hcov_num)
  rw [ProbabilityTheory.empSupCoveringNumber_toReal_eq_toNat]
  calc Real.log
        (((ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x).toNat : ℕ) : ℝ)
      ≤ Real.log ((∏ ℓ : Fin L, N_layer ℓ : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr htoNat_pos) (Nat.cast_le.mpr htoNat_le)
    _ = Real.log (∏ ℓ : Fin L, (N_layer ℓ : ℝ)) := by push_cast; rfl
    _ = ∑ ℓ : Fin L, Real.log (N_layer ℓ : ℝ) :=
        Real.log_prod fun ℓ _ ↦ (Nat.cast_pos.mpr (hN_pos ℓ)).ne'

/-- **Multi-layer Lipschitz composition covering bound directly in terms of `empSupCoveringNumber`
(Section V-C, `sec:extension`)**: specialization of `log_empSupCoveringNumber_composed_le` when
each layer's empirical covering number satisfies `empSupCoveringNumber (ℱ ℓ) (ε_layer ℓ) z ≤
N_layer ℓ` on every intermediate sample `z` reachable within propagated error from preceding layers
for nonnegative layer radii `0 ≤ ε_layer ℓ`. -/
theorem log_empSupCoveringNumber_composed_le_of_empSupCoveringNumber
    {L n : ℕ} {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)]
    (ℱ : ∀ ℓ : Fin L, Set (E ℓ.1 → E (ℓ.1 + 1)))
    (K : Fin L → ℝ≥0)
    (hℱ_lip : ∀ (ℓ : Fin L), ∀ f ∈ ℱ ℓ, LipschitzWith (K ℓ) f)
    (x : Fin n → E 0)
    {ε : ℝ} (hε : 0 < ε) (ε_layer : Fin L → ℝ) (hε_layer : ∀ ℓ : Fin L, 0 ≤ ε_layer ℓ)
    (hprop : ∑ ℓ : Fin L, ε_layer ℓ *
      ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ ℓ.1 < j.1), (K j : ℝ) ≤ ε)
    (N_layer : Fin L → ℕ) (hN_pos : ∀ ℓ : Fin L, 0 < N_layer ℓ)
    (hcov_layer : ∀ (ℓ : Fin L) (z : Fin n → E ℓ.1),
      (∃ fs : ∀ j : Fin ℓ.1, E j.1 → E (j.1 + 1),
        (∀ j : Fin ℓ.1, fs j ∈ ℱ ⟨j.1, lt_trans j.isLt ℓ.isLt⟩) ∧
        ∀ i : Fin n, ‖finSeqComp ℓ.1 fs (x i) - z i‖ ≤
          ∑ j : Fin ℓ.1, ε_layer ⟨j.1, lt_trans j.isLt ℓ.isLt⟩ *
            ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ.1 ↦ j.1 < r.1),
              (K ⟨r.1, lt_trans r.isLt ℓ.isLt⟩ : ℝ)) →
      ProbabilityTheory.empSupCoveringNumber (ℱ ℓ) (ε_layer ℓ) z ≤ (N_layer ℓ : ℕ∞)) :
    (composedLipClass L E ℱ).Nonempty →
    Real.log (ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x :
      ℝ≥0∞).toReal ≤ ∑ ℓ : Fin L, Real.log (N_layer ℓ : ℝ) := by
  classical
  refine log_empSupCoveringNumber_composed_le ℱ K hℱ_lip x hε ε_layer hprop N_layer hN_pos ?_
  intro ℓ z hz
  obtain ⟨C, hC_card, hC_net⟩ :=
    (ProbabilityTheory.empSupCoveringNumber_le_iff (ℱ ℓ) (ε_layer ℓ) z (N_layer ℓ)).mp
      (hcov_layer ℓ z hz)
  let toFn : (Fin n → E (ℓ.1 + 1)) → E ℓ.1 → E (ℓ.1 + 1) := fun c w ↦
    if h : ∃ j : Fin n, z j = w then c (Classical.choose h) else 0
  refine ⟨C.image toFn, Finset.card_image_le.trans hC_card, fun f hf ↦ ?_⟩
  obtain ⟨c, hcC, hfc⟩ := hC_net f hf
  refine ⟨toFn c, Finset.mem_image_of_mem toFn hcC, fun i ↦ ?_⟩
  have hex : ∃ j : Fin n, z j = z i := ⟨i, rfl⟩
  let j : Fin n := Classical.choose hex
  have hj : z j = z i := Classical.choose_spec hex
  have hval : toFn c (z i) = c j := by simp only [toFn, hex, ↓reduceDIte, j]
  rw [hval, ← hj]
  simpa only [max_eq_left (hε_layer ℓ)] using hfc j

/-- **Multi-layer Lipschitz composition covering bound over norm-bounded intermediate domains
(Section V-C, `sec:extension`)**: given layer-wise norm bounds `R m` preserved by each class
$\mathcal{F}_\ell$, the metric entropy of the composed class is bounded by
$\sum_{\ell=1}^L \log N_\ell$ assuming layer empirical covering bounds only over intermediate
samples `z` lying in the closed ball of radius $R_\ell$ plus the propagated layer error. -/
theorem log_empSupCoveringNumber_composed_le_of_normBall
    {L n : ℕ} {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)]
    (ℱ : ∀ ℓ : Fin L, Set (E ℓ.1 → E (ℓ.1 + 1)))
    (K : Fin L → ℝ≥0)
    (hℱ_lip : ∀ (ℓ : Fin L), ∀ f ∈ ℱ ℓ, LipschitzWith (K ℓ) f)
    (R : ℕ → ℝ) (x : Fin n → E 0) (hx : ∀ i : Fin n, ‖x i‖ ≤ R 0)
    (hmap : ∀ (ℓ : Fin L) (f : E ℓ.1 → E (ℓ.1 + 1)) (v : E ℓ.1),
      f ∈ ℱ ℓ → ‖v‖ ≤ R ℓ.1 → ‖f v‖ ≤ R (ℓ.1 + 1))
    {ε : ℝ} (hε : 0 < ε) (ε_layer : Fin L → ℝ) (hε_layer : ∀ ℓ : Fin L, 0 ≤ ε_layer ℓ)
    (hprop : ∑ ℓ : Fin L, ε_layer ℓ *
      ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ ℓ.1 < j.1), (K j : ℝ) ≤ ε)
    (N_layer : Fin L → ℕ) (hN_pos : ∀ ℓ : Fin L, 0 < N_layer ℓ)
    (hcov_layer : ∀ (ℓ : Fin L) (z : Fin n → E ℓ.1),
      (∀ i : Fin n, ‖z i‖ ≤ R ℓ.1 +
        ∑ j : Fin ℓ.1, ε_layer ⟨j.1, lt_trans j.isLt ℓ.isLt⟩ *
          ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ.1 ↦ j.1 < r.1),
            (K ⟨r.1, lt_trans r.isLt ℓ.isLt⟩ : ℝ)) →
      ProbabilityTheory.empSupCoveringNumber (ℱ ℓ) (ε_layer ℓ) z ≤ (N_layer ℓ : ℕ∞)) :
    (composedLipClass L E ℱ).Nonempty →
    Real.log (ProbabilityTheory.empSupCoveringNumber (composedLipClass L E ℱ) ε x :
      ℝ≥0∞).toReal ≤ ∑ ℓ : Fin L, Real.log (N_layer ℓ : ℝ) := by
  refine log_empSupCoveringNumber_composed_le_of_empSupCoveringNumber ℱ K hℱ_lip x hε ε_layer
    hε_layer hprop N_layer hN_pos ?_
  intro ℓ z ⟨fs, hfs, hdist⟩
  have hnorm_seq : ∀ (m : ℕ) (hm : m ≤ L)
      (gs : ∀ j : Fin m, E j.1 → E (j.1 + 1)),
      (∀ j : Fin m, gs j ∈ ℱ ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) →
      ∀ i : Fin n, ‖finSeqComp m gs (x i)‖ ≤ R m := by
    intro m
    induction m with
    | zero => intro _ _ _ i; simpa [finSeqComp_zero] using hx i
    | succ m ih =>
      intro hm gs hgs i
      rw [finSeqComp_succ]
      exact hmap ⟨m, hm⟩ (gs ⟨m, Nat.lt_succ_self m⟩) _ (hgs ⟨m, Nat.lt_succ_self m⟩)
        (ih (Nat.le_of_succ_le hm) (fun j ↦ gs j.castSucc) (fun j ↦ hgs j.castSucc) i)
  refine hcov_layer ℓ z fun i ↦ ?_
  calc ‖z i‖
      = ‖finSeqComp ℓ.1 fs (x i) - (finSeqComp ℓ.1 fs (x i) - z i)‖ := by abel_nf
    _ ≤ ‖finSeqComp ℓ.1 fs (x i)‖ + ‖finSeqComp ℓ.1 fs (x i) - z i‖ := norm_sub_le _ _
    _ ≤ R ℓ.1 + ∑ j : Fin ℓ.1, ε_layer ⟨j.1, lt_trans j.isLt ℓ.isLt⟩ *
          ∏ r ∈ Finset.univ.filter (fun r : Fin ℓ.1 ↦ j.1 < r.1),
            (K ⟨r.1, lt_trans r.isLt ℓ.isLt⟩ : ℝ) :=
        add_le_add (hnorm_seq ℓ.1 ℓ.isLt.le fs hfs i) (hdist i)

/-- **Residual connection Lipschitz bound (Section V-C, `sec:extension`)**: if $f$ is
$K$-Lipschitz on a normed space $E$, then the residual map $x \mapsto x + f(x)$ is
$(1 + K)$-Lipschitz: $\mathrm{Lip}(I + f) \le 1 + \mathrm{Lip}(f)$. -/
theorem residual_lipschitzWith {E : Type*} [SeminormedAddCommGroup E] {K : ℝ≥0} {f : E → E}
    (hf : LipschitzWith K f) : LipschitzWith (1 + K) (fun x : E ↦ x + f x) :=
  LipschitzWith.id.add hf

/-- **Coordinatewise Euclidean covering bound for vector-valued functions (Section V-C,
`sec:extension`)**: for $m \ge 1$, a class $\mathcal{F} \subseteq (\alpha \to
\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;m))$, and coordinate projections
$\mathcal{F}_j = \{x \mapsto (f(x))_j : f \in \mathcal{F}\}$, the empirical $L_\infty$ metric
entropy satisfies
$\log N_\infty(\mathcal{F}, \varepsilon, x) \le
\sum_{j=1}^m \log N_\infty(\mathcal{F}_j, \varepsilon / \sqrt{m}, x)$. -/
theorem log_empSupCoveringNumber_vec_le_sum_coords {α : Type*} {m n : ℕ} (hm : 0 < m)
    (ℱ : Set (α → EuclideanSpace ℝ (Fin m))) (hℱ_ne : ℱ.Nonempty)
    {ε : ℝ} (hε : 0 < ε) (x : Fin n → α)
    (hfin : ∀ j : Fin m, ProbabilityTheory.empSupCoveringNumber
      {g : α → ℝ | ∃ f ∈ ℱ, g = fun z ↦ (f z).ofLp j} (ε / Real.sqrt (m : ℝ)) x < ⊤) :
    Real.log (ProbabilityTheory.empSupCoveringNumber ℱ ε x : ℝ≥0∞).toReal ≤
      ∑ j : Fin m, Real.log (ProbabilityTheory.empSupCoveringNumber
        {g : α → ℝ | ∃ f ∈ ℱ, g = fun z ↦ (f z).ofLp j} (ε / Real.sqrt (m : ℝ)) x :
        ℝ≥0∞).toReal := by
  classical
  let δ : ℝ := ε / Real.sqrt (m : ℝ)
  have hδ : 0 < δ := by positivity
  let ℱcoord (j : Fin m) : Set (α → ℝ) := {g : α → ℝ | ∃ f ∈ ℱ, g = fun z ↦ (f z).ofLp j}
  let N (j : Fin m) : ℕ := (ProbabilityTheory.empSupCoveringNumber (ℱcoord j) δ x).toNat
  have hN_coe : ∀ j : Fin m,
      (N j : ℕ∞) = ProbabilityTheory.empSupCoveringNumber (ℱcoord j) δ x := fun j ↦
    ENat.natCast_toNat (hfin j).ne
  have hN_pos : ∀ j : Fin m, 0 < N j := fun j ↦ by
    obtain ⟨f₀, hf₀⟩ := hℱ_ne
    have hpos : 0 < ProbabilityTheory.empSupCoveringNumber (ℱcoord j) δ x :=
      (ProbabilityTheory.empSupCoveringNumber_pos_iff _ δ x).mpr ⟨_, f₀, hf₀, rfl⟩
    by_contra h0
    have hz : N j = 0 := by omega
    have hcj := hN_coe j
    rw [hz, Nat.cast_zero] at hcj
    exact hpos.ne hcj
  have hcoord_net : ∀ j : Fin m, ∃ C : Finset (Fin n → ℝ), C.card ≤ N j ∧
      ∀ f ∈ ℱ, ∃ c ∈ C, ∀ i : Fin n, |(f (x i)).ofLp j - c i| ≤ δ := fun j ↦ by
    obtain ⟨C, hcard, hnet⟩ :=
      (ProbabilityTheory.empSupCoveringNumber_le_iff (ℱcoord j) δ x (N j)).mp (hN_coe j).ge
    refine ⟨C, hcard, fun f hf ↦ ?_⟩
    obtain ⟨c, hc, hpt⟩ := hnet (fun z ↦ (f z).ofLp j) ⟨f, hf, rfl⟩
    exact ⟨c, hc, fun i ↦ by simpa [Real.norm_eq_abs, max_eq_left hδ.le] using hpt i⟩
  choose C hC_card hC_net using hcoord_net
  let ProdC := Finset.univ.pi (fun j : Fin m ↦ C j)
  let mkVec : (Π j ∈ (Finset.univ : Finset (Fin m)), Fin n → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin m)) :=
    fun p i ↦ WithLp.toLp 2 (fun j : Fin m ↦ p j (Finset.mem_univ j) i)
  let Net : Finset (Fin n → EuclideanSpace ℝ (Fin m)) := ProdC.image mkVec
  have hNet_card : Net.card ≤ ∏ j : Fin m, N j := by
    calc Net.card ≤ ProdC.card := Finset.card_image_le
      _ = ∏ j : Fin m, (C j).card := Finset.card_pi _ _
      _ ≤ ∏ j : Fin m, N j := Finset.prod_le_prod fun j _ ↦ hC_card j
  have hcov_num : ProbabilityTheory.empSupCoveringNumber ℱ ε x ≤
      ((∏ j : Fin m, N j : ℕ) : ℕ∞) := by
    refine (ProbabilityTheory.empSupCoveringNumber_le_of_net Net ?_).trans
      (ENat.natCast_le_natCast.mpr hNet_card)
    intro f hf
    choose c hc_mem hc_dist using fun j : Fin m ↦ hC_net j f hf
    refine ⟨mkVec (fun j _ ↦ c j), Finset.mem_image.mpr ⟨fun j _ ↦ c j,
      Finset.mem_pi.mpr fun j _ ↦ hc_mem j, rfl⟩, fun i ↦ ?_⟩
    rw [max_eq_left hε.le]
    refine le_of_sq_le_sq ?_ hε.le
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin m, ‖(f (x i) - mkVec (fun j _ ↦ c j) i).ofLp j‖ ^ 2
        = ∑ j : Fin m, |(f (x i)).ofLp j - c j i| ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [mkVec, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin m, δ ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hc_dist j i) 2
      _ = (m : ℝ) * (ε / Real.sqrt (m : ℝ)) ^ 2 := by
          dsimp only [δ]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ε ^ 2 := by
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          rw [div_pow, Real.sq_sqrt hm_pos.le]
          field_simp [hm_pos.ne']
  have hpos_vec : 0 < ProbabilityTheory.empSupCoveringNumber ℱ ε x :=
    (ProbabilityTheory.empSupCoveringNumber_pos_iff ℱ ε x).mpr hℱ_ne
  have hlt_vec : ProbabilityTheory.empSupCoveringNumber ℱ ε x < ⊤ :=
    hcov_num.trans_lt (ENat.natCast_lt_top _)
  let M_vec : ℕ := (ProbabilityTheory.empSupCoveringNumber ℱ ε x).toNat
  have hM_coe : (M_vec : ℕ∞) = ProbabilityTheory.empSupCoveringNumber ℱ ε x :=
    ENat.natCast_toNat hlt_vec.ne
  have hM_pos : 0 < M_vec := by
    by_contra h0; have hz : M_vec = 0 := by omega
    rw [hz, Nat.cast_zero] at hM_coe; exact hpos_vec.ne hM_coe
  have hM_le : M_vec ≤ ∏ j : Fin m, N j := ENat.natCast_le_natCast.mp (hM_coe.trans_le hcov_num)
  rw [ProbabilityTheory.empSupCoveringNumber_toReal_eq_toNat]
  simp_rw [ProbabilityTheory.empSupCoveringNumber_toReal_eq_toNat]
  calc Real.log (M_vec : ℝ)
      ≤ Real.log ((∏ j : Fin m, N j : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hM_pos) (Nat.cast_le.mpr hM_le)
    _ = Real.log (∏ j : Fin m, (N j : ℝ)) := by push_cast; rfl
    _ = ∑ j : Fin m, Real.log (N j : ℝ) :=
        Real.log_prod fun j _ ↦ (Nat.cast_pos.mpr (hN_pos j)).ne'

end MultilayerAndVectorExtensions

end Papers.arxiv_2410_11500
