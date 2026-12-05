module

/- Source paper attribution (adapted work):
Sultan Aitzhan, David M. Ambrose, "Local well-posedness of the Benjamin-Ono equation with
spatially quasiperiodic data", arXiv:2412.12457 (2024-12-16), https://arxiv.org/abs/2412.12457.
Copyright © 2024 Sultan Aitzhan, David M. Ambrose. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2412_12457.Operators

/-!
# Bona–Smith Data Regularization and Frequency-Truncation Difference Estimates

This module establishes the quantitative properties of the Bona–Smith initial data regularization
`QPSobolev.dataReg` ($u_\delta$) and its higher-regularity lift `QPSobolev.dataRegLift`, proves
compactness of the regularized-datum family $\{u_\delta : \delta \ge 0\} \cup \{u_0\}$ in
$H^s_{qp}$, and establishes the frequency-truncation difference estimate for $\chi_n - \chi_m$
together with a counterexample demonstrating the necessary $|\alpha|^l$ scaling factor.

## Main declarations

* `Papers.arxiv_2412_12457.QPSobolev.norm_dataRegLift_le_rpow`,
  `Papers.arxiv_2412_12457.QPSobolev.norm_dataRegLift_le_rpow_norm`:
  higher-Sobolev growth bound
  $\|u_\delta\|_{H^{s+j}_{qp}} \le 2^{j/2} \delta^j \|u_\delta\|_{H^s_{qp}}$
  for $\delta \ge 1$ and $j \ge 0$.
* `Papers.arxiv_2412_12457.QPSobolev.norm_dataReg_sub_sq`:
  tail-sum formula for $\|u_\delta - u\|_{H^s_{qp}}^2$.
* `Papers.arxiv_2412_12457.QPSobolev.tendsto_norm_dataReg_sub_zero`,
  `Papers.arxiv_2412_12457.QPSobolev.tendsto_dataReg_self`,
  `Papers.arxiv_2412_12457.QPSobolev.tendstoUniformlyOn_dataReg_of_isCompact`,
  `Papers.arxiv_2412_12457.QPSobolev.uniform_dataReg_sub_of_isCompact`:
  pointwise and compact-uniform convergence $\|u_\delta - u\|_{H^s_{qp}} \to 0$ as
  $\delta \to \infty$.
* `Papers.arxiv_2412_12457.QPSobolev.norm_toL2_dataReg_sub_le`,
  `Papers.arxiv_2412_12457.QPSobolev.isLittleO_norm_toL2_dataReg_sub`,
  `Papers.arxiv_2412_12457.QPSobolev.uniform_l2_dataReg_sub_of_isCompact`:
  deterministic and compact-uniform $L^2_{qp}$ decay
  $\|u_\delta - u\|_{L^2_{qp}} = o(\delta^{-s})$ for $s \ge 0$.
* `Papers.arxiv_2412_12457.QPSobolev.isCompact_insert_range_dataReg`:
  compactness of $\{u_\delta : \delta \ge 0\} \cup \{u_0\}$ in $H^s_{qp}$.
* `Papers.arxiv_2412_12457.QPSobolev.norm_chiTrunc_sub_le`,
  `Papers.arxiv_2412_12457.QPSobolev.norm_chiTrunc_sub_le_norm`,
  `Papers.arxiv_2412_12457.QPSobolev.norm_chiTrunc_sub_castLE_le_norm`,
  `Papers.arxiv_2412_12457.QPSobolev.norm_chiTrunc_sub_toL2_le`,
  `Papers.arxiv_2412_12457.QPSobolev.norm_chiTrunc_sub_toL2_le_norm`:
  frequency-truncation difference estimates for $\chi_n - \chi_m$ in $H^s_{qp}$ and $L^2_{qp}$ with
  the sharp factor $(|\alpha| \max(1/n, 1/m))^l$.
* `Papers.arxiv_2412_12457.QPSobolev.exists_counterexample_differenceEst_without_freqNorm`:
  refutation of the unscaled constant $1$ in the truncation difference estimate on
  $\alpha = (1, \sqrt{2})$ with $v(x) = \cos((1 + \sqrt{2}) x)$.

## Source correspondence

Formalizes Section 3.1 (`\eqref{RD1}`, `\eqref{RD2}`, `\eqref{RD3}`), the compactness observation
for $\mathcal{U} = \{(u_0)_\delta : \delta \ge 0\} \cup \{u_0\}$ in Section 3.4, and Section 3.4
`\label{DifferenceEst}` of Aitzhan–Ambrose, arXiv:2412.12457v1.

## Formalization Notes

In Section 3.4, the proof uses $|\alpha \cdot k| \le |k|$ instead of
Cauchy–Schwarz $|\alpha \cdot k| \le |\alpha| |k|$. When $|\alpha| > 1$ (for instance on the
paper's example $\alpha = (1, \sqrt{2})$ where $|\alpha| = \sqrt{3}$), the unscaled inequality
$\|(\chi_n - \chi_m) v\|_{L^2_{qp}} \le \max(1/n, 1/m)^l \|D^l_x v\|_{L^2_{qp}}$ fails; the
sharp inequality carries the factor $|\alpha|^l$ (`norm_chiTrunc_sub_le`,
`norm_chiTrunc_sub_toL2_le`), and `exists_counterexample_differenceEst_without_freqNorm` exhibits
a counterexample without $|\alpha|^l$.
-/

public section

open Filter Topology

noncomputable section

namespace Papers.arxiv_2412_12457

namespace QPSobolev

/-! ### Higher-Regularity Growth Bound (`\eqref{RD1}`) -/

section DataRegLift

variable {N : ℕ} {s j : ℝ}

/-- Higher-regularity growth bound for Bona–Smith regularized data (`\eqref{RD1}`): for $j \ge 0$
and $\delta \ge 1$,
$\|u_\delta\|_{H^{s + j}_{qp}} \le 2^{j / 2} \delta^j \|u_\delta\|_{H^s_{qp}}$. -/
theorem norm_dataRegLift_le_rpow {δ : ℝ} (hδ : 1 ≤ δ) (hj : 0 ≤ j) (u : QPSobolev N s) :
    ‖dataRegLift δ hj u‖ ≤ (2 : ℝ) ^ (j / 2) * δ ^ j * ‖dataReg δ u‖ := by
  have hδ0 : 0 ≤ δ := zero_le_one.trans hδ
  have h12 : 1 + max δ 0 ^ 2 ≤ 2 * δ ^ 2 := by
    rw [max_eq_left hδ0]
    nlinarith
  have hpow : (1 + max δ 0 ^ 2) ^ (j / 2) ≤ (2 : ℝ) ^ (j / 2) * δ ^ j := by
    have h1 : (1 + max δ 0 ^ 2) ^ (j / 2) ≤ (2 * δ ^ 2) ^ (j / 2) :=
      Real.rpow_le_rpow (by positivity) h12 (by linarith)
    have h2 : (2 * δ ^ 2) ^ (j / 2) = (2 : ℝ) ^ (j / 2) * δ ^ j := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg δ), ← Real.rpow_two, ← Real.rpow_mul hδ0]
      ring_nf
    exact h1.trans_eq h2
  have heq : dataRegLift δ hj u = dataRegLift δ hj (dataReg δ u) := by
    ext k
    simp only [dataRegLift_coeff, dataReg_coeff]
    split_ifs <;> rfl
  rw [heq]
  exact (norm_dataRegLift_le δ hj (dataReg δ u)).trans
    (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

/-- Higher-regularity growth bound for Bona–Smith regularized data in terms of $\|u\|_{H^s_{qp}}$:
for $j \ge 0$ and $\delta \ge 1$,
$\|u_\delta\|_{H^{s + j}_{qp}} \le 2^{j / 2} \delta^j \|u\|_{H^s_{qp}}$. -/
theorem norm_dataRegLift_le_rpow_norm {δ : ℝ} (hδ : 1 ≤ δ) (hj : 0 ≤ j) (u : QPSobolev N s) :
    ‖dataRegLift δ hj u‖ ≤ (2 : ℝ) ^ (j / 2) * δ ^ j * ‖u‖ := by
  have hδ0 : 0 ≤ δ := zero_le_one.trans hδ
  exact (norm_dataRegLift_le_rpow hδ hj u).trans
    (mul_le_mul_of_nonneg_left (norm_dataReg_le δ u)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hδ0 _)))

end DataRegLift

/-! ### Tail-Sum Identity and Convergence in $H^s_{qp}$ (`\eqref{RD3}`) -/

section DataRegConvergence

variable {N : ℕ} {s : ℝ}

/-- Tail-sum identity for the Bona–Smith approximation error in $H^s_{qp}$:
$\|u_\delta - u\|_{H^s_{qp}}^2 = \sum_{|k| > \delta} \langle k \rangle^{2s} |\hat{u}(k)|^2$. -/
theorem norm_dataReg_sub_sq (δ : ℝ) (u : QPSobolev N s) :
    ‖dataReg δ u - u‖ ^ 2 =
      ∑' k : Fin N → ℤ,
        if δ < latticeNorm k then jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 else 0 := by
  rw [norm_sq_eq]
  congr 1
  ext k
  simp only [sub_coeff, dataReg_coeff]
  split_ifs with h1 h2 h2
  · linarith
  · simp
  · simp
  · exact absurd (not_lt.mp h2) h1

private lemma summable_dataReg_tail (δ : ℝ) (u : QPSobolev N s) :
    Summable (fun k : Fin N → ℤ ↦
      if δ < latticeNorm k then jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 else 0) :=
  Summable.of_nonneg_of_le
    (fun k ↦ by split_ifs <;> positivity [jpBracket_rpow_pos k (2 * s)])
    (fun k ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (jpBracket_rpow_pos k (2 * s)).le (sq_nonneg _))
    u.summable_sq

/-- Monotonicity of the Bona–Smith approximation error in $\delta$: if $\delta_1 \le \delta_2$,
then $\|u_{\delta_2} - u\|_{H^s_{qp}} \le \|u_{\delta_1} - u\|_{H^s_{qp}}$. -/
lemma norm_dataReg_sub_antitone {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (u : QPSobolev N s) :
    ‖dataReg δ₂ u - u‖ ≤ ‖dataReg δ₁ u - u‖ := by
  have hsq : ‖dataReg δ₂ u - u‖ ^ 2 ≤ ‖dataReg δ₁ u - u‖ ^ 2 := by
    rw [norm_dataReg_sub_sq, norm_dataReg_sub_sq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (summable_dataReg_tail δ₂ u) (summable_dataReg_tail δ₁ u)
    split_ifs with h2 h1 h1
    · exact le_rfl
    · exact absurd (hδ.trans_lt h2) h1
    · exact mul_nonneg (jpBracket_rpow_pos k (2 * s)).le (sq_nonneg _)
    · exact le_rfl
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Pointwise convergence of Bona–Smith regularized data in $H^s_{qp}$ (`\eqref{RD3}`):
for every $u \in H^s_{qp}$, $\|u_\delta - u\|_{H^s_{qp}} \to 0$ as $\delta \to \infty$. -/
theorem tendsto_norm_dataReg_sub_zero (u : QPSobolev N s) :
    Tendsto (fun δ : ℝ ↦ ‖dataReg δ u - u‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let g : (Fin N → ℤ) → ℝ := fun k ↦ jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦
    mul_nonneg (jpBracket_rpow_pos k (2 * s)).le (sq_nonneg _)
  have hhasSum : Tendsto (fun F : Finset (Fin N → ℤ) ↦ ∑ k ∈ F, g k) atTop (𝓝 (∑' k, g k)) :=
    u.summable_sq.hasSum
  rw [Metric.tendsto_atTop] at hhasSum
  obtain ⟨F, hF⟩ := hhasSum (ε ^ 2) (sq_pos_of_pos hε)
  let M : ℝ := F.fold max 0 latticeNorm
  have hle_M : ∀ k ∈ F, latticeNorm k ≤ M := by
    intro k hk
    exact (Finset.le_fold_max (s := F) (f := latticeNorm) (b := (0 : ℝ)) (latticeNorm k)).mpr
      (Or.inr ⟨k, hk, le_rfl⟩)
  refine ⟨M, fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have htail_le : ‖dataReg δ u - u‖ ^ 2 ≤ (∑' k, g k) - ∑ k ∈ F, g k := by
    rw [norm_dataReg_sub_sq]
    have hF_sum : Summable (fun k : Fin N → ℤ ↦ if k ∈ F then g k else 0) :=
      summable_of_ne_finset_zero (s := F) fun k hk ↦ ite_eq_right hk
    have hF_eq : ∑ k ∈ F, g k = ∑' k : Fin N → ℤ, if k ∈ F then g k else 0 := by
      rw [tsum_eq_sum (s := F) (fun k hk ↦ ite_eq_right hk)]
      exact Finset.sum_congr rfl fun k hk ↦ (ite_eq_left hk).symm
    have hsum_tot :
        (∑ k ∈ F, g k) +
          (∑' k : Fin N → ℤ,
            if δ < latticeNorm k then jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2 else 0) ≤
        ∑' k, g k := by
      rw [hF_eq, ← hF_sum.tsum_add (summable_dataReg_tail δ u)]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        (hF_sum.add (summable_dataReg_tail δ u)) u.summable_sq
      by_cases hkF : k ∈ F
      · have hnot : ¬(δ < latticeNorm k) := not_lt.mpr ((hle_M k hkF).trans hδ)
        simp only [ite_eq_left hkF, ite_eq_right hnot, add_zero]
        exact le_rfl
      · simp only [ite_eq_right hkF, zero_add]
        by_cases hlt : δ < latticeNorm k
        · rw [ite_eq_left hlt]
        · rw [ite_eq_right hlt]; exact hg_nonneg k
    linarith
  have hdist := hF F le_rfl
  rw [Real.dist_eq] at hdist
  have hsum_le : ∑ k ∈ F, g k ≤ ∑' k, g k := u.summable_sq.sum_le_tsum F (fun k _ ↦ hg_nonneg k)
  have hdiff_lt : (∑' k, g k) - ∑ k ∈ F, g k < ε ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hsum_le)] at hdist
    linarith
  have hsq_lt : ‖dataReg δ u - u‖ ^ 2 < ε ^ 2 := htail_le.trans_lt hdiff_lt
  nlinarith [norm_nonneg (dataReg δ u - u)]

/-- Pointwise convergence $u_\delta \to u$ in $H^s_{qp}$ as $\delta \to \infty$. -/
theorem tendsto_dataReg_self (u : QPSobolev N s) :
    Tendsto (fun δ : ℝ ↦ dataReg δ u) atTop (𝓝 u) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_norm_dataReg_sub_zero u)

/-- Compact-uniform convergence of Bona–Smith regularized data in $H^s_{qp}$ (`\eqref{RD3}`):
for any compact subset $K \subseteq H^s_{qp}$ and $\varepsilon > 0$, there exists $M \in \mathbb{R}$
such that $\|u_\delta - u\|_{H^s_{qp}} < \varepsilon$ for all $\delta > M$ and $u \in K$. -/
theorem uniform_dataReg_sub_of_isCompact {K : Set (QPSobolev N s)} (hK : IsCompact K) :
    ∀ ε > 0, ∃ M : ℝ, ∀ δ > M, ∀ u ∈ K, ‖dataReg δ u - u‖ < ε := by
  intro ε hε
  obtain ⟨t, -, hcover⟩ := hK.elim_nhds_subcover (fun v ↦ Metric.ball v (ε / 3))
    (fun v _ ↦ Metric.ball_mem_nhds v (by linarith))
  choose M_of hM_of using fun u : QPSobolev N s ↦
    (Metric.tendsto_atTop.mp (tendsto_norm_dataReg_sub_zero u)) (ε / 3) (by linarith)
  let M : ℝ := t.fold max 0 M_of
  refine ⟨M, fun δ hδ u hu ↦ ?_⟩
  obtain ⟨v, hv_mem, huv⟩ := Set.mem_iUnion₂.mp (hcover hu)
  rw [Metric.mem_ball, dist_eq_norm] at huv
  have hMv : M_of v ≤ M :=
    (Finset.le_fold_max (s := t) (f := M_of) (b := (0 : ℝ)) (M_of v)).mpr
      (Or.inr ⟨v, hv_mem, le_rfl⟩)
  have hv_err : ‖dataReg δ v - v‖ < ε / 3 := by
    have h := hM_of v δ (hMv.trans hδ.le)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hdiff : dataReg δ u - u = (dataReg δ (u - v)) + (dataReg δ v - v) + (v - u) := by
    rw [map_sub]; abel
  calc ‖dataReg δ u - u‖
      = ‖dataReg δ (u - v) + (dataReg δ v - v) + (v - u)‖ := by rw [hdiff]
    _ ≤ ‖dataReg δ (u - v) + (dataReg δ v - v)‖ + ‖v - u‖ := norm_add_le _ _
    _ ≤ ‖dataReg δ (u - v)‖ + ‖dataReg δ v - v‖ + ‖v - u‖ := by
        linarith [norm_add_le (dataReg δ (u - v)) (dataReg δ v - v)]
    _ ≤ ‖u - v‖ + ‖dataReg δ v - v‖ + ‖u - v‖ := by
        rw [norm_sub_rev v u]
        linarith [norm_dataReg_le δ (u - v)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Uniform convergence $u_\delta \to u$ on any compact subset $K \subseteq H^s_{qp}$ as
$\delta \to \infty$ (`\eqref{RD3}`). -/
theorem tendstoUniformlyOn_dataReg_of_isCompact {K : Set (QPSobolev N s)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun δ : ℝ ↦ fun u : QPSobolev N s ↦ dataReg δ u) id atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := uniform_dataReg_sub_of_isCompact hK ε hε
  filter_upwards [eventually_gt_atTop M] with δ hδ u hu
  rw [id_eq, dist_eq_norm, norm_sub_rev]
  exact hM δ hδ u hu

end DataRegConvergence

/-! ### Deterministic and Compact-Uniform $L^2_{qp}$ Decay (`\eqref{RD2}`) -/

section DataRegL2Decay

variable {N : ℕ} {s : ℝ}

/-- Deterministic $L^2_{qp}$ bound for Bona–Smith regularized data: for $s \ge 0$, $\delta > 0$,
and $u \in H^s_{qp}$, $\|u_\delta - u\|_{L^2_{qp}} \le \delta^{-s} \|u_\delta - u\|_{H^s_{qp}}$. -/
theorem norm_toL2_dataReg_sub_le (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 < δ) (u : QPSobolev N s) :
    ‖toL2 hs (dataReg δ u - u)‖ ≤ δ ^ (-s) * ‖dataReg δ u - u‖ := by
  have hsq : ‖toL2 hs (dataReg δ u - u)‖ ^ 2 ≤ (δ ^ (-s) * ‖dataReg δ u - u‖) ^ 2 := by
    have hcoeff : ∀ k : Fin N → ℤ,
        jpBracket k ^ (2 * (0 : ℝ)) * ‖(toL2 hs (dataReg δ u - u)).coeff k‖ ^ 2 =
          if δ < latticeNorm k then ‖u.coeff k‖ ^ 2 else 0 := by
      intro k
      simp only [mul_zero, Real.rpow_zero, one_mul, toL2_coeff, sub_coeff, dataReg_coeff]
      split_ifs with h1 h2 h2
      · linarith
      · simp
      · simp
      · exact absurd (not_lt.mp h2) h1
    rw [norm_sq_eq, mul_pow, norm_dataReg_sub_sq, ← tsum_mul_left]
    have hL2_eq : (∑' k : Fin N → ℤ,
        jpBracket k ^ (2 * (0 : ℝ)) * ‖(toL2 hs (dataReg δ u - u)).coeff k‖ ^ 2) =
        ∑' k : Fin N → ℤ, if δ < latticeNorm k then ‖u.coeff k‖ ^ 2 else 0 := by
      congr 1; ext k; exact hcoeff k
    rw [hL2_eq]
    have hsum_L2 : Summable (fun k : Fin N → ℤ ↦
        if δ < latticeNorm k then ‖u.coeff k‖ ^ 2 else 0) :=
      (toL2 hs (dataReg δ u - u)).summable_sq.congr hcoeff
    refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum_L2
      ((summable_dataReg_tail δ u).mul_left ((δ ^ (-s)) ^ 2))
    split_ifs with hlt
    · have hδ_le_jp : δ ≤ jpBracket k := hlt.le.trans (latticeNorm_le_jpBracket k)
      have hrpow : δ ^ (2 * s) ≤ jpBracket k ^ (2 * s) :=
        Real.rpow_le_rpow hδ.le hδ_le_jp (by linarith)
      have hpow_neg : (δ ^ (-s)) ^ 2 * δ ^ (2 * s) = 1 := by
        rw [← Real.rpow_two, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
        have : -s * 2 + 2 * s = 0 := by ring
        rw [this, Real.rpow_zero]
      have hone : 1 ≤ (δ ^ (-s)) ^ 2 * jpBracket k ^ (2 * s) := by
        rw [← hpow_neg]
        exact mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
      calc ‖u.coeff k‖ ^ 2
          = 1 * ‖u.coeff k‖ ^ 2 := (one_mul _).symm
        _ ≤ ((δ ^ (-s)) ^ 2 * jpBracket k ^ (2 * s)) * ‖u.coeff k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hone (sq_nonneg _)
        _ = (δ ^ (-s)) ^ 2 * (jpBracket k ^ (2 * s) * ‖u.coeff k‖ ^ 2) := by ring
    · simp
  exact nonneg_le_nonneg_of_sq_le_sq
    (mul_nonneg (Real.rpow_nonneg hδ.le _) (norm_nonneg _)) (by simpa [sq] using hsq)

/-- Little-$o$ $L^2_{qp}$ decay of Bona–Smith regularized data (`\eqref{RD2}`): for $s \ge 0$ and
$u \in H^s_{qp}$, $\|u_\delta - u\|_{L^2_{qp}} = o(\delta^{-s})$ as $\delta \to \infty$. -/
theorem isLittleO_norm_toL2_dataReg_sub (hs : 0 ≤ s) (u : QPSobolev N s) :
    (fun δ : ℝ ↦ ‖toL2 hs (dataReg δ u - u)‖) =o[atTop] (fun δ : ℝ ↦ δ ^ (-s)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have ht := (Metric.tendsto_atTop.mp (tendsto_norm_dataReg_sub_zero u)) c hc
  obtain ⟨M, hM⟩ := ht
  filter_upwards [eventually_gt_atTop (max M 0)] with δ hδ
  have hδ0 : 0 < δ := (le_max_right M 0).trans_lt hδ
  have hδM : M ≤ δ := (le_max_left M 0).trans hδ.le
  have hnorm_lt : ‖dataReg δ u - u‖ < c := by
    have h := hM δ hδM
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hδ0.le _)]
  calc ‖toL2 hs (dataReg δ u - u)‖
      ≤ δ ^ (-s) * ‖dataReg δ u - u‖ := norm_toL2_dataReg_sub_le hs hδ0 u
    _ ≤ δ ^ (-s) * c := mul_le_mul_of_nonneg_left hnorm_lt.le (Real.rpow_nonneg hδ0.le _)
    _ = c * δ ^ (-s) := mul_comm _ _

/-- Compact-uniform $L^2_{qp}$ decay of Bona–Smith regularized data (`\eqref{RD2}`): for $s \ge 0$,
any compact $K \subseteq H^s_{qp}$, and $\varepsilon > 0$, there exists $M > 1$ such that
$\|u_\delta - u\|_{L^2_{qp}} \le \varepsilon \delta^{-s}$ for all $\delta > M$ and $u \in K$. -/
theorem uniform_l2_dataReg_sub_of_isCompact (hs : 0 ≤ s) {K : Set (QPSobolev N s)}
    (hK : IsCompact K) :
    ∀ ε > 0, ∃ M > (1 : ℝ), ∀ δ > M, ∀ u ∈ K,
      ‖toL2 hs (dataReg δ u - u)‖ ≤ ε * δ ^ (-s) := by
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := uniform_dataReg_sub_of_isCompact hK ε hε
  refine ⟨max M₀ 2, by linarith [le_max_right M₀ 2], fun δ hδ u hu ↦ ?_⟩
  have hδ0 : 0 < δ := by linarith [le_max_right M₀ 2]
  have hδM₀ : M₀ < δ := (le_max_left M₀ 2).trans_lt hδ
  calc ‖toL2 hs (dataReg δ u - u)‖
      ≤ δ ^ (-s) * ‖dataReg δ u - u‖ := norm_toL2_dataReg_sub_le hs hδ0 u
    _ ≤ δ ^ (-s) * ε :=
        mul_le_mul_of_nonneg_left (hM₀ δ hδM₀ u hu).le (Real.rpow_nonneg hδ0.le _)
    _ = ε * δ ^ (-s) := mul_comm _ _

end DataRegL2Decay

/-! ### Compactness of the Regularized-Datum Family -/

section DataRegFamilyCompact

variable {N : ℕ} {s : ℝ}

private lemma latticeNormSq_eq_natCast (k : Fin N → ℤ) :
    latticeNormSq k = ((∑ i : Fin N, (k i).natAbs ^ 2 : ℕ) : ℝ) := by
  rw [latticeNormSq_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma dataReg_eq_dataReg_sqrt_floor {δ : ℝ} (hδ : 0 ≤ δ) (u : QPSobolev N s) :
    dataReg δ u = dataReg (Real.sqrt (⌊δ ^ 2⌋₊ : ℝ)) u := by
  ext k
  simp only [dataReg_coeff]
  have hiff : latticeNorm k ≤ δ ↔ latticeNorm k ≤ Real.sqrt (⌊δ ^ 2⌋₊ : ℝ) := by
    have h1 : latticeNorm k ≤ δ ↔ latticeNormSq k ≤ δ ^ 2 := by
      constructor
      · intro h
        rw [← latticeNorm_sq]
        exact pow_le_pow_left₀ (latticeNorm_nonneg k) h 2
      · intro h
        rw [latticeNorm_def]
        exact Real.sqrt_le_iff.mpr ⟨hδ, h⟩
    have h2 : latticeNorm k ≤ Real.sqrt (⌊δ ^ 2⌋₊ : ℝ) ↔
        latticeNormSq k ≤ (⌊δ ^ 2⌋₊ : ℝ) := by
      rw [latticeNorm_def, Real.sqrt_le_sqrt_iff (Nat.cast_nonneg _)]
    rw [h1, h2, latticeNormSq_eq_natCast]
    exact (Nat.le_floor_iff (sq_nonneg δ)).symm.trans Nat.cast_le.symm
  by_cases h : latticeNorm k ≤ δ
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Compactness of the Bona–Smith regularized-datum family
$\{u_\delta : \delta \ge 0\} \cup \{u_0\}$ in $H^s_{qp}$: because $|k|^2 \in \mathbb{N}$ takes
only natural-number values, the family coincides with the image of the convergent sequence
$m \mapsto (u_0)_{\sqrt{m}}$ together with its limit $u_0$. -/
theorem isCompact_insert_range_dataReg (u₀ : QPSobolev N s) :
    IsCompact (insert u₀ {v : QPSobolev N s | ∃ δ : ℝ, 0 ≤ δ ∧ v = dataReg δ u₀}) := by
  have hset : {v : QPSobolev N s | ∃ δ : ℝ, 0 ≤ δ ∧ v = dataReg δ u₀} =
      Set.range (fun m : ℕ ↦ dataReg (Real.sqrt (m : ℝ)) u₀) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      exact ⟨⌊δ ^ 2⌋₊, (dataReg_eq_dataReg_sqrt_floor hδ u₀).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨Real.sqrt (m : ℝ), Real.sqrt_nonneg _, rfl⟩
  rw [hset]
  have hsqrt : Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨⌈max b 0 ^ 2⌉₊, fun m hm ↦ ?_⟩
    have h1 : max b 0 ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    calc b ≤ max b 0 := le_max_left b 0
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt h1
  exact ((tendsto_dataReg_self u₀).comp hsqrt).isCompact_insert_range

end DataRegFamilyCompact

/-! ### Frequency-Truncation Difference Estimate -/

section DifferenceEstimate

variable {N : ℕ}

private lemma one_le_freqNorm_max_inv_mul_latticeNorm (α : Fin N → ℝ) {n m : ℝ}
    (hn : 0 < n) (hm : 0 < m) {k : Fin N → ℤ} (hmin : min n m ≤ |freqDot α k|) :
    1 ≤ freqNorm α * max (1 / n) (1 / m) * latticeNorm k := by
  have hmin_pos : 0 < min n m := lt_min hn hm
  have hinv_eq : (min n m)⁻¹ = max (1 / n) (1 / m) := by
    rw [one_div, one_div]
    rcases le_total n m with hnm | hmn
    · rw [min_eq_left hnm, max_eq_left (inv_anti₀ hn hnm)]
    · rw [min_eq_right hmn, max_eq_right (inv_anti₀ hm hmn)]
  have hcs : min n m ≤ freqNorm α * latticeNorm k := hmin.trans (abs_freqDot_le α k)
  have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hmin_pos.le)
  rw [inv_mul_cancel₀ hmin_pos.ne', hinv_eq] at hmul
  linarith

/-- Frequency-truncation difference estimate in $H^s_{qp}$ (repaired form of
`\label{DifferenceEst}` with the sharp factor $|\alpha|^l$): for any $s \in \mathbb{R}$,
$l \ge 0$, $n, m > 0$, and $v \in H^{s + l}_{qp}$,
$\|(\chi_n - \chi_m) v\|_{H^s_{qp}} \le (|\alpha| \max(1/n, 1/m))^l \|D^l_x v\|_{H^s_{qp}}$. -/
theorem norm_chiTrunc_sub_le (α : Fin N → ℝ) {s l n m : ℝ} (hl : 0 ≤ l)
    (hn : 0 < n) (hm : 0 < m) (v : QPSobolev N (s + l)) :
    ‖chiTrunc α n (castLE (le_add_of_nonneg_right hl) v) -
        chiTrunc α m (castLE (le_add_of_nonneg_right hl) v)‖ ≤
      (freqNorm α * max (1 / n) (1 / m)) ^ l *
        ‖castLE (by linarith : s ≤ s + l - l) (fracDerivOp l hl v)‖ := by
  set C : ℝ := freqNorm α * max (1 / n) (1 / m)
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (freqNorm_nonneg α) (le_trans (by positivity) (le_max_left (1 / n) (1 / m)))
  have hCl_nonneg : 0 ≤ C ^ l := Real.rpow_nonneg hC_nonneg l
  have hsq : ‖chiTrunc α n (castLE (le_add_of_nonneg_right hl) v) -
        chiTrunc α m (castLE (le_add_of_nonneg_right hl) v)‖ ^ 2 ≤
      (C ^ l * ‖castLE (by linarith : s ≤ s + l - l) (fracDerivOp l hl v)‖) ^ 2 := by
    rw [norm_sq_eq, mul_pow, norm_sq_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_)
      (chiTrunc α n (castLE (le_add_of_nonneg_right hl) v) -
        chiTrunc α m (castLE (le_add_of_nonneg_right hl) v)).summable_sq
      ((castLE (by linarith : s ≤ s + l - l) (fracDerivOp l hl v)).summable_sq.mul_left
        ((C ^ l) ^ 2))
    simp only [sub_coeff, chiTrunc_coeff, castLE_coeff, fracDerivOp_coeff]
    have hfrac_norm : ‖((latticeNorm k ^ l : ℝ) : ℂ) * v.coeff k‖ ^ 2 =
        (latticeNorm k ^ l) ^ 2 * ‖v.coeff k‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (latticeNorm_nonneg k) l), mul_pow]
    rw [hfrac_norm]
    by_cases hkn : |freqDot α k| < n <;> by_cases hkm : |freqDot α k| < m
    · simp only [ite_eq_left hkn, ite_eq_left hkm, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity [jpBracket_rpow_pos k (2 * s)]
    · simp only [ite_eq_left hkn, ite_eq_right hkm, sub_zero]
      have hmin : min n m ≤ |freqDot α k| := (min_le_right n m).trans (not_lt.mp hkm)
      have hone : 1 ≤ C * latticeNorm k :=
        one_le_freqNorm_max_inv_mul_latticeNorm α hn hm hmin
      have hrpow : 1 ≤ C ^ l * latticeNorm k ^ l := by
        rw [← Real.mul_rpow hC_nonneg (latticeNorm_nonneg k)]
        exact Real.one_le_rpow hone hl
      have hpow2 : 1 ≤ (C ^ l) ^ 2 * (latticeNorm k ^ l) ^ 2 := by
        rw [← mul_pow]
        nlinarith
      calc jpBracket k ^ (2 * s) * ‖v.coeff k‖ ^ 2
          = 1 * (jpBracket k ^ (2 * s) * ‖v.coeff k‖ ^ 2) := (one_mul _).symm
        _ ≤ ((C ^ l) ^ 2 * (latticeNorm k ^ l) ^ 2) *
              (jpBracket k ^ (2 * s) * ‖v.coeff k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hpow2
              (mul_nonneg (jpBracket_rpow_pos k (2 * s)).le (sq_nonneg _))
        _ = (C ^ l) ^ 2 *
              (jpBracket k ^ (2 * s) * ((latticeNorm k ^ l) ^ 2 * ‖v.coeff k‖ ^ 2)) := by
            ring
    · simp only [ite_eq_right hkn, ite_eq_left hkm, zero_sub, norm_neg]
      have hmin : min n m ≤ |freqDot α k| := (min_le_left n m).trans (not_lt.mp hkn)
      have hone : 1 ≤ C * latticeNorm k :=
        one_le_freqNorm_max_inv_mul_latticeNorm α hn hm hmin
      have hrpow : 1 ≤ C ^ l * latticeNorm k ^ l := by
        rw [← Real.mul_rpow hC_nonneg (latticeNorm_nonneg k)]
        exact Real.one_le_rpow hone hl
      have hpow2 : 1 ≤ (C ^ l) ^ 2 * (latticeNorm k ^ l) ^ 2 := by
        rw [← mul_pow]
        nlinarith
      calc jpBracket k ^ (2 * s) * ‖v.coeff k‖ ^ 2
          = 1 * (jpBracket k ^ (2 * s) * ‖v.coeff k‖ ^ 2) := (one_mul _).symm
        _ ≤ ((C ^ l) ^ 2 * (latticeNorm k ^ l) ^ 2) *
              (jpBracket k ^ (2 * s) * ‖v.coeff k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hpow2
              (mul_nonneg (jpBracket_rpow_pos k (2 * s)).le (sq_nonneg _))
        _ = (C ^ l) ^ 2 *
              (jpBracket k ^ (2 * s) * ((latticeNorm k ^ l) ^ 2 * ‖v.coeff k‖ ^ 2)) := by
            ring
    · simp only [ite_eq_right hkn, ite_eq_right hkm, sub_self, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity [jpBracket_rpow_pos k (2 * s)]
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hCl_nonneg (norm_nonneg _))
    (by simpa [sq] using hsq)

/-- Frequency-truncation difference estimate in $H^s_{qp}$ bounded by the $H^{s + l}_{qp}$ norm:
$\|(\chi_n - \chi_m) v\|_{H^s_{qp}} \le (|\alpha| \max(1/n, 1/m))^l \|v\|_{H^{s + l}_{qp}}$. -/
theorem norm_chiTrunc_sub_le_norm (α : Fin N → ℝ) {s l n m : ℝ} (hl : 0 ≤ l)
    (hn : 0 < n) (hm : 0 < m) (v : QPSobolev N (s + l)) :
    ‖chiTrunc α n (castLE (le_add_of_nonneg_right hl) v) -
        chiTrunc α m (castLE (le_add_of_nonneg_right hl) v)‖ ≤
      (freqNorm α * max (1 / n) (1 / m)) ^ l * ‖v‖ := by
  have hC_nonneg : 0 ≤ freqNorm α * max (1 / n) (1 / m) :=
    mul_nonneg (freqNorm_nonneg α) (le_trans (by positivity) (le_max_left (1 / n) (1 / m)))
  have hle : ‖castLE (by linarith : s ≤ s + l - l) (fracDerivOp l hl v)‖ ≤ ‖v‖ :=
    (norm_castLE_le _ _).trans (norm_fracDerivOp_le l hl v)
  exact (norm_chiTrunc_sub_le α hl hn hm v).trans
    (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hC_nonneg l))

/-- Frequency-truncation difference estimate for an arbitrary Sobolev embedding
$H^{s_2}_{qp} \hookrightarrow H^{s_1}_{qp}$ ($s_1 \le s_2$):
$\|(\chi_n - \chi_m) v\|_{H^{s_1}_{qp}} \le
(|\alpha| \max(1/n, 1/m))^{s_2 - s_1} \|v\|_{H^{s_2}_{qp}}$. -/
theorem norm_chiTrunc_sub_castLE_le_norm (α : Fin N → ℝ) {s₁ s₂ n m : ℝ} (h : s₁ ≤ s₂)
    (hn : 0 < n) (hm : 0 < m) (v : QPSobolev N s₂) :
    ‖chiTrunc α n (castLE h v) - chiTrunc α m (castLE h v)‖ ≤
      (freqNorm α * max (1 / n) (1 / m)) ^ (s₂ - s₁) * ‖v‖ := by
  have hl : 0 ≤ s₂ - s₁ := sub_nonneg.mpr h
  let v' : QPSobolev N (s₁ + (s₂ - s₁)) := castLE (by linarith : s₁ + (s₂ - s₁) ≤ s₂) v
  have h1 : castLE h v = castLE (le_add_of_nonneg_right hl) v' := by
    ext k; simp [v']
  have hnorm : ‖v'‖ ≤ ‖v‖ := norm_castLE_le _ v
  have hC_nonneg : 0 ≤ freqNorm α * max (1 / n) (1 / m) :=
    mul_nonneg (freqNorm_nonneg α) (le_trans (by positivity) (le_max_left (1 / n) (1 / m)))
  rw [h1]
  exact (norm_chiTrunc_sub_le_norm α hl hn hm v').trans
    (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hC_nonneg _))

/-- Frequency-truncation difference estimate in $L^2_{qp}$ (repaired form of
`\label{DifferenceEst}`): for $l \ge 0$, $n, m > 0$, and $v \in H^l_{qp}$,
$\|(\chi_n - \chi_m) v\|_{L^2_{qp}} \le (|\alpha| \max(1/n, 1/m))^l \|D^l_x v\|_{L^2_{qp}}$. -/
theorem norm_chiTrunc_sub_toL2_le (α : Fin N → ℝ) {l n m : ℝ} (hl : 0 ≤ l)
    (hn : 0 < n) (hm : 0 < m) (v : QPSobolev N l) :
    ‖chiTrunc α n (toL2 hl v) - chiTrunc α m (toL2 hl v)‖ ≤
      (freqNorm α * max (1 / n) (1 / m)) ^ l * ‖fracDerivL2 hl v‖ := by
  let v' : QPSobolev N (0 + l) := castLE (by linarith : 0 + l ≤ l) v
  have h1 : toL2 hl v = castLE (le_add_of_nonneg_right hl) v' := by
    ext k; simp [v']
  have h2 : fracDerivL2 hl v =
      castLE (by linarith : (0 : ℝ) ≤ 0 + l - l) (fracDerivOp l hl v') := by
    ext k; simp [v']
  rw [h1, h2]
  exact norm_chiTrunc_sub_le α hl hn hm v'

/-- Frequency-truncation difference estimate in $L^2_{qp}$ bounded by $\|v\|_{H^l_{qp}}$:
$\|(\chi_n - \chi_m) v\|_{L^2_{qp}} \le (|\alpha| \max(1/n, 1/m))^l \|v\|_{H^l_{qp}}$. -/
theorem norm_chiTrunc_sub_toL2_le_norm (α : Fin N → ℝ) {l n m : ℝ} (hl : 0 ≤ l)
    (hn : 0 < n) (hm : 0 < m) (v : QPSobolev N l) :
    ‖chiTrunc α n (toL2 hl v) - chiTrunc α m (toL2 hl v)‖ ≤
      (freqNorm α * max (1 / n) (1 / m)) ^ l * ‖v‖ := by
  have hC_nonneg : 0 ≤ freqNorm α * max (1 / n) (1 / m) :=
    mul_nonneg (freqNorm_nonneg α) (le_trans (by positivity) (le_max_left (1 / n) (1 / m)))
  exact (norm_chiTrunc_sub_toL2_le α hl hn hm v).trans
    (mul_le_mul_of_nonneg_left (norm_fracDerivL2_le hl v) (Real.rpow_nonneg hC_nonneg l))

/-- When $|\alpha| \le 1$, the unscaled truncation difference estimate holds with constant $1$:
$\|(\chi_n - \chi_m) v\|_{L^2_{qp}} \le \max(1/n, 1/m)^l \|D^l_x v\|_{L^2_{qp}}$. -/
theorem norm_chiTrunc_sub_toL2_le_of_freqNorm_le_one {α : Fin N → ℝ} (hα : freqNorm α ≤ 1)
    {l n m : ℝ} (hl : 0 ≤ l) (hn : 0 < n) (hm : 0 < m) (v : QPSobolev N l) :
    ‖chiTrunc α n (toL2 hl v) - chiTrunc α m (toL2 hl v)‖ ≤
      max (1 / n) (1 / m) ^ l * ‖fracDerivL2 hl v‖ := by
  have hmax_nonneg : 0 ≤ max (1 / n) (1 / m) :=
    le_trans (by positivity) (le_max_left (1 / n) (1 / m))
  have hmul : freqNorm α * max (1 / n) (1 / m) ≤ max (1 / n) (1 / m) := by
    calc freqNorm α * max (1 / n) (1 / m) ≤ 1 * max (1 / n) (1 / m) :=
          mul_le_mul_of_nonneg_right hα hmax_nonneg
      _ = max (1 / n) (1 / m) := one_mul _
  have hrpow : (freqNorm α * max (1 / n) (1 / m)) ^ l ≤ max (1 / n) (1 / m) ^ l :=
    Real.rpow_le_rpow (mul_nonneg (freqNorm_nonneg α) hmax_nonneg) hmul hl
  exact (norm_chiTrunc_sub_toL2_le α hl hn hm v).trans
    (mul_le_mul_of_nonneg_right hrpow (norm_nonneg _))

end DifferenceEstimate

/-! ### Counterexample to the Unscaled Constant in `\label{DifferenceEst}` -/

section DifferenceEstimateCounterexample

private def diagPairSupp : Finset (Fin 2 → ℤ) := {![1, 1], ![-1, -1]}

private lemma mem_diagPairSupp_iff (k : Fin 2 → ℤ) :
    k ∈ diagPairSupp ↔ (k 0 = 1 ∧ k 1 = 1) ∨ (k 0 = -1 ∧ k 1 = -1) := by
  simp only [diagPairSupp, Finset.mem_insert, Finset.mem_singleton]
  have hfin : ∀ a b : ℤ, k = ![a, b] ↔ (k 0 = a ∧ k 1 = b) := by
    intro a b
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simpa using ‹_›
  rw [hfin 1 1, hfin (-1) (-1)]

private lemma diagPairCoeff_herm (k : Fin 2 → ℤ) :
    (if (-k 0 = 1 ∧ -k 1 = 1) ∨ (-k 0 = -1 ∧ -k 1 = -1) then (1 / 2 : ℂ) else 0) =
      star (if (k 0 = 1 ∧ k 1 = 1) ∨ (k 0 = -1 ∧ k 1 = -1) then (1 / 2 : ℂ) else 0) := by
  by_cases hk : (k 0 = 1 ∧ k 1 = 1) ∨ (k 0 = -1 ∧ k 1 = -1)
  · have hneg : (-k 0 = 1 ∧ -k 1 = 1) ∨ (-k 0 = -1 ∧ -k 1 = -1) := by omega
    rw [ite_eq_left hneg, ite_eq_left hk]; simp
  · have hneg : ¬((-k 0 = 1 ∧ -k 1 = 1) ∨ (-k 0 = -1 ∧ -k 1 = -1)) := by omega
    rw [ite_eq_right hneg, ite_eq_right hk]; simp

/-- Two-mode quasiperiodic witness $\cos((1 + \sqrt{2}) x) \in H^2_{qp}$ with Fourier modes at
$(1, 1)$ and $(-1, -1)$. -/
private def cosOnePlusSqrtTwo : QPSobolev 2 2 :=
  ofFinset diagPairSupp
    (fun k ↦ if (k 0 = 1 ∧ k 1 = 1) ∨ (k 0 = -1 ∧ k 1 = -1) then (1 / 2 : ℂ) else 0)
    (fun k hk ↦ by rw [mem_diagPairSupp_iff] at hk; exact ite_eq_right hk)
    diagPairCoeff_herm

private lemma cosOnePlusSqrtTwo_coeff (k : Fin 2 → ℤ) :
    cosOnePlusSqrtTwo.coeff k =
      if (k 0 = 1 ∧ k 1 = 1) ∨ (k 0 = -1 ∧ k 1 = -1) then (1 / 2 : ℂ) else 0 := by
  simp [cosOnePlusSqrtTwo]

private lemma freqDot_sqrtTwo_one_one :
    freqDot sqrtTwoFreq ![1, 1] = 1 + Real.sqrt 2 := by
  rw [freqDot_def, sqrtTwoFreq_def, Fin.sum_univ_two]
  simp

private lemma freqDot_sqrtTwo_neg_one_one :
    freqDot sqrtTwoFreq ![-1, -1] = -(1 + Real.sqrt 2) := by
  rw [freqDot_def, sqrtTwoFreq_def, Fin.sum_univ_two]
  simp
  ring

private lemma latticeNorm_one_one : latticeNorm (![1, 1] : Fin 2 → ℤ) = Real.sqrt 2 := by
  rw [latticeNorm_def, latticeNormSq_def, Fin.sum_univ_two]
  norm_num

private lemma latticeNorm_neg_one_one : latticeNorm (![-1, -1] : Fin 2 → ℤ) = Real.sqrt 2 := by
  rw [latticeNorm_def, latticeNormSq_def, Fin.sum_univ_two]
  norm_num

private lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  constructor
  · have h : (1 : ℝ) < 2 := by norm_num
    simpa using Real.sqrt_lt_sqrt (by norm_num) h
  · have h : (2 : ℝ) < 2 ^ 2 := by norm_num
    have hlt := Real.sqrt_lt_sqrt (by norm_num) h
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hlt

/-- Refutation of the unscaled constant $1$ in the Section 3.4 truncation difference estimate:
for the non-resonant frequency vector $\alpha = (1, \sqrt{2})$,
$n = 2$, $m = 3$, $l = 2$, and $v(x) = \cos((1 + \sqrt{2}) x) \in H^2_{qp}$,
$\|(\chi_2 - \chi_3) v\|_{L^2_{qp}} = 1 / \sqrt{2} > \sqrt{2} / 4 =
\max(1/2, 1/3)^2 \|D^2_x v\|_{L^2_{qp}}$. -/
theorem exists_counterexample_differenceEst_without_freqNorm :
    ∃ (v : QPSobolev 2 2),
      IsNonresonant sqrtTwoFreq ∧
      max (1 / (2 : ℝ)) (1 / (3 : ℝ)) ^ (2 : ℝ) *
        ‖fracDerivL2 (by norm_num : (0 : ℝ) ≤ 2) v‖ <
      ‖chiTrunc sqrtTwoFreq 2 (toL2 (by norm_num : (0 : ℝ) ≤ 2) v) -
        chiTrunc sqrtTwoFreq 3 (toL2 (by norm_num : (0 : ℝ) ≤ 2) v)‖ := by
  refine ⟨cosOnePlusSqrtTwo, isNonresonant_sqrtTwoFreq, ?_⟩
  have h2lt : (2 : ℝ) < 1 + Real.sqrt 2 := by linarith [sqrt_two_bounds.1]
  have hlt3 : 1 + Real.sqrt 2 < (3 : ℝ) := by linarith [sqrt_two_bounds.2]
  have hne : (![1, 1] : Fin 2 → ℤ) ≠ ![-1, -1] := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  let hs2 : (0 : ℝ) ≤ 2 := by norm_num
  let w := chiTrunc sqrtTwoFreq 2 (toL2 hs2 cosOnePlusSqrtTwo) -
    chiTrunc sqrtTwoFreq 3 (toL2 hs2 cosOnePlusSqrtTwo)
  have hdiff_sq : ‖w‖ ^ 2 = 1 / 2 := by
    rw [norm_sq_eq]
    have htsum : (∑' k : Fin 2 → ℤ, jpBracket k ^ (2 * (0 : ℝ)) * ‖w.coeff k‖ ^ 2) =
        ∑ k ∈ diagPairSupp, ‖w.coeff k‖ ^ 2 := by
      have hsimp : ∀ k : Fin 2 → ℤ,
          jpBracket k ^ (2 * (0 : ℝ)) * ‖w.coeff k‖ ^ 2 = ‖w.coeff k‖ ^ 2 := by
        intro k; simp
      simp_rw [hsimp]
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [mem_diagPairSupp_iff] at hk
      simp only [w, sub_coeff, chiTrunc_coeff, toL2_coeff, cosOnePlusSqrtTwo_coeff,
        ite_eq_right hk]
      split_ifs <;> simp
    rw [htsum]
    dsimp only [diagPairSupp]
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    have h11 : ¬(|freqDot sqrtTwoFreq ![1, 1]| < 2) ∧ |freqDot sqrtTwoFreq ![1, 1]| < 3 := by
      rw [freqDot_sqrtTwo_one_one, abs_of_pos (by linarith)]
      exact ⟨not_lt.mpr h2lt.le, hlt3⟩
    have hm11 : ¬(|freqDot sqrtTwoFreq ![-1, -1]| < 2) ∧ |freqDot sqrtTwoFreq ![-1, -1]| < 3 := by
      rw [freqDot_sqrtTwo_neg_one_one, abs_neg, abs_of_pos (by linarith)]
      exact ⟨not_lt.mpr h2lt.le, hlt3⟩
    simp only [w, sub_coeff, chiTrunc_coeff, toL2_coeff, cosOnePlusSqrtTwo_coeff,
      ite_eq_right h11.1, ite_eq_left h11.2, ite_eq_right hm11.1, ite_eq_left hm11.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, true_and, true_or, or_true, ite_true,
      zero_sub, norm_neg]
    have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hnorm]; norm_num
  have hfrac_sq : ‖fracDerivL2 hs2 cosOnePlusSqrtTwo‖ ^ 2 = 2 := by
    rw [norm_sq_eq]
    have htsum : (∑' k : Fin 2 → ℤ,
          jpBracket k ^ (2 * (0 : ℝ)) * ‖(fracDerivL2 hs2 cosOnePlusSqrtTwo).coeff k‖ ^ 2) =
        ∑ k ∈ diagPairSupp, ‖(fracDerivL2 hs2 cosOnePlusSqrtTwo).coeff k‖ ^ 2 := by
      have hsimp : ∀ k : Fin 2 → ℤ,
          jpBracket k ^ (2 * (0 : ℝ)) * ‖(fracDerivL2 hs2 cosOnePlusSqrtTwo).coeff k‖ ^ 2 =
            ‖(fracDerivL2 hs2 cosOnePlusSqrtTwo).coeff k‖ ^ 2 := by
        intro k; simp
      simp_rw [hsimp]
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [mem_diagPairSupp_iff] at hk
      simp only [fracDerivL2_coeff, cosOnePlusSqrtTwo_coeff, ite_eq_right hk, mul_zero, norm_zero]
      norm_num
    rw [htsum]
    dsimp only [diagPairSupp]
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    simp only [fracDerivL2_coeff, cosOnePlusSqrtTwo_coeff, latticeNorm_one_one,
      latticeNorm_neg_one_one, Matrix.cons_val_zero, Matrix.cons_val_one, true_and, true_or,
      or_true, ite_true, Real.rpow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hnorm : ‖((2 : ℝ) : ℂ) * (1 / 2 : ℂ)‖ = 1 := by norm_num
    rw [hnorm]; norm_num
  have hmax : max (1 / (2 : ℝ)) (1 / (3 : ℝ)) ^ (2 : ℝ) = 1 / 4 := by
    rw [max_eq_left (by norm_num : (1 / (3 : ℝ)) ≤ 1 / 2), Real.rpow_two]
    norm_num
  rw [hmax]
  have hrhs_sq : ((1 / 4 : ℝ) * ‖fracDerivL2 hs2 cosOnePlusSqrtTwo‖) ^ 2 < ‖w‖ ^ 2 := by
    rw [mul_pow, hfrac_sq, hdiff_sq]
    norm_num
  nlinarith [norm_nonneg (fracDerivL2 hs2 cosOnePlusSqrtTwo), norm_nonneg w]

end DifferenceEstimateCounterexample

end QPSobolev

end Papers.arxiv_2412_12457

end
