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

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.ProbabilityTools

/-!
# Algorithm 1 (SVOGS): Definitions, Variance Reduction, Lyapunov Non-Negativity, and One-Step Drift

Core definitions and deterministic/conditional one-step inequalities for Algorithm 1 (Stochastic
Variance-Reduced Optimistic Gradient Sliding, SVOGS):

1. **Difference operators and variance-reduced optimistic gradient estimator**:
   $G_i = F_i - F_0$, $G = F - F_0$, $\delta^k$ (Line 6 of Algorithm 1), exact unbiasedness
   $\mathbb{E}_k[\delta^k] = G(z^k) + \alpha(G(z^k) - G(z^{k-1}))$, and the mini-batch variance
   bound $\mathbb{E}_k[\|\delta^k - \mathbb{E}_k[\delta^k]\|^2] \le \frac{2\delta^2}{b}\|z^k -
   w^{k-1}\|^2 + \frac{2\delta^2\alpha^2}{b}\|z^k - z^{k-1}\|^2$ (Lemma `\label{lem:lem1prooflem1}`
   Part 1).
2. **Lyapunov potentials and Appendix B non-negativity**: both the paper's stated Lyapunov
   function $\Phi^k$ and the Algorithm-1-aligned potential
   $\widetilde{\Phi}^k$ satisfy $\frac{1}{2\eta}\|z^k - z^*\|^2 \le \Phi^k, \widetilde{\Phi}^k$
   under $\eta \le 1/(32\delta)$ and $\gamma \le 1/8$.
3. **Deterministic one-step building blocks**: Young's inequality, three-point subproblem
   optimality (`\label{eq:21-main}`–`\label{eq:28-main}`), SCSC and CC drift bounds
   (Lemma `\label{lem:lem1prooflem1}` Part 2), and quadratic norm-splitting inequalities
   (Lemma `\label{lem:lem1prooflem2}`).
4. **Finite-horizon SVOGS process**: `SVOGSState`, `SVOGSOutcome`, `svogsOutcomeProb`, `svogsExp`,
   `svogsTraj`, total probability mass `1`, and the tower property `svogsExp_succ`.

## Main declarations

- `Papers.arxiv_2405_16126.diffOp`, `Papers.arxiv_2405_16126.avgDiffOp`,
  `Papers.arxiv_2405_16126.svogsDelta`, `Papers.arxiv_2405_16126.svogsDeltaMean`.
- `Papers.arxiv_2405_16126.uniformBatchExp_svogsDelta`,
  `Papers.arxiv_2405_16126.uniformBatchExp_svogsDelta_var_le`.
- `Papers.arxiv_2405_16126.lyapunovOriginal`, `Papers.arxiv_2405_16126.lyapunovAligned`,
  `Papers.arxiv_2405_16126.half_inv_eta_norm_sq_le_lyapunovOriginal`,
  `Papers.arxiv_2405_16126.lyapunovOriginal_nonneg`,
  `Papers.arxiv_2405_16126.half_inv_eta_norm_sq_le_lyapunovAligned`,
  `Papers.arxiv_2405_16126.lyapunovAligned_nonneg`.
- `Papers.arxiv_2405_16126.neg_two_inner_le_young`,
  `Papers.arxiv_2405_16126.svogs_stochastic_drift_cross_le`,
  `Papers.arxiv_2405_16126.svogs_drift_bound_scsc_exact`,
  `Papers.arxiv_2405_16126.svogs_drift_bound_scsc`,
  `Papers.arxiv_2405_16126.svogs_drift_bound_cc`,
  `Papers.arxiv_2405_16126.svogs_quad_split_scsc`,
  `Papers.arxiv_2405_16126.svogs_three_point_step`.
- `Papers.arxiv_2405_16126.SVOGSState`, `Papers.arxiv_2405_16126.SVOGSOutcome`,
  `Papers.arxiv_2405_16126.svogsOutcomeProb`, `Papers.arxiv_2405_16126.svogsExp`,
  `Papers.arxiv_2405_16126.svogsTraj`, `Papers.arxiv_2405_16126.svogsExp_succ`,
  `Papers.arxiv_2405_16126.svogsExp_const_one`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 3 (`\label{alg:SVOGS}`, lines 319–344).
- Section 4 (`\label{eq:Lyapunov}`, lines 444–450).
- Appendix B (`\label{appx:nonneg-Lya}`, lines 779–795).
- Appendix C.1 (`\label{lem:lem1prooflem1}`,
  `\label{eq:21-main}`–`\label{eq:28-main}`, lines 814–955).

## Formalization notes

None in this module; see `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`) for
Lyapunov/snapshot alignment notes.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Difference Operators and Optimistic Variance-Reduced Estimator -/

section EstimatorDefs

/-- Difference operator $G_i(z) := F_i(z) - F_0(z)$ relative to server node $0$ (representing node
$1$ in 1-indexed notation). -/
def diffOp {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {n : ℕ} (hn : 0 < n) (F : Fin n → SaddleSpace X Y → SaddleSpace X Y)
    (i : Fin n) (z : SaddleSpace X Y) : SaddleSpace X Y :=
  F i z - F ⟨0, hn⟩ z

/-- Definitional unfolding of `diffOp`. -/
theorem diffOp_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {n : ℕ} (hn : 0 < n) (F : Fin n → SaddleSpace X Y → SaddleSpace X Y)
    (i : Fin n) (z : SaddleSpace X Y) :
    diffOp hn F i z = F i z - F ⟨0, hn⟩ z := rfl

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Average difference operator $G(z) := F(z) - F_0(z)$. -/
noncomputable def avgDiffOp {n : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y)
    (z : SaddleSpace X Y) : SaddleSpace X Y :=
  avgOp F z - F ⟨0, hn⟩ z

/-- Definitional unfolding of `avgDiffOp`. -/
theorem avgDiffOp_def {n : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y)
    (z : SaddleSpace X Y) :
    avgDiffOp hn F z = avgOp F z - F ⟨0, hn⟩ z := rfl

/-- `avgDiffOp` is the finite average of `diffOp` over all $n$ nodes. -/
theorem avgDiffOp_eq_avg_diffOp {n : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (z : SaddleSpace X Y) :
    avgDiffOp hn F z = ((n : ℝ)⁻¹) • ∑ i : Fin n, diffOp hn F i z := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [avgDiffOp_def, avgOp_def]
  simp only [diffOp_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hnR.ne', one_smul]

/-- The SVOGS stochastic variance-reduced optimistic gradient estimator $\delta^k$ (Line 6 of
Algorithm 1). -/
noncomputable def svogsDelta {n b : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (α : ℝ)
    (zCurr zPrev wPrev : SaddleSpace X Y) (S : Fin b → Fin n) : SaddleSpace X Y :=
  avgDiffOp hn F wPrev +
    batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j wPrev) S +
    α • batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j zPrev) S

/-- Definitional unfolding of `svogsDelta`. -/
theorem svogsDelta_def {n b : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (α : ℝ)
    (zCurr zPrev wPrev : SaddleSpace X Y) (S : Fin b → Fin n) :
    svogsDelta hn F α zCurr zPrev wPrev S =
      avgDiffOp hn F wPrev +
        batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j wPrev) S +
        α • batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j zPrev) S := rfl

/-- The conditional expectation $\mathbb{E}_k[\delta^k] = G(z^k) + \alpha(G(z^k) - G(z^{k-1}))$. -/
noncomputable def svogsDeltaMean {n : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (α : ℝ)
    (zCurr zPrev : SaddleSpace X Y) : SaddleSpace X Y :=
  avgDiffOp hn F zCurr + α • (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev)

/-- Definitional unfolding of `svogsDeltaMean`. -/
theorem svogsDeltaMean_def {n : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (α : ℝ)
    (zCurr zPrev : SaddleSpace X Y) :
    svogsDeltaMean hn F α zCurr zPrev =
      avgDiffOp hn F zCurr + α • (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) := rfl

/-- Exact decomposition of the centered stochastic error $\delta^k - \mathbb{E}_k[\delta^k]$ into
variance-reduction error plus momentum error (canceling the server term $F_0$). -/
theorem svogsDelta_sub_mean {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (α : ℝ)
    (zCurr zPrev wPrev : SaddleSpace X Y) (S : Fin b → Fin n) :
    svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev =
      (batchAvg (fun j ↦ F j zCurr - F j wPrev) S - (avgOp F zCurr - avgOp F wPrev)) +
      α • (batchAvg (fun j ↦ F j zCurr - F j zPrev) S - (avgOp F zCurr - avgOp F zPrev)) := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hcancel : ∀ a c : SaddleSpace X Y,
      batchAvg (fun j ↦ diffOp hn F j a - diffOp hn F j c) S -
        (avgDiffOp hn F a - avgDiffOp hn F c) =
      batchAvg (fun j ↦ F j a - F j c) S - (avgOp F a - avgOp F c) := by
    intro a c
    have hpt : ∀ j : Fin n,
        diffOp hn F j a - diffOp hn F j c = (F j a - F j c) - (F ⟨0, hn⟩ a - F ⟨0, hn⟩ c) := by
      intro j; simp only [diffOp_def]; abel
    rw [batchAvg_def, batchAvg_def]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hbR.ne', one_smul]
    simp only [avgDiffOp_def]
    abel
  rw [svogsDelta_def, svogsDeltaMean_def]
  have hrearr :
      (avgDiffOp hn F wPrev +
          batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j wPrev) S +
          α • batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j zPrev) S) -
        (avgDiffOp hn F zCurr + α • (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev)) =
      (batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j wPrev) S -
          (avgDiffOp hn F zCurr - avgDiffOp hn F wPrev)) +
        α • (batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j zPrev) S -
          (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev)) := by
    module
  rw [hrearr, hcancel zCurr wPrev, hcancel zCurr zPrev]

/-- Unbiasedness of `svogsDelta` under independent uniform mini-batch sampling:
$\mathbb{E}_S[\delta^k] = \mathbb{E}_k[\delta^k]$. -/
theorem uniformBatchExp_svogsDelta {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (α : ℝ)
    (zCurr zPrev wPrev : SaddleSpace X Y) :
    uniformBatchExp (b := b) (svogsDelta (b := b) hn F α zCurr zPrev wPrev) =
      svogsDeltaMean hn F α zCurr zPrev := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnb : ((n : ℝ) ^ b) ≠ 0 := pow_ne_zero b hnR.ne'
  rw [uniformBatchExp_def]
  simp only [svogsDelta_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_add]
  have h0 : (((n : ℝ) ^ b)⁻¹) • ((n ^ b) • avgDiffOp hn F wPrev) = avgDiffOp hn F wPrev := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul, inv_mul_cancel₀ hnb, one_smul]
  have h1 : (((n : ℝ) ^ b)⁻¹) • ∑ S : Fin b → Fin n,
      batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j wPrev) S =
      avgDiffOp hn F zCurr - avgDiffOp hn F wPrev := by
    have h := uniformBatchExp_batchAvg (b := b) hn hb
      (fun j ↦ diffOp hn F j zCurr - diffOp hn F j wPrev)
    rw [uniformBatchExp_def] at h
    rw [h, Finset.sum_sub_distrib, smul_sub, ← avgDiffOp_eq_avg_diffOp, ← avgDiffOp_eq_avg_diffOp]
  have h2 : (((n : ℝ) ^ b)⁻¹) • ∑ S : Fin b → Fin n,
      α • batchAvg (fun j ↦ diffOp hn F j zCurr - diffOp hn F j zPrev) S =
      α • (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) := by
    rw [← Finset.smul_sum, smul_comm]
    congr 1
    have h := uniformBatchExp_batchAvg (b := b) hn hb
      (fun j ↦ diffOp hn F j zCurr - diffOp hn F j zPrev)
    rw [uniformBatchExp_def] at h
    rw [h, Finset.sum_sub_distrib, smul_sub, ← avgDiffOp_eq_avg_diffOp, ← avgDiffOp_eq_avg_diffOp]
  rw [h0, h1, h2, svogsDeltaMean_def]
  abel

/-- Variance bound for `svogsDelta` under mean-squared $\delta$-second-order similarity
(first step of Lemma `\label{lem:lem1prooflem1}`):
$$\mathbb{E}_S\bigl[\|\delta^k - \mathbb{E}_k[\delta^k]\|^2\bigr]
  \le \frac{2\delta^2}{b}\|z^k - w^{k-1}\|^2 + \frac{2\delta^2\alpha^2}{b}\|z^k - z^{k-1}\|^2.$$ -/
theorem uniformBatchExp_svogsDelta_var_le {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {δ : ℝ}
    (hsim : IsMeanSquaredSimilar F δ) (α : ℝ)
    (zCurr zPrev wPrev : SaddleSpace X Y) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
        ‖svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev‖ ^ 2) ≤
      (2 * δ ^ 2 / (b : ℝ)) * ‖zCurr - wPrev‖ ^ 2 +
      (2 * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hnb_nn : (0 : ℝ) ≤ ((n : ℝ) ^ b)⁻¹ := by positivity
  have htri : ∀ S : Fin b → Fin n,
      ‖svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev‖ ^ 2 ≤
        2 * ‖batchAvg (fun j ↦ F j zCurr - F j wPrev) S -
              (avgOp F zCurr - avgOp F wPrev)‖ ^ 2 +
        2 * α ^ 2 * ‖batchAvg (fun j ↦ F j zCurr - F j zPrev) S -
              (avgOp F zCurr - avgOp F zPrev)‖ ^ 2 := by
    intro S
    rw [svogsDelta_sub_mean hn hb F α zCurr zPrev wPrev S]
    set a := batchAvg (fun j ↦ F j zCurr - F j wPrev) S - (avgOp F zCurr - avgOp F wPrev)
    set c := batchAvg (fun j ↦ F j zCurr - F j zPrev) S - (avgOp F zCurr - avgOp F zPrev)
    have h1 : ‖a + α • c‖ ≤ ‖a‖ + |α| * ‖c‖ := by
      calc ‖a + α • c‖ ≤ ‖a‖ + ‖α • c‖ := norm_add_le _ _
        _ = ‖a‖ + |α| * ‖c‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : (‖a‖ + |α| * ‖c‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * (|α| * ‖c‖) ^ 2 := by
      nlinarith [sq_nonneg (‖a‖ - |α| * ‖c‖)]
    have h3 : (|α| * ‖c‖) ^ 2 = α ^ 2 * ‖c‖ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [norm_nonneg (a + α • c), h1, h2, h3]
  have hmean_eq : ∀ u w : SaddleSpace X Y,
      avgOp F u - avgOp F w = ((n : ℝ)⁻¹) • ∑ i : Fin n, (F i u - F i w) := by
    intro u w
    rw [avgOp_def, avgOp_def, ← smul_sub, ← Finset.sum_sub_distrib]
  have hvar1 : uniformBatchExp (fun S : Fin b → Fin n ↦
      ‖batchAvg (fun j ↦ F j zCurr - F j wPrev) S - (avgOp F zCurr - avgOp F wPrev)‖ ^ 2) ≤
      (b : ℝ)⁻¹ * (δ ^ 2 * ‖zCurr - wPrev‖ ^ 2) := by
    rw [hmean_eq zCurr wPrev]
    refine uniformBatchExp_norm_sub_le_of_meanSquared hn hb (fun j ↦ F j zCurr - F j wPrev) ?_
    have hs := hsim zCurr wPrev
    have hpt : ∀ i : Fin n,
        (F i zCurr - F i wPrev) - ((n : ℝ)⁻¹) • ∑ j : Fin n, (F j zCurr - F j wPrev) =
        (F i zCurr - avgOp F zCurr) - (F i wPrev - avgOp F wPrev) := by
      intro i; rw [← hmean_eq zCurr wPrev]; abel
    simpa only [hpt] using hs
  have hvar2 : uniformBatchExp (fun S : Fin b → Fin n ↦
      ‖batchAvg (fun j ↦ F j zCurr - F j zPrev) S - (avgOp F zCurr - avgOp F zPrev)‖ ^ 2) ≤
      (b : ℝ)⁻¹ * (δ ^ 2 * ‖zCurr - zPrev‖ ^ 2) := by
    rw [hmean_eq zCurr zPrev]
    refine uniformBatchExp_norm_sub_le_of_meanSquared hn hb (fun j ↦ F j zCurr - F j zPrev) ?_
    have hs := hsim zCurr zPrev
    have hpt : ∀ i : Fin n,
        (F i zCurr - F i zPrev) - ((n : ℝ)⁻¹) • ∑ j : Fin n, (F j zCurr - F j zPrev) =
        (F i zCurr - avgOp F zCurr) - (F i zPrev - avgOp F zPrev) := by
      intro i; rw [← hmean_eq zCurr zPrev]; abel
    simpa only [hpt] using hs
  have hlin : uniformBatchExp (fun S : Fin b → Fin n ↦
        ‖svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev‖ ^ 2) ≤
      2 * uniformBatchExp (fun S : Fin b → Fin n ↦
            ‖batchAvg (fun j ↦ F j zCurr - F j wPrev) S -
              (avgOp F zCurr - avgOp F wPrev)‖ ^ 2) +
      2 * α ^ 2 * uniformBatchExp (fun S : Fin b → Fin n ↦
            ‖batchAvg (fun j ↦ F j zCurr - F j zPrev) S -
              (avgOp F zCurr - avgOp F zPrev)‖ ^ 2) := by
    simp only [uniformBatchExp_def, smul_eq_mul]
    calc ((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n,
            ‖svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev‖ ^ 2
        ≤ ((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n,
            (2 * ‖batchAvg (fun j ↦ F j zCurr - F j wPrev) S -
                  (avgOp F zCurr - avgOp F wPrev)‖ ^ 2 +
             2 * α ^ 2 * ‖batchAvg (fun j ↦ F j zCurr - F j zPrev) S -
                  (avgOp F zCurr - avgOp F zPrev)‖ ^ 2) := by
          gcongr with S
          exact htri S
      _ = 2 * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n,
              ‖batchAvg (fun j ↦ F j zCurr - F j wPrev) S -
                (avgOp F zCurr - avgOp F wPrev)‖ ^ 2) +
          2 * α ^ 2 * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n,
              ‖batchAvg (fun j ↦ F j zCurr - F j zPrev) S -
                (avgOp F zCurr - avgOp F zPrev)‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
  have hα2 : 0 ≤ 2 * α ^ 2 := by positivity
  calc uniformBatchExp (fun S : Fin b → Fin n ↦
          ‖svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev‖ ^ 2)
      ≤ 2 * ((b : ℝ)⁻¹ * (δ ^ 2 * ‖zCurr - wPrev‖ ^ 2)) +
        2 * α ^ 2 * ((b : ℝ)⁻¹ * (δ ^ 2 * ‖zCurr - zPrev‖ ^ 2)) := by
        linarith [hlin, mul_le_mul_of_nonneg_left hvar1 (by norm_num : (0 : ℝ) ≤ 2),
          mul_le_mul_of_nonneg_left hvar2 hα2]
    _ = (2 * δ ^ 2 / (b : ℝ)) * ‖zCurr - wPrev‖ ^ 2 +
        (2 * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by
        ring

end EstimatorDefs

/-! ### Lyapunov Potentials and Appendix B Non-Negativity -/

section LyapunovDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The Lyapunov potential $\Phi^k$ defined in equation `\label{eq:Lyapunov}` of Section 4. -/
noncomputable def lyapunovOriginal (G : SaddleSpace X Y → SaddleSpace X Y)
    (η μ γ p : ℝ) (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y) : ℝ :=
  (η⁻¹ + μ) * ‖zCurr - zStar‖ ^ 2 +
  2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
  (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 +
  (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
  ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2

/-- Definitional unfolding of `lyapunovOriginal`. -/
theorem lyapunovOriginal_def (G : SaddleSpace X Y → SaddleSpace X Y)
    (η μ γ p : ℝ) (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y) :
    lyapunovOriginal G η μ γ p zStar zCurr zPrev wPrev wCurr =
      (η⁻¹ + μ) * ‖zCurr - zStar‖ ^ 2 +
      2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
      (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 +
      (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
      ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2 := rfl

/-- The Algorithm-1-aligned Lyapunov potential $\widetilde{\Phi}^k$ matching the literal snapshot
update $w^{k+1} = z^{k+1}$ with probability $p$ (Line 10 of Algorithm 1). -/
noncomputable def lyapunovAligned (G : SaddleSpace X Y → SaddleSpace X Y)
    (η μ γ p : ℝ) (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y) : ℝ :=
  ((1 - γ) / η + μ / 2) * ‖zCurr - zStar‖ ^ 2 +
  2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
  (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 +
  (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
  ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2

/-- Definitional unfolding of `lyapunovAligned`. -/
theorem lyapunovAligned_def (G : SaddleSpace X Y → SaddleSpace X Y)
    (η μ γ p : ℝ) (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y) :
    lyapunovAligned G η μ γ p zStar zCurr zPrev wPrev wCurr =
      ((1 - γ) / η + μ / 2) * ‖zCurr - zStar‖ ^ 2 +
      2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
      (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 +
      (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
      ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2 := rfl

/-- Shared cross-term lower bound for Appendix B: under $\eta \le 1/(32\delta)$ and
$\delta$-Lipschitz $G$,
$$2\langle G(z^{k-1}) - G(z^k), z^k - z^* \rangle + \frac{1}{64\eta}\|z^k - z^{k-1}\|^2
  \ge -\frac{1}{16\eta}\|z^k - z^*\|^2.$$ -/
theorem lyapunov_cross_term_ge {G : SaddleSpace X Y → SaddleSpace X Y} {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹)
    (hG : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev : SaddleSpace X Y) :
    -(16 * η)⁻¹ * ‖zCurr - zStar‖ ^ 2 ≤
      2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) +
      (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 := by
  have hηδ_mul : η * δ ≤ 1 / 32 := by
    have h32 : (0 : ℝ) < 32 * δ := by positivity
    have h1 := mul_le_mul_of_nonneg_right hηδ h32.le
    rw [inv_mul_cancel₀ h32.ne'] at h1
    linarith
  have hcs : -2 * inner ℝ (G zPrev - G zCurr) (zCurr - zStar) ≤
      2 * (δ * ‖zCurr - zPrev‖) * ‖zCurr - zStar‖ := by
    have h1 : -inner ℝ (G zPrev - G zCurr) (zCurr - zStar) ≤
        ‖G zPrev - G zCurr‖ * ‖zCurr - zStar‖ :=
      le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
    have h2 : ‖G zPrev - G zCurr‖ ≤ δ * ‖zCurr - zPrev‖ := by
      simpa only [norm_sub_rev zPrev zCurr] using hG zPrev zCurr
    nlinarith [norm_nonneg (zCurr - zStar)]
  have hyoung : 2 * (δ * ‖zCurr - zPrev‖) * ‖zCurr - zStar‖ ≤
      (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 + 64 * η * δ ^ 2 * ‖zCurr - zStar‖ ^ 2 := by
    have hsq : 0 ≤ ((8 * Real.sqrt η)⁻¹ * ‖zCurr - zPrev‖ -
        8 * Real.sqrt η * δ * ‖zCurr - zStar‖) ^ 2 := sq_nonneg _
    have hsqη : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
    have hne : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hexp : ((8 * Real.sqrt η)⁻¹ * ‖zCurr - zPrev‖ -
        8 * Real.sqrt η * δ * ‖zCurr - zStar‖) ^ 2 =
        (64 * η)⁻¹ * ‖zCurr - zPrev‖ ^ 2 + 64 * η * δ ^ 2 * ‖zCurr - zStar‖ ^ 2 -
        2 * (δ * ‖zCurr - zPrev‖) * ‖zCurr - zStar‖ := by
      field_simp [hne]; rw [hsqη]; ring
    linarith
  have h64 : 64 * η * δ ^ 2 ≤ (16 * η)⁻¹ := by
    have hsq : (η * δ) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      have : 0 ≤ η * δ := by positivity
      nlinarith
    have h1 : 64 * (η * δ) ^ 2 ≤ 1 / 16 := by linarith
    have h2 : 64 * η * δ ^ 2 = η⁻¹ * (64 * (η * δ) ^ 2) := by field_simp [hη.ne']
    have h3 : (16 * η)⁻¹ = η⁻¹ * (1 / 16) := by field_simp [hη.ne']
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη.le)
  nlinarith [sq_nonneg ‖zCurr - zStar‖]

/-- **Appendix B** — lower bound
$\frac{1}{2\eta}\|z^k - z^*\|^2 \le \Phi^k$. -/
theorem half_inv_eta_norm_sq_le_lyapunovOriginal
    {G : SaddleSpace X Y → SaddleSpace X Y} {δ η μ γ p : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hp : 0 < p)
    (hG : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y) :
    (2 * η)⁻¹ * ‖zCurr - zStar‖ ^ 2 ≤
      lyapunovOriginal G η μ γ p zStar zCurr zPrev wPrev wCurr := by
  rw [lyapunovOriginal_def]
  have hcross := lyapunov_cross_term_ge hδ hη hηδ hG zStar zCurr zPrev
  have hcoeff : (2 * η)⁻¹ + (16 * η)⁻¹ ≤ η⁻¹ := by
    have hpos : 0 < η⁻¹ := inv_pos.mpr hη
    have e1 : (2 * η)⁻¹ = (1 / 2) * η⁻¹ := by field_simp [hη.ne']
    have e2 : (16 * η)⁻¹ = (1 / 16) * η⁻¹ := by field_simp [hη.ne']
    linarith
  have hnonneg_extra : 0 ≤ μ * ‖zCurr - zStar‖ ^ 2 + (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
      ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖zCurr - zStar‖]

/-- **Appendix B** — non-negativity of `lyapunovOriginal`. -/
theorem lyapunovOriginal_nonneg
    {G : SaddleSpace X Y → SaddleSpace X Y} {δ η μ γ p : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hp : 0 < p)
    (hG : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y) :
    0 ≤ lyapunovOriginal G η μ γ p zStar zCurr zPrev wPrev wCurr :=
  le_trans (by positivity)
    (half_inv_eta_norm_sq_le_lyapunovOriginal hδ hη hηδ hμ hγ hp hG zStar zCurr zPrev wPrev wCurr)

/-- Lower bound $\frac{1}{2\eta}\|z^k - z^*\|^2 \le \widetilde{\Phi}^k$ for the Algorithm-1-aligned
Lyapunov potential under $\gamma \le 1/8$ and $\eta \le 1/(32\delta)$. -/
theorem half_inv_eta_norm_sq_le_lyapunovAligned
    {G : SaddleSpace X Y → SaddleSpace X Y} {δ η μ γ p : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹)
    (hμ : 0 ≤ μ) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp : 0 < p)
    (hG : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y) :
    (2 * η)⁻¹ * ‖zCurr - zStar‖ ^ 2 ≤
      lyapunovAligned G η μ γ p zStar zCurr zPrev wPrev wCurr := by
  rw [lyapunovAligned_def]
  have hcross := lyapunov_cross_term_ge hδ hη hηδ hG zStar zCurr zPrev
  have hcoeff : (2 * η)⁻¹ + (16 * η)⁻¹ ≤ (1 - γ) / η := by
    have hpos : 0 < η⁻¹ := inv_pos.mpr hη
    have e0 : (1 - γ) / η = (1 - γ) * η⁻¹ := div_eq_mul_inv _ _
    have e1 : (2 * η)⁻¹ = (1 / 2) * η⁻¹ := by field_simp [hη.ne']
    have e2 : (16 * η)⁻¹ = (1 / 16) * η⁻¹ := by field_simp [hη.ne']
    nlinarith
  have hnonneg_extra : 0 ≤ (μ / 2) * ‖zCurr - zStar‖ ^ 2 +
      (γ / (4 * η)) * ‖wPrev - zCurr‖ ^ 2 +
      ((2 * γ + η * μ) / (2 * p * η)) * ‖wCurr - zStar‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖zCurr - zStar‖]

/-- Non-negativity of `lyapunovAligned`. -/
theorem lyapunovAligned_nonneg
    {G : SaddleSpace X Y → SaddleSpace X Y} {δ η μ γ p : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹)
    (hμ : 0 ≤ μ) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp : 0 < p)
    (hG : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev wPrev wCurr : SaddleSpace X Y) :
    0 ≤ lyapunovAligned G η μ γ p zStar zCurr zPrev wPrev wCurr :=
  le_trans (by positivity)
    (half_inv_eta_norm_sq_le_lyapunovAligned hδ hη hηδ hμ hγ0 hγ8 hp hG
      zStar zCurr zPrev wPrev wCurr)

end LyapunovDefs

/-! ### One-Step Drift Lemmas -/

section DeterministicOneStep

/-- Young's inequality for real inner products:
$-2\langle a, b \rangle \le c \|a\|^2 + c^{-1} \|b\|^2$ for any $c > 0$. -/
theorem neg_two_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {c : ℝ} (hc : 0 < c) :
    -2 * inner ℝ a b ≤ c * ‖a‖ ^ 2 + c⁻¹ * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ ‖Real.sqrt c • a + (Real.sqrt c)⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c)), mul_pow, mul_pow,
    Real.sq_sqrt hc.le, inv_pow, Real.sq_sqrt hc.le, inner_smul_left, inner_smul_right] at hsq
  simp only [conj_trivial] at hsq
  have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have h2 : 2 * (Real.sqrt c * ((Real.sqrt c)⁻¹ * inner ℝ a b)) = 2 * inner ℝ a b := by
    field_simp [hne]
  linarith

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Lemma `\label{lem:lem1prooflem1}`, Part 1** — stochastic cross-term bound in mini-batch
expectation: for $n, b \ge 1$, $\eta > 0$, $\delta$-mean-squared similar operators $F$, and any
batch-measurable iterate $\hat{u} : (\mathrm{Fin}\ b \to \mathrm{Fin}\ n) \to
\mathrm{SaddleSpace}\ X\ Y$,
$$\mathbb{E}_S\bigl[-2\langle \delta^k - \mathbb{E}_k[\delta^k], \hat{u}^k - z^k\rangle\bigr]
  \le \frac{1}{2\eta}\mathbb{E}_S\bigl[\|\hat{u}^k - z^k\|^2\bigr]
    + \frac{4\eta\delta^2}{b}\|z^k - w^{k-1}\|^2
    + \frac{4\eta\delta^2\alpha^2}{b}\|z^k - z^{k-1}\|^2.$$ -/
theorem svogs_stochastic_drift_cross_le {n b : ℕ} (hn : 0 < n) (hb : 0 < b)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {δ η : ℝ}
    (hη : 0 < η) (hsim : IsMeanSquaredSimilar F δ) (α : ℝ)
    (zCurr zPrev wPrev : SaddleSpace X Y) (uHat : (Fin b → Fin n) → SaddleSpace X Y) :
    uniformBatchExp (fun S : Fin b → Fin n ↦
        -2 * inner ℝ (svogsDelta hn F α zCurr zPrev wPrev S - svogsDeltaMean hn F α zCurr zPrev)
          (uHat S - zCurr)) ≤
      (2 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖uHat S - zCurr‖ ^ 2) +
      (4 * η * δ ^ 2 / (b : ℝ)) * ‖zCurr - wPrev‖ ^ 2 +
      (4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by
  set dFun := svogsDelta (b := b) hn F α zCurr zPrev wPrev
  set dMean := svogsDeltaMean hn F α zCurr zPrev
  have hpt : ∀ S : Fin b → Fin n,
      -2 * inner ℝ (dFun S - dMean) (uHat S - zCurr) ≤
        (2 * η) * ‖dFun S - dMean‖ ^ 2 + (2 * η)⁻¹ * ‖uHat S - zCurr‖ ^ 2 :=
    fun S ↦
      neg_two_inner_le_young (dFun S - dMean) (uHat S - zCurr) (c := 2 * η) (by positivity)
  have havg :
      uniformBatchExp (fun S : Fin b → Fin n ↦
          -2 * inner ℝ (dFun S - dMean) (uHat S - zCurr)) ≤
        (2 * η) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) +
        (2 * η)⁻¹ * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖uHat S - zCurr‖ ^ 2) := by
    simp only [uniformBatchExp_def, smul_eq_mul]
    calc ((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n,
            -2 * inner ℝ (dFun S - dMean) (uHat S - zCurr)
        ≤ ((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n,
            ((2 * η) * ‖dFun S - dMean‖ ^ 2 + (2 * η)⁻¹ * ‖uHat S - zCurr‖ ^ 2) := by
          gcongr with S
          exact hpt S
      _ = (2 * η) * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, ‖dFun S - dMean‖ ^ 2) +
          (2 * η)⁻¹ * (((n : ℝ) ^ b)⁻¹ * ∑ S : Fin b → Fin n, ‖uHat S - zCurr‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
  have hvar := uniformBatchExp_svogsDelta_var_le (b := b) hn hb hsim α zCurr zPrev wPrev
  have hvar_mul :
      (2 * η) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2) ≤
        (4 * η * δ ^ 2 / (b : ℝ)) * ‖zCurr - wPrev‖ ^ 2 +
        (4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by
    calc (2 * η) * uniformBatchExp (fun S : Fin b → Fin n ↦ ‖dFun S - dMean‖ ^ 2)
        ≤ (2 * η) * ((2 * δ ^ 2 / (b : ℝ)) * ‖zCurr - wPrev‖ ^ 2 +
            (2 * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hvar (by positivity : (0 : ℝ) ≤ 2 * η)
      _ = (4 * η * δ ^ 2 / (b : ℝ)) * ‖zCurr - wPrev‖ ^ 2 +
          (4 * η * δ ^ 2 * α ^ 2 / (b : ℝ)) * ‖zCurr - zPrev‖ ^ 2 := by ring
  dsimp only [dFun, dMean] at havg hvar_mul
  linarith

/-- Algebraic decomposition of the deterministic one-step inner product. -/
private lemma svogs_drift_identity
    {n : ℕ} (hn : 0 < n) (F : Fin n → SaddleSpace X Y → SaddleSpace X Y) (α : ℝ)
    (zStar zCurr zPrev uHat u : SaddleSpace X Y) :
    -2 * inner ℝ (svogsDeltaMean hn F α zCurr zPrev + F ⟨0, hn⟩ uHat - avgOp F zStar)
        (uHat - zStar) =
      -2 * inner ℝ (avgDiffOp hn F u - avgDiffOp hn F uHat) (uHat - zStar) -
      2 * inner ℝ (avgOp F uHat - avgOp F zStar) (uHat - zStar) -
      2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F u) (uHat - u) -
      2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F u) (u - zStar) -
      2 * α * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) (uHat - zCurr) -
      2 * α * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) (zCurr - zStar) := by
  set G := avgDiffOp hn F
  have hsplit :
      svogsDeltaMean hn F α zCurr zPrev + F ⟨0, hn⟩ uHat - avgOp F zStar =
      (G u - G uHat) + (avgOp F uHat - avgOp F zStar) + (G zCurr - G u) +
      α • (G zCurr - G zPrev) := by
    simp only [svogsDeltaMean_def, G, avgDiffOp_def]; abel
  rw [hsplit, inner_add_left, inner_add_left, inner_add_left, inner_smul_left]
  simp only [conj_trivial]
  have h1 : inner ℝ (G zCurr - G u) (uHat - zStar) =
      inner ℝ (G zCurr - G u) (uHat - u) + inner ℝ (G zCurr - G u) (u - zStar) := by
    rw [← inner_add_right]; congr 1; abel
  have h2 : inner ℝ (G zCurr - G zPrev) (uHat - zStar) =
      inner ℝ (G zCurr - G zPrev) (uHat - zCurr) +
      inner ℝ (G zCurr - G zPrev) (zCurr - zStar) := by
    rw [← inner_add_right]; congr 1; abel
  rw [h1, h2]; ring

/-- Young's inequality bound on the subproblem error cross term with parameter `k > 0`. -/
private lemma svogs_drift_err_term_le
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {δ η k : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hk : 0 < k)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zCurr uHat u : SaddleSpace X Y) :
    -2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F u) (uHat - u) ≤
      (k * η)⁻¹ * ‖zCurr - u‖ ^ 2 + k * η * δ ^ 2 * ‖uHat - u‖ ^ 2 := by
  set G := avgDiffOp hn F
  have hy := neg_two_inner_le_young (G zCurr - G u) (uHat - u)
    (c := (k * η * δ ^ 2)⁻¹) (by positivity)
  rw [inv_inv] at hy
  have hsq : ‖G zCurr - G u‖ ^ 2 ≤ δ ^ 2 * ‖zCurr - u‖ ^ 2 := by
    nlinarith [norm_nonneg (G zCurr - G u), hG zCurr u]
  have hmul : (k * η * δ ^ 2)⁻¹ * ‖G zCurr - G u‖ ^ 2 ≤ (k * η)⁻¹ * ‖zCurr - u‖ ^ 2 := by
    calc (k * η * δ ^ 2)⁻¹ * ‖G zCurr - G u‖ ^ 2
        ≤ (k * η * δ ^ 2)⁻¹ * (δ ^ 2 * ‖zCurr - u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (k * η)⁻¹ * ‖zCurr - u‖ ^ 2 := by field_simp [hk.ne', hη.ne', hδ.ne']
  linarith

/-- Young's inequality bound on the optimistic momentum cross term. -/
private lemma svogs_drift_momentum_term_le
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y} {δ η : ℝ}
    (hη : 0 < η)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (α : ℝ) (zCurr zPrev uHat : SaddleSpace X Y) :
    -2 * α * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) (uHat - zCurr) ≤
      (4 * η)⁻¹ * ‖zCurr - uHat‖ ^ 2 + 4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 := by
  set G := avgDiffOp hn F
  have hsmul : -2 * α * inner ℝ (G zCurr - G zPrev) (uHat - zCurr) =
      -2 * inner ℝ (α • (G zCurr - G zPrev)) (uHat - zCurr) := by
    rw [inner_smul_left]; simp only [conj_trivial]; ring
  rw [hsmul]
  have hy := neg_two_inner_le_young (α • (G zCurr - G zPrev)) (uHat - zCurr)
    (c := 4 * η) (by positivity)
  have hnorm : ‖α • (G zCurr - G zPrev)‖ ^ 2 ≤ α ^ 2 * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq : ‖G zCurr - G zPrev‖ ^ 2 ≤ δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 := by
      nlinarith [norm_nonneg (G zCurr - G zPrev), hG zCurr zPrev]
    nlinarith [sq_nonneg α]
  rw [norm_sub_rev uHat zCurr] at hy
  nlinarith

/-- Parameterized SCSC deterministic drift bound for coefficient `k > 0`. -/
private lemma svogs_drift_bound_scsc_param
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {f : SaddleSpace X Y → ℝ} {δ η μ α k : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hμ : 0 < μ) (hk : 0 < k)
    (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev uHat u : SaddleSpace X Y) :
    -2 * inner ℝ (svogsDeltaMean hn F α zCurr zPrev + F ⟨0, hn⟩ uHat - avgOp F zStar)
        (uHat - zStar) ≤
      (2 * δ ^ 2 / μ + k * η * δ ^ 2) * ‖uHat - u‖ ^ 2 -
      (3 * μ / 2) * ‖uHat - zStar‖ ^ 2 +
      (k * η)⁻¹ * ‖zCurr - u‖ ^ 2 -
      2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F u) (u - zStar) +
      (4 * η)⁻¹ * ‖zCurr - uHat‖ ^ 2 +
      4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 -
      2 * α * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) (zCurr - zStar) := by
  set G := avgDiffOp hn F
  rw [svogs_drift_identity hn F α zStar zCurr zPrev uHat u]
  have ht1 : -2 * inner ℝ (G u - G uHat) (uHat - zStar) ≤
      (2 * δ ^ 2 / μ) * ‖uHat - u‖ ^ 2 + (μ / 2) * ‖uHat - zStar‖ ^ 2 := by
    have hy := neg_two_inner_le_young (G u - G uHat) (uHat - zStar) (c := 2 / μ) (by positivity)
    have hinv : (2 / μ)⁻¹ = μ / 2 := by field_simp [hμ.ne']
    rw [hinv] at hy
    have hlip : ‖G u - G uHat‖ ≤ δ * ‖uHat - u‖ := by
      simpa only [norm_sub_rev u uHat] using hG u uHat
    have hsq : ‖G u - G uHat‖ ^ 2 ≤ δ ^ 2 * ‖uHat - u‖ ^ 2 := by
      nlinarith [norm_nonneg (G u - G uHat)]
    have hmul : (2 / μ) * ‖G u - G uHat‖ ^ 2 ≤ (2 * δ ^ 2 / μ) * ‖uHat - u‖ ^ 2 := by
      calc (2 / μ) * ‖G u - G uHat‖ ^ 2 ≤ (2 / μ) * (δ ^ 2 * ‖uHat - u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 * δ ^ 2 / μ) * ‖uHat - u‖ ^ 2 := by ring
    linarith
  have ht2 : -2 * inner ℝ (avgOp F uHat - avgOp F zStar) (uHat - zStar) ≤
      -2 * μ * ‖uHat - zStar‖ ^ 2 := by
    linarith [inner_saddleOp_sub_ge_of_stronglyConvexConcave hsc uHat zStar]
  have ht3 := svogs_drift_err_term_le hn hδ hη hk hG zCurr uHat u
  have ht5 := svogs_drift_momentum_term_le hn hη hG α zCurr zPrev uHat
  linarith

/-- **Lemma `\label{lem:lem1prooflem1}`, Part 2** — literal deterministic SCSC ($\mu > 0$) drift
bound with constants $64\eta\delta^2$ and $(64\eta)^{-1}$. -/
theorem svogs_drift_bound_scsc_exact
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {f : SaddleSpace X Y → ℝ} {δ η μ α : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hμ : 0 < μ)
    (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev uHat u : SaddleSpace X Y) :
    -2 * inner ℝ (svogsDeltaMean hn F α zCurr zPrev + F ⟨0, hn⟩ uHat - avgOp F zStar)
        (uHat - zStar) ≤
      (2 * δ ^ 2 / μ + 64 * η * δ ^ 2) * ‖uHat - u‖ ^ 2 -
      (3 * μ / 2) * ‖uHat - zStar‖ ^ 2 +
      (64 * η)⁻¹ * ‖zCurr - u‖ ^ 2 -
      2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F u) (u - zStar) +
      (4 * η)⁻¹ * ‖zCurr - uHat‖ ^ 2 +
      4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 -
      2 * α * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) (zCurr - zStar) :=
  svogs_drift_bound_scsc_param hn hδ hη hμ (by norm_num) hsc hG zStar zCurr zPrev uHat u

/-- **Lemma `\label{lem:lem1prooflem1}`, Part 2 (Lyapunov-adapted constant)** — deterministic SCSC
($\mu > 0$) drift bound. -/
theorem svogs_drift_bound_scsc
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {f : SaddleSpace X Y → ℝ} {δ η μ α : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hμ : 0 < μ)
    (hsc : IsStronglyConvexConcave f (avgOp F) μ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev uHat u : SaddleSpace X Y) :
    -2 * inner ℝ (svogsDeltaMean hn F α zCurr zPrev + F ⟨0, hn⟩ uHat - avgOp F zStar)
        (uHat - zStar) ≤
      (2 * δ ^ 2 / μ + 128 * η * δ ^ 2) * ‖uHat - u‖ ^ 2 -
      (3 * μ / 2) * ‖uHat - zStar‖ ^ 2 +
      (128 * η)⁻¹ * ‖zCurr - u‖ ^ 2 -
      2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F u) (u - zStar) +
      (4 * η)⁻¹ * ‖zCurr - uHat‖ ^ 2 +
      4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 -
      2 * α * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) (zCurr - zStar) :=
  svogs_drift_bound_scsc_param hn hδ hη hμ (by norm_num) hsc hG zStar zCurr zPrev uHat u

/-- **Lemma `\label{lem:lem1prooflem1}`, Part 2 (convex-concave $\mu = 0$ version)** — deterministic
drift inequality on a domain of diameter $D$. -/
theorem svogs_drift_bound_cc
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {f : SaddleSpace X Y → ℝ} {δ η α D : ℝ}
    (hδ : 0 < δ) (hη : 0 < η)
    (hcc : IsConvexConcave f (avgOp F))
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar zCurr zPrev uHat u : SaddleSpace X Y)
    (hD : ‖uHat - zStar‖ ≤ D) :
    -2 * inner ℝ (svogsDeltaMean hn F α zCurr zPrev + F ⟨0, hn⟩ uHat - avgOp F zStar)
        (uHat - zStar) ≤
      2 * δ * D * ‖uHat - u‖ +
      128 * η * δ ^ 2 * ‖uHat - u‖ ^ 2 +
      (128 * η)⁻¹ * ‖zCurr - u‖ ^ 2 -
      2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F u) (u - zStar) +
      (4 * η)⁻¹ * ‖zCurr - uHat‖ ^ 2 +
      4 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 -
      2 * α * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) (zCurr - zStar) := by
  set G := avgDiffOp hn F
  rw [svogs_drift_identity hn F α zStar zCurr zPrev uHat u]
  have ht1 : -2 * inner ℝ (G u - G uHat) (uHat - zStar) ≤ 2 * δ * D * ‖uHat - u‖ := by
    have hcs : -inner ℝ (G u - G uHat) (uHat - zStar) ≤ ‖G u - G uHat‖ * ‖uHat - zStar‖ :=
      le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
    have hlip : ‖G u - G uHat‖ ≤ δ * ‖uHat - u‖ := by
      simpa only [norm_sub_rev u uHat] using hG u uHat
    nlinarith [norm_nonneg (G u - G uHat), norm_nonneg (uHat - zStar)]
  have ht2 : -2 * inner ℝ (avgOp F uHat - avgOp F zStar) (uHat - zStar) ≤ 0 := by
    linarith [inner_saddleOp_sub_nonneg_of_convexConcave hcc uHat zStar]
  have ht3 := svogs_drift_err_term_le hn hδ hη (by norm_num : (0 : ℝ) < 128) hG zCurr uHat u
  have ht5 := svogs_drift_momentum_term_le hn hη hG α zCurr zPrev uHat
  linarith

end DeterministicOneStep

section QuadSplit

/-- **Lemma `\label{lem:lem1prooflem2}`** — quadratic norm-splitting inequalities relating
$\hat{u}^k$ to $z^{k+1} = u^k$. -/
theorem svogs_quad_split_scsc {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {η γ μ : ℝ} (hη : 0 < η) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8)
    (hμ : 0 ≤ μ) (zCurr wCurr uHat u zStar : SaddleSpace X Y) :
    -(8 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 - (γ / η) * ‖wCurr - uHat‖ ^ 2 -
        (3 * μ / 2) * ‖uHat - zStar‖ ^ 2 ≤
      -(16 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 - (32 * η)⁻¹ * ‖u - zCurr‖ ^ 2 +
      ((8 * η)⁻¹ + 3 * μ) * ‖uHat - u‖ ^ 2 -
      (γ / (2 * η)) * ‖wCurr - uHat‖ ^ 2 -
      (γ / (4 * η)) * ‖wCurr - u‖ ^ 2 -
      μ * ‖u - zStar‖ ^ 2 := by
  have hsq2 : ∀ a b : SaddleSpace X Y, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    intro a b
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    nlinarith [norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
  have hsq3 : ∀ a b : SaddleSpace X Y, ‖a + b‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 := by
    intro a b
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    nlinarith [norm_nonneg (a + b), sq_nonneg (‖a‖ - 2 * ‖b‖)]
  have h1 : ‖u - zCurr‖ ^ 2 ≤ 2 * ‖uHat - zCurr‖ ^ 2 + 2 * ‖uHat - u‖ ^ 2 := by
    have heq : u - zCurr = (uHat - zCurr) + (u - uHat) := by abel
    have h := hsq2 (uHat - zCurr) (u - uHat)
    rwa [← heq, norm_sub_rev u uHat] at h
  have h2 : ‖wCurr - u‖ ^ 2 ≤ 2 * ‖wCurr - uHat‖ ^ 2 + 2 * ‖uHat - u‖ ^ 2 := by
    have heq : wCurr - u = (wCurr - uHat) + (uHat - u) := by abel
    have h := hsq2 (wCurr - uHat) (uHat - u)
    rwa [← heq] at h
  have h3 : ‖u - zStar‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖uHat - zStar‖ ^ 2 + 3 * ‖uHat - u‖ ^ 2 := by
    have heq : u - zStar = (uHat - zStar) + (u - uHat) := by abel
    have h := hsq3 (uHat - zStar) (u - uHat)
    rwa [← heq, norm_sub_rev u uHat] at h
  have ha : -(8 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 ≤
      -(16 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 - (32 * η)⁻¹ * ‖u - zCurr‖ ^ 2 +
        (16 * η)⁻¹ * ‖uHat - u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (32 * η)⁻¹)
    have e1 : (8 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 =
        (16 * η)⁻¹ * ‖uHat - zCurr‖ ^ 2 + (32 * η)⁻¹ * (2 * ‖uHat - zCurr‖ ^ 2) := by
      field_simp [hη.ne']; ring
    have e2 : (32 * η)⁻¹ * (2 * ‖uHat - u‖ ^ 2) = (16 * η)⁻¹ * ‖uHat - u‖ ^ 2 := by
      field_simp [hη.ne']; ring
    linarith
  have hb : -(γ / η) * ‖wCurr - uHat‖ ^ 2 ≤
      -(γ / (2 * η)) * ‖wCurr - uHat‖ ^ 2 - (γ / (4 * η)) * ‖wCurr - u‖ ^ 2 +
        (16 * η)⁻¹ * ‖uHat - u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ γ / (4 * η))
    have e1 : (γ / η) * ‖wCurr - uHat‖ ^ 2 =
        (γ / (2 * η)) * ‖wCurr - uHat‖ ^ 2 + (γ / (4 * η)) * (2 * ‖wCurr - uHat‖ ^ 2) := by
      field_simp [hη.ne']; ring
    have e2 : (γ / (4 * η)) * (2 * ‖uHat - u‖ ^ 2) ≤ (16 * η)⁻¹ * ‖uHat - u‖ ^ 2 := by
      have hpos : 0 < η⁻¹ := inv_pos.mpr hη
      have hc : (γ / (4 * η)) * 2 = (γ / 2) * η⁻¹ := by field_simp [hη.ne']; ring
      have hc2 : (16 * η)⁻¹ = (1 / 16) * η⁻¹ := by field_simp [hη.ne']
      have hle : (γ / (4 * η)) * 2 ≤ (16 * η)⁻¹ := by nlinarith
      have hre : (γ / (4 * η)) * (2 * ‖uHat - u‖ ^ 2) = ((γ / (4 * η)) * 2) * ‖uHat - u‖ ^ 2 := by
        ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    linarith
  have hc : -(3 * μ / 2) * ‖uHat - zStar‖ ^ 2 ≤
      -μ * ‖u - zStar‖ ^ 2 + 3 * μ * ‖uHat - u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h3 hμ
    linarith
  have e16 : (16 * η)⁻¹ * ‖uHat - u‖ ^ 2 + (16 * η)⁻¹ * ‖uHat - u‖ ^ 2 =
      (8 * η)⁻¹ * ‖uHat - u‖ ^ 2 := by field_simp [hη.ne']; ring
  linarith

end QuadSplit

section ThreePointStep

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Three-point optimality inequality for the exact subproblem solution $\hat{u}^k$ (equations
`\label{eq:21-main}`–`\label{eq:28-main}`). -/
theorem svogs_three_point_step
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {η γ : ℝ} (hη : 0 < η)
    (zCurr wCurr deltaK uHat zStar : SaddleSpace X Y)
    (hopt : 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ uHat + uHat - (((1 - γ) • zCurr + γ • wCurr) - η • deltaK))
      (zStar - uHat))
    (hvi : 0 ≤ inner ℝ (avgOp F zStar) (uHat - zStar))
    (deltaMean : SaddleSpace X Y) :
    η⁻¹ * ‖uHat - zStar‖ ^ 2 ≤
      ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
      (γ / η) * ‖wCurr - zStar‖ ^ 2 -
      (γ / η) * ‖wCurr - uHat‖ ^ 2 -
      ((1 - γ) / η) * ‖uHat - zCurr‖ ^ 2 -
      2 * inner ℝ (deltaK - deltaMean) (uHat - zCurr) -
      2 * inner ℝ (deltaK - deltaMean) (zCurr - zStar) -
      2 * inner ℝ (deltaMean + F ⟨0, hn⟩ uHat - avgOp F zStar) (uHat - zStar) := by
  set zBar := (1 - γ) • zCurr + γ • wCurr
  have h24 : -η⁻¹ * inner ℝ (zBar - uHat - η • deltaK) (uHat - zStar) ≤
      -inner ℝ (F ⟨0, hn⟩ uHat - avgOp F zStar) (uHat - zStar) := by
    have hneg : inner ℝ (η • F ⟨0, hn⟩ uHat + uHat - (zBar - η • deltaK)) (uHat - zStar) ≤ 0 := by
      have hsub : zStar - uHat = -(uHat - zStar) := by abel
      rw [hsub, inner_neg_right] at hopt
      linarith
    have hsplit : η • F ⟨0, hn⟩ uHat + uHat - (zBar - η • deltaK) =
        η • F ⟨0, hn⟩ uHat - (zBar - uHat - η • deltaK) := by abel
    rw [hsplit, inner_sub_left, inner_smul_left] at hneg
    simp only [conj_trivial] at hneg
    have hdiv := mul_le_mul_of_nonneg_left hneg (inv_nonneg.mpr hη.le)
    rw [mul_zero, mul_sub, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at hdiv
    have hsub_f : inner ℝ (F ⟨0, hn⟩ uHat - avgOp F zStar) (uHat - zStar) =
        inner ℝ (F ⟨0, hn⟩ uHat) (uHat - zStar) - inner ℝ (avgOp F zStar) (uHat - zStar) :=
      inner_sub_left _ _ _
    linarith
  have hpar1 : ‖uHat - zStar‖ ^ 2 =
      ‖zCurr - zStar‖ ^ 2 + 2 * inner ℝ (uHat - zCurr) (uHat - zStar) - ‖uHat - zCurr‖ ^ 2 := by
    have heq : zCurr - zStar = (uHat - zStar) - (uHat - zCurr) := by abel
    have hns := norm_sub_sq_real (uHat - zStar) (uHat - zCurr)
    rw [← heq, real_inner_comm (uHat - zCurr) (uHat - zStar)] at hns
    linarith
  have hpar2 : 2 * inner ℝ (wCurr - zCurr) (uHat - zStar) =
      ‖wCurr - zStar‖ ^ 2 - ‖wCurr - uHat‖ ^ 2 - ‖zCurr - zStar‖ ^ 2 + ‖uHat - zCurr‖ ^ 2 := by
    have hw : ‖wCurr - zStar‖ ^ 2 =
        ‖wCurr - uHat‖ ^ 2 + 2 * inner ℝ (wCurr - uHat) (uHat - zStar) + ‖uHat - zStar‖ ^ 2 := by
      have heq : wCurr - zStar = (wCurr - uHat) + (uHat - zStar) := by abel
      have hna := norm_add_sq_real (wCurr - uHat) (uHat - zStar)
      rwa [← heq] at hna
    have hadd : inner ℝ (wCurr - zCurr) (uHat - zStar) =
        inner ℝ (wCurr - uHat) (uHat - zStar) + inner ℝ (uHat - zCurr) (uHat - zStar) := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  have hvec : uHat - zCurr = γ • (wCurr - zCurr) - η • deltaK - (zBar - uHat - η • deltaK) := by
    simp only [zBar, sub_smul, one_smul, smul_sub]; abel
  have hstep1 : η⁻¹ * ‖uHat - zStar‖ ^ 2 ≤
      η⁻¹ * ‖zCurr - zStar‖ ^ 2 + (2 * γ / η) * inner ℝ (wCurr - zCurr) (uHat - zStar) -
      2 * inner ℝ deltaK (uHat - zStar) - η⁻¹ * ‖uHat - zCurr‖ ^ 2 -
      2 * inner ℝ (F ⟨0, hn⟩ uHat - avgOp F zStar) (uHat - zStar) := by
    have hinner_u : inner ℝ (uHat - zCurr) (uHat - zStar) =
        γ * inner ℝ (wCurr - zCurr) (uHat - zStar) -
        η * inner ℝ deltaK (uHat - zStar) -
        inner ℝ (zBar - uHat - η • deltaK) (uHat - zStar) := by
      rw [hvec, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
    have hmul : η⁻¹ * ‖uHat - zStar‖ ^ 2 =
        η⁻¹ * ‖zCurr - zStar‖ ^ 2 +
        (2 * γ / η) * inner ℝ (wCurr - zCurr) (uHat - zStar) -
        2 * inner ℝ deltaK (uHat - zStar) -
        η⁻¹ * ‖uHat - zCurr‖ ^ 2 -
        2 * η⁻¹ * inner ℝ (zBar - uHat - η • deltaK) (uHat - zStar) := by
      rw [hpar1, hinner_u]
      field_simp [hη.ne']; ring
    linarith
  have hsplit_d :
      -2 * inner ℝ deltaK (uHat - zStar) -
        2 * inner ℝ (F ⟨0, hn⟩ uHat - avgOp F zStar) (uHat - zStar) =
      -2 * inner ℝ (deltaK - deltaMean) (uHat - zCurr) -
      2 * inner ℝ (deltaK - deltaMean) (zCurr - zStar) -
      2 * inner ℝ (deltaMean + F ⟨0, hn⟩ uHat - avgOp F zStar) (uHat - zStar) := by
    have h1 : inner ℝ deltaK (uHat - zStar) =
        inner ℝ (deltaK - deltaMean) (uHat - zStar) + inner ℝ deltaMean (uHat - zStar) := by
      rw [← inner_add_left]; congr 1; abel
    have h2 : inner ℝ (deltaK - deltaMean) (uHat - zStar) =
        inner ℝ (deltaK - deltaMean) (uHat - zCurr) +
        inner ℝ (deltaK - deltaMean) (zCurr - zStar) := by
      rw [← inner_add_right]; congr 1; abel
    have h3 : inner ℝ (deltaMean + F ⟨0, hn⟩ uHat - avgOp F zStar) (uHat - zStar) =
        inner ℝ deltaMean (uHat - zStar) +
        inner ℝ (F ⟨0, hn⟩ uHat - avgOp F zStar) (uHat - zStar) := by
      rw [← inner_add_left]; congr 1; abel
    rw [h1, h2, h3]; ring
  have hcoeff : η⁻¹ * ‖zCurr - zStar‖ ^ 2 +
      (2 * γ / η) * inner ℝ (wCurr - zCurr) (uHat - zStar) -
      η⁻¹ * ‖uHat - zCurr‖ ^ 2 =
      ((1 - γ) / η) * ‖zCurr - zStar‖ ^ 2 +
      (γ / η) * ‖wCurr - zStar‖ ^ 2 -
      (γ / η) * ‖wCurr - uHat‖ ^ 2 -
      ((1 - γ) / η) * ‖uHat - zCurr‖ ^ 2 := by
    have hdiv : (2 * γ / η) * inner ℝ (wCurr - zCurr) (uHat - zStar) =
        (γ / η) * (2 * inner ℝ (wCurr - zCurr) (uHat - zStar)) := by ring
    rw [hdiv, hpar2]
    field_simp [hη.ne']; ring
  linarith

end ThreePointStep

/-! ### Finite-Horizon SVOGS Process and Tower Property -/

section ProcessCore

/-- State of Algorithm 1 (SVOGS) at the start of round $k$: the quadruple $(z^k, z^{k-1},
w^{k-1}, w^k)$. -/
structure SVOGSState (X Y : Type*) where
  /-- Current iterate $z^k$. -/
  zCurr : SaddleSpace X Y
  /-- Previous iterate $z^{k-1}$. -/
  zPrev : SaddleSpace X Y
  /-- Previous snapshot $w^{k-1}$. -/
  wPrev : SaddleSpace X Y
  /-- Current snapshot $w^k$. -/
  wCurr : SaddleSpace X Y

/-- Initial state $z^{-1} = w^{-1} = w^0 = z^0$ (Line 2 of Algorithm 1). -/
def SVOGSState.init {X Y : Type*} (z₀ : SaddleSpace X Y) : SVOGSState X Y :=
  ⟨z₀, z₀, z₀, z₀⟩

@[simp, grind =]
theorem SVOGSState.init_zCurr {X Y : Type*} (z₀ : SaddleSpace X Y) :
    (SVOGSState.init z₀).zCurr = z₀ := rfl

@[simp, grind =]
theorem SVOGSState.init_zPrev {X Y : Type*} (z₀ : SaddleSpace X Y) :
    (SVOGSState.init z₀).zPrev = z₀ := rfl

@[simp, grind =]
theorem SVOGSState.init_wPrev {X Y : Type*} (z₀ : SaddleSpace X Y) :
    (SVOGSState.init z₀).wPrev = z₀ := rfl

@[simp, grind =]
theorem SVOGSState.init_wCurr {X Y : Type*} (z₀ : SaddleSpace X Y) :
    (SVOGSState.init z₀).wCurr = z₀ := rfl

/-- One-step state transition of Algorithm 1 (Lines 4–10). -/
def SVOGSState.step {X Y : Type*} {n b : ℕ}
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (st : SVOGSState X Y) (S : Fin b → Fin n) (upd : Bool) : SVOGSState X Y :=
  let u := solver st S
  ⟨u, st.zCurr, st.wCurr, if upd then u else st.wCurr⟩

@[simp, grind =]
theorem SVOGSState.step_zCurr {X Y : Type*} {n b : ℕ}
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (st : SVOGSState X Y) (S : Fin b → Fin n) (upd : Bool) :
    (st.step solver S upd).zCurr = solver st S := rfl

@[simp, grind =]
theorem SVOGSState.step_zPrev {X Y : Type*} {n b : ℕ}
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (st : SVOGSState X Y) (S : Fin b → Fin n) (upd : Bool) :
    (st.step solver S upd).zPrev = st.zCurr := rfl

@[simp, grind =]
theorem SVOGSState.step_wPrev {X Y : Type*} {n b : ℕ}
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (st : SVOGSState X Y) (S : Fin b → Fin n) (upd : Bool) :
    (st.step solver S upd).wPrev = st.wCurr := rfl

@[simp, grind =]
theorem SVOGSState.step_wCurr {X Y : Type*} {n b : ℕ}
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (st : SVOGSState X Y) (S : Fin b → Fin n) (upd : Bool) :
    (st.step solver S upd).wCurr = if upd then solver st S else st.wCurr := rfl

/-- Finite-horizon random outcome for $K$ rounds of SVOGS. -/
abbrev SVOGSOutcome (n b K : ℕ) := Fin K → (Fin b → Fin n) × Bool

/-- Exact probability weight of a trajectory `ω : SVOGSOutcome n b K`. -/
noncomputable def svogsOutcomeProb {n b K : ℕ} (p : ℝ) (ω : SVOGSOutcome n b K) : ℝ :=
  ∏ k : Fin K, ((n : ℝ) ^ b)⁻¹ * (if (ω k).2 then p else 1 - p)

/-- Definitional unfolding of `svogsOutcomeProb`. -/
theorem svogsOutcomeProb_def {n b K : ℕ} (p : ℝ) (ω : SVOGSOutcome n b K) :
    svogsOutcomeProb p ω = ∏ k : Fin K, ((n : ℝ) ^ b)⁻¹ * (if (ω k).2 then p else 1 - p) := rfl

/-- Exact probability weights are nonnegative for $p \in [0, 1]$. -/
theorem svogsOutcomeProb_nonneg {n b K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : SVOGSOutcome n b K) : 0 ≤ svogsOutcomeProb p ω := by
  rw [svogsOutcomeProb_def]
  refine Finset.prod_nonneg fun k _ ↦ ?_
  have h1 : (0 : ℝ) ≤ ((n : ℝ) ^ b)⁻¹ := by positivity
  have h2 : 0 ≤ (if (ω k).2 then p else 1 - p) := by split_ifs <;> linarith
  exact mul_nonneg h1 h2

/-- Exact expectation of a real-valued functional `φ` over `SVOGSOutcome n b K`. -/
noncomputable def svogsExp {n b K : ℕ} (p : ℝ) (φ : SVOGSOutcome n b K → ℝ) : ℝ :=
  ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * φ ω

/-- Definitional unfolding of `svogsExp`. -/
theorem svogsExp_def {n b K : ℕ} (p : ℝ) (φ : SVOGSOutcome n b K → ℝ) :
    svogsExp p φ = ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * φ ω := rfl

/-- State after $k$ rounds (`k ≤ K`) along a trajectory `ω : SVOGSOutcome n b K`. -/
def svogsTraj {X Y : Type*} {n b K : ℕ} (z₀ : SaddleSpace X Y)
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (ω : SVOGSOutcome n b K) : (k : ℕ) → k ≤ K → SVOGSState X Y
  | 0, _ => SVOGSState.init z₀
  | k + 1, hk =>
    let st := svogsTraj z₀ solver ω k (Nat.le_of_succ_le hk)
    let step := ω ⟨k, hk⟩
    st.step solver step.1 step.2

@[simp, grind =]
theorem svogsTraj_zero {X Y : Type*} {n b K : ℕ} (z₀ : SaddleSpace X Y)
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (ω : SVOGSOutcome n b K) (h0 : 0 ≤ K) :
    svogsTraj z₀ solver ω 0 h0 = SVOGSState.init z₀ := rfl

@[simp, grind =]
theorem svogsTraj_succ {X Y : Type*} {n b K : ℕ} (z₀ : SaddleSpace X Y)
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (ω : SVOGSOutcome n b K) (k : ℕ) (hk : k + 1 ≤ K) :
    svogsTraj z₀ solver ω (k + 1) hk =
      (svogsTraj z₀ solver ω k (Nat.le_of_succ_le hk)).step solver
        (ω ⟨k, hk⟩).1 (ω ⟨k, hk⟩).2 := rfl

/-- Exact tower-property recursion for `svogsExp` over horizon `K + 1`. -/
theorem svogsExp_succ {n b K : ℕ} (p : ℝ) (φ : SVOGSOutcome n b (K + 1) → ℝ) :
    svogsExp p φ =
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        uniformBatchExp (fun S : Fin b → Fin n ↦
          p * φ (Fin.snoc ω (S, true)) + (1 - p) * φ (Fin.snoc ω (S, false)))) := by
  let e : SVOGSOutcome n b (K + 1) ≃ SVOGSOutcome n b K × ((Fin b → Fin n) × Bool) :=
    { toFun := fun ω ↦ (Fin.init ω, ω (Fin.last K))
      invFun := fun ⟨ω, last⟩ ↦ Fin.snoc ω last
      left_inv := fun ω ↦ Fin.snoc_init_self ω
      right_inv := fun ⟨ω, last⟩ ↦ by
        apply Prod.ext
        · funext k; simp [Fin.init, Fin.snoc_castSucc]
        · simp [Fin.snoc_last] }
  rw [svogsExp_def, svogsExp_def]
  have hsum : ∑ ω : SVOGSOutcome n b (K + 1), svogsOutcomeProb p ω * φ ω =
      ∑ q : SVOGSOutcome n b K × ((Fin b → Fin n) × Bool),
        svogsOutcomeProb p (Fin.snoc q.1 q.2) * φ (Fin.snoc q.1 q.2) :=
    Fintype.sum_equiv e _ _ (fun ω ↦ by simp [e, Fin.snoc_init_self])
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Fintype.sum_prod_type, uniformBatchExp_def, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Fintype.sum_bool]
  have hprob : ∀ upd : Bool,
      svogsOutcomeProb p (Fin.snoc ω (S, upd)) =
        svogsOutcomeProb p ω * (((n : ℝ) ^ b)⁻¹ * (if upd then p else 1 - p)) := by
    intro upd
    rw [svogsOutcomeProb_def, svogsOutcomeProb_def, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ by simp [Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  rw [hprob true, hprob false]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Total probability mass of `svogsOutcomeProb` equals `1` for $n \ge 1$. -/
theorem svogsExp_const_one {n b K : ℕ} (hn : 0 < n) (p : ℝ) :
    svogsExp (n := n) (b := b) (K := K) p (fun _ ↦ (1 : ℝ)) = 1 := by
  induction K with
  | zero =>
    rw [svogsExp_def]
    have huniq : ∀ ω : SVOGSOutcome n b 0, svogsOutcomeProb p ω = 1 := fun ω ↦ by
      simp [svogsOutcomeProb_def]
    simp only [huniq, mul_one, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (SVOGSOutcome n b 0) = 1 := by
      rw [Fintype.card_fun, Fintype.card_fin, pow_zero]
    rw [hcard, one_nsmul]
  | succ m ih =>
    rw [svogsExp_succ]
    have hinner : ∀ _ω : SVOGSOutcome n b m,
        uniformBatchExp (fun _S : Fin b → Fin n ↦ p * 1 + (1 - p) * 1) = 1 := by
      intro _
      have hnb : ((n : ℝ) ^ b) ≠ 0 := pow_ne_zero b (Nat.cast_pos.mpr hn).ne'
      rw [uniformBatchExp_def, smul_eq_mul]
      have h1 : (fun _S : Fin b → Fin n ↦ p * 1 + (1 - p) * 1) = fun _ ↦ (1 : ℝ) := by
        ext _; ring
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, inv_mul_cancel₀ hnb]
    have hfun : (fun ω : SVOGSOutcome n b m ↦
        uniformBatchExp (fun _S : Fin b → Fin n ↦ p * 1 + (1 - p) * 1)) = fun _ ↦ (1 : ℝ) :=
      funext hinner
    rw [hfun]
    exact ih

/-- Prefix invariance of `svogsTraj`: extending a trajectory by a new step `(S, upd)` leaves all
earlier states `k ≤ m` unchanged, and advances state `m + 1` via `SVOGSState.step`. -/
theorem svogsTraj_snoc_prefix {X Y : Type*} {n b m : ℕ} (z₀ : SaddleSpace X Y)
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (ω : SVOGSOutcome n b m) (S : Fin b → Fin n) (upd : Bool)
    (k : ℕ) (hk : k ≤ m) :
    svogsTraj z₀ solver (Fin.snoc ω (S, upd)) k (Nat.le_trans hk (Nat.le_succ m)) =
      svogsTraj z₀ solver ω k hk := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [svogsTraj_succ]
    rw [ih (Nat.le_of_succ_le hk)]
    have hfin : (⟨j, Nat.lt_succ_of_lt hk⟩ : Fin (m + 1)) = (⟨j, hk⟩ : Fin m).castSucc := rfl
    rw [hfin, Fin.snoc_castSucc]

/-- Final step formula for `svogsTraj` on `Fin.snoc ω (S, upd)`. -/
theorem svogsTraj_snoc_last {X Y : Type*} {n b m : ℕ} (z₀ : SaddleSpace X Y)
    (solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y)
    (ω : SVOGSOutcome n b m) (S : Fin b → Fin n) (upd : Bool) :
    svogsTraj z₀ solver (Fin.snoc ω (S, upd)) (m + 1) le_rfl =
      (svogsTraj z₀ solver ω m le_rfl).step solver S upd := by
  simp only [svogsTraj_succ]
  rw [svogsTraj_snoc_prefix z₀ solver ω S upd m le_rfl]
  have hlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hlast, Fin.snoc_last]

/-- The Algorithm-1-aligned Lyapunov potential evaluated at a state `st : SVOGSState X Y`. -/
noncomputable def stateLyapunovAligned {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (G : SaddleSpace X Y → SaddleSpace X Y)
    (η μ γ p : ℝ) (zStar : SaddleSpace X Y) (st : SVOGSState X Y) : ℝ :=
  lyapunovAligned G η μ γ p zStar st.zCurr st.zPrev st.wPrev st.wCurr

/-- Definitional unfolding of `stateLyapunovAligned`. -/
theorem stateLyapunovAligned_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (G : SaddleSpace X Y → SaddleSpace X Y)
    (η μ γ p : ℝ) (zStar : SaddleSpace X Y) (st : SVOGSState X Y) :
    stateLyapunovAligned G η μ γ p zStar st =
      lyapunovAligned G η μ γ p zStar st.zCurr st.zPrev st.wPrev st.wCurr := rfl

/-- Initial value of `stateLyapunovAligned` at `SVOGSState.init z₀`. -/
theorem stateLyapunovAligned_init {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (G : SaddleSpace X Y → SaddleSpace X Y)
    (η μ γ p : ℝ) (zStar z₀ : SaddleSpace X Y) :
    stateLyapunovAligned G η μ γ p zStar (SVOGSState.init z₀) =
      ((1 - γ) / η + μ / 2 + (2 * γ + η * μ) / (2 * p * η)) * ‖z₀ - zStar‖ ^ 2 := by
  simp only [stateLyapunovAligned_def, SVOGSState.init_zCurr, SVOGSState.init_zPrev,
    SVOGSState.init_wPrev, SVOGSState.init_wCurr, lyapunovAligned_def, sub_self, inner_zero_left,
    norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
  ring

end ProcessCore

end Papers.arxiv_2405_16126
