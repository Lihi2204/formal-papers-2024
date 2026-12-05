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

public import Papers.arxiv_2405_16126.SVOGSLyapunov

/-!
# Convex-Concave Auxiliary Bounds (Lemma 7 and Martingale Supremum Tools)

Auxiliary bounds supporting Theorem 1 for SVOGS in the
convex-concave setting:

- `Papers.arxiv_2405_16126.svogs_cc_drift_bound`: Lemma `\label{lem:thm1prooflem1}` (one-step
  variational drift bound in the convex-concave setting).
- `Papers.arxiv_2405_16126.svogsExp_sSup_sum_inner_le`: finite-branch martingale supremum
  inequality over `SVOGSOutcome` trajectories.
- `Papers.arxiv_2405_16126.svogsExp_inner_zero_of_prefix_mean_zero`: conditional orthogonality
  for zero-mean prefix-adapted increments.
- `Papers.arxiv_2405_16126.ccPointwisePotential`,
  `Papers.arxiv_2405_16126.ccPointwisePotential_init`,
  `Papers.arxiv_2405_16126.ccPointwisePotential_nonneg`,
  `Papers.arxiv_2405_16126.svogs_cc_pathwise_step`: pointwise reference potential $\Psi^k(z)$
  and pathwise one-step variational descent inequality.
- `Papers.arxiv_2405_16126.svogs_cc_params_valid`, `Papers.arxiv_2405_16126.ccZeta`,
  `Papers.arxiv_2405_16126.ccZeta_pos`: Theorem 1 parameter schedule validity and subproblem
  accuracy threshold `\label{value-zeta}`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Section 4.1 (`\label{thm:convergenceSVOGScc}` parameter schedule, lines 470–475).
- Appendix C.2 (`\label{lem:thm1prooflem1}`, lines 1109–1220).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 1–2) for snapshot alignment
in $e_2(z, k)$ and the convex-concave subproblem tolerance. Proof note for Lemma
`\label{lem:thm1prooflem2}`: splitting $\hat{u}^k - z = (\hat{u}^k - z^k) + (z^k - z)$ in
$e_{11}, e_{12}$ keeps the martingale difference paired with $\mathcal{F}_k$-measurable $z^k - z$
while bounding the correlated $\hat{u}^k - z^k$ term via Young's inequality.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Auxiliary Lemmas for Theorem 1 (`lem:thm1prooflem1`, `lem:thm1prooflem2`) -/

section ConvexConcaveAux

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Lemma 7** — deterministic variational drift inequality for an
arbitrary reference point $z \in \mathcal{Z}$ in the convex-concave setting:
for an $L$-smooth family $\{F_i\}$ with $\delta$-Lipschitz server difference $G = F - F_0$,
diameter bound $D$, operator norm bound $D_F$ on $\mathcal{Z}$, and $\eta > 0$,
$$-2\langle \mathbb{E}_k[\delta^k] + F_0(\hat{u}), \hat{u} - z \rangle
  \le 2 \langle F(u), z - u \rangle
    + (12 L D + 6 D_F)\|\hat{u} - u\| + 16\eta\delta^2 \|\hat{u} - u\|^2
    + \frac{1}{16\eta}\|z^k - u\|^2
    - 2\langle G(z^k) - G(u), u - z \rangle
    + \frac{1}{2\eta}\|z^k - \hat{u}\|^2
    + 2\eta\delta^2\alpha^2\|z^k - z^{k-1}\|^2
    - 2\alpha\langle G(z^k) - G(z^{k-1}), z^k - z \rangle.$$ -/
theorem svogs_cc_drift_bound
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {L δ η α D D_F : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) (hη : 0 < η) (hD : 0 ≤ D) (hDF : 0 ≤ D_F)
    (hF_smooth : IsSmoothOp (avgOp F) L)
    (hF0_smooth : IsSmoothOp (F ⟨0, hn⟩) L)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (z zCurr zPrev uHat u : SaddleSpace X Y)
    (h_uHat_z : ‖uHat - z‖ ≤ D)
    (h_Fu : ‖avgOp F u‖ ≤ D_F) :
    -2 * inner ℝ (svogsDeltaMean hn F α zCurr zPrev + F ⟨0, hn⟩ uHat) (uHat - z) ≤
      2 * inner ℝ (avgOp F u) (z - u) +
      (12 * L * D + 6 * D_F) * ‖uHat - u‖ +
      16 * η * δ ^ 2 * ‖uHat - u‖ ^ 2 +
      (16 * η)⁻¹ * ‖zCurr - u‖ ^ 2 -
      2 * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F u) (u - z) +
      (2 * η)⁻¹ * ‖zCurr - uHat‖ ^ 2 +
      2 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 -
      2 * α * inner ℝ (avgDiffOp hn F zCurr - avgDiffOp hn F zPrev) (zCurr - z) := by
  set G := avgDiffOp hn F
  have hsplit :
      svogsDeltaMean hn F α zCurr zPrev + F ⟨0, hn⟩ uHat =
      (G u - G uHat) + avgOp F uHat + (G zCurr - G u) + α • (G zCurr - G zPrev) := by
    simp only [svogsDeltaMean_def, G, avgDiffOp_def]; abel
  have hid :
      -2 * inner ℝ (svogsDeltaMean hn F α zCurr zPrev + F ⟨0, hn⟩ uHat) (uHat - z) =
      -2 * inner ℝ (G u - G uHat) (uHat - z) -
      2 * inner ℝ (avgOp F uHat) (uHat - z) -
      2 * inner ℝ (G zCurr - G u) (uHat - u) -
      2 * inner ℝ (G zCurr - G u) (u - z) -
      2 * α * inner ℝ (G zCurr - G zPrev) (uHat - zCurr) -
      2 * α * inner ℝ (G zCurr - G zPrev) (zCurr - z) := by
    rw [hsplit, inner_add_left, inner_add_left, inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    have h1 : inner ℝ (G zCurr - G u) (uHat - z) =
        inner ℝ (G zCurr - G u) (uHat - u) + inner ℝ (G zCurr - G u) (u - z) := by
      rw [← inner_add_right]; congr 1; abel
    have h2 : inner ℝ (G zCurr - G zPrev) (uHat - z) =
        inner ℝ (G zCurr - G zPrev) (uHat - zCurr) + inner ℝ (G zCurr - G zPrev) (zCurr - z) := by
      rw [← inner_add_right]; congr 1; abel
    rw [h1, h2]; ring
  rw [hid]
  -- Term 1: -2 <G u - G uHat, uHat - z> <= 4 L D ‖uHat - u‖
  have ht1 : -2 * inner ℝ (G u - G uHat) (uHat - z) ≤ 4 * L * D * ‖uHat - u‖ := by
    have hcs : -inner ℝ (G u - G uHat) (uHat - z) ≤ ‖G u - G uHat‖ * ‖uHat - z‖ :=
      le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
    have hGlip : ‖G u - G uHat‖ ≤ 2 * L * ‖uHat - u‖ := by
      have hsub : G u - G uHat = (avgOp F u - avgOp F uHat) - (F ⟨0, hn⟩ u - F ⟨0, hn⟩ uHat) := by
        simp only [G, avgDiffOp_def]; abel
      rw [hsub]
      calc ‖(avgOp F u - avgOp F uHat) - (F ⟨0, hn⟩ u - F ⟨0, hn⟩ uHat)‖
          ≤ ‖avgOp F u - avgOp F uHat‖ + ‖F ⟨0, hn⟩ u - F ⟨0, hn⟩ uHat‖ := norm_sub_le _ _
        _ ≤ L * ‖u - uHat‖ + L * ‖u - uHat‖ := add_le_add (hF_smooth u uHat) (hF0_smooth u uHat)
        _ = 2 * L * ‖uHat - u‖ := by rw [norm_sub_rev u uHat]; ring
    have hnn1 : 0 ≤ ‖G u - G uHat‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖uHat - z‖ := norm_nonneg _
    nlinarith
  -- Term 2: -2 <F uHat, uHat - z> <= 2 <F u, z - u> + (8 L D + 6 D_F) ‖uHat - u‖
  have ht2 : -2 * inner ℝ (avgOp F uHat) (uHat - z) ≤
      2 * inner ℝ (avgOp F u) (z - u) + (8 * L * D + 6 * D_F) * ‖uHat - u‖ := by
    have hdec : -inner ℝ (avgOp F uHat) (uHat - z) =
        inner ℝ (avgOp F u) (z - u) - inner ℝ (avgOp F uHat - avgOp F u) (uHat - z) -
        inner ℝ (avgOp F u) (uHat - u) := by
      have h1 : uHat - z = (uHat - u) + (u - z) := by abel
      have h2 : avgOp F uHat = (avgOp F uHat - avgOp F u) + avgOp F u := by abel
      have hneg : inner ℝ (avgOp F u) (u - z) = -inner ℝ (avgOp F u) (z - u) := by
        rw [← inner_neg_right, neg_sub]
      calc -inner ℝ (avgOp F uHat) (uHat - z)
          = -inner ℝ ((avgOp F uHat - avgOp F u) + avgOp F u) (uHat - z) := by rw [← h2]
        _ = -inner ℝ (avgOp F uHat - avgOp F u) (uHat - z) -
            inner ℝ (avgOp F u) ((uHat - u) + (u - z)) := by
            rw [inner_add_left, ← h1]; ring
        _ = -inner ℝ (avgOp F uHat - avgOp F u) (uHat - z) -
            inner ℝ (avgOp F u) (uHat - u) - inner ℝ (avgOp F u) (u - z) := by
            rw [inner_add_right]; ring
        _ = inner ℝ (avgOp F u) (z - u) - inner ℝ (avgOp F uHat - avgOp F u) (uHat - z) -
            inner ℝ (avgOp F u) (uHat - u) := by rw [hneg]; ring
    have ha : -inner ℝ (avgOp F uHat - avgOp F u) (uHat - z) ≤ L * D * ‖uHat - u‖ := by
      have hcs := le_trans (neg_le_abs _)
        (abs_real_inner_le_norm (avgOp F uHat - avgOp F u) (uHat - z))
      have hlip := hF_smooth uHat u
      have hnn := norm_nonneg (avgOp F uHat - avgOp F u)
      have hnn2 := norm_nonneg (uHat - z)
      nlinarith
    have hb : -inner ℝ (avgOp F u) (uHat - u) ≤ D_F * ‖uHat - u‖ := by
      have hcs := le_trans (neg_le_abs _) (abs_real_inner_le_norm (avgOp F u) (uHat - u))
      have hnn := norm_nonneg (uHat - u)
      nlinarith
    have hnn_err : 0 ≤ ‖uHat - u‖ := norm_nonneg _
    have hLD_nn : 0 ≤ L * D := mul_nonneg hL hD
    nlinarith
  -- Term 3: -2 <G zCurr - G u, uHat - u> <= (16 η)⁻¹ ‖zCurr - u‖² + 16 η δ² ‖uHat - u‖²
  have ht3 : -2 * inner ℝ (G zCurr - G u) (uHat - u) ≤
      (16 * η)⁻¹ * ‖zCurr - u‖ ^ 2 + 16 * η * δ ^ 2 * ‖uHat - u‖ ^ 2 := by
    have hy := neg_two_inner_le_young (G zCurr - G u) (uHat - u)
      (c := (16 * η * δ ^ 2)⁻¹) (by positivity)
    rw [inv_inv] at hy
    have hlip := hG zCurr u
    have hsq : ‖G zCurr - G u‖ ^ 2 ≤ δ ^ 2 * ‖zCurr - u‖ ^ 2 := by
      nlinarith [norm_nonneg (G zCurr - G u)]
    have hmul : (16 * η * δ ^ 2)⁻¹ * ‖G zCurr - G u‖ ^ 2 ≤ (16 * η)⁻¹ * ‖zCurr - u‖ ^ 2 := by
      have hpos : 0 ≤ (16 * η * δ ^ 2)⁻¹ := by positivity
      calc (16 * η * δ ^ 2)⁻¹ * ‖G zCurr - G u‖ ^ 2
          ≤ (16 * η * δ ^ 2)⁻¹ * (δ ^ 2 * ‖zCurr - u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hpos
        _ = (16 * η)⁻¹ * ‖zCurr - u‖ ^ 2 := by field_simp [hη.ne', hδ.ne']
    linarith
  -- Term 5: -2 α <G zCurr - G zPrev, uHat - zCurr>
  --         <= (2 η)⁻¹ ‖zCurr - uHat‖² + 2 η δ² α² ‖zCurr - zPrev‖²
  have ht5 : -2 * α * inner ℝ (G zCurr - G zPrev) (uHat - zCurr) ≤
      (2 * η)⁻¹ * ‖zCurr - uHat‖ ^ 2 + 2 * η * δ ^ 2 * α ^ 2 * ‖zCurr - zPrev‖ ^ 2 := by
    have hsmul : -2 * α * inner ℝ (G zCurr - G zPrev) (uHat - zCurr) =
        -2 * inner ℝ (α • (G zCurr - G zPrev)) (uHat - zCurr) := by
      rw [inner_smul_left]; simp only [conj_trivial]; ring
    rw [hsmul]
    have hy := neg_two_inner_le_young (α • (G zCurr - G zPrev)) (uHat - zCurr)
      (c := 2 * η) (by positivity)
    have hlip := hG zCurr zPrev
    have hnorm : ‖α • (G zCurr - G zPrev)‖ ^ 2 ≤ α ^ 2 * δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq : ‖G zCurr - G zPrev‖ ^ 2 ≤ δ ^ 2 * ‖zCurr - zPrev‖ ^ 2 := by
        nlinarith [norm_nonneg (G zCurr - G zPrev)]
      nlinarith [sq_nonneg α]
    have hrev : ‖uHat - zCurr‖ ^ 2 = ‖zCurr - uHat‖ ^ 2 := by rw [norm_sub_rev]
    rw [hrev] at hy
    nlinarith
  linarith

/-- Finite-branch martingale supremum bound over `SVOGSOutcome n b K` for any adapted martingale
difference sequence `r : (k : Fin K) → SVOGSOutcome n b K → SaddleSpace X Y` satisfying zero
conditional expectation given the prefix up to `k`:
$$\mathbb{E}\Bigl[\sup_{z \in Z} \sum_{k=0}^{K-1} \langle r_k, z \rangle\Bigr]
  \le \frac{\beta}{2} R^2 + \frac{1}{2\beta} \sum_{k=0}^{K-1} \mathbb{E}[\|r_k\|^2].$$ -/
theorem svogsExp_sSup_sum_inner_le {n b K : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : Fin K → SVOGSOutcome n b K → SaddleSpace X Y)
    (z₀ : SaddleSpace X Y) {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty)
    {Rsq β : ℝ} (hRsq : ∀ z ∈ Z, ‖z₀ - z‖ ^ 2 ≤ Rsq) (hβ : 0 < β)
    (hsum_prob : svogsExp p (fun _ : SVOGSOutcome n b K ↦ (1 : ℝ)) = 1)
    (horth : ∀ (k : Fin K),
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        inner ℝ (r k ω)
          (auxMirrorSeq z₀ β (fun j ↦ if hj : j < K then r ⟨j, hj⟩ ω else 0) k.val)) = 0) :
    svogsExp p (fun ω : SVOGSOutcome n b K ↦
      sSup ((fun z ↦ ∑ k : Fin K, inner ℝ (r k ω) z) '' Z)) ≤
      (β / 2) * Rsq +
      (2 * β)⁻¹ * ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦ ‖r k ω‖ ^ 2) := by
  let rExt : SVOGSOutcome n b K → ℕ → SaddleSpace X Y :=
    fun ω j ↦ if hj : j < K then r ⟨j, hj⟩ ω else 0
  have hpoint : ∀ ω : SVOGSOutcome n b K,
      sSup ((fun z ↦ ∑ k : Fin K, inner ℝ (r k ω) z) '' Z) ≤
        (β / 2) * Rsq +
        (2 * β)⁻¹ * ∑ k : Fin K, ‖r k ω‖ ^ 2 +
        ∑ k : Fin K, inner ℝ (r k ω) (auxMirrorSeq z₀ β (rExt ω) k.val) := by
    intro ω
    refine csSup_le (hZ_ne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 := sum_inner_le_of_auxMirrorSeq z₀ z hβ (rExt ω) K
    have hfin1 : ∑ k ∈ Finset.range K, inner ℝ (rExt ω k) z =
        ∑ k : Fin K, inner ℝ (r k ω) z := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ inner ℝ (rExt ω j) z) K]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [rExt, k.isLt]
    have hfin2 : ∑ k ∈ Finset.range K, ‖rExt ω k‖ ^ 2 = ∑ k : Fin K, ‖r k ω‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ‖rExt ω j‖ ^ 2) K]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [rExt, k.isLt]
    have hfin3 : ∑ k ∈ Finset.range K, inner ℝ (rExt ω k) (auxMirrorSeq z₀ β (rExt ω) k) =
        ∑ k : Fin K, inner ℝ (r k ω) (auxMirrorSeq z₀ β (rExt ω) k.val) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun j ↦ inner ℝ (rExt ω j) (auxMirrorSeq z₀ β (rExt ω) j)) K]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [rExt, k.isLt]
    rw [hfin1, hfin2, hfin3] at h1
    have h2 : (β / 2) * ‖z₀ - z‖ ^ 2 ≤ (β / 2) * Rsq :=
      mul_le_mul_of_nonneg_left (hRsq z hz) (by positivity)
    linarith
  have hmono :
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        sSup ((fun z ↦ ∑ k : Fin K, inner ℝ (r k ω) z) '' Z)) ≤
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        (β / 2) * Rsq +
        (2 * β)⁻¹ * ∑ k : Fin K, ‖r k ω‖ ^ 2 +
        ∑ k : Fin K, inner ℝ (r k ω) (auxMirrorSeq z₀ β (rExt ω) k.val)) := by
    rw [svogsExp_def, svogsExp_def]
    exact Finset.sum_le_sum fun ω _ ↦
      mul_le_mul_of_nonneg_left (hpoint ω) (svogsOutcomeProb_nonneg hp0 hp1 ω)
  have hexpand :
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        (β / 2) * Rsq +
        (2 * β)⁻¹ * ∑ k : Fin K, ‖r k ω‖ ^ 2 +
        ∑ k : Fin K, inner ℝ (r k ω) (auxMirrorSeq z₀ β (rExt ω) k.val)) =
      (β / 2) * Rsq * svogsExp p (fun _ : SVOGSOutcome n b K ↦ (1 : ℝ)) +
      (2 * β)⁻¹ * ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦ ‖r k ω‖ ^ 2) +
      ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
        inner ℝ (r k ω) (auxMirrorSeq z₀ β (rExt ω) k.val)) := by
    simp only [svogsExp_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun ω _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    · rw [Finset.sum_comm]
  rw [hexpand, hsum_prob, mul_one] at hmono
  have hzero : ∑ k : Fin K, svogsExp p (fun ω : SVOGSOutcome n b K ↦
      inner ℝ (r k ω) (auxMirrorSeq z₀ β (rExt ω) k.val)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ horth k
  linarith

/-- Helper: if a random vector `r` at round `k` has zero conditional expectation over step `k`'s
randomness `(S_k, upd_k)` given the prefix `0..k-1`, then its inner product with any
prefix-measurable vector `v` (depending only on `0..k-1`) has zero total expectation under
`svogsExp`. -/
theorem svogsExp_inner_zero_of_prefix_mean_zero {n b K : ℕ} (hn : 0 < n) (p : ℝ) (k : Fin K)
    (r : SVOGSOutcome n b K → SaddleSpace X Y)
    (v : SVOGSOutcome n b K → SaddleSpace X Y)
    (hv_prefix : ∀ ω₁ ω₂ : SVOGSOutcome n b K,
      (∀ j : Fin K, j.val < k.val → ω₁ j = ω₂ j) → v ω₁ = v ω₂)
    (hcond_zero : ∀ ω : SVOGSOutcome n b K,
      uniformBatchExp (fun S : Fin b → Fin n ↦
        p • r (Function.update ω k (S, true)) +
        (1 - p) • r (Function.update ω k (S, false))) = 0) :
    svogsExp p (fun ω ↦ inner ℝ (r ω) (v ω)) = 0 := by
  let e : SVOGSOutcome n b K ≃
      ({j : Fin K // j ≠ k} → (Fin b → Fin n) × Bool) × ((Fin b → Fin n) × Bool) :=
    { toFun := fun ω ↦ (fun ⟨j, _⟩ ↦ ω j, ω k)
      invFun := fun ⟨f, s⟩ j ↦ if hj : j = k then s else f ⟨j, hj⟩
      left_inv := fun ω ↦ by
        funext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨f, s⟩ ↦ by
        apply Prod.ext
        · funext ⟨j, hj⟩
          simp [hj]
        · simp }
  rw [svogsExp_def]
  have hsum_eq : ∑ ω : SVOGSOutcome n b K, svogsOutcomeProb p ω * inner ℝ (r ω) (v ω) =
      ∑ q : ({j : Fin K // j ≠ k} → (Fin b → Fin n) × Bool) × ((Fin b → Fin n) × Bool),
        svogsOutcomeProb p (e.symm q) * inner ℝ (r (e.symm q)) (v (e.symm q)) :=
    Fintype.sum_equiv e _ _ (fun ω ↦ by simp [e.symm_apply_apply])
  rw [hsum_eq, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  let s₀ : (Fin b → Fin n) × Bool := (fun _ ↦ ⟨0, hn⟩, true)
  set base : SVOGSOutcome n b K := e.symm (f, s₀)
  have hupd_eq : ∀ s : (Fin b → Fin n) × Bool,
      e.symm (f, s) = Function.update base k s := by
    intro s
    funext j
    by_cases hj : j = k
    · subst hj; simp [e, base]
    · simp [e, base, hj]
  have hv_const : ∀ s : (Fin b → Fin n) × Bool, v (e.symm (f, s)) = v base := by
    intro s
    refine hv_prefix _ _ fun j hjlt ↦ ?_
    have hne : j ≠ k := fun h ↦ by subst h; omega
    simp [e, base, hne]
  let restProb : ℝ :=
    ∏ j ∈ Finset.univ.erase k, ((n : ℝ) ^ b)⁻¹ * (if (base j).2 then p else 1 - p)
  have hprob_split : ∀ s : (Fin b → Fin n) × Bool,
      svogsOutcomeProb p (e.symm (f, s)) =
        restProb * (((n : ℝ) ^ b)⁻¹ * (if s.2 then p else 1 - p)) := by
    intro s
    rw [svogsOutcomeProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ k := Finset.ne_of_mem_erase hj
      simp [e, base, hne]
    · simp [e]
  simp_rw [hv_const, hprob_split, hupd_eq]
  rw [Fintype.sum_prod_type]
  have hbool : ∀ S : Fin b → Fin n,
      ∑ upd : Bool,
        restProb * (((n : ℝ) ^ b)⁻¹ * (if upd then p else 1 - p)) *
          inner ℝ (r (Function.update base k (S, upd))) (v base) =
      restProb * (((n : ℝ) ^ b)⁻¹ *
        inner ℝ (p • r (Function.update base k (S, true)) +
                 (1 - p) • r (Function.update base k (S, false))) (v base)) := by
    intro S
    rw [Fintype.sum_bool, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, ↓reduceIte, Bool.false_eq_true]
    ring
  simp_rw [hbool, ← Finset.mul_sum, ← sum_inner]
  have hinner_smul : ((n : ℝ) ^ b)⁻¹ *
      inner ℝ (∑ S : Fin b → Fin n,
        (p • r (Function.update base k (S, true)) +
         (1 - p) • r (Function.update base k (S, false)))) (v base) =
      inner ℝ (uniformBatchExp (fun S : Fin b → Fin n ↦
        p • r (Function.update base k (S, true)) +
        (1 - p) • r (Function.update base k (S, false)))) (v base) := by
    rw [uniformBatchExp_def, inner_smul_left]
    simp [conj_trivial]
  rw [hinner_smul, hcond_zero base, inner_zero_left, mul_zero]

end ConvexConcaveAux

/-! ### Theorem 1 (`thm:convergenceSVOGScc`), Corollaries 1 & 2, and Appendix G -/

section MainConvergenceAndComplexity

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Pointwise potential $\Psi_k(z)$ for the convex-concave variational bound at arbitrary
$z \in \mathcal{Z}$:
$$\Psi_k(z) := (1 - \gamma)\|z^k - z\|^2 + \frac{\gamma}{p}\|w^k - z\|^2
  + \frac{1}{16}\|z^k - z^{k-1}\|^2 + 2\eta\langle G(z^{k-1}) - G(z^k), z^k - z \rangle.$$ -/
noncomputable def ccPointwisePotential (G : SaddleSpace X Y → SaddleSpace X Y)
    (η γ p : ℝ) (z : SaddleSpace X Y) (st : SVOGSState X Y) : ℝ :=
  (1 - γ) * ‖st.zCurr - z‖ ^ 2 +
  (γ / p) * ‖st.wCurr - z‖ ^ 2 +
  (1 / 16 : ℝ) * ‖st.zCurr - st.zPrev‖ ^ 2 +
  2 * η * inner ℝ (G st.zPrev - G st.zCurr) (st.zCurr - z)

/-- Initial value of `ccPointwisePotential` at `SVOGSState.init z₀`:
$\Psi_0(z) = (1 - \gamma + \gamma / p)\|z^0 - z\|^2$. -/
theorem ccPointwisePotential_init (G : SaddleSpace X Y → SaddleSpace X Y)
    (η γ p : ℝ) (z z₀ : SaddleSpace X Y) :
    ccPointwisePotential G η γ p z (SVOGSState.init z₀) =
      (1 - γ + γ / p) * ‖z₀ - z‖ ^ 2 := by
  simp only [ccPointwisePotential, SVOGSState.init_zCurr, SVOGSState.init_zPrev,
    SVOGSState.init_wCurr, sub_self, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, inner_zero_left]
  ring

/-- Non-negativity of `ccPointwisePotential` whenever $\eta \le 1/(32\delta)$ and $\gamma \le 1/8$.
-/
theorem ccPointwisePotential_nonneg {G : SaddleSpace X Y → SaddleSpace X Y} {δ η γ p : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹) (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp : 0 < p)
    (hG : ∀ z₁ z₂, ‖G z₁ - G z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (z : SaddleSpace X Y) (st : SVOGSState X Y) :
    0 ≤ ccPointwisePotential G η γ p z st := by
  have hcross := lyapunov_cross_term_ge hδ hη hηδ hG z st.zCurr st.zPrev
  have hmul := mul_le_mul_of_nonneg_left hcross hη.le
  have h1 : η * (-(16 * η)⁻¹ * ‖st.zCurr - z‖ ^ 2) = -(1 / 16 : ℝ) * ‖st.zCurr - z‖ ^ 2 := by
    field_simp [hη.ne']
  have h2 : η * (2 * inner ℝ (G st.zPrev - G st.zCurr) (st.zCurr - z) +
      (64 * η)⁻¹ * ‖st.zCurr - st.zPrev‖ ^ 2) =
      2 * η * inner ℝ (G st.zPrev - G st.zCurr) (st.zCurr - z) +
      (1 / 64 : ℝ) * ‖st.zCurr - st.zPrev‖ ^ 2 := by
    field_simp [hη.ne']
  rw [h1, h2] at hmul
  rw [ccPointwisePotential]
  have hw_nn : 0 ≤ (γ / p) * ‖st.wCurr - z‖ ^ 2 := by positivity
  have hz_nn : 0 ≤ ‖st.zCurr - z‖ ^ 2 := sq_nonneg _
  have hprev_nn : 0 ≤ ‖st.zCurr - st.zPrev‖ ^ 2 := sq_nonneg _
  nlinarith

private lemma svogs_cc_pathwise_combine
    {η γ p L D D_F δ uz uhz zc wc wn wuh uhzc uzc zdzp uuh uuh2 dm
     i_dm i_dmz i_dmf i_fu i_gz i_gp : ℝ} (hp0 : p ≠ 0)
    (h3p : uhz ≤ (1 - γ) * zc + γ * wc - γ * wuh - (1 - γ) * uhzc -
      2 * η * i_dm + i_dmz - 2 * η * i_dmf)
    (hvar_y : -2 * η * i_dm ≤ 8 * η ^ 2 * dm + (1 / 8 : ℝ) * uhzc)
    (hdrift : -2 * η * i_dmf ≤
      -2 * η * i_fu + (12 * η * L * D + 6 * η * D_F) * uuh + 16 * η ^ 2 * δ ^ 2 * uuh2 +
      (1 / 16 : ℝ) * uzc - 2 * η * i_gz + (1 / 2 : ℝ) * uhzc +
      2 * η ^ 2 * δ ^ 2 * zdzp + 2 * η * i_gp)
    (hcoeff_uhat : (-(1 - γ) + 1 / 8 + 1 / 2) * uhzc ≤ -(1 / 4 : ℝ) * uhzc)
    (hsplit_u : -(1 / 4 : ℝ) * uhzc ≤ -(1 / 8 : ℝ) * uzc + (1 / 4 : ℝ) * uuh2)
    (hu_z_rel : uz - 2 * D * uuh - (3 / 4 : ℝ) * uuh2 ≤ uhz)
    (h2ηδ : 2 * η ^ 2 * δ ^ 2 * zdzp ≤ (1 / 16 : ℝ) * zdzp)
    (hw_uhat_nn : 0 ≤ γ * wuh) :
    2 * η * i_fu ≤
      ((1 - γ) * zc + (γ / p) * wc + (1 / 16 : ℝ) * zdzp + 2 * η * i_gp) -
      ((1 - γ) * uz + (γ / p) * wn + (1 / 16 : ℝ) * uzc + 2 * η * i_gz) +
      8 * η ^ 2 * dm + i_dmz + (γ / p) * (wn - p * uz - (1 - p) * wc) +
      (12 * η * L * D + 6 * η * D_F + 2 * D) * uuh + (16 * η ^ 2 * δ ^ 2 + 1) * uuh2 := by
  have hsnap :
      γ * wc - uz = (γ / p) * wc - (1 - γ) * uz - (γ / p) * wn +
        (γ / p) * (wn - p * uz - (1 - p) * wc) := by
    field_simp [hp0]; ring
  linarith

/-- One-step pathwise variational inequality for an arbitrary reference point $z \in \mathcal{Z}$
in the convex-concave ($\alpha = 1$) setting (equations `\label{eq:211-main}`–`\label{eq:93-main}`
with the correlated $\hat{u}^k - z^k$ stochastic error term kept explicitly):
$$2\eta \langle F(u), u - z \rangle \le \Psi_k(z) - \Psi_{k+1}(z)
  + 8\eta^2 \|\delta^k - \mathbb{E}_k[\delta^k]\|^2
  + \langle 2\eta(\delta^k - \mathbb{E}_k[\delta^k]), z - z^k \rangle
  + \frac{\gamma}{p}\bigl(\|w^+ - z\|^2 - p\|u - z\|^2 - (1 - p)\|w^k - z\|^2\bigr)
  + (12\eta L D + 6\eta D_F + 2 D)\|\hat{u} - u\|
  + (16\eta^2\delta^2 + 1)\|\hat{u} - u\|^2.$$ -/
theorem svogs_cc_pathwise_step
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {L δ η γ p D D_F : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ) (hη : 0 < η) (hηδ : η ≤ (32 * δ)⁻¹)
    (hγ0 : 0 ≤ γ) (hγ8 : γ ≤ 1 / 8) (hp0 : 0 < p) (hD : 0 ≤ D) (hDF : 0 ≤ D_F)
    (hF_smooth : IsSmoothOp (avgOp F) L)
    (hF0_smooth : IsSmoothOp (F ⟨0, hn⟩) L)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (st : SVOGSState X Y) (deltaK uHat u wNext z : SaddleSpace X Y)
    (hopt : 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ uHat + uHat - (((1 - γ) • st.zCurr + γ • st.wCurr) - η • deltaK))
      (z - uHat))
    (h_uHat_z : ‖uHat - z‖ ≤ D)
    (h_u_z : ‖u - z‖ ≤ D)
    (h_Fu : ‖avgOp F u‖ ≤ D_F) :
    let G := avgDiffOp hn F
    let dMean := svogsDeltaMean hn F 1 st.zCurr st.zPrev
    let stNext : SVOGSState X Y := ⟨u, st.zCurr, st.wCurr, wNext⟩
    2 * η * inner ℝ (avgOp F u) (u - z) ≤
      ccPointwisePotential G η γ p z st - ccPointwisePotential G η γ p z stNext +
      8 * η ^ 2 * ‖deltaK - dMean‖ ^ 2 +
      inner ℝ ((2 * η) • (deltaK - dMean)) (z - st.zCurr) +
      (γ / p) * (‖wNext - z‖ ^ 2 - p * ‖u - z‖ ^ 2 - (1 - p) * ‖st.wCurr - z‖ ^ 2) +
      (12 * η * L * D + 6 * η * D_F + 2 * D) * ‖uHat - u‖ +
      (16 * η ^ 2 * δ ^ 2 + 1) * ‖uHat - u‖ ^ 2 := by
  intro G dMean stNext
  set zBar := (1 - γ) • st.zCurr + γ • st.wCurr
  have h24 : -2 * inner ℝ (zBar - uHat - η • deltaK) (uHat - z) ≤
      -2 * η * inner ℝ (F ⟨0, hn⟩ uHat) (uHat - z) := by
    have hneg : inner ℝ (η • F ⟨0, hn⟩ uHat + uHat - (zBar - η • deltaK)) (uHat - z) ≤ 0 := by
      have hsub : z - uHat = -(uHat - z) := by abel
      rw [hsub, inner_neg_right] at hopt; linarith
    have hsplit : η • F ⟨0, hn⟩ uHat + uHat - (zBar - η • deltaK) =
        η • F ⟨0, hn⟩ uHat - (zBar - uHat - η • deltaK) := by abel
    rw [hsplit, inner_sub_left, inner_smul_left] at hneg
    simp only [conj_trivial] at hneg
    linarith
  have hpar1 : ‖uHat - z‖ ^ 2 =
      ‖st.zCurr - z‖ ^ 2 + 2 * inner ℝ (uHat - st.zCurr) (uHat - z) - ‖uHat - st.zCurr‖ ^ 2 := by
    have heq : st.zCurr - z = (uHat - z) - (uHat - st.zCurr) := by abel
    have hns := norm_sub_sq_real (uHat - z) (uHat - st.zCurr)
    rw [← heq, real_inner_comm (uHat - st.zCurr) (uHat - z)] at hns
    linarith
  have hpar2 : 2 * inner ℝ (st.wCurr - st.zCurr) (uHat - z) =
      ‖st.wCurr - z‖ ^ 2 - ‖st.wCurr - uHat‖ ^ 2 - ‖st.zCurr - z‖ ^ 2 +
      ‖uHat - st.zCurr‖ ^ 2 := by
    have hw : ‖st.wCurr - z‖ ^ 2 =
        ‖st.wCurr - uHat‖ ^ 2 + 2 * inner ℝ (st.wCurr - uHat) (uHat - z) + ‖uHat - z‖ ^ 2 := by
      have heq : st.wCurr - z = (st.wCurr - uHat) + (uHat - z) := by abel
      have hna := norm_add_sq_real (st.wCurr - uHat) (uHat - z)
      rwa [← heq] at hna
    have hadd : inner ℝ (st.wCurr - st.zCurr) (uHat - z) =
        inner ℝ (st.wCurr - uHat) (uHat - z) + inner ℝ (uHat - st.zCurr) (uHat - z) := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  have hvec : uHat - st.zCurr =
      γ • (st.wCurr - st.zCurr) - η • deltaK - (zBar - uHat - η • deltaK) := by
    simp only [zBar, sub_smul, one_smul, smul_sub]; abel
  have h3p : ‖uHat - z‖ ^ 2 ≤
      (1 - γ) * ‖st.zCurr - z‖ ^ 2 + γ * ‖st.wCurr - z‖ ^ 2 - γ * ‖st.wCurr - uHat‖ ^ 2 -
      (1 - γ) * ‖uHat - st.zCurr‖ ^ 2 -
      2 * η * inner ℝ (deltaK - dMean) (uHat - st.zCurr) +
      inner ℝ ((2 * η) • (deltaK - dMean)) (z - st.zCurr) -
      2 * η * inner ℝ (dMean + F ⟨0, hn⟩ uHat) (uHat - z) := by
    have hinner_u : 2 * inner ℝ (uHat - st.zCurr) (uHat - z) =
        γ * (2 * inner ℝ (st.wCurr - st.zCurr) (uHat - z)) -
        2 * η * inner ℝ deltaK (uHat - z) -
        2 * inner ℝ (zBar - uHat - η • deltaK) (uHat - z) := by
      rw [hvec, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]; ring
    have hsplit_d : -2 * η * inner ℝ deltaK (uHat - z) -
        2 * η * inner ℝ (F ⟨0, hn⟩ uHat) (uHat - z) =
        -2 * η * inner ℝ (deltaK - dMean) (uHat - st.zCurr) +
        inner ℝ ((2 * η) • (deltaK - dMean)) (z - st.zCurr) -
        2 * η * inner ℝ (dMean + F ⟨0, hn⟩ uHat) (uHat - z) := by
      have h1 : inner ℝ deltaK (uHat - z) =
          inner ℝ (deltaK - dMean) (uHat - z) + inner ℝ dMean (uHat - z) := by
        rw [← inner_add_left]; congr 1; abel
      have h2 : inner ℝ (deltaK - dMean) (uHat - z) =
          inner ℝ (deltaK - dMean) (uHat - st.zCurr) -
          inner ℝ (deltaK - dMean) (z - st.zCurr) := by
        rw [← inner_sub_right]; congr 1; abel
      have h3 : inner ℝ ((2 * η) • (deltaK - dMean)) (z - st.zCurr) =
          2 * η * inner ℝ (deltaK - dMean) (z - st.zCurr) := by
        rw [inner_smul_left]; simp [conj_trivial]
      rw [h1, h2, h3, inner_add_left]
      ring
    have hid1 : ‖uHat - z‖ ^ 2 =
        (1 - γ) * ‖st.zCurr - z‖ ^ 2 + γ * ‖st.wCurr - z‖ ^ 2 - γ * ‖st.wCurr - uHat‖ ^ 2 -
        (1 - γ) * ‖uHat - st.zCurr‖ ^ 2 - 2 * η * inner ℝ deltaK (uHat - z) -
        2 * inner ℝ (zBar - uHat - η • deltaK) (uHat - z) := by
      rw [hpar1, hinner_u, hpar2]; ring
    rw [hid1]
    linarith [h24, hsplit_d]
  have hvar_y : -2 * η * inner ℝ (deltaK - dMean) (uHat - st.zCurr) ≤
      8 * η ^ 2 * ‖deltaK - dMean‖ ^ 2 + (1 / 8 : ℝ) * ‖uHat - st.zCurr‖ ^ 2 := by
    have hy := neg_two_inner_le_young (η • (deltaK - dMean)) (uHat - st.zCurr)
      (c := 8) (by norm_num)
    rw [inner_smul_left, norm_smul, Real.norm_of_nonneg hη.le, mul_pow] at hy
    simp only [conj_trivial] at hy
    linarith
  have hdrift_raw := svogs_cc_drift_bound (α := 1) hn hL hδ hη hD hDF hF_smooth hF0_smooth hG
    z st.zCurr st.zPrev uHat u h_uHat_z h_Fu
  simp only [one_pow, mul_one] at hdrift_raw
  have hdrift := mul_le_mul_of_nonneg_left hdrift_raw hη.le
  have hsimp_d : η * (2 * inner ℝ (avgOp F u) (z - u) +
      (12 * L * D + 6 * D_F) * ‖uHat - u‖ +
      16 * η * δ ^ 2 * ‖uHat - u‖ ^ 2 +
      (16 * η)⁻¹ * ‖st.zCurr - u‖ ^ 2 -
      2 * inner ℝ (G st.zCurr - G u) (u - z) +
      (2 * η)⁻¹ * ‖st.zCurr - uHat‖ ^ 2 +
      2 * η * δ ^ 2 * ‖st.zCurr - st.zPrev‖ ^ 2 -
      2 * inner ℝ (G st.zCurr - G st.zPrev) (st.zCurr - z)) =
      -2 * η * inner ℝ (avgOp F u) (u - z) +
      (12 * η * L * D + 6 * η * D_F) * ‖uHat - u‖ +
      16 * η ^ 2 * δ ^ 2 * ‖uHat - u‖ ^ 2 +
      (1 / 16 : ℝ) * ‖u - st.zCurr‖ ^ 2 -
      2 * η * inner ℝ (G st.zCurr - G u) (u - z) +
      (1 / 2 : ℝ) * ‖uHat - st.zCurr‖ ^ 2 +
      2 * η ^ 2 * δ ^ 2 * ‖st.zCurr - st.zPrev‖ ^ 2 +
      2 * η * inner ℝ (G st.zPrev - G st.zCurr) (st.zCurr - z) := by
    have hneg1 : inner ℝ (avgOp F u) (z - u) = -inner ℝ (avgOp F u) (u - z) := by
      rw [← inner_neg_right, neg_sub]
    have hneg2 : -inner ℝ (G st.zCurr - G st.zPrev) (st.zCurr - z) =
        inner ℝ (G st.zPrev - G st.zCurr) (st.zCurr - z) := by
      rw [← inner_neg_left, neg_sub]
    rw [hneg1, norm_sub_rev st.zCurr u, norm_sub_rev st.zCurr uHat]
    field_simp [hη.ne']
    linarith [congrArg (2 * η * ·) hneg2]
  rw [hsimp_d] at hdrift
  have hdrift_l : η * (-2 * inner ℝ (dMean + F ⟨0, hn⟩ uHat) (uHat - z)) =
      -2 * η * inner ℝ (dMean + F ⟨0, hn⟩ uHat) (uHat - z) := by ring
  rw [hdrift_l] at hdrift
  have hsplit_u : -(1 / 4 : ℝ) * ‖uHat - st.zCurr‖ ^ 2 ≤
      -(1 / 8 : ℝ) * ‖u - st.zCurr‖ ^ 2 + (1 / 4 : ℝ) * ‖uHat - u‖ ^ 2 := by
    have heq : u - st.zCurr = (uHat - st.zCurr) - (uHat - u) := by abel
    have htri : ‖u - st.zCurr‖ ≤ ‖uHat - st.zCurr‖ + ‖uHat - u‖ := by
      rw [heq]; exact norm_sub_le _ _
    nlinarith [norm_nonneg (u - st.zCurr), sq_nonneg (‖uHat - st.zCurr‖ - ‖uHat - u‖)]
  have hcoeff_uhat : (-(1 - γ) + 1 / 8 + 1 / 2) * ‖uHat - st.zCurr‖ ^ 2 ≤
      -(1 / 4 : ℝ) * ‖uHat - st.zCurr‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hu_z_rel : ‖u - z‖ ^ 2 - 2 * D * ‖uHat - u‖ - (3 / 4 : ℝ) * ‖uHat - u‖ ^ 2 ≤
      ‖uHat - z‖ ^ 2 := by
    have heq : uHat - z = (u - z) + (uHat - u) := by abel
    have hna := norm_add_sq_real (u - z) (uHat - u)
    rw [← heq] at hna
    have hcs : -inner ℝ (u - z) (uHat - u) ≤ D * ‖uHat - u‖ := by
      have h1 := le_trans (neg_le_abs _) (abs_real_inner_le_norm (u - z) (uHat - u))
      have h2 := mul_le_mul_of_nonneg_right h_u_z (norm_nonneg (uHat - u))
      linarith
    have hnn_err : 0 ≤ ‖uHat - u‖ ^ 2 := sq_nonneg _
    rw [hna]
    linarith
  have h2ηδ : 2 * η ^ 2 * δ ^ 2 * ‖st.zCurr - st.zPrev‖ ^ 2 ≤
      (1 / 16 : ℝ) * ‖st.zCurr - st.zPrev‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h32 : (0 : ℝ) < 32 * δ := by positivity
    have hηδ' : η * δ ≤ 1 / 32 := by
      have h1 := mul_le_mul_of_nonneg_right hηδ h32.le
      rw [inv_mul_cancel₀ h32.ne'] at h1
      linarith
    have hsq_le : (η * δ) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hη.le hδ.le) hηδ' 2
    calc 2 * η ^ 2 * δ ^ 2 = 2 * (η * δ) ^ 2 := by ring
      _ ≤ 2 * (1 / 32 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      _ ≤ 1 / 16 := by norm_num
  have hw_uhat_nn : 0 ≤ γ * ‖st.wCurr - uHat‖ ^ 2 := by positivity
  simp only [ccPointwisePotential, stNext]
  exact svogs_cc_pathwise_combine hp0.ne' h3p hvar_y hdrift hcoeff_uhat hsplit_u hu_z_rel h2ηδ
    hw_uhat_nn

/-- Parameter validity and key constants for Theorem 1 (`\label{thm:convergenceSVOGScc}`,
equations `\label{value-zeta}`). -/
theorem svogs_cc_params_valid {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    let b : ℕ := Nat.ceil (Real.sqrt n)
    let γ : ℝ := (Real.sqrt n + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt (γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    0 < b ∧ 0 < γ ∧ γ ≤ 1 / 9 ∧ γ ≤ 1 / 8 ∧ 0 < p ∧ p ≤ 1 ∧
      0 < η ∧ η ≤ (32 * δ)⁻¹ ∧
      256 * η ^ 2 * δ ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ 1 ∧
      4 * η * δ ^ 2 / (b : ℝ) ≤ γ / (4 * η) ∧
      4 * η ^ 2 * δ ^ 2 / (b : ℝ) ≤ γ / 4 := by
  intro b γ p η
  have h1n : (1 : ℝ) ≤ Real.sqrt n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt this
  have hb_ge : Real.sqrt n ≤ (b : ℝ) := Nat.le_ceil _
  have hb_ge1 : (1 : ℝ) ≤ b := le_trans h1n hb_ge
  have hb_pos : 0 < b := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hb_ge1)
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith)
  have hγ9 : γ ≤ 1 / 9 := by
    rw [one_div]; exact inv_anti₀ (by norm_num : (0 : ℝ) < 9) (by linarith)
  have hγ8 : γ ≤ 1 / 8 := le_trans hγ9 (by norm_num)
  have hp1 : p ≤ 1 := le_trans hγ9 (by norm_num)
  have hη_pos : 0 < η := lt_min (div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity))
    (by positivity)
  have hη32 : η ≤ (32 * δ)⁻¹ := min_le_right _ _
  have hηδ : η * δ ≤ 1 / 32 := by
    have h32 : (0 : ℝ) < 32 * δ := by positivity
    have h1 := mul_le_mul_of_nonneg_right hη32 h32.le
    rw [inv_mul_cancel₀ h32.ne'] at h1
    linarith
  have hcond1 : 256 * η ^ 2 * δ ^ 2 * ((b : ℝ) + 1) / (b : ℝ) ≤ 1 := by
    have hfrac : ((b : ℝ) + 1) / (b : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < b)]; linarith
    have hηδ2 : (η * δ) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      nlinarith [show 0 ≤ η * δ by positivity]
    have h256 : 256 * η ^ 2 * δ ^ 2 * ((b : ℝ) + 1) / (b : ℝ) =
        (256 * (η * δ) ^ 2) * (((b : ℝ) + 1) / (b : ℝ)) := by ring
    rw [h256]
    nlinarith [show 0 ≤ 256 * (η * δ) ^ 2 by positivity]
  have h4η2 : 4 * η ^ 2 * δ ^ 2 / (b : ℝ) ≤ γ / 4 := by
    have hη_le : η ≤ Real.sqrt (γ * (b : ℝ)) / (4 * δ) := min_le_left _ _
    have h4δη : 4 * δ * η ≤ Real.sqrt (γ * (b : ℝ)) := by
      rwa [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * δ), mul_comm] at hη_le
    have hsq : 16 * η ^ 2 * δ ^ 2 ≤ γ * (b : ℝ) := by
      have h1 : (4 * δ * η) ^ 2 ≤ Real.sqrt (γ * (b : ℝ)) ^ 2 := by
        nlinarith [show 0 ≤ 4 * δ * η by positivity]
      rw [Real.sq_sqrt (by positivity)] at h1
      linarith
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < b) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hcond2 : 4 * η * δ ^ 2 / (b : ℝ) ≤ γ / (4 * η) := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < b) (by positivity : (0 : ℝ) < 4 * η)]
    have h1 := (div_le_div_iff₀ (by positivity : (0 : ℝ) < b) (by norm_num : (0 : ℝ) < 4)).mp h4η2
    linarith
  exact ⟨hb_pos, hγ_pos, hγ9, hγ8, hγ_pos, hp1, hη_pos, hη32, hcond1, hcond2, h4η2⟩

/-- Explicit polynomial subproblem accuracy threshold $\zeta$ in Theorem 1
(equation `\label{value-zeta}`). -/
noncomputable def ccZeta (η L δ D F0max ε : ℝ) : ℝ :=
  min ((η * ε) ^ 2 / (16 * (9 * η * L * D + 3 * η * F0max + D + 1) ^ 2))
      (η * ε / (8 * (16 * η ^ 2 * δ ^ 2 + 2)))

/-- Positivity of `ccZeta` when $\eta, \varepsilon > 0$ and $L, \delta, D, F_{0,\max} \ge 0$. -/
theorem ccZeta_pos {η L δ D F0max ε : ℝ}
    (hη : 0 < η) (hL : 0 ≤ L) (hD : 0 ≤ D) (hF0 : 0 ≤ F0max) (hε : 0 < ε) :
    0 < ccZeta η L δ D F0max ε := by
  rw [ccZeta]
  refine lt_min ?_ ?_
  · exact div_pos (by positivity) (by positivity)
  · exact div_pos (by positivity) (by positivity)

/-- Uniform absolute subproblem squared-error threshold $\zeta_{\mathrm{en}}$ ensuring that the
per-step Lyapunov dissipation additive error in Theorem 1 / Corollary 1 is at most $\varepsilon/40$,
achievable by a uniform finite number of Extragradient steps. -/
noncomputable def ccEnergyZeta (η δ γ D ε : ℝ) : ℝ :=
  min ((ε / (80 * (2 * δ * D + 2 * D / η))) ^ 2)
      (ε / (80 * (128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η))))

/-- Combined uniform absolute subproblem squared-error threshold
$\zeta_{\mathrm{tot}} = \min\{\zeta, \zeta_{\mathrm{en}}\}$ for Theorem 1 and Corollary 1. -/
noncomputable def ccTotalZeta (η L δ γ D F0max ε : ℝ) : ℝ :=
  min (ccZeta η L δ D F0max ε) (ccEnergyZeta η δ γ D ε)

/-- Positivity of `ccEnergyZeta` when $\eta, \delta, D, \varepsilon > 0$ and $\gamma \ge 0$. -/
theorem ccEnergyZeta_pos {η δ γ D ε : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hD : 0 < D) (hε : 0 < ε) :
    0 < ccEnergyZeta η δ γ D ε := by
  rw [ccEnergyZeta]
  refine lt_min ?_ ?_
  · exact sq_pos_of_pos (div_pos hε (by positivity))
  · exact div_pos hε (by positivity)

/-- Positivity of `ccTotalZeta`. -/
theorem ccTotalZeta_pos {η L δ γ D F0max ε : ℝ}
    (hη : 0 < η) (hL : 0 ≤ L) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hD : 0 < D)
    (hF0 : 0 ≤ F0max) (hε : 0 < ε) :
    0 < ccTotalZeta η L δ γ D F0max ε :=
  lt_min (ccZeta_pos hη hL hD.le hF0 hε) (ccEnergyZeta_pos hη hδ hγ hD hε)

/-- Any squared error `ζ ≤ ccEnergyZeta η δ γ D ε` keeps the per-step CC Lyapunov additive error
bounded by `ε / 40`. -/
theorem ccEnergyZeta_add_le {η δ γ D ε ζ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hγ : 0 ≤ γ) (hD : 0 < D) (hε : 0 < ε)
    (hζ : ζ ≤ ccEnergyZeta η δ γ D ε) :
    (2 * δ * D + 2 * D / η) * Real.sqrt ζ +
      (128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)) * ζ ≤ ε / 40 := by
  set B1 := 2 * δ * D + 2 * D / η
  set B2 := 128 * η * δ ^ 2 + η⁻¹ + 3 / (64 * η) + γ / (2 * η)
  have hB1 : 0 < B1 := by positivity
  have hB2 : 0 < B2 := by positivity
  have h1_le : ζ ≤ (ε / (80 * B1)) ^ 2 := le_trans hζ (min_le_left _ _)
  have h2_le : ζ ≤ ε / (80 * B2) := le_trans hζ (min_le_right _ _)
  have hsqrt : Real.sqrt ζ ≤ ε / (80 * B1) := by
    have hs := Real.sqrt_le_sqrt h1_le
    rwa [Real.sqrt_sq (by positivity)] at hs
  have hterm1 : B1 * Real.sqrt ζ ≤ ε / 80 := by
    have hm := mul_le_mul_of_nonneg_left hsqrt hB1.le
    have heq : B1 * (ε / (80 * B1)) = ε / 80 := by field_simp [hB1.ne']
    linarith
  have hterm2 : B2 * ζ ≤ ε / 80 := by
    have hm := mul_le_mul_of_nonneg_left h2_le hB2.le
    have heq : B2 * (ε / (80 * B2)) = ε / 80 := by field_simp [hB2.ne']
    linarith
  linarith

end MainConvergenceAndComplexity

end Papers.arxiv_2405_16126
