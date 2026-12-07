module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v2),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2405_15992.GaussianPartition

/-!
# Gaussian Sampling and Continuous Nonlinear $n$-Widths for `arXiv:2405.15992v2`

This module formalizes Theorems 2.6 and 2.7, the Gaussian-weighted Sobolev embedding
counterexample (Erratum 2), and the Bernstein-width lower bound used by Theorem D.2
(`thm:lp-gauss`) for `EuclideanSpace ℝ (Fin d)` equipped with `ProbabilityTheory.stdGaussian`:

* Explicit two-point collision pair `exists_ckRdUnitBall_collision_pair` on `ckRdUnitBall d k`
  with identical values at arbitrary $n$ sample points and sharp $L^p_{\rho_d}$ separation,
  used directly by `OperatorLowerBounds.lean` (`thm:ol-gaussian`).
* **Theorem 2.6** (`thm_sampling_width_gaussian_ck`, `thm_sampling_width_gaussian_wkp`,
  `thm_sampling_width_gaussian_wkp_ebound`, `thm_sampling_width_gaussian_wkp_ball`):
  $s_n(K)_{L^p_{\rho_d}} \ge Q(k,q) (1 + d/(kp))^{-k} d^{-k/q} n^{-k/d}$ for all
  $1 \le p, q \le \infty$, $d \ge 1$, $n \ge 1$.
* **Erratum 2 Gaussian counterexample** (`erratum2_gaussian_wkp_not_memLp`): for every $d \ge 1$,
  $k \in \mathbb{N}$, and $1 \le q < p < \infty$, there exists a smooth function $f$ in
  $\mathcal{U}(W^{k,q}_{\rho_d}(\mathbb{R}^d))$ that fails to lie in $L^p_{\rho_d}(\mathbb{R}^d)$
  (so `gaussianWkpUnitBallLp d k q p` and `gaussianWkpContUnitBallLp d k q p` are unbounded in
  $L^p_{\rho_d}$ whenever $q < p$).
* **Theorem 2.7** (`thm_continuous_width_gaussian_wkp`, `thm_continuous_width_gaussian_wkp_ebound`,
  `thm_continuous_width_gaussian_wkp_ball`, `thm_continuous_width_gaussian_ck`):
  $d_n(K)_{L^p_{\rho_d}} \ge Q(k,q) (1 + d/(kp))^{-k} d^{-k/q} n^{-k/d}$ for all
  $1 \le q \le p \le \infty$, $d \ge 1$, $n \ge 1$.
* **Theorem D.2 Gaussian $L^p$ Bernstein rate** (`contNonlinearWidth_ckRd_lp_ge`):
  $d_n(\mathcal{U}(C^k(\mathbb{R}^d)))_{L^p_{\rho_d}} \ge C \, \text{widthLowerRate}(d,k,p,\top,n)
  \, n^{-1/p}$ for $1 \le p < \infty$, $d \ge 1$, $n \ge 1$ (`paper.tex`, line 1496).

## Main declarations

* `Papers.«arxiv-2405.15992».exists_ckRdUnitBall_collision_pair`
* `Papers.«arxiv-2405.15992».thm_sampling_width_gaussian_ck`,
  `Papers.«arxiv-2405.15992».thm_sampling_width_gaussian_wkp`,
  `Papers.«arxiv-2405.15992».thm_sampling_width_gaussian_wkp_ebound`,
  `Papers.«arxiv-2405.15992».thm_sampling_width_gaussian_wkp_ball`
* `Papers.«arxiv-2405.15992».erratum2_gaussian_wkp_not_memLp`
* `Papers.«arxiv-2405.15992».thm_continuous_width_gaussian_wkp`,
  `Papers.«arxiv-2405.15992».thm_continuous_width_gaussian_wkp_ebound`,
  `Papers.«arxiv-2405.15992».thm_continuous_width_gaussian_wkp_ball`,
  `Papers.«arxiv-2405.15992».thm_continuous_width_gaussian_ck`
* `Papers.«arxiv-2405.15992».contNonlinearWidth_ckRd_lp_ge`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v2`):
  - Section 2.2.2 (`subsec:lowerbounds_gaussian`, lines 230–242): Theorems 2.6 and 2.7.
  - Appendix C.2.2–C.2.3 (lines 1229–1276): proofs of Theorems 2.6 and 2.7.
  - Appendix D (line 1496): fixed-$\gamma$ $n^{-k/d - 1/p}$ lower bound for `thm:lp-gauss`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology BoundedContinuousFunction Polynomial

private lemma isBounded_inter_closedBall {X : Type*} [PseudoMetricSpace X]
    (s : Set X) (c : X) (R : ℝ) : Bornology.IsBounded (s ∩ Metric.closedBall c R) :=
  Metric.isBounded_closedBall.subset Set.inter_subset_right

/-! ### Two-Point Collision Construction on `ckRdUnitBall` and Theorem 2.6 -/

private noncomputable def gaussianSamplingScale (k : ℕ) (q : ℝ≥0∞) : ℝ :=
  (((k : ℝ) + 1) ^ (q⁻¹).toReal * gaussianBumpDerivConst k * (8 : ℝ) ^ k)⁻¹

private lemma gaussianSamplingScale_pos (k : ℕ) (q : ℝ≥0∞) : 0 < gaussianSamplingScale k q := by
  rw [gaussianSamplingScale]
  have := gaussianBumpDerivConst_pos k
  positivity

private lemma gaussianSamplingScale_le_one (k : ℕ) (q : ℝ≥0∞) :
    gaussianSamplingScale k q ≤ 1 := by
  rw [gaussianSamplingScale]
  exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) ENNReal.toReal_nonneg)
      (one_le_gaussianBumpDerivConst k))
    (one_le_pow₀ (by norm_num)))

private lemma exists_gaussian_collision_bumps {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ (f g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ),
      (f : EuclideanSpace ℝ (Fin d) → ℝ) =
          sumGaussianBumps hd (gaussianGamma d k p)
            (fun _ : Fin (cubeCellCount hd (2 * n)) ↦
              gaussianSamplingScale k q * widthLowerRate d k p q n) ∧
        (∃ β : Fin (cubeCellCount hd (2 * n)) → ℝ,
          (∀ j, |β j| ≤ gaussianSamplingScale k q * widthLowerRate d k p q n) ∧
          (g : EuclideanSpace ℝ (Fin d) → ℝ) =
            sumGaussianBumps hd (gaussianGamma d k p) β ∧
          (∀ i : Fin n, f (z i) = g (z i)) ∧
          (∃ T : Finset (Fin (cubeCellCount hd (2 * n))),
            n ≤ T.card ∧
            ∀ j ∈ T, β j = -(gaussianSamplingScale k q * widthLowerRate d k p q n))) ∧
        (q = ⊤ → f ∈ ckRdUnitBall d k ∧ g ∈ ckRdUnitBall d k) ∧
        MemGaussianWkpUnitBall d k q f ∧ MemGaussianWkpUnitBall d k q g ∧
        0 ≤ gaussianSamplingScale k q * widthLowerRate d k p q n ∧
        gaussianSamplingScale k q * widthLowerRate d k p q n ≤ 1 := by
  classical
  let N : ℕ := 2 * n
  let γ : ℝ := gaussianGamma d k p
  let J : ℝ := gaussianSamplingScale k q * widthLowerRate d k p q n
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := gaussianGamma_pos hd p hp
  have hγ1 : γ < 1 := gaussianGamma_lt_one hd p hp
  have hJ_pos : 0 < J := mul_pos (gaussianSamplingScale_pos k q) (widthLowerRate_pos hd hn p q)
  have hJ_le1 : J ≤ 1 :=
    (mul_le_mul_of_nonneg_right (gaussianSamplingScale_le_one k q)
      (widthLowerRate_pos hd hn p q).le).trans (by simpa using widthLowerRate_le_one hd hn p q)
  let B : ℝ := gaussianBumpDerivConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k /
    (1 - γ) ^ k
  let W : ℝ := (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
    (n : ℝ) ^ ((k : ℝ) / (d : ℝ))
  have hder_ck : J * B ≤
      (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) := by
    have hbound : B ≤ gaussianBumpDerivConst k * (8 : ℝ) ^ k * W := by
      have h0 := derivConst_mul_pow_le hd (k := k) (N := N) (n := n) (cN := 2) (by simp [N])
        (by norm_num) p hp
      rw [show ((4 : ℝ) * ((2 : ℕ) : ℝ)) = 8 by norm_num] at h0; exact h0
    have hrate := gaussian_widthRate_mul_inv_le hd hn (k := k) p q
    have hpos_c : gaussianBumpDerivConst k * (8 : ℝ) ^ k ≠ 0 := by
      have := gaussianBumpDerivConst_pos k; positivity
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hdk_cancel : (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
        (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) = 1 := by
      rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero]
    calc J * B
      _ ≤ J * (gaussianBumpDerivConst k * (8 : ℝ) ^ k * W) :=
          mul_le_mul_of_nonneg_left hbound hJ_pos.le
      _ = (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
            ((gaussianBumpDerivConst k * (8 : ℝ) ^ k)⁻¹ *
              (gaussianBumpDerivConst k * (8 : ℝ) ^ k)) * (widthLowerRate d k p q n * W) := by
          simp only [J, gaussianSamplingScale]; ring
      _ = (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
            (widthLowerRate d k p q n * (W * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal)) *
              (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal))) := by
          rw [inv_mul_cancel₀ hpos_c, mul_one]
          rw [show (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (widthLowerRate d k p q n * W) =
              (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (widthLowerRate d k p q n * (W * 1)) by ring,
            ← hdk_cancel]; ring
      _ ≤ (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (1 * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal))) := by
          have hrate' : widthLowerRate d k p q n *
              (W * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal)) ≤ 1 := by
            refine hrate.trans_eq' ?_; dsimp [W]; ring
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrate' (Real.rpow_nonneg (Nat.cast_nonneg d) _))
            (by positivity)
      _ = (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) :=
          by ring
  have hder_wkp : ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
      (J * B) ≤ 1 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hk1_ne : ((k : ℝ) + 1) ^ (q⁻¹).toReal ≠ 0 := by positivity
    refine (mul_le_mul_of_nonneg_left hder_ck (by positivity)).trans_eq ?_
    rw [show ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
        ((((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal))) =
      (((k : ℝ) + 1) ^ (q⁻¹).toReal * (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹) *
        ((d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal))) by ring,
      mul_inv_cancel₀ hk1_ne, ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  let hit : Finset (Fin (cubeCellCount hd N)) :=
    Finset.univ.image fun i : Fin n ↦
      if hex : ∃ j : Fin (cubeCellCount hd N), knotheRosenblattGaussian d (z i) ∈ openSubBox hd j
      then Classical.choose hex
      else ⟨0, lt_of_lt_of_le hN (le_cubeCellCount hd)⟩
  let T : Finset (Fin (cubeCellCount hd N)) := Finset.univ \ hit
  have hT_card : n ≤ T.card := by
    have hhit_le : hit.card ≤ n := (Finset.card_image_le).trans_eq (Finset.card_fin n)
    have huniv_card : 2 * n ≤ (Finset.univ : Finset (Fin (cubeCellCount hd N))).card := by
      simpa [Finset.card_fin, N] using le_cubeCellCount hd (N := N)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ hit)]
    omega
  let β : Fin (cubeCellCount hd N) → ℝ := fun j ↦ if j ∈ hit then J else -J
  have hβ_bd : ∀ j, |β j| ≤ J := fun j ↦ by
    by_cases hj : j ∈ hit <;> simp [β, hj, abs_of_pos hJ_pos]
  let f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
    sumGaussianBumpsBCF hd hN hγ1 hJ_pos.le (fun _ ↦ le_of_eq (abs_of_pos hJ_pos))
  let g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
    sumGaussianBumpsBCF hd hN hγ1 hJ_pos.le hβ_bd
  have hf_coe : (f : EuclideanSpace ℝ (Fin d) → ℝ) = sumGaussianBumps hd γ (fun _ ↦ J) :=
    sumGaussianBumpsBCF_coeFn hd hN hγ1 hJ_pos.le (fun _ ↦ le_of_eq (abs_of_pos hJ_pos))
  have hg_coe : (g : EuclideanSpace ℝ (Fin d) → ℝ) = sumGaussianBumps hd γ β :=
    sumGaussianBumpsBCF_coeFn hd hN hγ1 hJ_pos.le hβ_bd
  have hfg_eq : ∀ i : Fin n, f (z i) = g (z i) := fun i ↦ by
    rw [show f (z i) = sumGaussianBumps hd γ (fun _ ↦ J) (z i) from congrFun hf_coe (z i),
      show g (z i) = sumGaussianBumps hd γ β (z i) from congrFun hg_coe (z i)]
    by_cases hex :
        ∃ j : Fin (cubeCellCount hd N), knotheRosenblattGaussian d (z i) ∈ openSubBox hd j
    · obtain ⟨j₀, hj₀⟩ := hex
      have hex' : ∃ j : Fin (cubeCellCount hd N),
          knotheRosenblattGaussian d (z i) ∈ openSubBox hd j := ⟨j₀, hj₀⟩
      have hj_hit : Classical.choose hex' ∈ hit := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by
        rw [dite_eq_left_of_eq_true (eq_true hex')]⟩
      rw [sumGaussianBumps_eq_on_openSubBox hd hN hγ1 (fun _ ↦ J) _ (Classical.choose_spec hex'),
        sumGaussianBumps_eq_on_openSubBox hd hN hγ1 β _ (Classical.choose_spec hex')]
      simp [β, hj_hit]
    · push Not at hex
      have h0 : ∀ α' : Fin (cubeCellCount hd N) → ℝ, sumGaussianBumps hd γ α' (z i) = 0 :=
        fun α' ↦ by
          rw [sumGaussianBumps_def]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [shiftedGaussianBump_eq_zero_of_notMem hd hN hγ1 j (hex j), mul_zero]
      rw [h0 _, h0 _]
  refine ⟨f, g, hf_coe, ⟨β, hβ_bd, hg_coe, hfg_eq, ⟨T, hT_card, fun j hj ↦ ?_⟩⟩,
    ?_, ?_, ?_, hJ_pos.le, hJ_le1⟩
  · exact ite_eq_right (Finset.mem_sdiff.mp hj).2
  · rintro rfl
    have hder1 : J * B ≤ 1 := by refine hder_ck.trans ?_; simp [ENNReal.inv_top]
    exact ⟨sumGaussianBumps_mem_ckRdUnitBall hd hN hγ0 hγ1 hJ_pos.le
        (fun _ ↦ le_of_eq (abs_of_pos hJ_pos)) hder1,
      sumGaussianBumps_mem_ckRdUnitBall hd hN hγ0 hγ1 hJ_pos.le hβ_bd hder1⟩
  · rw [hf_coe]
    exact sumGaussianBumps_memGaussianWkpUnitBall hd hN hγ0 hγ1 q hq hJ_pos.le
      (fun _ ↦ le_of_eq (abs_of_pos hJ_pos)) hder_wkp
  · rw [hg_coe]
    exact sumGaussianBumps_memGaussianWkpUnitBall hd hN hγ0 hγ1 q hq hJ_pos.le hβ_bd hder_wkp

private lemma eDist_collision_pair_ge {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) [Fact (1 ≤ p)]
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    let _γ : ℝ := gaussianGamma d k p
    let J : ℝ := gaussianSamplingScale k q * widthLowerRate d k p q n
    ∃ (f g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ),
      (q = ⊤ → f ∈ ckRdUnitBall d k ∧ g ∈ ckRdUnitBall d k) ∧
      MemGaussianWkpUnitBall d k q f ∧ MemGaussianWkpUnitBall d k q g ∧
      ‖f‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧
      (∀ i : Fin n, f (z i) = g (z i)) ∧
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J) ≤
        edist (bcfToGaussianLp d p f) (bcfToGaussianLp d p g) := by
  intro γ J
  let N : ℕ := 2 * n
  obtain ⟨f, g, hf_eq, ⟨β, hβ_bd, hg_eq, hfg_eq, ⟨T, hT_card, hT_val⟩⟩, hck, hwf, hwg, hJ0, hJ1⟩ :=
    exists_gaussian_collision_bumps hd hn p q hp hq z
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := gaussianGamma_pos hd p hp
  have hγ1 : γ < 1 := gaussianGamma_lt_one hd p hp
  have hf_norm : ‖f‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
    rw [Real.norm_eq_abs, hf_eq]
    exact (abs_sumGaussianBumps_le hd hN hγ1 hJ0 (fun _ ↦ le_of_eq (abs_of_nonneg hJ0)) x).trans hJ1
  have hg_norm : ‖g‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ by
    rw [Real.norm_eq_abs, hg_eq]
    exact (abs_sumGaussianBumps_le hd hN hγ1 hJ0 hβ_bd x).trans hJ1
  have hdiff_eq : (fun x ↦ (f : EuclideanSpace ℝ (Fin d) → ℝ) x - g x) =
      sumGaussianBumps hd γ (fun j ↦ J - β j) := by
    ext x; rw [hf_eq, hg_eq, sumGaussianBumps_def, sumGaussianBumps_def, sumGaussianBumps_def,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hed : edist (bcfToGaussianLp d p f) (bcfToGaussianLp d p g) =
      eLpNorm (sumGaussianBumps hd γ (fun j ↦ J - β j)) p
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [Lp.edist_def]
    have _ := Lp.coeFn_sub (bcfToGaussianLp d p f) (bcfToGaussianLp d p g)
    have hae : (↑(bcfToGaussianLp d p f) - ↑(bcfToGaussianLp d p g) :
          EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin d))]
        sumGaussianBumps hd γ (fun j ↦ J - β j) := by
      filter_upwards [bcfToGaussianLp_coeFn (d := d) (p := p) f,
        bcfToGaussianLp_coeFn (d := d) (p := p) g] with x hfx hgx
      simp [Pi.sub_apply, hfx, hgx, ← hdiff_eq]
    exact eLpNorm_congr_ae hae
  have hsep : ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J) ≤
      eLpNorm (sumGaussianBumps hd γ (fun j ↦ J - β j)) p
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hT_ne : T.Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_of_ne_zero (by omega)) hT_card)
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · obtain ⟨j₀, hj₀⟩ := hT_ne
      have hge := eLpNorm_sumGaussianBumps_ge_top hd hN hγ0 hγ1 (fun j ↦ J - β j) j₀
      rw [show |J - β j₀| = 2 * J by
        rw [hT_val j₀ hj₀, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]] at hge
      exact (ENNReal.ofReal_le_ofReal
        (by nlinarith [Real.exp_le_one_iff.mpr (by linarith : -(k : ℝ) ≤ 0)])).trans hge
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hge := eLpNorm_sumGaussianBumps_ge_fin hd hN hγ0 hγ1 hp hp_top
        (fun j ↦ J - β j) T
      have hsum_val : (∑ j ∈ T, |J - β j| ^ p.toReal) = (T.card : ℝ) * (2 * J) ^ p.toReal := by
        calc ∑ j ∈ T, |J - β j| ^ p.toReal
          _ = ∑ _j ∈ T, (2 * J) ^ p.toReal := Finset.sum_congr rfl fun j hj ↦ by
              rw [hT_val j hj, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
          _ = (T.card : ℝ) * (2 * J) ^ p.toReal := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_val, Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), ENNReal.toReal_inv, mul_inv_cancel₀ hp_pos.ne',
        Real.rpow_one] at hge
      have hM_pos : (0 : ℝ) < cubeCellCount hd N :=
        Nat.cast_pos.mpr (lt_of_lt_of_le hN (le_cubeCellCount hd))
      have hcell' : (1 / 4 : ℝ) ≤ ((T.card : ℝ) / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal :=
        (gaussian_cellCount_rpow_inv_ge hd hn (N := N) (by omega) (by omega) p hp).trans
          (Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_right (by exact_mod_cast hT_card) hM_pos.le)
            ENNReal.toReal_nonneg)
      have hrate_ge : (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J ≤
          (γ ^ d / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal *
            ((T.card : ℝ) ^ (p⁻¹).toReal * (2 * J)) := by
        rw [show (γ ^ d / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal *
              ((T.card : ℝ) ^ (p⁻¹).toReal * (2 * J)) =
            (γ ^ d) ^ (p⁻¹).toReal * ((T.card : ℝ) / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal *
              (2 * J) by
          rw [Real.div_rpow (pow_nonneg hγ0.le d) hM_pos.le,
            Real.div_rpow (Nat.cast_nonneg _) hM_pos.le]; ring]
        calc (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J
          _ = ((1 / 2 : ℝ) * Real.exp (-(k : ℝ))) * (1 / 4 : ℝ) * (2 * J) := by ring
          _ ≤ (γ ^ d) ^ (p⁻¹).toReal *
                ((T.card : ℝ) / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal * (2 * J) :=
              mul_le_mul (mul_le_mul (gaussianGamma_rpow_inv_ge hd p hp) hcell' (by norm_num)
                (Real.rpow_nonneg (pow_nonneg hγ0.le d) _)) le_rfl (by positivity) (by positivity)
      rw [← ENNReal.toReal_inv] at hge
      exact (ENNReal.ofReal_le_ofReal hrate_ge).trans hge
  exact ⟨f, g, hck, hwf, hwg, hf_norm, hg_norm, hfg_eq, hed.symm ▸ hsep⟩

/-- Explicit two-point collision pair in `ckRdUnitBall d k` agreeing at arbitrary $n$ sample points
`z : Fin n → EuclideanSpace ℝ (Fin d)` with $L^p_{\rho_d}$ separation at least
`C * widthLowerRate d k p ⊤ n` for a constant `C > 0` depending only on `k`. -/
theorem exists_ckRdUnitBall_collision_pair (k : ℕ) :
    ∃ C > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → [Fact (1 ≤ p)] →
      ∀ z : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ f ∈ ckRdUnitBall d k, ∃ g ∈ ckRdUnitBall d k,
          (∀ i : Fin n, f (z i) = g (z i)) ∧
          C * widthLowerRate d k p ⊤ n ≤
            dist (bcfToGaussianLp d p f) (bcfToGaussianLp d p g) := by
  refine ⟨(1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * gaussianSamplingScale k ⊤,
    by have := gaussianSamplingScale_pos k ⊤; have := Real.exp_pos (-(k : ℝ)); positivity, ?_⟩
  intro d n hd hn p hp _ z
  obtain ⟨f, g, hck, -, -, -, -, hfg_eq, hed⟩ := eDist_collision_pair_ge hd hn p ⊤ hp le_top z
  obtain ⟨hf_ck, hg_ck⟩ := hck rfl
  refine ⟨f, hf_ck, g, hg_ck, hfg_eq, ?_⟩
  rw [Lp.edist_dist] at hed
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) *
      (gaussianSamplingScale k ⊤ * widthLowerRate d k p ⊤ n) := by
    have := gaussianSamplingScale_pos k ⊤; have := widthLowerRate_pos hd hn p ⊤ (k := k)
    have := Real.exp_pos (-(k : ℝ)); positivity
  rw [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal hnonneg] at hle
  simpa only [mul_assoc] using hle

/-- Sampling nonlinear $n$-width lower bound for $\mathcal{U}(C^k(\mathbb{R}^d))$ in
$L^p_{\rho_d}$: for every $k \in \mathbb{N}$ and $1 \le p \le \infty$, there exists $Q(k) > 0$ such
that $s_n(\mathcal{U}(C^k(\mathbb{R}^d)))_{L^p_{\rho_d}} \ge Q \cdot \text{widthLowerRate}(d, k,
p, \infty, n)$ for all $d \ge 1$ and $n \ge 1$. -/
theorem thm_sampling_width_gaussian_ck (k : ℕ) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p ⊤ n ≤
          samplingNonlinearWidth (bcfToGaussianLp d p '' ckRdUnitBall d k)
            gaussianPointEval n := by
  obtain ⟨C, hC_pos, hpair⟩ := exists_ckRdUnitBall_collision_pair k
  refine ⟨C / 2, by positivity, fun {d n} hd hn p hp _ ↦ ?_⟩
  refine le_samplingNonlinearWidth_of_collision_pair (isBounded_image_ckRdUnitBall d k p) fun z ↦ ?_
  obtain ⟨f, hf, g, hg, hfg_eq, hdist⟩ := hpair hd hn p hp z
  refine ⟨bcfToGaussianLp d p f, ⟨f, hf, rfl⟩, bcfToGaussianLp d p g, ⟨g, hg, rfl⟩,
    fun i ↦ ?_, by linarith⟩
  rw [gaussianPointEval_bcfToGaussianLp, gaussianPointEval_bcfToGaussianLp, hfg_eq i]

/-- Extended-real sampling nonlinear $n$-width lower bound for
$W^{k,q}_{\rho_d} \cap C_b(\mathbb{R}^d)$ in $L^p_{\rho_d}$, holding in `ℝ≥0∞` for all
$1 \le p, q \le \infty$ without boundedness assumptions on `gaussianWkpContUnitBallLp d k q p`. -/
theorem thm_sampling_width_gaussian_wkp_ebound (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → [Fact (1 ≤ p)] →
        ENNReal.ofReal (Q * widthLowerRate d k p q n) ≤
          eSamplingNonlinearWidth (gaussianWkpContUnitBallLp d k q p)
            gaussianPointEval n := by
  refine ⟨(1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * gaussianSamplingScale k q, ?_, ?_⟩
  · have := gaussianSamplingScale_pos k q; have := Real.exp_pos (-(k : ℝ)); positivity
  · intro d n hd hn p hp _
    rw [eSamplingNonlinearWidth_def]
    refine le_iInf₂ fun z dec ↦ ?_
    obtain ⟨f, g, -, hwf, hwg, -, -, hfg_eq, hed⟩ := eDist_collision_pair_ge hd hn p q hp hq z
    have hf_lp : bcfToGaussianLp d p f ∈ gaussianWkpContUnitBallLp d k q p :=
      mem_gaussianWkpContUnitBallLp_iff.mpr ⟨f, hwf, bcfToGaussianLp_coeFn f⟩
    have hg_lp : bcfToGaussianLp d p g ∈ gaussianWkpContUnitBallLp d k q p :=
      mem_gaussianWkpContUnitBallLp_iff.mpr ⟨g, hwg, bcfToGaussianLp_coeFn g⟩
    have hvec : sampleEvalVec gaussianPointEval z (bcfToGaussianLp d p f) =
        sampleEvalVec gaussianPointEval z (bcfToGaussianLp d p g) :=
      sampleEvalVec_eq_of_forall_eq fun i ↦ by
        rw [gaussianPointEval_bcfToGaussianLp, gaussianPointEval_bcfToGaussianLp, hfg_eq i]
    set w := dec (sampleEvalVec gaussianPointEval z (bcfToGaussianLp d p f))
    let c : ℝ := (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) *
      (gaussianSamplingScale k q * widthLowerRate d k p q n)
    have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal c ≤
        edist (bcfToGaussianLp d p f) w + edist (bcfToGaussianLp d p g) w := by
      have h2eq : (2 : ℝ≥0∞) * ENNReal.ofReal c =
          ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(k : ℝ)) *
            (gaussianSamplingScale k q * widthLowerRate d k p q n)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; dsimp [c]; ring
      rw [h2eq]
      exact hed.trans ((edist_triangle _ w _).trans_eq (by rw [edist_comm w]))
    have hcase : ENNReal.ofReal c ≤
        max (edist (bcfToGaussianLp d p f) w) (edist (bcfToGaussianLp d p g) w) := by
      by_contra! hlt
      have hmax := max_lt_iff.mp hlt
      exact not_lt_of_ge htwo (by simpa only [two_mul] using ENNReal.add_lt_add hmax.1 hmax.2)
    have hceq : ENNReal.ofReal ((1 / 8 : ℝ) * Real.exp (-(k : ℝ)) *
        gaussianSamplingScale k q * widthLowerRate d k p q n) = ENNReal.ofReal c := by
      dsimp [c]; congr 1; ring
    rw [hceq]
    rcases le_max_iff.mp hcase with h1 | h2
    · exact h1.trans (edist_le_eWorstError hf_lp)
    · exact (h2.trans_eq (by rw [← hvec])).trans (edist_le_eWorstError hg_lp)

/-- Real-valued sampling nonlinear $n$-width lower bound for
$W^{k,q}_{\rho_d} \cap C_b(\mathbb{R}^d)$ in $L^p_{\rho_d}$ when $p \le q$. When $q < p$,
`gaussianWkpContUnitBallLp` is unbounded in $L^p_{\rho_d}$ (`erratum2_gaussian_wkp_not_memLp`), so
real-valued `toReal` widths apply either for `p ≤ q` (`thm_sampling_width_gaussian_wkp`) or on
`· ∩ Metric.closedBall 0 R` (`thm_sampling_width_gaussian_wkp_ball`). -/
theorem thm_sampling_width_gaussian_wkp (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≤ q → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p q n ≤
          samplingNonlinearWidth (gaussianWkpContUnitBallLp d k q p)
            gaussianPointEval n := by
  obtain ⟨Q, hQ_pos, hbound⟩ := thm_sampling_width_gaussian_wkp_ebound k q hq
  refine ⟨Q, hQ_pos, fun {d n} hd hn p hp hpq _ ↦ ?_⟩
  have hlt := eSamplingNonlinearWidth_lt_top (Ω := EuclideanSpace ℝ (Fin d))
    (isBounded_gaussianWkpContUnitBallLp_of_le d k hp hpq) gaussianPointEval n
  have htoReal := ENNReal.toReal_mono hlt.ne (hbound hd hn p hp)
  have hnonneg : 0 ≤ Q * widthLowerRate d k p q n :=
    mul_nonneg hQ_pos.le (widthLowerRate_pos hd hn p q).le
  rwa [ENNReal.toReal_ofReal hnonneg, ← samplingNonlinearWidth_def] at htoReal

/-- Real-valued sampling nonlinear $n$-width lower bound on the $R$-ball-truncated class
`gaussianWkpContUnitBallLp d k q p ∩ Metric.closedBall 0 R` for all $1 \le p, q \le \infty$ and
`1 ≤ R`. -/
theorem thm_sampling_width_gaussian_wkp_ball (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p q n ≤
          samplingNonlinearWidth
            (gaussianWkpContUnitBallLp d k q p ∩ Metric.closedBall 0 R)
            gaussianPointEval n := by
  refine ⟨(1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * gaussianSamplingScale k q, ?_, ?_⟩
  · have := gaussianSamplingScale_pos k q; have := Real.exp_pos (-(k : ℝ)); positivity
  · intro d n hd hn p hp _
    refine le_samplingNonlinearWidth_of_collision_pair
      (isBounded_inter_closedBall _ 0 R) fun z ↦ ?_
    obtain ⟨f, g, -, hwf, hwg, hf_norm, hg_norm, hfg_eq, hed⟩ :=
      eDist_collision_pair_ge hd hn p q hp hq z
    have hf_mem : bcfToGaussianLp d p f ∈
        gaussianWkpContUnitBallLp d k q p ∩ Metric.closedBall 0 R :=
      ⟨mem_gaussianWkpContUnitBallLp_iff.mpr ⟨f, hwf, bcfToGaussianLp_coeFn f⟩,
        by rw [Metric.mem_closedBall, dist_zero_right]
           exact (bcfToGaussianLp_norm_le f).trans (hf_norm.trans hR)⟩
    have hg_mem : bcfToGaussianLp d p g ∈
        gaussianWkpContUnitBallLp d k q p ∩ Metric.closedBall 0 R :=
      ⟨mem_gaussianWkpContUnitBallLp_iff.mpr ⟨g, hwg, bcfToGaussianLp_coeFn g⟩,
        by rw [Metric.mem_closedBall, dist_zero_right]
           exact (bcfToGaussianLp_norm_le g).trans (hg_norm.trans hR)⟩
    refine ⟨bcfToGaussianLp d p f, hf_mem, bcfToGaussianLp d p g, hg_mem, fun i ↦ ?_, ?_⟩
    · rw [gaussianPointEval_bcfToGaussianLp, gaussianPointEval_bcfToGaussianLp, hfg_eq i]
    · rw [Lp.edist_dist] at hed
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      have hnonneg : 0 ≤ (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) *
          (gaussianSamplingScale k q * widthLowerRate d k p q n) := by
        have := gaussianSamplingScale_pos k q; have := widthLowerRate_pos hd hn p q (k := k)
        have := Real.exp_pos (-(k : ℝ)); positivity
      rw [ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal hnonneg] at hle
      linarith

/-! ### Erratum 2 Gaussian Counterexample: $W^{k,q}_{\rho_d}(\mathbb{R}^d) \not\subseteq
L^p_{\rho_d}(\mathbb{R}^d)$ for $1 \le q < p < \infty$ -/

private lemma measurePreserving_coord0_stdGaussian {d : ℕ} (hd : 1 ≤ d) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x ⟨0, hd⟩)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (gaussianReal 0 1) := by
  have h2 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    refine ⟨(PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable, ?_⟩
    rw [← map_pi_eq_stdGaussian (ι := Fin d), Measure.map_map
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable]
    change (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map id = _
    rw [Measure.map_id]
  exact (measurePreserving_eval (μ := fun _ : Fin d ↦ gaussianReal 0 1) ⟨0, hd⟩).comp h2

private lemma eLpNorm_comp_coord0_stdGaussian {d : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (x ⟨0, hd⟩)) p
        (stdGaussian (EuclideanSpace ℝ (Fin d))) = eLpNorm φ p (gaussianReal 0 1) :=
  eLpNorm_comp_measurePreserving hφ.aestronglyMeasurable (measurePreserving_coord0_stdGaussian hd)

private noncomputable def expQuadDerivPoly (α : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | m + 1 =>
      Polynomial.derivative (expQuadDerivPoly α m) +
        Polynomial.C α * Polynomial.X * expQuadDerivPoly α m

private lemma iteratedDeriv_exp_half_quad (α : ℝ) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ Real.exp (α * s ^ 2 / 2)) t =
      (expQuadDerivPoly α m).eval t * Real.exp (α * t ^ 2 / 2) := by
  induction m generalizing t with
  | zero => simp [expQuadDerivPoly]
  | succ m ih =>
    have hfun : iteratedDeriv m (fun s : ℝ ↦ Real.exp (α * s ^ 2 / 2)) =
        fun y : ℝ ↦ (expQuadDerivPoly α m).eval y * Real.exp (α * y ^ 2 / 2) := funext ih
    rw [iteratedDeriv_succ, hfun]
    have h1 : HasDerivAt (fun y : ℝ ↦ (expQuadDerivPoly α m).eval y)
        ((Polynomial.derivative (expQuadDerivPoly α m)).eval t) t := by
      simpa [Polynomial.deriv] using (expQuadDerivPoly α m).hasDerivAt t
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (α * y ^ 2 / 2))
        (α * t * Real.exp (α * t ^ 2 / 2)) t := by
      simpa [mul_div_assoc, mul_comm] using
        (((hasDerivAt_pow 2 t).const_mul α).div_const 2).exp
    have hd_mul : deriv (fun y : ℝ ↦ (expQuadDerivPoly α m).eval y * Real.exp (α * y ^ 2 / 2)) t =
        (Polynomial.derivative (expQuadDerivPoly α m)).eval t * Real.exp (α * t ^ 2 / 2) +
          (expQuadDerivPoly α m).eval t * (α * t * Real.exp (α * t ^ 2 / 2)) :=
      (h1.mul h2).deriv
    rw [hd_mul, expQuadDerivPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private lemma abs_eval_poly_le (P : ℝ[X]) (t : ℝ) :
    |P.eval t| ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
      (1 + |t|) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (pow_le_pow_left₀ (abs_nonneg t) (by linarith [abs_nonneg t]) i).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private lemma eLpNorm_poly_mul_exp_half_quad_lt_top {α : ℝ} (_hα : 0 < α)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ⊤) (hqα : q.toReal * α < 1) (P : ℝ[X]) :
    eLpNorm (fun t : ℝ ↦ P.eval t * Real.exp (α * t ^ 2 / 2)) q (gaussianReal 0 1) < ⊤ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hcont : Continuous (fun t : ℝ ↦ P.eval t * Real.exp (α * t ^ 2 / 2)) :=
    P.continuous.mul (by fun_prop)
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq_top hcont.aestronglyMeasurable]
  let b : ℝ := (1 - q.toReal * α) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  let a : ℝ := b / (2 * q.toReal)
  have ha : 0 < a := by positivity
  let C0 : ℝ := (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) ^ q.toReal *
      (Real.sqrt (2 * Real.pi))⁻¹
  let D0 : ℝ := ((Nat.factorial P.natDegree : ℝ) / (a / 2) ^ P.natDegree) * Real.exp a
  have hD0 : 0 ≤ D0 := by positivity
  have hpt : ∀ t : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 t) *
      ‖P.eval t * Real.exp (α * t ^ 2 / 2)‖ₑ ^ q.toReal ≤
      ENNReal.ofReal (C0 * D0 ^ q.toReal * Real.exp (-(b / 2) * t ^ 2)) := fun t ↦ by
    have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 t := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]; positivity
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
      ← ENNReal.ofReal_mul hpdf_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have htau : (1 + |t|) ^ P.natDegree * Real.exp (-a * |t| ^ 2) ≤ D0 :=
      TauCeti.one_add_pow_mul_exp_neg_mul_sq_le ha P.natDegree
    have hmul_le : |P.eval t| * Real.exp (-a * |t| ^ 2) ≤
        (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * D0 := by
      calc |P.eval t| * Real.exp (-a * |t| ^ 2)
        _ ≤ ((∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
              (1 + |t|) ^ P.natDegree) * Real.exp (-a * |t| ^ 2) :=
            mul_le_mul_of_nonneg_right (abs_eval_poly_le P t) (Real.exp_pos _).le
        _ = (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) *
              ((1 + |t|) ^ P.natDegree * Real.exp (-a * |t| ^ 2)) := by ring
        _ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i|) * D0 :=
            mul_le_mul_of_nonneg_left htau (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have htau_q := Real.rpow_le_rpow (by positivity) hmul_le hq_pos.le
    rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le,
      Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hD0,
      ← Real.exp_mul, sq_abs, show -a * t ^ 2 * q.toReal = -(b / 2) * t ^ 2 by
        dsimp [a]; field_simp [hq_pos.ne']] at htau_q
    have hexp_split : Real.exp (-(t ^ 2 / 2)) * Real.exp (α * t ^ 2 / 2 * q.toReal) =
        Real.exp (-(b / 2) * t ^ 2) * Real.exp (-(b / 2) * t ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [b]; ring
    have hprod_eq : gaussianPDFReal 0 1 t *
        |P.eval t * Real.exp (α * t ^ 2 / 2)| ^ q.toReal =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (|P.eval t| ^ q.toReal * Real.exp (-(b / 2) * t ^ 2)) *
          Real.exp (-(b / 2) * t ^ 2) := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) *
            (|P.eval t| ^ q.toReal * Real.exp (α * t ^ 2 / 2 * q.toReal))
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * |P.eval t| ^ q.toReal *
              (Real.exp (-(t ^ 2 / 2)) * Real.exp (α * t ^ 2 / 2 * q.toReal)) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * (|P.eval t| ^ q.toReal * Real.exp (-(b / 2) * t ^ 2)) *
              Real.exp (-(b / 2) * t ^ 2) := by rw [hexp_split]; ring
    rw [hprod_eq]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htau_q (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi))))
      (Real.exp_pos _).le).trans_eq (by dsimp [C0]; ring)
  have hint : Integrable (fun t : ℝ ↦ C0 * D0 ^ q.toReal * Real.exp (-(b / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hlint_lt : (∫⁻ t : ℝ, ENNReal.ofReal (C0 * D0 ^ q.toReal * Real.exp (-(b / 2) * t ^ 2))
      ∂volume) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  rw [show gaussianReal (0 : ℝ) 1 =
      (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t)) by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def],
    lintegral_withDensity_eq_lintegral_mul₀
      (measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable
      (hcont.measurable.eNorm.pow_const q.toReal).aemeasurable]
  exact (lintegral_mono hpt).trans_lt hlint_lt

/-- For every dimension $d \ge 1$, smoothness $k \in \mathbb{N}$, and $1 \le q < p < \infty$, there
exists a smooth function $f \in C^\infty(\mathbb{R}^d)$ lying in
$\mathcal{U}(W^{k,q}_{\rho_d}(\mathbb{R}^d))$ that does not belong to
$L^p_{\rho_d}(\mathbb{R}^d)$. -/
theorem erratum2_gaussian_wkp_not_memLp {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {q p : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q < p) (hp_top : p ≠ ⊤) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      MemGaussianWkpUnitBall d k q f ∧
      ¬ MemLp f p (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hq_top : q ≠ ⊤ := ne_top_of_lt (hqp.trans_le le_top)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (hq.trans hqp.le)).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hqp_real : q.toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hqp
  let α : ℝ := ((p.toReal)⁻¹ + (q.toReal)⁻¹) / 2
  have hα_pos : 0 < α := by positivity
  have hqα : q.toReal * α < 1 := by
    have : q.toReal * α = (q.toReal / p.toReal + 1) / 2 := by dsimp [α]; field_simp [hq_pos.ne']
    linarith [(div_lt_one hp_pos).mpr hqp_real]
  have hpα : 1 < p.toReal * α := by
    have : p.toReal * α = (1 + p.toReal / q.toReal) / 2 := by dsimp [α]; field_simp [hp_pos.ne']
    linarith [(one_lt_div hq_pos).mpr hqp_real]
  let i₀ : Fin d := ⟨0, hd⟩
  let g0 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (α * (x i₀) ^ 2 / 2)
  let fac : Fin d → ℝ → ℝ := fun j s ↦ if j = i₀ then Real.exp (α * s ^ 2 / 2) else 1
  have hg0_prod : g0 = fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, fac i (y i) := by
    ext y; dsimp [g0]
    rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ by simp [fac, hi])
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    simp [fac]
  have hg0_cd : ContDiff ℝ (⊤ : ℕ∞) g0 :=
    ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.pow 2)).div_const 2).exp
  have hderiv_g0 : ∀ ν : Fin d → ℕ, (multiPartialDeriv ν g0 = 0) ∨
      (multiPartialDeriv ν g0 = fun x : EuclideanSpace ℝ (Fin d) ↦
        (expQuadDerivPoly α (ν i₀)).eval (x i₀) * Real.exp (α * (x i₀) ^ 2 / 2)) := fun ν ↦ by
    by_cases hother : ∀ i : Fin d, i ≠ i₀ → ν i = 0
    · right; ext x
      rw [hg0_prod, multiPartialDeriv_sepProd ν fac x, Finset.prod_eq_single i₀
        (fun i _ hi ↦ by
          have hfun : fac i = fun _ ↦ (1 : ℝ) := funext fun _ ↦ ite_eq_right hi
          rw [hother i hi, iteratedDeriv_zero, hfun])
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simp only [fac, ↓reduceIte]; exact iteratedDeriv_exp_half_quad α (ν i₀) (x i₀)
    · push Not at hother; obtain ⟨j, hjne, hj0⟩ := hother; left; ext x
      rw [hg0_prod, multiPartialDeriv_sepProd ν fac x]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hfun : fac j = fun _ ↦ (1 : ℝ) := funext fun _ ↦ ite_eq_right hjne
      rw [hfun, iteratedDeriv_const, ite_eq_right hj0]
  have hmem_each : ∀ ν ∈ multiIndexFinset d k,
      MemLp (multiPartialDeriv ν g0) q (stdGaussian (EuclideanSpace ℝ (Fin d))) := fun ν _ ↦ by
    rcases hderiv_g0 ν with hz | hform
    · rw [hz]; exact MemLp.zero
    · rw [hform]
      have hcomp_cd : Continuous
          (fun t : ℝ ↦ (expQuadDerivPoly α (ν i₀)).eval t * Real.exp (α * t ^ 2 / 2)) :=
        (expQuadDerivPoly α (ν i₀)).continuous.mul (by fun_prop)
      rw [memLp_iff, eLpNorm_comp_coord0_stdGaussian hd q hcomp_cd]
      exact eLpNorm_poly_mul_exp_half_quad_lt_top hα_pos hq hq_top hqα (expQuadDerivPoly α (ν i₀))
  let Dg : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦ multiPartialDeriv ν g0
  have hSob_ne_top :
      multiDerivSobolevENorm (stdGaussian (EuclideanSpace ℝ (Fin d))) q d k Dg ≠ ⊤ := by
    rw [multiDerivSobolevENorm_def, ite_eq_right hq_top, ← lt_top_iff_ne_top]
    refine (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq_pos)).mpr ?_
    rw [ENNReal.sum_lt_top]
    exact fun ν hν ↦ (ENNReal.rpow_lt_top_iff_of_pos hq_pos).mpr (hmem_each ν hν).eLpNorm_lt_top
  let R0 : ℝ :=
    (multiDerivSobolevENorm (stdGaussian (EuclideanSpace ℝ (Fin d))) q d k Dg).toReal + 1
  have hR0_pos : 0 < R0 := by
    dsimp [R0]; linarith [ENNReal.toReal_nonneg (a := multiDerivSobolevENorm
      (stdGaussian (EuclideanSpace ℝ (Fin d))) q d k Dg)]
  let c : ℝ := R0⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hR0_pos
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c * g0 x
  refine ⟨f, contDiff_const.mul hg0_cd, ?_, ?_⟩
  · have hfac_cd : ∀ (_ : Unit) (_ : () ∈ ({()} : Finset Unit)) (i : Fin d),
        ContDiff ℝ (⊤ : ℕ∞) (fac i) := fun _ _ i ↦ by
      by_cases hi : i = i₀
      · subst hi
        rw [show fac i₀ = fun s : ℝ ↦ Real.exp (α * s ^ 2 / 2) from funext fun _ ↦ ite_eq_left rfl]
        exact ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).exp
      · rw [show fac i = fun _ : ℝ ↦ (1 : ℝ) from funext fun _ ↦ ite_eq_right hi]
        exact contDiff_const
    have hDf : ∀ ν : Fin d → ℕ, multiPartialDeriv ν f = c • Dg ν := fun ν ↦ by
      ext x
      have hf_eq : f = fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ _u ∈ ({()} : Finset Unit),
          c * ∏ i : Fin d, fac i (y i) := by ext y; simp [f, hg0_prod, fac]
      have hsum := multiPartialDeriv_sum_sepProd ({()} : Finset Unit) (fun _ ↦ c)
        (fun _ ↦ fac) hfac_cd ν x
      rw [Finset.sum_singleton] at hsum
      rw [hf_eq, hsum, Pi.smul_apply, smul_eq_mul,
        show Dg ν x = ∏ i : Fin d, iteratedDeriv (ν i) (fac i) (x i) by
          dsimp [Dg]; rw [hg0_prod, multiPartialDeriv_sepProd ν fac x]]
    let Df : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦ multiPartialDeriv ν f
    rw [memGaussianWkpUnitBall_iff]
    refine ⟨Df, (fun ν hν ↦ ?_),
      hasWeakMultiDeriv_of_contDiff k MeasurableSet.univ (contDiff_const.mul hg0_cd), ?_⟩
    · rw [show Df ν = c • Dg ν from hDf ν]; exact (hmem_each ν hν).const_smul c
    have heq_norm : multiDerivSobolevENorm (stdGaussian (EuclideanSpace ℝ (Fin d))) q d k Df =
        ENNReal.ofReal c *
          multiDerivSobolevENorm (stdGaussian (EuclideanSpace ℝ (Fin d))) q d k Dg := by
      rw [multiDerivSobolevENorm_def, multiDerivSobolevENorm_def, ite_eq_right hq_top,
        ite_eq_right hq_top]
      have hterm : ∀ ν : Fin d → ℕ, eLpNorm (Df ν) q (stdGaussian _) ^ q.toReal =
          ENNReal.ofReal c ^ q.toReal * eLpNorm (Dg ν) q (stdGaussian _) ^ q.toReal := fun ν ↦ by
        rw [show Df ν = c • Dg ν from hDf ν, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
          abs_of_pos hc_pos, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
        ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
    rw [heq_norm, ← ENNReal.ofReal_toReal hSob_ne_top, ← ENNReal.ofReal_mul hc_pos.le,
      ENNReal.ofReal_le_one]
    dsimp [c, R0]
    rw [inv_mul_le_one₀ (by linarith [ENNReal.toReal_nonneg (a := multiDerivSobolevENorm
      (stdGaussian (EuclideanSpace ℝ (Fin d))) q d k Dg)])]
    linarith
  · intro hf_memLp
    have hcont_1d : Continuous (fun t : ℝ ↦ c * Real.exp (α * t ^ 2 / 2)) := by fun_prop
    have heLp_lt : eLpNorm (fun t : ℝ ↦ c * Real.exp (α * t ^ 2 / 2)) p (gaussianReal 0 1) < ⊤ := by
      rw [← eLpNorm_comp_coord0_stdGaussian hd p hcont_1d]; exact hf_memLp.eLpNorm_lt_top
    have hlow : ∀ t : ℝ, ENNReal.ofReal (c ^ p.toReal * (Real.sqrt (2 * Real.pi))⁻¹) ≤
        ‖c * Real.exp (α * t ^ 2 / 2)‖ₑ ^ p.toReal *
          ENNReal.ofReal (gaussianPDFReal 0 1 t) := fun t ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (mul_pos hc_pos (Real.exp_pos _)),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        Real.mul_rpow hc_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
      have hexp_ge : 1 ≤ Real.exp (α * t ^ 2 / 2 * p.toReal) * Real.exp (-(t ^ 2 / 2)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff, show α * t ^ 2 / 2 * p.toReal + -(t ^ 2 / 2) =
          (p.toReal * α - 1) * t ^ 2 / 2 by ring]
        exact div_nonneg (mul_nonneg (sub_pos.mpr hpα).le (sq_nonneg t)) zero_le_two
      calc c ^ p.toReal * (Real.sqrt (2 * Real.pi))⁻¹
        _ ≤ c ^ p.toReal * (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (α * t ^ 2 / 2 * p.toReal) * Real.exp (-(t ^ 2 / 2))) :=
            le_mul_of_one_le_right (by positivity) hexp_ge
        _ = c ^ p.toReal * Real.exp (α * t ^ 2 / 2 * p.toReal) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2))) := by ring
    have hlint_lt :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hcont_1d.aestronglyMeasurable).mp
        heLp_lt
    rw [show gaussianReal (0 : ℝ) 1 =
        (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal 0 1 t)) by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def],
      lintegral_withDensity_eq_lintegral_mul₀
        (measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable
        (hcont_1d.measurable.eNorm.pow_const p.toReal).aemeasurable] at hlint_lt
    have hconst_pos : 0 < ENNReal.ofReal (c ^ p.toReal * (Real.sqrt (2 * Real.pi))⁻¹) := by
      rw [ENNReal.ofReal_pos]; positivity
    have hinf : (⊤ : ℝ≥0∞) ≤ ∫⁻ t : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 t) *
        ‖c * Real.exp (α * t ^ 2 / 2)‖ₑ ^ p.toReal ∂volume := by
      calc (⊤ : ℝ≥0∞)
        _ = ENNReal.ofReal (c ^ p.toReal * (Real.sqrt (2 * Real.pi))⁻¹) *
              volume (Set.Ioi (0 : ℝ)) := by rw [Real.volume_Ioi, ENNReal.mul_top hconst_pos.ne']
        _ = ∫⁻ _t in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (c ^ p.toReal * (Real.sqrt (2 * Real.pi))⁻¹) ∂volume :=
            (setLIntegral_const (Set.Ioi (0 : ℝ)) _).symm
        _ ≤ ∫⁻ _t : ℝ, ENNReal.ofReal (c ^ p.toReal * (Real.sqrt (2 * Real.pi))⁻¹) ∂volume :=
            setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (gaussianPDFReal 0 1 t) *
              ‖c * Real.exp (α * t ^ 2 / 2)‖ₑ ^ p.toReal ∂volume :=
            lintegral_mono fun t ↦ by rw [mul_comm (ENNReal.ofReal _)]; exact hlow t
    exact not_lt_of_ge hinf hlint_lt

/-! ### Theorem 2.7 and Theorem D.2 Bernstein-Width Lower Bound -/

private lemma gaussian_bernstein_subspace_base {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (p : ℝ≥0∞) (hp : 1 ≤ p) [Fact (1 ≤ p)] :
    let γ : ℝ := gaussianGamma d k p
    let N : ℕ := n + 1
    let M : ℕ := cubeCellCount hd N
    let cpad : EuclideanSpace ℝ (Fin (n + 1)) → Fin M → ℝ :=
      fun α j ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0
    ∃ (T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d)))),
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)),
        ∃ g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
          (g : EuclideanSpace ℝ (Fin d) → ℝ) = sumGaussianBumps hd γ (cpad α) ∧
          T α = bcfToGaussianLp d p g) ∧
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)), α ≠ 0 → 0 < ‖T α‖) ∧
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)), ∀ j : Fin (n + 1),
        |α j| ≤ 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖) ∧
      (∀ (q : ℝ≥0∞), 1 ≤ q → q ≠ ⊤ → q ≤ p →
        ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
          (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal ≤
            2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * ‖T α‖) ∧
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)),
        ∀ {q : ℝ≥0∞}, 1 ≤ q → q ≠ ⊤ →
        ∀ g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
          (g : EuclideanSpace ℝ (Fin d) → ℝ) = sumGaussianBumps hd γ (cpad α) →
          let Bderiv : ℝ := gaussianBumpDerivConst k *
            (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k
          let lq : ℝ := (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal
          ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
              (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) ≤ 1 →
            MemGaussianWkpUnitBall d k q g) := by
  intro γ N M cpad
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := gaussianGamma_pos hd p hp
  have hγ1 : γ < 1 := gaussianGamma_lt_one hd p hp
  have hM_ge : n + 1 ≤ M := le_cubeCellCount hd (N := N)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hN hM_ge)
  let emb : Fin (n + 1) → Fin M := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hM_ge⟩
  let bFun : Fin (n + 1) → EuclideanSpace ℝ (Fin d) →ᵇ ℝ := fun j ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (shiftedGaussianBump hd γ (emb j))
      (contDiff_shiftedGaussianBump hd γ (emb j) (n := (⊤ : ℕ∞))).continuous 1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (shiftedGaussianBump_nonneg hd γ (emb j) x)]
        exact shiftedGaussianBump_le_one hd γ (emb j) x
  let T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
      Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    { toFun := fun α ↦ ∑ j : Fin (n + 1), α j • bcfToGaussianLp d p (bFun j)
      map_add' := fun _ _ ↦ by simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hT_bcf : ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
      ∃ g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
        (g : EuclideanSpace ℝ (Fin d) → ℝ) = sumGaussianBumps hd γ (cpad α) ∧
        T α = bcfToGaussianLp d p g := fun α ↦ by
    let A : ℝ := ∑ i : Fin (n + 1), |α i|
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hcα_bd : ∀ j : Fin M, |cpad α j| ≤ A := fun j ↦ by
      by_cases hj : j.1 < n + 1
      · simp only [cpad, hj, ↓reduceDIte]
        exact Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ |α i|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨j.1, hj⟩ : Fin (n + 1)))
      · dsimp [cpad]; rw [dite_eq_right hj, abs_zero]; exact hA0
    let g := sumGaussianBumpsBCF hd hN hγ1 hA0 hcα_bd
    have hg_coe : (g : EuclideanSpace ℝ (Fin d) → ℝ) = sumGaussianBumps hd γ (cpad α) :=
      sumGaussianBumpsBCF_coeFn hd hN hγ1 hA0 hcα_bd
    refine ⟨g, hg_coe, ?_⟩
    have hsum_eq : (∑ j : Fin (n + 1), α j • bFun j : EuclideanSpace ℝ (Fin d) →ᵇ ℝ) = g := by
      ext x; rw [FunLike.coe_sum, Finset.sum_apply, hg_coe]
      change (∑ j : Fin (n + 1), α j * shiftedGaussianBump hd γ (emb j) x) =
        sumGaussianBumps hd γ (cpad α) x
      rw [sumGaussianBumps_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin M ↦ j.1 < n + 1)]
      have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ ¬ j.1 < n + 1),
          cpad α j * shiftedGaussianBump hd γ j x) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          dsimp [cpad]; rw [dite_eq_right (Finset.mem_filter.mp hj).2, zero_mul]
      rw [h0, add_zero]
      exact (Finset.sum_nbij' (fun j : Fin (n + 1) ↦ emb j)
        (fun j : Fin M ↦ if hj : j.1 < n + 1 then ⟨j.1, hj⟩ else ⟨0, Nat.zero_lt_succ n⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ Fin.ext (by simp [emb, j.2]))
        (fun j hj ↦ by ext; simp [(Finset.mem_filter.mp hj).2, emb])
        (fun j _ ↦ by simp only [emb, cpad, j.2, ↓reduceDIte]))
    change (∑ j : Fin (n + 1), α j • bcfToGaussianLp d p (bFun j)) = bcfToGaussianLp d p g
    rw [← hsum_eq, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
  have hnorm_formula : ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
      ‖T α‖ = (eLpNorm (sumGaussianBumps hd γ (cpad α)) p
        (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal ∧
      eLpNorm (sumGaussianBumps hd γ (cpad α)) p
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := fun α ↦ by
    obtain ⟨g, hg_eq, hTg⟩ := hT_bcf α
    have hae : (bcfToGaussianLp d p g : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[stdGaussian _]
        sumGaussianBumps hd γ (cpad α) := by
      filter_upwards [bcfToGaussianLp_coeFn (d := d) (p := p) g] with x hx; rw [hx, hg_eq]
    exact ⟨by rw [hTg, Lp.norm_def, eLpNorm_congr_ae hae],
      by rw [← eLpNorm_congr_ae hae, ← hTg]; exact Lp.eLpNorm_ne_top _⟩
  have hinv_gam : ((γ ^ d) ^ (p⁻¹).toReal)⁻¹ ≤ 2 * Real.exp (k : ℝ) :=
    (inv_anti₀ (by positivity) (gaussianGamma_rpow_inv_ge hd (k := k) p hp)).trans_eq
      (by rw [mul_inv, Real.exp_neg, inv_inv]; norm_num)
  have hLp_sub_ge : ∀ (hp_top : p ≠ ⊤) (α : EuclideanSpace ℝ (Fin (n + 1)))
      (Sset : Finset (Fin (n + 1))),
      (∑ j ∈ Sset, |α j| ^ p.toReal) ^ (p⁻¹).toReal ≤
        2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖ := fun hp_top α Sset ↦ by
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    have hge := eLpNorm_sumGaussianBumps_ge_fin hd hN hγ0 hγ1 hp hp_top (cpad α) (Sset.image emb)
    have ⟨hnorm_eq, hne_top⟩ := hnorm_formula α
    have hle_real := ENNReal.toReal_mono hne_top hge
    have hsum_Tset : ∑ j ∈ Sset.image emb, |cpad α j| ^ p.toReal = ∑ j ∈ Sset, |α j| ^ p.toReal :=
      (Finset.sum_nbij emb (fun _ hj ↦ Finset.mem_image_of_mem _ hj)
        (fun _ _ _ _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun _ hy ↦ by rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩)
        (fun j _ ↦ by simp only [cpad, emb, j.2, ↓reduceDIte])).symm
    have hnonneg_base : 0 ≤ (γ ^ d / (M : ℝ)) ^ (p⁻¹).toReal *
        (∑ j ∈ Sset, |α j| ^ p.toReal) ^ (p⁻¹).toReal := by positivity
    rw [← hnorm_eq, hsum_Tset, ENNReal.toReal_ofReal hnonneg_base,
      Real.div_rpow (pow_nonneg hγ0.le d) hM_pos.le, div_eq_mul_inv] at hle_real
    have hpos1 : 0 < (γ ^ d) ^ (p⁻¹).toReal := Real.rpow_pos_of_pos (pow_pos hγ0 d) _
    have hpos2 : 0 < (M : ℝ) ^ (p⁻¹).toReal := Real.rpow_pos_of_pos hM_pos _
    calc (∑ j ∈ Sset, |α j| ^ p.toReal) ^ (p⁻¹).toReal
      _ = ((γ ^ d) ^ (p⁻¹).toReal)⁻¹ * (M : ℝ) ^ (p⁻¹).toReal *
            ((γ ^ d) ^ (p⁻¹).toReal * ((M : ℝ) ^ (p⁻¹).toReal)⁻¹ *
              (∑ j ∈ Sset, |α j| ^ p.toReal) ^ (p⁻¹).toReal) := by
          field_simp [hpos1.ne', hpos2.ne']
      _ ≤ ((γ ^ d) ^ (p⁻¹).toReal)⁻¹ * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖ :=
          mul_le_mul_of_nonneg_left hle_real (by positivity)
      _ ≤ 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_gam hpos2.le) (norm_nonneg _)
  have hT_pos : ∀ α : EuclideanSpace ℝ (Fin (n + 1)), α ≠ 0 → 0 < ‖T α‖ := fun α hα0 ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), α j₀ ≠ 0 := by by_contra! hall; exact hα0 (PiLp.ext hall)
    have ⟨hnorm_eq, hne_top⟩ := hnorm_formula α; rw [hnorm_eq]
    refine ENNReal.toReal_pos ?_ hne_top
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have hge := eLpNorm_sumGaussianBumps_ge_top hd hN hγ0 hγ1 (cpad α) (emb j₀)
      rw [show |cpad α (emb j₀)| = |α j₀| by simp only [cpad, emb, j₀.2, ↓reduceDIte]] at hge
      exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (abs_pos.mpr hj₀)) hge).ne'
    · have hge := eLpNorm_sumGaussianBumps_ge_fin hd hN hγ0 hγ1 hp hp_top (cpad α) {emb j₀}
      have hpos_rhs : 0 < (γ ^ d / (M : ℝ)) ^ (p⁻¹).toReal *
          (∑ j ∈ ({emb j₀} : Finset (Fin M)), |cpad α j| ^ p.toReal) ^ (p⁻¹).toReal := by
        rw [Finset.sum_singleton]; simp only [emb, cpad, j₀.2, ↓reduceDIte]
        exact mul_pos (Real.rpow_pos_of_pos (div_pos (pow_pos hγ0 d) hM_pos) _)
          (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hj₀) _) _)
      exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos_rhs) hge).ne'
  have hcoord_le : ∀ α : EuclideanSpace ℝ (Fin (n + 1)), ∀ j : Fin (n + 1),
      |α j| ≤ 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖ := fun α j ↦ by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have hge := eLpNorm_sumGaussianBumps_ge_top hd hN hγ0 hγ1 (cpad α) (emb j)
      have ⟨hnorm_eq, hne_top⟩ := hnorm_formula α
      have hle_real := ENNReal.toReal_mono hne_top hge
      rw [show |cpad α (emb j)| = |α j| by simp only [cpad, emb, j.2, ↓reduceDIte],
        ENNReal.toReal_ofReal (abs_nonneg _), ← hnorm_eq] at hle_real
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one]
      have hexp1 : (1 : ℝ) ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
      nlinarith [norm_nonneg (T α)]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hle := hLp_sub_ge hp_top α {j}
      rw [Finset.sum_singleton, ← Real.rpow_mul (abs_nonneg _), ENNReal.toReal_inv,
        mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hle
      rwa [ENNReal.toReal_inv]
  have hlq_le : ∀ (q : ℝ≥0∞), 1 ≤ q → q ≠ ⊤ → q ≤ p →
      ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
        (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal ≤
          2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * ‖T α‖ := fun q hq hq_top hqp α ↦ by
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have h_each : ∑ j : Fin (n + 1), |α j| ^ q.toReal ≤
          (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal * (M : ℝ) := by
        calc ∑ j : Fin (n + 1), |α j| ^ q.toReal
          _ ≤ ∑ _j : Fin (n + 1), (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal :=
              Finset.sum_le_sum fun j _ ↦ by
                have hj := hcoord_le α j
                simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hj
                exact Real.rpow_le_rpow (abs_nonneg _) hj hq_pos.le
          _ = (n + 1 : ℝ) * (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; rfl
          _ ≤ (M : ℝ) * (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal :=
              mul_le_mul_of_nonneg_right (by simpa using (Nat.cast_le (α := ℝ)).mpr hM_ge)
                (by positivity)
          _ = (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal * (M : ℝ) := by ring
      have hback := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        h_each (one_div_nonneg.mpr hq_pos.le)
      rw [Real.mul_rpow (by positivity) hM_pos.le, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one, one_div] at hback
      rw [ENNReal.toReal_inv]; exact hback.trans_eq (by ring)
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hqp
      have hsum_pq := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        (s := (Finset.univ : Finset (Fin (n + 1)))) (f := fun j ↦ |α j| ^ q.toReal)
        ((one_le_div hq_pos).mpr hqp_real) (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum_pq
      simp_rw [show ∀ j : Fin (n + 1), (|α j| ^ q.toReal) ^ (p.toReal / q.toReal) =
        |α j| ^ p.toReal from fun j ↦ by
          rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq_pos.ne']] at hsum_pq
      have hsum_p_pow : ∑ j : Fin (n + 1), |α j| ^ p.toReal ≤
          (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖) ^ p.toReal := by
        have h0 := Real.rpow_le_rpow (Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
          (hLp_sub_ge hp_top α Finset.univ) hp_pos.le
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.toReal_inv, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at h0
        rwa [ENNReal.toReal_inv]
      have hmain_pq : (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (p.toReal / q.toReal) ≤
          (n + 1 : ℝ) ^ (p.toReal / q.toReal - 1) *
            (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖) ^ p.toReal := by
        simpa [Nat.cast_add, Nat.cast_one] using
          hsum_pq.trans (mul_le_mul_of_nonneg_left hsum_p_pow
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hback := Real.rpow_le_rpow (Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        hmain_pq (one_div_nonneg.mpr hp_pos.le)
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        show (p.toReal / q.toReal * (1 / p.toReal)) = (q⁻¹).toReal by
          rw [ENNReal.toReal_inv]; field_simp [hp_pos.ne', hq_pos.ne'],
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        show (p.toReal / q.toReal - 1) * (1 / p.toReal) = (q.toReal)⁻¹ - (p.toReal)⁻¹ by
          field_simp [hp_pos.ne', hq_pos.ne']] at hback
      have hexp_nn : 0 ≤ (q.toReal)⁻¹ - (p.toReal)⁻¹ := by linarith [inv_anti₀ hq_pos hqp_real]
      have hnM : (n + 1 : ℝ) ^ ((q.toReal)⁻¹ - (p.toReal)⁻¹) * (M : ℝ) ^ (p⁻¹).toReal ≤
          (M : ℝ) ^ (q⁻¹).toReal :=
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
          (by simpa using (Nat.cast_le (α := ℝ)).mpr hM_ge) hexp_nn)
          (Real.rpow_nonneg hM_pos.le _)).trans_eq
          (by rw [← Real.rpow_add hM_pos, ENNReal.toReal_inv, ENNReal.toReal_inv, sub_add_cancel])
      calc (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal
        _ ≤ (2 * Real.exp (k : ℝ) * ‖T α‖) *
              ((n + 1 : ℝ) ^ ((q.toReal)⁻¹ - (p.toReal)⁻¹) * (M : ℝ) ^ (p⁻¹).toReal) :=
            hback.trans_eq (by ring)
        _ ≤ (2 * Real.exp (k : ℝ) * ‖T α‖) * (M : ℝ) ^ (q⁻¹).toReal :=
            mul_le_mul_of_nonneg_left hnM (by positivity)
        _ = 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * ‖T α‖ := by ring
  have hwkp_fin : ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
      ∀ {q : ℝ≥0∞}, 1 ≤ q → q ≠ ⊤ →
      ∀ g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
        (g : EuclideanSpace ℝ (Fin d) → ℝ) = sumGaussianBumps hd γ (cpad α) →
        let Bderiv : ℝ := gaussianBumpDerivConst k *
          (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k
        let lq : ℝ := (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal
        ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
            (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) ≤ 1 →
          MemGaussianWkpUnitBall d k q g := by
    intro α q hq hq_top g hg_eq Bderiv lq h_scale_bd
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have hBderiv0 : 0 ≤ Bderiv := by
      have := gaussianBumpDerivConst_pos k; have := sub_pos.mpr hγ1; positivity
    let Dg : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ := fun ν ↦ multiPartialDeriv ν g
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) (g : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [hg_eq]; exact contDiff_sumGaussianBumps hd γ (cpad α)
    have hDg_cd : ∀ ν : Fin d → ℕ, ContDiff ℝ (⊤ : ℕ∞) (Dg ν) :=
      fun ν ↦ contDiff_multiPartialDeriv ν hg_cd
    have hDg_eLp : ∀ ν ∈ multiIndexFinset d k,
        eLpNorm (Dg ν) q (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) := fun ν hν ↦ by
      have h_eLp_lt : eLpNorm (Dg ν) q (stdGaussian (EuclideanSpace ℝ (Fin d))) ^ q.toReal ≤
          ENNReal.ofReal (Bderiv ^ q.toReal * (M : ℝ)⁻¹ * ∑ j : Fin (n + 1), |α j| ^ q.toReal) := by
        let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
          (hDg_cd ν).continuous.aestronglyMeasurable,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        let E : Fin M → Set (EuclideanSpace ℝ (Fin d)) :=
          fun j ↦ knotheRosenblattGaussian d ⁻¹' openSubBox hd j
        have hE_meas : ∀ j : Fin M, MeasurableSet (E j) := fun j ↦
          (measurableSet_openSubBox hd j).preimage (measurable_knotheRosenblattGaussian d)
        have hE_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) E :=
          fun j _ j' _ hjne ↦ Set.disjoint_left.mpr fun x hxj hxj' ↦
            Set.disjoint_left.mp (pairwise_disjoint_openSubBox hd hN hjne) hxj hxj'
        have h_mu_E : ∀ j : Fin M, μ (E j) = ENNReal.ofReal ((M : ℝ)⁻¹) := fun j ↦ by
          have hm := measurableSet_openSubBox hd j
          rw [(measurePreserving_knotheRosenblattGaussian d).measure_preimage hm.nullMeasurableSet,
            Measure.restrict_apply hm,
            Set.inter_eq_left.mpr (openSubBox_subset_unitOpenCube hd hN j),
            volume_openSubBox hd j, one_div]
        have hDg_sum : ∀ x, Dg ν x = ∑ j : Fin M,
            cpad α j * multiPartialDeriv ν (shiftedGaussianBump hd γ j) x := fun x ↦ by
          change multiPartialDeriv ν (g : EuclideanSpace ℝ (Fin d) → ℝ) x = _
          rw [hg_eq, multiPartialDeriv_sumGaussianBumps]
        have hcongr_ind : (fun x ↦ ‖Dg ν x‖ₑ ^ q.toReal) =
            (⋃ j : Fin M, E j).indicator (fun x ↦ ‖Dg ν x‖ₑ ^ q.toReal) := by
          ext x
          by_cases hx : x ∈ ⋃ j : Fin M, E j
          · simp [hx]
          · have h0 : Dg ν x = 0 := by
              rw [hDg_sum x]; exact Finset.sum_eq_zero fun j _ ↦ by
                rw [multiPartialDeriv_shiftedGaussianBump_eq_zero_of_notMem hd hN hγ1 j ν
                  (fun hj ↦ hx (Set.mem_iUnion.mpr ⟨j, hj⟩)), mul_zero]
            rw [Set.indicator_of_notMem hx, h0, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos]
        rw [hcongr_ind, lintegral_indicator (MeasurableSet.iUnion hE_meas),
          show (⋃ j : Fin M, E j) = ⋃ j ∈ (Finset.univ : Finset (Fin M)), E j by simp,
          lintegral_biUnion_finset (by simpa using hE_disj) (fun j _ ↦ hE_meas j)]
        have hterm_E : ∀ j : Fin M, (∫⁻ x in E j, ‖Dg ν x‖ₑ ^ q.toReal ∂μ) ≤
            ENNReal.ofReal (Bderiv ^ q.toReal * (M : ℝ)⁻¹ * |cpad α j| ^ q.toReal) := fun j ↦ by
          have hpt_E : ∀ x ∈ E j, ‖Dg ν x‖ₑ ^ q.toReal ≤
              ENNReal.ofReal (Bderiv ^ q.toReal * |cpad α j| ^ q.toReal) := fun x hx ↦ by
            have hsingle : Dg ν x =
                cpad α j * multiPartialDeriv ν (shiftedGaussianBump hd γ j) x := by
              rw [hDg_sum x]; refine Finset.sum_eq_single j (fun j' _ hjne ↦ ?_)
                (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
              rw [multiPartialDeriv_shiftedGaussianBump_eq_zero_of_notMem hd hN hγ1 j' ν
                (Set.disjoint_left.mp (pairwise_disjoint_openSubBox hd hN hjne.symm) hx), mul_zero]
            have hval_le : |Dg ν x| ≤ Bderiv * |cpad α j| := by
              rw [hsingle, abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right
                (abs_multiPartialDeriv_shiftedGaussianBump_le hd hN hγ0 hγ1 j hν x) (abs_nonneg _)
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
            exact ENNReal.ofReal_le_ofReal
              ((Real.rpow_le_rpow (abs_nonneg _) hval_le hq_pos.le).trans_eq
                (Real.mul_rpow hBderiv0 (abs_nonneg _)))
          calc ∫⁻ x in E j, ‖Dg ν x‖ₑ ^ q.toReal ∂μ
            _ ≤ ∫⁻ _x in E j, ENNReal.ofReal (Bderiv ^ q.toReal * |cpad α j| ^ q.toReal) ∂μ :=
                setLIntegral_mono_ae' (hE_meas j) (.of_forall hpt_E)
            _ = ENNReal.ofReal (Bderiv ^ q.toReal * |cpad α j| ^ q.toReal) * μ (E j) :=
                setLIntegral_const (E j) _
            _ = ENNReal.ofReal (Bderiv ^ q.toReal * (M : ℝ)⁻¹ * |cpad α j| ^ q.toReal) := by
                rw [h_mu_E j, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        have hsum_bd : ∑ j : Fin M, |cpad α j| ^ q.toReal =
            ∑ j : Fin (n + 1), |α j| ^ q.toReal := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M ↦ j.1 < n + 1)]
          have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ ¬ j.1 < n + 1),
              |cpad α j| ^ q.toReal) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              dsimp [cpad]
              rw [dite_eq_right (Finset.mem_filter.mp hj).2, abs_zero, Real.zero_rpow hq_pos.ne']
          rw [h0, add_zero]
          exact (Finset.sum_nbij' (fun j : Fin (n + 1) ↦ emb j)
            (fun j : Fin M ↦ if hj : j.1 < n + 1 then ⟨j.1, hj⟩ else ⟨0, Nat.zero_lt_succ n⟩)
            (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun j _ ↦ Fin.ext (by simp [emb, j.2]))
            (fun j hj ↦ by ext; simp [(Finset.mem_filter.mp hj).2, emb])
            (fun j _ ↦ by simp only [cpad, emb, j.2, ↓reduceDIte])).symm
        exact (Finset.sum_le_sum fun j _ ↦ hterm_E j).trans_eq (by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum, hsum_bd])
      have hpow_back := ENNReal.rpow_le_rpow h_eLp_lt (one_div_nonneg.mpr hq_pos.le)
      have hsum_nn : 0 ≤ ∑ j : Fin (n + 1), |α j| ^ q.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq_pos.le)] at hpow_back
      refine hpow_back.trans_eq (congrArg ENNReal.ofReal ?_)
      rw [Real.mul_rpow (by positivity) hsum_nn,
        Real.mul_rpow (Real.rpow_nonneg hBderiv0 _) (inv_nonneg.mpr hM_pos.le),
        ← Real.rpow_mul hBderiv0, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le]
      simp only [lq, one_div, ENNReal.toReal_inv]
    rw [memGaussianWkpUnitBall_iff]
    refine ⟨Dg, fun ν hν ↦ memLp_iff.mpr ((hDg_eLp ν hν).trans_lt ENNReal.ofReal_lt_top),
      hasWeakMultiDeriv_of_contDiff k MeasurableSet.univ hg_cd, ?_⟩
    rw [multiDerivSobolevENorm_def, ite_eq_right hq_top]
    have hcard : ((multiIndexFinset d k).card : ℝ) ≤ ((k : ℝ) + 1) * (d : ℝ) ^ k := by
      exact_mod_cast card_multiIndexFinset_le hd k
    have h1 : (∑ ν ∈ multiIndexFinset d k, eLpNorm (Dg ν) q (stdGaussian _) ^ q.toReal) ≤
        ∑ _ν ∈ multiIndexFinset d k,
          ENNReal.ofReal (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) ^ q.toReal :=
      Finset.sum_le_sum fun ν hν ↦ ENNReal.rpow_le_rpow (hDg_eLp ν hν) hq_pos.le
    rw [Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
    have hsum_le := h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)))
    have hpow_le := ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hq_pos.le)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq_pos.le)] at hpow_le
    refine hpow_le.trans ?_; rw [ENNReal.ofReal_le_one]
    have h_base_nn : 0 ≤ Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq := by positivity
    have hrhs : ((((k : ℝ) + 1) * (d : ℝ) ^ k) *
          (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) ^ q.toReal) ^ (1 / q.toReal) =
        ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
          (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg h_base_nn _),
        Real.mul_rpow (by positivity) (pow_nonneg (Nat.cast_nonneg d) _),
        ← Real.rpow_mul h_base_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg d),
        one_div, ENNReal.toReal_inv]
    rwa [hrhs]
  exact ⟨T, hT_bcf, hT_pos, hcoord_le, hlq_le, hwkp_fin⟩

private lemma gaussian_bernstein_subspace {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ p)] :
    let r : ℝ := ((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
      (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * widthLowerRate d k p q n
    ∃ (T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d)))),
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)), α ≠ 0 → 0 < ‖T α‖) ∧
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)), ‖T α‖ ≤ r →
        ∃ f : EuclideanSpace ℝ (Fin d) →ᵇ ℝ,
          T α = bcfToGaussianLp d p f ∧
          (q = ⊤ → f ∈ ckRdUnitBall d k) ∧
          MemGaussianWkpUnitBall d k q f ∧
          ‖T α‖ ≤ 1) ∧
      0 < r := by
  intro r
  obtain ⟨T, hT_bcf, hT_pos, hcoord_le, hlq_le, hwkp_fin⟩ :=
    gaussian_bernstein_subspace_base hd hn p hp (k := k)
  let γ : ℝ := gaussianGamma d k p
  let N : ℕ := n + 1; let M : ℕ := cubeCellCount hd N
  let cpad : EuclideanSpace ℝ (Fin (n + 1)) → Fin M → ℝ :=
    fun α j ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := gaussianGamma_pos hd p hp
  have hγ1 : γ < 1 := gaussianGamma_lt_one hd p hp
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hN (le_cubeCellCount hd (N := N)))
  have hcb_pos := gaussianBumpDerivConst_pos k
  have hr_pos : 0 < r := by
    have := widthLowerRate_pos hd hn (k := k) p q; have := Real.exp_pos (-(k : ℝ)); positivity
  have hr_le_1 : r ≤ 1 := by
    have hc_le : ((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (one_le_gaussianBumpDerivConst k))
        (Real.one_le_rpow (by linarith) ENNReal.toReal_nonneg))
    have hc0 : 0 ≤ ((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ := by
      positivity
    have ha_le : ((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
        (1 / 8 : ℝ) ≤ 1 := by linarith
    have hb_le : ((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
        (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) ≤ 1 :=
      (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by linarith : -(k : ℝ) ≤ 0))).trans ha_le
    exact (mul_le_of_le_one_right (by positivity) (widthLowerRate_le_one hd hn p q)).trans hb_le
  refine ⟨T, hT_pos, fun α hTα_le ↦ ?_, hr_pos⟩
  obtain ⟨g, hg_eq, hTg⟩ := hT_bcf α
  let A : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j : Fin (n + 1) ↦ |α j|)
  have hA0 : 0 ≤ A :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (n + 1) ↦ |α j|) (Finset.mem_univ 0))
  have hcα_bd : ∀ j : Fin M, |cpad α j| ≤ A := fun j ↦ by
    by_cases hj : j.1 < n + 1
    · simp only [cpad, hj, ↓reduceDIte]
      exact Finset.le_sup' (fun i : Fin (n + 1) ↦ |α i|) (Finset.mem_univ _)
    · dsimp [cpad]; rw [dite_eq_right hj, abs_zero]; exact hA0
  let Bderiv : ℝ := gaussianBumpDerivConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k /
    (1 - γ) ^ k
  let W : ℝ := (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
    (n : ℝ) ^ ((k : ℝ) / (d : ℝ))
  have hderiv_bound : Bderiv ≤ gaussianBumpDerivConst k * (8 : ℝ) ^ k * W := by
    have h0 := derivConst_mul_pow_le hd (k := k) (N := N) (n := n) (cN := 2) (by omega)
      (by norm_num) p hp
    rw [show ((4 : ℝ) * ((2 : ℕ) : ℝ)) = 8 by norm_num] at h0; exact h0
  have hrate := gaussian_widthRate_mul_inv_le hd hn (k := k) p q
  have hBderiv0 : 0 ≤ Bderiv := by have := sub_pos.mpr hγ1; positivity
  have hr_mul : r * ((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal *
      (W * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal))) ≤ (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) := by
    have hpos_c : (8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal ≠ 0 := by
      positivity
    have hrate' : widthLowerRate d k p q n * (W * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal)) ≤ 1 := by
      refine hrate.trans_eq' ?_; dsimp [W]; ring
    calc r * ((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal *
          (W * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal)))
      _ = (((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
            ((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)) *
            ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) *
            (widthLowerRate d k p q n * (W * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal))) := by
          dsimp [r]; ring
      _ ≤ ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) * 1 := by
          rw [inv_mul_cancel₀ hpos_c, one_mul]
          exact mul_le_mul_of_nonneg_left hrate' (by positivity)
      _ = (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) := mul_one _
  have hexp_mul : Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hck_or_wkp : (q = ⊤ → g ∈ ckRdUnitBall d k) ∧ MemGaussianWkpUnitBall d k q g := by
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · have hp_top : p = ⊤ := eq_top_iff.mpr hqp; subst hp_top
      have hA_le : A ≤ 2 * Real.exp (k : ℝ) * r := Finset.sup'_le _ _ fun j _ ↦ by
        have hj := hcoord_le α j
        simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hj
        exact hj.trans (mul_le_mul_of_nonneg_left hTα_le (by positivity))
      have hder1 : A * Bderiv ≤ 1 := by
        have hr_mul' := hr_mul
        simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero,
          Real.rpow_zero, mul_one] at hr_mul'
        calc A * Bderiv
          _ ≤ (2 * Real.exp (k : ℝ) * r) * (gaussianBumpDerivConst k * (8 : ℝ) ^ k * W) :=
              mul_le_mul hA_le hderiv_bound hBderiv0 (by positivity)
          _ = 2 * Real.exp (k : ℝ) * (r * ((8 : ℝ) ^ k * gaussianBumpDerivConst k * W)) := by ring
          _ ≤ 2 * Real.exp (k : ℝ) * ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) :=
              mul_le_mul_of_nonneg_left hr_mul' (by positivity)
          _ ≤ 1 := by rw [show 2 * Real.exp (k : ℝ) * ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) =
              (1 / 4 : ℝ) * (Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) by ring, hexp_mul]; norm_num
      have hg_wkp : MemGaussianWkpUnitBall d k ⊤ g := by
        rw [hg_eq]
        exact sumGaussianBumps_memGaussianWkpUnitBall hd hN hγ0 hγ1 ⊤ hq hA0 hcα_bd
          (by simpa [Bderiv, ENNReal.inv_top] using hder1)
      exact ⟨fun _ ↦ bcf_mem_ckRdUnitBall_of_sumGaussianBumps hd hN hγ0 hγ1 hA0 hcα_bd hder1 hg_eq,
        hg_wkp⟩
    · let lq : ℝ := (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal
      have hlq_le' : lq ≤ 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * r :=
        (hlq_le q hq hq_top hqp α).trans (mul_le_mul_of_nonneg_left hTα_le (by positivity))
      have hM_cancel : (M : ℝ) ^ (-(q⁻¹).toReal) * (M : ℝ) ^ (q⁻¹).toReal = 1 := by
        rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
      have hprod_le : Bderiv * ((M : ℝ) ^ (-(q⁻¹).toReal) * lq) ≤
          (gaussianBumpDerivConst k * (8 : ℝ) ^ k * W) * (2 * Real.exp (k : ℝ) * r) := by
        have hlq_nn : 0 ≤ lq :=
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
        refine mul_le_mul hderiv_bound ?_ (mul_nonneg (Real.rpow_nonneg hM_pos.le _) hlq_nn)
          (by positivity)
        calc (M : ℝ) ^ (-(q⁻¹).toReal) * lq
          _ ≤ (M : ℝ) ^ (-(q⁻¹).toReal) * (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * r) :=
              mul_le_mul_of_nonneg_left hlq_le' (Real.rpow_nonneg hM_pos.le _)
          _ = 2 * Real.exp (k : ℝ) * r := by
              rw [show (M : ℝ) ^ (-(q⁻¹).toReal) *
                (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * r) =
                2 * Real.exp (k : ℝ) * ((M : ℝ) ^ (-(q⁻¹).toReal) * (M : ℝ) ^ (q⁻¹).toReal) * r
                by ring, hM_cancel, mul_one]
      have h_scale_bd : ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
          (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) ≤ 1 := by
        calc ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
              (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq)
          _ = ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
                (Bderiv * ((M : ℝ) ^ (-(q⁻¹).toReal) * lq)) := by ring
          _ ≤ 2 * Real.exp (k : ℝ) * (r * ((8 : ℝ) ^ k * gaussianBumpDerivConst k *
                ((k : ℝ) + 1) ^ (q⁻¹).toReal * (W * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal)))) :=
              (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)
          _ ≤ 2 * Real.exp (k : ℝ) * ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) :=
              mul_le_mul_of_nonneg_left hr_mul (by positivity)
          _ ≤ 1 := by rw [show 2 * Real.exp (k : ℝ) * ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) =
              (1 / 4 : ℝ) * (Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) by ring, hexp_mul]; norm_num
      exact ⟨fun hqt ↦ (hq_top hqt).elim, hwkp_fin α hq hq_top g hg_eq h_scale_bd⟩
  refine ⟨g, hTg, hck_or_wkp.1, hck_or_wkp.2, hTα_le.trans hr_le_1⟩

/-- Real-valued continuous nonlinear $n$-width lower bound on the $R$-ball-truncated class
`gaussianWkpUnitBallLp d k q p ∩ Metric.closedBall 0 R` for $1 \le q \le p \le \infty$ and
`1 ≤ R`. -/
theorem thm_continuous_width_gaussian_wkp_ball (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → q ≤ p → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p q n ≤
          contNonlinearWidth
            (gaussianWkpUnitBallLp d k q p ∩ Metric.closedBall 0 R) n := by
  refine ⟨((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
      (1 / 8 : ℝ) * Real.exp (-(k : ℝ)),
    by have := gaussianBumpDerivConst_pos k; have := Real.exp_pos (-(k : ℝ)); positivity, ?_⟩
  intro d n hd hn p hp hqp _
  obtain ⟨T, hT_pos, hT_mem, -⟩ := gaussian_bernstein_subspace hd hn p q hp hq hqp
  refine bernstein_le_contNonlinearWidth (isBounded_inter_closedBall _ 0 R) T hT_pos ?_
  intro α hα; obtain ⟨f, hTf, -, hwf, hnorm⟩ := hT_mem α hα
  rw [Set.mem_inter_iff, mem_gaussianWkpUnitBallLp_iff]
  exact ⟨⟨f, hwf, hTf ▸ bcfToGaussianLp_coeFn f⟩,
    by rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm.trans hR⟩

/-- Extended-real continuous nonlinear $n$-width lower bound for
$\mathcal{U}(W^{k,q}_{\rho_d}(\mathbb{R}^d))$ in $L^p_{\rho_d}$, holding in `ℝ≥0∞` for all
$1 \le q \le p \le \infty$ without boundedness hypotheses on `gaussianWkpUnitBallLp d k q p`. -/
theorem thm_continuous_width_gaussian_wkp_ebound (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → q ≤ p → [Fact (1 ≤ p)] →
        ENNReal.ofReal (Q * widthLowerRate d k p q n) ≤
          eContNonlinearWidth (gaussianWkpUnitBallLp d k q p) n := by
  obtain ⟨Q, hQ_pos, hball⟩ := thm_continuous_width_gaussian_wkp_ball k q hq (R := 1) le_rfl
  refine ⟨Q, hQ_pos, fun {d n} hd hn p hp hqp _ ↦ ?_⟩
  have he1 : ENNReal.ofReal (Q * widthLowerRate d k p q n) ≤
      eContNonlinearWidth (gaussianWkpUnitBallLp d k q p ∩ Metric.closedBall 0 1) n := by
    have hlt := eContNonlinearWidth_lt_top (isBounded_inter_closedBall
      (gaussianWkpUnitBallLp d k q p) 0 1) n
    rw [← ENNReal.ofReal_toReal hlt.ne, ← contNonlinearWidth_def]
    exact ENNReal.ofReal_le_ofReal (hball hd hn p hp hqp)
  rw [eContNonlinearWidth_def]; refine he1.trans (le_iInf₂ fun enc dec ↦ ?_)
  let enc' : {E : Lp ℝ p (stdGaussian (EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin n) //
      ContinuousOn E (gaussianWkpUnitBallLp d k q p ∩ Metric.closedBall 0 1)} :=
    ⟨enc.1, enc.2.mono Set.inter_subset_left⟩
  have hle : eContNonlinearWidth (gaussianWkpUnitBallLp d k q p ∩ Metric.closedBall 0 1) n ≤
      eWorstError (gaussianWkpUnitBallLp d k q p ∩ Metric.closedBall 0 1) enc'.1 dec := by
    rw [eContNonlinearWidth_def]; exact iInf_le_of_le enc' (iInf_le _ dec)
  exact hle.trans (by rw [eWorstError_def]; exact iSup₂_le fun _ hf ↦ edist_le_eWorstError hf.1)

/-- Real-valued continuous nonlinear $n$-width lower bound for
$\mathcal{U}(W^{k,q}_{\rho_d}(\mathbb{R}^d))$ in $L^p_{\rho_d}$ when $p = q$. When $q < p$,
`gaussianWkpUnitBallLp` is unbounded in $L^p_{\rho_d}$ (`erratum2_gaussian_wkp_not_memLp`), so
real-valued `toReal` widths apply either for `p = q` (`thm_continuous_width_gaussian_wkp`) or on
`· ∩ Metric.closedBall 0 R` (`thm_continuous_width_gaussian_wkp_ball`). -/
theorem thm_continuous_width_gaussian_wkp (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) [Fact (1 ≤ q)] :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      Q * widthLowerRate d k q q n ≤
        contNonlinearWidth (gaussianWkpUnitBallLp d k q q) n := by
  obtain ⟨Q, hQ_pos, hbound⟩ := thm_continuous_width_gaussian_wkp_ebound k q hq
  refine ⟨Q, hQ_pos, fun {d n} hd hn ↦ ?_⟩
  have hlt := eContNonlinearWidth_lt_top (isBounded_gaussianWkpUnitBallLp_of_le d k hq le_rfl) n
  have htoReal := ENNReal.toReal_mono hlt.ne (hbound hd hn q hq le_rfl)
  have hnonneg : 0 ≤ Q * widthLowerRate d k q q n :=
    mul_nonneg hQ_pos.le (widthLowerRate_pos hd hn q q).le
  rwa [ENNReal.toReal_ofReal hnonneg, ← contNonlinearWidth_def] at htoReal

/-- Real-valued continuous nonlinear $n$-width lower bound for $\mathcal{U}(C^k(\mathbb{R}^d))$
in $L^\infty_{\rho_d}$: for every $k \in \mathbb{N}$, there exists $Q > 0$ such that
$Q \cdot \text{widthLowerRate}(d, k, \top, \top, n) \le
d_n(\mathcal{U}(C^k(\mathbb{R}^d)))_{L^\infty_{\rho_d}}$ for all $d \ge 1$ and $n \ge 1$. -/
theorem thm_continuous_width_gaussian_ck (k : ℕ) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      Q * widthLowerRate d k ⊤ ⊤ n ≤
        contNonlinearWidth (bcfToGaussianLp d ⊤ '' ckRdUnitBall d k) n := by
  refine ⟨((8 : ℝ) ^ k * gaussianBumpDerivConst k * ((k : ℝ) + 1) ^ ((⊤ : ℝ≥0∞)⁻¹).toReal)⁻¹ *
      (1 / 8 : ℝ) * Real.exp (-(k : ℝ)), ?_, ?_⟩
  · have := gaussianBumpDerivConst_pos k; have := Real.exp_pos (-(k : ℝ)); positivity
  · intro d n hd hn
    obtain ⟨T, hT_pos, hT_mem, -⟩ := gaussian_bernstein_subspace hd hn ⊤ ⊤ le_top le_top le_rfl
    refine bernstein_le_contNonlinearWidth (isBounded_image_ckRdUnitBall d k ⊤) T hT_pos ?_
    intro α hα; obtain ⟨f, hTf, hf_ck, -, -⟩ := hT_mem α hα
    exact ⟨f, hf_ck rfl, hTf.symm⟩

/-- Gaussian Bernstein-width lower bound in $L^p_{\rho_d}$: for every $k \in \mathbb{N}$ and
$1 \le p < \infty$, there exists $C > 0$ independent of $d$ and $n$ such that
`C * widthLowerRate d k p ⊤ n * (n : ℝ) ^ (-(p⁻¹).toReal) ≤
contNonlinearWidth (bcfToGaussianLp d p '' ckRdUnitBall d k) n` for all $d \ge 1$, $n \ge 1$. -/
theorem contNonlinearWidth_ckRd_lp_ge (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    [Fact (1 ≤ p)] :
    ∃ C > 0, ∀ (d : ℕ), 1 ≤ d → ∀ (n : ℕ), 1 ≤ n →
      C * widthLowerRate d k p ⊤ n * (n : ℝ) ^ (-(p⁻¹).toReal) ≤
        contNonlinearWidth (bcfToGaussianLp d p '' ckRdUnitBall d k) n := by
  refine ⟨((8 : ℝ) ^ k * gaussianBumpDerivConst k)⁻¹ * (1 / 16 : ℝ) * Real.exp (-(k : ℝ)),
    by have := gaussianBumpDerivConst_pos k; have := Real.exp_pos (-(k : ℝ)); positivity, ?_⟩
  intro d hd n hn
  obtain ⟨T, hT_bcf, hT_pos, hcoord_le, -, -⟩ :=
    gaussian_bernstein_subspace_base hd hn p hp (k := k)
  let N : ℕ := n + 1; let M : ℕ := cubeCellCount hd N; let γ : ℝ := gaussianGamma d k p
  let cpad : EuclideanSpace ℝ (Fin (n + 1)) → Fin M → ℝ :=
    fun α j ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := gaussianGamma_pos hd p hp
  have hγ1 : γ < 1 := gaussianGamma_lt_one hd p hp
  have hM_pos : (0 : ℝ) < M :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hN (le_cubeCellCount hd (N := N)))
  let r : ℝ := ((8 : ℝ) ^ k * gaussianBumpDerivConst k)⁻¹ * (1 / 16 : ℝ) *
    Real.exp (-(k : ℝ)) * widthLowerRate d k p ⊤ n * (n : ℝ) ^ (-(p⁻¹).toReal)
  refine bernstein_le_contNonlinearWidth (isBounded_image_ckRdUnitBall d k p) T hT_pos ?_
  intro α hTα_le; obtain ⟨g, hg_eq, hTg⟩ := hT_bcf α
  let A : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j : Fin (n + 1) ↦ |α j|)
  have hA0 : 0 ≤ A :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (n + 1) ↦ |α j|) (Finset.mem_univ 0))
  have hcα_bd : ∀ j : Fin M, |cpad α j| ≤ A := fun j ↦ by
    by_cases hj : j.1 < n + 1
    · simp only [cpad, hj, ↓reduceDIte]
      exact Finset.le_sup' (fun i : Fin (n + 1) ↦ |α i|) (Finset.mem_univ _)
    · dsimp [cpad]; rw [dite_eq_right hj, abs_zero]; exact hA0
  have hA_le : A ≤ 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * r :=
    Finset.sup'_le _ _ fun j _ ↦
      (hcoord_le α j).trans (mul_le_mul_of_nonneg_left hTα_le (by positivity))
  have hM_rpow_le : (M : ℝ) ^ (p⁻¹).toReal * (n : ℝ) ^ (-(p⁻¹).toReal) ≤ 4 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_mn : (M : ℝ) / (n : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hn_pos]; exact_mod_cast (cubeCellCount_le_two_mul hd hN).trans (by omega)
    have hp_inv_le : (p⁻¹).toReal ≤ 1 := by
      rw [ENNReal.toReal_inv]
      exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
    calc (M : ℝ) ^ (p⁻¹).toReal * (n : ℝ) ^ (-(p⁻¹).toReal)
      _ = ((M : ℝ) / (n : ℝ)) ^ (p⁻¹).toReal := by
          rw [Real.div_rpow hM_pos.le hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv]
      _ ≤ (4 : ℝ) ^ (p⁻¹).toReal := Real.rpow_le_rpow (by positivity) h_mn ENNReal.toReal_nonneg
      _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_inv_le
      _ = 4 := Real.rpow_one 4
  let B : ℝ := gaussianBumpDerivConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k /
    (1 - γ) ^ k
  let W : ℝ := (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
    (n : ℝ) ^ ((k : ℝ) / (d : ℝ))
  have hderiv_bound : B ≤ gaussianBumpDerivConst k * (8 : ℝ) ^ k * W := by
    have h0 := derivConst_mul_pow_le hd (k := k) (N := N) (n := n) (cN := 2) (by omega)
      (by norm_num) p hp
    rw [show ((4 : ℝ) * ((2 : ℕ) : ℝ)) = 8 by norm_num] at h0; exact h0
  have hrate : widthLowerRate d k p ⊤ n * W ≤ 1 := by
    simpa [W, ENNReal.inv_top] using gaussian_widthRate_mul_inv_le hd hn (k := k) p ⊤
  have hpos_c : (8 : ℝ) ^ k * gaussianBumpDerivConst k ≠ 0 := by
    have := gaussianBumpDerivConst_pos k; positivity
  have hexp_mul : Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hB0 : 0 ≤ B := by
    have := gaussianBumpDerivConst_pos k; have := sub_pos.mpr hγ1; positivity
  have hder1 : A * B ≤ 1 := by
    calc A * B
      _ ≤ (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * r) *
            (gaussianBumpDerivConst k * (8 : ℝ) ^ k * W) :=
          mul_le_mul hA_le hderiv_bound hB0 (hA0.trans hA_le)
      _ = (2 * (Real.exp (k : ℝ) * Real.exp (-(k : ℝ)))) * (1 / 16 : ℝ) *
            (((8 : ℝ) ^ k * gaussianBumpDerivConst k)⁻¹ *
              ((8 : ℝ) ^ k * gaussianBumpDerivConst k)) *
            ((M : ℝ) ^ (p⁻¹).toReal * (n : ℝ) ^ (-(p⁻¹).toReal)) *
            (widthLowerRate d k p ⊤ n * W) := by dsimp [r]; ring
      _ = (2 * 1) * (1 / 16 : ℝ) * 1 *
            ((M : ℝ) ^ (p⁻¹).toReal * (n : ℝ) ^ (-(p⁻¹).toReal)) *
            (widthLowerRate d k p ⊤ n * W) := by rw [hexp_mul, inv_mul_cancel₀ hpos_c]
      _ ≤ (2 * 1) * (1 / 16 : ℝ) * 1 * 4 * 1 := by
          have hw_nn : 0 ≤ widthLowerRate d k p ⊤ n * W :=
            mul_nonneg (widthLowerRate_pos hd hn (k := k) p ⊤).le (by dsimp [W]; positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hM_rpow_le (by norm_num))
            hrate hw_nn (by norm_num)
      _ ≤ 1 := by norm_num
  exact ⟨g, bcf_mem_ckRdUnitBall_of_sumGaussianBumps hd hN hγ0 hγ1 hA0 hcα_bd hder1 hg_eq,
    hTg.symm⟩

end Papers.arxiv_2405_15992

end
