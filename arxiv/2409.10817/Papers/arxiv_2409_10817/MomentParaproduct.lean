module

public import Papers.arxiv_2409_10817.MomentProductVanishing

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Moment Paraproducts `g ≺_ℓ h`, Three-Component Derivatives `D^k(f, g, h)`, and `Ω^{α, β, γ}`

This module defines the higher-order moment paraproducts $g \prec_\ell h$, the bounded continuous
formal derivatives $D^k(f, g, h)$, and the three-component Taylor remainder
$\Omega^{\alpha, \beta, \gamma}(f, g, h)$ from Theorem 1.1(2) and Section 3 (`main.tex` lines
117–142 and 634–681) of Masato Hoshino's *"A note on the Taylor estimates of iterated
paraproducts"* (`arXiv:2409.10817v1`):

* `momentParaproductSeq`, `isDyadicBlockSeq_momentParaproductSeq`: the dyadic sequence
  $\{\Delta_{< j - 1}^\ell g \cdot \Delta_{j - 1} h\}_{j = 0}^\infty$ belongs to
  $\mathbb{B}^{\beta + \gamma + |\ell|}$ when $\ell \neq 0$.
* `momentParaproduct`, `momentParaproduct_zero`, `momentParaproduct_memLPBesov`: the moment
  paraproduct $g \prec_\ell h \in B_{\infty, \infty}^{\beta + \gamma + |\ell|}$ ($\ell \neq 0$) and
  its identification $g \prec_0 h = g \prec h$.
* `isNonIntInterval_triple`, `isNonIntInterval_pair_sum`: non-integrality verification on
  $[0, 3)$ and $[0, 2)$ under the six hypotheses of Theorem 1.1.
* `DThreeFunc`, `DThreeFunc_continuous_and_bound`: bounded continuous formal derivative
  $D^k(f, g, h)$ for $|k| < \alpha + \beta + \gamma$.
* `omegaTwoEll`, `omegaThree`: $\Omega_\ell^{\beta, \gamma}(g, h)$ and
  $\Omega^{\alpha, \beta, \gamma}(f, g, h)$ (`\eqref{mainthm2}`).
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section MomentParaproductSection

variable {d : ℕ}

/-- Dyadic block sequence for the moment paraproduct $g \prec_k h$:
`j ↦ Δ_{< j - 1}^k g * Δ_{j - 1} h`. -/
def momentParaproductSeq {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β γ : ℝ} (hβ : 0 < β) (k : MultiIndex d) {g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h) :
    ℕ → CoordinateSpace d → ℂ :=
  let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
  bpairProd 1 (momentBlockSeq hLP k (besovRep hLP hβ hg)) hSeq

/-- Unfolding lemma for `momentParaproductSeq`. -/
theorem momentParaproductSeq_def {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β γ : ℝ} (hβ : 0 < β) (k : MultiIndex d) {g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h) :
    momentParaproductSeq hLP hβ k hg hh =
      bpairProd 1 (momentBlockSeq hLP k (besovRep hLP hβ hg))
        (lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose) :=
  rfl

/-- Dyadic block membership of `momentParaproductSeq` in `𝔹^γ(8/3)` for all `k`. -/
theorem isDyadicBlockSeq_momentParaproductSeq_gamma {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {β γ : ℝ} (hβ : 0 < β) (k : MultiIndex d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g h : 𝓢'(CoordinateSpace d, ℂ)}
        (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h),
        IsDyadicBlockSeq (8 / 3) γ ∞ ∞ (momentParaproductSeq hLP hβ k hg hh) ∧
          dyadicNorm γ ∞ ∞ (momentParaproductSeq hLP hβ k hg hh) ≤
            C * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h := by
  obtain ⟨Cm, hCm0, hm⟩ := isDyadicBlockSeq_momentBlockSeq hLP hβ k
  have hβk : 0 < β + k.degree := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
  have hinv0 : 0 ≤ (1 - (2 : ℝ) ^ (-(β + k.degree)))⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_neg_of_pos hβk)).le)
  refine ⟨(1 - (2 : ℝ) ^ (-(β + k.degree)))⁻¹ * Cm * (2 : ℝ) ^ γ,
    mul_nonneg (mul_nonneg hinv0 hCm0) (by positivity), fun {g h} hg hh ↦ ?_⟩
  have hg_seq := hm hg
  have hh_seq := isDyadicBlockSeq_lpSmoothSeq hLP hh (memLPBesov_iff.1 hh).choose_spec.1
  obtain ⟨hseq, hnorm⟩ := isDyadicBlockSeq_bpairProd 1 hβk hg_seq.1 hh_seq.1
  rw [show (4 / 3 : ℝ) + 4 / 3 = 8 / 3 by norm_num] at hseq
  refine ⟨hseq, hnorm.trans ?_⟩
  calc (1 - (2 : ℝ) ^ (-(β + k.degree)))⁻¹ *
        dyadicNorm (β + k.degree) ∞ ∞ (momentBlockSeq hLP k (besovRep hLP hβ hg)) *
        dyadicNorm γ ∞ ∞ (lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose)
      ≤ (1 - (2 : ℝ) ^ (-(β + k.degree)))⁻¹ * (Cm * lpBesovNorm χ ϱ β ∞ ∞ g) *
          ((2 : ℝ) ^ γ * lpBesovNorm χ ϱ γ ∞ ∞ h) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg_seq.2 hinv0) hh_seq.2
          (dyadicNorm_nonneg _ _ _ _)
          (mul_nonneg hinv0 (mul_nonneg hCm0 (lpBesovNorm_nonneg _ _ _ _ _ g)))
    _ = (1 - (2 : ℝ) ^ (-(β + k.degree)))⁻¹ * Cm * (2 : ℝ) ^ γ *
          lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h := by ring

/-- When `k ≠ 0`, `momentParaproductSeq` belongs to `𝔹^{β + γ + |k|}(8 / 3)` because
`∑_{i < j - 1} Δ_{i-1}^k g = -∑_{i ≥ j - 1} Δ_{i-1}^k g = O(2^{-j(β + |k|)})`. -/
theorem isDyadicBlockSeq_momentParaproductSeq {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {β γ : ℝ} (hβ : 0 < β) {k : MultiIndex d} (hk : k ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g h : 𝓢'(CoordinateSpace d, ℂ)}
        (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h),
        IsDyadicBlockSeq (8 / 3) (β + γ + k.degree) ∞ ∞
            (momentParaproductSeq hLP hβ k hg hh) ∧
          dyadicNorm (β + γ + k.degree) ∞ ∞ (momentParaproductSeq hLP hβ k hg hh) ≤
            C * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h := by
  obtain ⟨Cm, hCm0, hm⟩ := isDyadicBlockSeq_momentBlockSeq hLP hβ k
  have hβk : 0 < β + k.degree := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
  have hr : (2 : ℝ) ^ (-(β + k.degree)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hβk)
  let K : ℝ := (2 : ℝ) ^ (β + k.degree) * (1 - (2 : ℝ) ^ (-(β + k.degree)))⁻¹
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (inv_nonneg.2 (sub_nonneg.2 hr.le))
  let C : ℝ := K * Cm * (2 : ℝ) ^ γ
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg hK0 hCm0) (by positivity)
  refine ⟨C, hC0, fun {g h} hg hh ↦ ?_⟩
  obtain ⟨_, _, hγ⟩ := isDyadicBlockSeq_momentParaproductSeq_gamma hLP hβ k
  have hseq_γ := (hγ hg hh).1
  have hg_seq := hm hg
  have hh_seq := isDyadicBlockSeq_lpSmoothSeq hLP hh (memLPBesov_iff.1 hh).choose_spec.1
  let vSeq := momentBlockSeq hLP k (besovRep hLP hβ hg)
  let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
  have hsum_v (x : CoordinateSpace d) :
      Summable (fun i : ℕ ↦ ‖vSeq i x‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
      (dyadicNorm (β + k.degree) ∞ ∞ vSeq)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    refine (norm_dyadicBlock_le hg_seq.1 i x).trans_eq ?_
    rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-(β + k.degree)) (i : ℝ), mul_neg, mul_comm]
  have hlow_le (j : ℕ) (x : CoordinateSpace d) :
      ‖partialSumLt 1 vSeq j x‖ ≤
        K * Cm * lpBesovNorm χ ϱ β ∞ ∞ g * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := by
    rw [partialSumLt_apply]
    have hsplit : (∑ i ∈ Finset.range (j - 1), vSeq i x) +
        ∑' i : ℕ, vSeq (i + (j - 1)) x = 0 := by
      have h0 : ∑' i : ℕ, vSeq i x = 0 := by
        rw [← dyadicSum_apply, dyadicSum_momentBlockSeq_eq_zero hLP hβ hk hg, Pi.zero_apply]
      simpa only [Nat.add_comm] using ((hsum_v x).of_norm.sum_add_tsum_nat_add (j - 1)).trans h0
    have hneg_eq : ∑ i ∈ Finset.range (j - 1), vSeq i x = -∑' i : ℕ, vSeq (i + (j - 1)) x :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [hneg_eq, norm_neg]
    have hsum_tail : Summable (fun i : ℕ ↦ vSeq (i + (j - 1)) x) :=
      ((hsum_v x).of_norm.comp_injective (add_left_injective (j - 1)))
    have htail_bd : ∀ i : ℕ, ‖vSeq (i + (j - 1)) x‖ ≤
        dyadicNorm (β + k.degree) ∞ ∞ vSeq * (2 : ℝ) ^ (-(((j - 1 : ℕ) : ℝ) * (β + k.degree))) *
          ((2 : ℝ) ^ (-(β + k.degree))) ^ i := fun i ↦ by
      calc ‖vSeq (i + (j - 1)) x‖
          ≤ (2 : ℝ) ^ (-(((i + (j - 1) : ℕ) : ℝ) * (β + k.degree))) *
              dyadicNorm (β + k.degree) ∞ ∞ vSeq :=
            norm_dyadicBlock_le hg_seq.1 (i + (j - 1)) x
        _ = dyadicNorm (β + k.degree) ∞ ∞ vSeq *
              (2 : ℝ) ^ (-(((j - 1 : ℕ) : ℝ) * (β + k.degree))) *
              ((2 : ℝ) ^ (-(β + k.degree))) ^ i := by
            rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-(β + k.degree)) (i : ℝ),
              mul_comm _ (dyadicNorm (β + k.degree) ∞ ∞ vSeq), mul_assoc, ← Real.rpow_add two_pos]
            congr 2; push_cast; ring
    have hmaj_sum : Summable (fun i : ℕ ↦ dyadicNorm (β + k.degree) ∞ ∞ vSeq *
        (2 : ℝ) ^ (-(((j - 1 : ℕ) : ℝ) * (β + k.degree))) * ((2 : ℝ) ^ (-(β + k.degree))) ^ i) :=
      (summable_geometric_of_lt_one (by positivity) hr).mul_left _
    refine (norm_tsum_le_tsum_norm hsum_tail.norm).trans
      ((hsum_tail.norm.tsum_le_tsum htail_bd hmaj_sum).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
    have hpow_j : (2 : ℝ) ^ (-(((j - 1 : ℕ) : ℝ) * (β + k.degree))) ≤
        (2 : ℝ) ^ (β + k.degree) * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hj_le : (j : ℝ) - 1 ≤ ((j - 1 : ℕ) : ℝ) := by
        rcases j with _ | j'
        · norm_num
        · push_cast; norm_num
      nlinarith [hβk]
    calc dyadicNorm (β + k.degree) ∞ ∞ vSeq * (2 : ℝ) ^ (-(((j - 1 : ℕ) : ℝ) * (β + k.degree))) *
          (1 - (2 : ℝ) ^ (-(β + k.degree)))⁻¹
        ≤ dyadicNorm (β + k.degree) ∞ ∞ vSeq *
            ((2 : ℝ) ^ (β + k.degree) * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree)))) *
            (1 - (2 : ℝ) ^ (-(β + k.degree)))⁻¹ := by
          gcongr
          exact dyadicNorm_nonneg _ _ _ _
      _ ≤ (Cm * lpBesovNorm χ ϱ β ∞ ∞ g) *
            ((2 : ℝ) ^ (β + k.degree) * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree)))) *
            (1 - (2 : ℝ) ^ (-(β + k.degree)))⁻¹ := by
          gcongr; exact hg_seq.2
      _ = K * Cm * lpBesovNorm χ ϱ β ∞ ∞ g * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := by
          dsimp only [K]; ring
  have hbd (j : ℕ) (x : CoordinateSpace d) :
      ‖momentParaproductSeq hLP hβ k hg hh j x‖ ≤
        (C * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h) *
          (2 : ℝ) ^ (-((j : ℝ) * (β + γ + k.degree))) := by
    rw [momentParaproductSeq_def, bpairProd_apply, norm_mul]
    have hh_bd : ‖hSeq j x‖ ≤
        ((2 : ℝ) ^ γ * lpBesovNorm χ ϱ γ ∞ ∞ h) * (2 : ℝ) ^ (-((j : ℝ) * γ)) := by
      refine (norm_dyadicBlock_le hh_seq.1 j x).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hh_seq.2 (by positivity)
    refine (mul_le_mul (hlow_le j x) hh_bd (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hK0 hCm0) (lpBesovNorm_nonneg _ _ _ _ _ g))
        (by positivity))).trans_eq ?_
    have hexp : (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) * (2 : ℝ) ^ (-((j : ℝ) * γ)) =
        (2 : ℝ) ^ (-((j : ℝ) * (β + γ + k.degree))) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    calc K * Cm * lpBesovNorm χ ϱ β ∞ ∞ g * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) *
          ((2 : ℝ) ^ γ * lpBesovNorm χ ϱ γ ∞ ∞ h * (2 : ℝ) ^ (-((j : ℝ) * γ)))
        = (K * Cm * (2 : ℝ) ^ γ * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h) *
            ((2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) * (2 : ℝ) ^ (-((j : ℝ) * γ))) := by ring
      _ = (C * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h) *
            (2 : ℝ) ^ (-((j : ℝ) * (β + γ + k.degree))) := by rw [hexp]
  have hvan : ∀ (j : ℕ) (w : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))),
      (w : CoordinateSpace d → ℂ) =ᵐ[volume] momentParaproductSeq hLP hβ k hg hh j →
      IsVanishingOn (𝓕 (w : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) ((8 / 3 : ℝ) * 2 ^ j))ᶜ := fun j w hw ↦ by
    obtain ⟨_, _, u, hae_u, hvan_u, _⟩ := hseq_γ
    have hlp_eq : w = u j := Lp.ext (hw.trans (hae_u j).symm)
    rw [hlp_eq]
    exact hvan_u j
  exact isDyadicBlockSeq_and_dyadicNorm_le_of_top (by norm_num)
    (mul_nonneg (mul_nonneg hC0 (lpBesovNorm_nonneg _ _ _ _ _ g)) (lpBesovNorm_nonneg _ _ _ _ _ h))
    hseq_γ.2.1 hbd hvan

/-- Moment paraproduct $g \prec_k h :=
\sum_{j = 0}^\infty \Delta_{< j - 1}^k g \, \Delta_{j - 1} h$
in $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$. -/
def momentParaproduct {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (k : MultiIndex d)
    {g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h) :
    𝓢'(CoordinateSpace d, ℂ) :=
  let hseq := ((isDyadicBlockSeq_momentParaproductSeq_gamma hLP hβ k).choose_spec.2 hg hh).1
  ((dyadicSumLp hγ hseq : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    𝓢'(CoordinateSpace d, ℂ))

/-- Definition unfolding of `momentParaproduct`. -/
theorem momentParaproduct_def {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (k : MultiIndex d)
    {g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h) :
    momentParaproduct hLP hβ hγ k hg hh =
      ((dyadicSumLp hγ ((isDyadicBlockSeq_momentParaproductSeq_gamma hLP hβ k).choose_spec.2
        hg hh).1 : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ)) :=
  rfl

/-- At `k = 0`, `momentParaproduct hLP hβ hγ 0 hg hh = bonyParaproduct χ ϱ g h`. -/
theorem momentParaproduct_zero {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h) :
    momentParaproduct hLP hβ hγ 0 hg hh = bonyParaproduct χ ϱ g h := by
  have hseq :=
    ((isDyadicBlockSeq_momentParaproductSeq_gamma hLP hβ (0 : MultiIndex d)).choose_spec.2 hg hh).1
  obtain ⟨hw, hbony⟩ := bonyParaproduct_toDistr_eq_dyadicSum hLP hβ hγ hg hh
    (memLPBesov_iff.1 hg).choose_spec.1 (memLPBesov_iff.1 hh).choose_spec.1
  have hseq_eq : momentParaproductSeq hLP hβ 0 hg hh =
      fun j x ↦ (∑ i ∈ Finset.range (j - 1),
          lpSmoothSeq hLP (memLPBesov_iff.1 hg).choose i x) *
        lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose j x := by
    ext j x
    rw [momentParaproductSeq_def, bpairProd_apply, partialSumLt_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [momentBlockSeq_zero_eq_lpSmoothSeq hLP hβ hg (memLPBesov_iff.1 hg).choose_spec.1]
  have hlp_eq : dyadicSumLp hγ hseq = dyadicSumLp hγ hw :=
    Lp.ext ((dyadicSumLp_ae_eq hγ hseq).trans
      ((EventuallyEq.of_eq (congrArg (fun f ↦ dyadicSum f) hseq_eq)).trans
        (dyadicSumLp_ae_eq hγ hw).symm))
  rw [momentParaproduct_def, hlp_eq, hbony]

/-- Besov regularity of $g \prec_k h$ for $k \neq 0$:
$g \prec_k h \in B_{\infty, \infty}^{\beta + \gamma + |k|}$ with norm
$\lesssim \|g\|_{B^\beta_{\infty, \infty}} \|h\|_{B^\gamma_{\infty, \infty}}$. -/
theorem momentParaproduct_memLPBesov {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {k : MultiIndex d} (hk : k ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g h : 𝓢'(CoordinateSpace d, ℂ)}
        (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h),
        MemLPBesov χ ϱ (β + γ + k.degree) ∞ ∞ (momentParaproduct hLP hβ hγ k hg hh) ∧
          lpBesovNorm χ ϱ (β + γ + k.degree) ∞ ∞ (momentParaproduct hLP hβ hγ k hg hh) ≤
            C * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h := by
  have hs : 0 < β + γ + k.degree := by positivity
  obtain ⟨Cs, hCs0, hsyn⟩ := exists_ball_synthesis_memLPBesov hLP (c := 8 / 3) hs
  obtain ⟨Cb, hCb0, hmb⟩ := isDyadicBlockSeq_momentParaproductSeq hLP hβ hk (γ := γ)
  refine ⟨Cs * ((2 : ℝ) ^ (-(β + γ + k.degree)) * Cb),
    mul_nonneg hCs0 (mul_nonneg (by positivity) hCb0), fun {g h} hg hh ↦ ?_⟩
  have hseq_γ := ((isDyadicBlockSeq_momentParaproductSeq_gamma hLP hβ k).choose_spec.2 hg hh).1
  obtain ⟨hseq_s, hnorm_s⟩ := hmb hg hh
  let B : ℝ := (2 : ℝ) ^ (-(β + γ + k.degree)) *
    (Cb * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h)
  have hB0 : 0 ≤ B := mul_nonneg (by positivity)
    (mul_nonneg (mul_nonneg hCb0 (lpBesovNorm_nonneg _ _ _ _ _ g))
      (lpBesovNorm_nonneg _ _ _ _ _ h))
  let b : lp (fun _ : ℕ ↦ ℝ) ∞ :=
    ⟨fun _ ↦ B, memℓp_infty ⟨B, Set.forall_mem_range.2 fun _ ↦
      le_of_eq (Real.norm_of_nonneg hB0)⟩⟩
  have hvan_w (n : ℕ) : IsVanishingOn
      (𝓕 (dyadicBlockLp hseq_s n : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall 0 ((8 / 3 : ℝ) * 2 ^ n))ᶜ := by
    obtain ⟨_, _, u, hae_u, hvan_u, _⟩ := id hseq_s
    have hlp_eq : dyadicBlockLp hseq_s n = u n :=
      Lp.ext ((dyadicBlockLp_ae_eq hseq_s n).trans (hae_u n).symm)
    rw [hlp_eq]
    exact hvan_u n
  have hwb (n : ℕ) : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (β + γ + k.degree)) *
      ‖dyadicBlockLp hseq_s n‖ ≤ b n := by
    have hn_le : ‖dyadicBlockLp hseq_s n‖ ≤ (2 : ℝ) ^ (-((n : ℝ) * (β + γ + k.degree))) *
        (Cb * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h) :=
      (norm_dyadicBlockLp_le hseq_s n).trans (mul_le_mul_of_nonneg_left hnorm_s (by positivity))
    have hexp : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * (β + γ + k.degree)) =
        (2 : ℝ) ^ (-(β + γ + k.degree)) * (2 : ℝ) ^ ((n : ℝ) * (β + γ + k.degree)) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    have hmul : (2 : ℝ) ^ ((n : ℝ) * (β + γ + k.degree)) * ‖dyadicBlockLp hseq_s n‖ ≤
        Cb * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h := by
      calc (2 : ℝ) ^ ((n : ℝ) * (β + γ + k.degree)) * ‖dyadicBlockLp hseq_s n‖
          ≤ (2 : ℝ) ^ ((n : ℝ) * (β + γ + k.degree)) *
              ((2 : ℝ) ^ (-((n : ℝ) * (β + γ + k.degree))) *
                (Cb * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h)) :=
            mul_le_mul_of_nonneg_left hn_le (by positivity)
        _ = ((2 : ℝ) ^ ((n : ℝ) * (β + γ + k.degree)) *
              (2 : ℝ) ^ (-((n : ℝ) * (β + γ + k.degree)))) *
              (Cb * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h) := by ring
        _ = Cb * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h := by
            rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hexp, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  obtain ⟨U, hU_lim, hU_mem, hU_norm⟩ :=
    hsyn (dyadicBlockLp hseq_s) b hvan_w hwb
  have hlim_eq : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, (dyadicBlockLp hseq_s n : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (momentParaproduct hLP hβ hγ k hg hh)) := by
    refine (tendsto_sum_dyadicBlock_toDistr hγ hseq_γ).congr fun N ↦ ?_
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    exact Lp.ext ((dyadicBlockLp_ae_eq hseq_γ n).trans (dyadicBlockLp_ae_eq hseq_s n).symm)
  have hU_eq : (U : 𝓢'(CoordinateSpace d, ℂ)) = momentParaproduct hLP hβ hγ k hg hh :=
    tendsto_nhds_unique hU_lim hlim_eq
  rw [← hU_eq]
  refine ⟨hU_mem, hU_norm.trans ?_⟩
  have hb_norm : ‖b‖ ≤ B := by
    rw [lp.norm_eq_ciSup]
    exact ciSup_le fun _ ↦ le_of_eq (Real.norm_of_nonneg hB0)
  calc Cs * ‖b‖ ≤ Cs * B := mul_le_mul_of_nonneg_left hb_norm hCs0
    _ = Cs * ((2 : ℝ) ^ (-(β + γ + k.degree)) * Cb) *
          lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h := by
        dsimp only [B]; ring

end MomentParaproductSection

section ThreeComponentDefs

variable {d : ℕ}

/-- Non-integrality verification on `[0, 3)` for `(α - |k|, β + |k|, γ)`. -/
theorem isNonIntInterval_triple {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hγ_not : ∀ n : ℕ, γ ≠ n) (hαβ_not : ∀ n : ℕ, α + β ≠ n)
    (hβγ_not : ∀ n : ℕ, β + γ ≠ n) (hαβγ_not : ∀ n : ℕ, α + β + γ ≠ n)
    (k : MultiIndex d) :
    IsNonIntInterval (tripleSeq (α - k.degree) (β + k.degree) γ) 0 3 := by
  intro a b ha0 hab hb0 n heq
  rcases (by omega :
      a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 0 ∧ b = 3 ∨
      a = 1 ∧ b = 2 ∨ a = 1 ∧ b = 3 ∨ a = 2 ∧ b = 3) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [alphaSum_singleton, tripleSeq_zero] at heq
    exact hα_not (n + k.degree) (by push_cast; linarith)
  · rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide),
      tripleSeq_zero, tripleSeq_one] at heq
    exact hαβ_not n (by linarith)
  · rw [alphaSum_def, show Finset.Ico 0 3 = {0, 1, 2} from rfl,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      tripleSeq_zero, tripleSeq_one, tripleSeq_two] at heq
    exact hαβγ_not n (by linarith)
  · rw [alphaSum_singleton, tripleSeq_one] at heq
    have hkn : k.degree < n := by
      have : (k.degree : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    exact hβ_not (n - k.degree) (by rw [Nat.cast_sub hkn.le]; linarith)
  · rw [alphaSum_def, show Finset.Ico 1 3 = {1, 2} from rfl, Finset.sum_pair (by decide),
      tripleSeq_one, tripleSeq_two] at heq
    have hkn : k.degree < n := by
      have : (k.degree : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this
    exact hβγ_not (n - k.degree) (by rw [Nat.cast_sub hkn.le]; linarith)
  · rw [alphaSum_singleton, tripleSeq_two] at heq
    exact hγ_not n heq

/-- Non-integrality verification on `[0, 2)` for `(α + β, γ)`. -/
theorem isNonIntInterval_pair_sum {α β γ : ℝ}
    (hγ_not : ∀ n : ℕ, γ ≠ n) (hαβ_not : ∀ n : ℕ, α + β ≠ n)
    (hαβγ_not : ∀ n : ℕ, α + β + γ ≠ n) :
    IsNonIntInterval (pairSeq (α + β) γ) 0 2 := by
  intro a b ha0 hab hb0 n heq
  rcases (by omega : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [alphaSum_singleton, pairSeq_zero] at heq
    exact hαβ_not n heq
  · rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide),
      pairSeq_zero, pairSeq_one] at heq
    exact hαβγ_not n heq
  · rw [alphaSum_singleton, pairSeq_one] at heq
    exact hγ_not n heq

/-- Explicit three-component formal derivative $D^m(f, g, h)(x)$:
`∑_{|k| < α} D_{[0, 3)}^m(∂^k f, Δ^k g, h)(x) + D_{[0, 2)}^m(R, h)(x)`. -/
def DThreeFunc {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) {f g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hh : MemLPBesov χ ϱ γ ∞ ∞ h) (m : MultiIndex d) (x : CoordinateSpace d) : ℂ :=
  let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
  let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
  let gRep := besovRep hLP hβ hg
  let rSeq := remainderBlockSeq hLP hα hf hg hβ
  (∑ k ∈ multiIndexLt d α,
    DFunc 1 (tripleSeq (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) hSeq)
      (tripleSeq (α - k.degree) (β + k.degree) γ) 0 3 m x) +
    DFunc 1 (pairSeq rSeq hSeq) (pairSeq (α + β) γ) 0 2 m x

/-- Definition unfolding of `DThreeFunc`. -/
theorem DThreeFunc_def {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) {f g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hh : MemLPBesov χ ϱ γ ∞ ∞ h) (m : MultiIndex d) (x : CoordinateSpace d) :
    DThreeFunc hLP hα hβ hf hg hh m x =
      (∑ k ∈ multiIndexLt d α,
        DFunc 1
          (tripleSeq (partialDerivSeq k (lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose))
            (momentBlockSeq hLP k (besovRep hLP hβ hg))
            (lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose))
          (tripleSeq (α - k.degree) (β + k.degree) γ) 0 3 m x) +
        DFunc 1
          (pairSeq (remainderBlockSeq hLP hα hf hg hβ)
            (lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose))
          (pairSeq (α + β) γ) 0 2 m x :=
  rfl

/-- Continuity and uniform $L^\infty$ bound for `DThreeFunc` when `|m| < α + β + γ`. -/
theorem DThreeFunc_continuous_and_bound {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n) (hγ_not : ∀ n : ℕ, γ ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n) (hβγ_not : ∀ n : ℕ, β + γ ≠ n)
    (hαβγ_not : ∀ n : ℕ, α + β + γ ≠ n)
    {m : MultiIndex d} (hm : (m.degree : ℝ) < α + β + γ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g h : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
        (hh : MemLPBesov χ ϱ γ ∞ ∞ h),
        Continuous (DThreeFunc hLP hα hβ hf hg hh m) ∧
          ∀ x : CoordinateSpace d,
            ‖DThreeFunc hLP hα hβ hf hg hh m x‖ ≤
              C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
                lpBesovNorm χ ϱ γ ∞ ∞ h := by
  classical
  let termC : MultiIndex d → ℝ := fun k ↦
    if hk : k ∈ multiIndexLt d α then
      let hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk)
      have hRt : ∀ i ∈ Finset.Ico 0 3,
          (0 : ℝ) < tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
        rw [tripleSeq_def]; split_ifs <;> norm_num
      have hαt : ∀ i ∈ Finset.Ico 0 3,
          0 < tripleSeq (α - k.degree) (β + k.degree) γ i := fun i hi ↦ by
        have := Finset.mem_Ico.1 hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hak
        · exact add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
        · exact hγ
      have hNI := isNonIntInterval_triple hβ hγ hα_not hβ_not hγ_not hαβ_not hβγ_not hαβγ_not k
      have hsum : alphaSum (tripleSeq (α - k.degree) (β + k.degree) γ) 0 3 = α + β + γ := by
        rw [alphaSum_def, show Finset.Ico 0 3 = {0, 1, 2} from rfl,
          Finset.sum_insert (by decide), Finset.sum_pair (by decide),
          tripleSeq_zero, tripleSeq_one, tripleSeq_two]
        ring
      let hDF := DFunc_continuous_and_bound (d := d) 1 le_rfl (by decide) le_rfl
        hRt hαt hNI (by rwa [hsum])
      let Cm := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose
      (1 - (2 : ℝ) ^ (-hDF.choose_spec.choose))⁻¹ * hDF.choose *
        ((bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree * (2 : ℝ) ^ α) * Cm * (2 : ℝ) ^ γ)
    else 0
  have htermC0 (k : MultiIndex d) : 0 ≤ termC k := by
    dsimp only [termC]
    split_ifs with hk
    · have hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk)
      have hRt : ∀ i ∈ Finset.Ico 0 3,
          (0 : ℝ) < tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
        rw [tripleSeq_def]; split_ifs <;> norm_num
      have hαt : ∀ i ∈ Finset.Ico 0 3,
          0 < tripleSeq (α - k.degree) (β + k.degree) γ i := fun i hi ↦ by
        have := Finset.mem_Ico.1 hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hak
        · exact add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
        · exact hγ
      have hNI := isNonIntInterval_triple hβ hγ hα_not hβ_not hγ_not hαβ_not hβγ_not hαβγ_not k
      have hsum : alphaSum (tripleSeq (α - k.degree) (β + k.degree) γ) 0 3 = α + β + γ := by
        rw [alphaSum_def, show Finset.Ico 0 3 = {0, 1, 2} from rfl,
          Finset.sum_insert (by decide), Finset.sum_pair (by decide),
          tripleSeq_zero, tripleSeq_one, tripleSeq_two]
        ring
      let hDF := DFunc_continuous_and_bound (d := d) 1 le_rfl (by decide) le_rfl
        hRt hαt hNI (by rwa [hsum])
      have hC₀0 : 0 ≤ hDF.choose := hDF.choose_spec.choose_spec.1
      have hθ : 0 < hDF.choose_spec.choose := hDF.choose_spec.choose_spec.2.1
      have hr : (2 : ℝ) ^ (-hDF.choose_spec.choose) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ)
      have hinv0 : 0 ≤ (1 - (2 : ℝ) ^ (-hDF.choose_spec.choose))⁻¹ :=
        inv_nonneg.2 (sub_nonneg.2 hr.le)
      have hCm0 := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.1
      exact mul_nonneg (mul_nonneg hinv0 hC₀0)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (bernsteinConst_nonneg d k)
          (by positivity)) (by positivity)) hCm0) (by positivity))
    · exact le_rfl
  have hRr : ∀ i ∈ Finset.Ico 0 2, (0 : ℝ) < pairSeq (8 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
    rw [pairSeq_def]; split_ifs <;> norm_num
  have hαr : ∀ i ∈ Finset.Ico 0 2, 0 < pairSeq (α + β) γ i := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact add_pos hα hβ; exact hγ]
  have hNIr := isNonIntInterval_pair_sum hγ_not hαβ_not hαβγ_not
  have hsumr : alphaSum (pairSeq (α + β) γ) 0 2 = α + β + γ := by
    rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide),
      pairSeq_zero, pairSeq_one]
  obtain ⟨Cr₀, θr, hCr₀, hθr, hDFr⟩ :=
    DFunc_continuous_and_bound (d := d) 1 le_rfl (by decide) le_rfl hRr hαr hNIr
      (by rwa [hsumr])
  obtain ⟨CR_seq, hCR_seq0, hrem_seq⟩ :=
    isDyadicBlockSeq_remainderBlockSeq hLP hα hβ hα_not hβ_not hαβ_not
  have hrr : (2 : ℝ) ^ (-θr) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθr)
  let remC : ℝ := (1 - (2 : ℝ) ^ (-θr))⁻¹ * Cr₀ * (CR_seq * (2 : ℝ) ^ γ)
  have hremC0 : 0 ≤ remC :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hrr.le)) hCr₀)
      (mul_nonneg hCR_seq0 (by positivity))
  refine ⟨(∑ k ∈ multiIndexLt d α, termC k) + remC,
    add_nonneg (Finset.sum_nonneg fun k _ ↦ htermC0 k) hremC0, fun {f g h} hf hg hh ↦ ?_⟩
  let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
  let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hhSeq := isDyadicBlockSeq_lpSmoothSeq hLP hh (memLPBesov_iff.1 hh).choose_spec.1
  have hterm_prop (k : MultiIndex d) (hk : k ∈ multiIndexLt d α) :
      Continuous (DFunc 1 (tripleSeq (partialDerivSeq k fSeq)
          (momentBlockSeq hLP k (besovRep hLP hβ hg)) hSeq)
          (tripleSeq (α - k.degree) (β + k.degree) γ) 0 3 m) ∧
        ∀ x : CoordinateSpace d,
          ‖DFunc 1 (tripleSeq (partialDerivSeq k fSeq)
              (momentBlockSeq hLP k (besovRep hLP hβ hg)) hSeq)
              (tripleSeq (α - k.degree) (β + k.degree) γ) 0 3 m x‖ ≤
            termC k * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
              lpBesovNorm χ ϱ γ ∞ ∞ h := by
    dsimp only [termC]
    rw [dite_eq_left hk]
    have hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk)
    have hRt : ∀ i ∈ Finset.Ico 0 3,
        (0 : ℝ) < tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
      rw [tripleSeq_def]; split_ifs <;> norm_num
    have hαt : ∀ i ∈ Finset.Ico 0 3,
        0 < tripleSeq (α - k.degree) (β + k.degree) γ i := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hak
      · exact add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
      · exact hγ
    have hNI := isNonIntInterval_triple hβ hγ hα_not hβ_not hγ_not hαβ_not hβγ_not hαβγ_not k
    have hsum : alphaSum (tripleSeq (α - k.degree) (β + k.degree) γ) 0 3 = α + β + γ := by
      rw [alphaSum_def, show Finset.Ico 0 3 = {0, 1, 2} from rfl,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide),
        tripleSeq_zero, tripleSeq_one, tripleSeq_two]
      ring
    let hDF := DFunc_continuous_and_bound (d := d) 1 le_rfl (by decide) le_rfl hRt hαt hNI
      (by rwa [hsum])
    have hC₀0 : 0 ≤ hDF.choose := hDF.choose_spec.choose_spec.1
    have hθ : 0 < hDF.choose_spec.choose := hDF.choose_spec.choose_spec.2.1
    have hr : (2 : ℝ) ^ (-hDF.choose_spec.choose) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ)
    have hinv0 : 0 ≤ (1 - (2 : ℝ) ^ (-hDF.choose_spec.choose))⁻¹ :=
      inv_nonneg.2 (sub_nonneg.2 hr.le)
    have hpd := isDyadicBlockSeq_partialDerivSeq k hfSeq.1
    have hm_seq := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg
    have hseq_t : ∀ i ∈ Finset.Ico 0 3,
        IsDyadicBlockSeq (tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i)
          (tripleSeq (α - k.degree) (β + k.degree) γ i) ∞ ∞
          (tripleSeq (partialDerivSeq k fSeq)
            (momentBlockSeq hLP k (besovRep hLP hβ hg)) hSeq i) := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hpd.1
      · exact hm_seq.1
      · exact hhSeq.1
    have hres := hDF.choose_spec.choose_spec.2.2 hseq_t
    refine ⟨hres.2.2.1, fun x ↦ (hres.2.2.2 x).trans ?_⟩
    have hprod : ∏ i ∈ Finset.Ico 0 3,
          dyadicNorm (tripleSeq (α - k.degree) (β + k.degree) γ i) ∞ ∞
            (tripleSeq (partialDerivSeq k fSeq)
              (momentBlockSeq hLP k (besovRep hLP hβ hg)) hSeq i) =
        dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k fSeq) *
          dyadicNorm (β + k.degree) ∞ ∞ (momentBlockSeq hLP k (besovRep hLP hβ hg)) *
          dyadicNorm γ ∞ ∞ hSeq := by
      rw [show Finset.Ico 0 3 = {0, 1, 2} from rfl,
        Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      simp only [tripleSeq_zero, tripleSeq_one, tripleSeq_two]
      ring
    rw [hprod]
    have h0_bd : dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k fSeq) ≤
        bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree * (2 : ℝ) ^ α *
          lpBesovNorm χ ϱ α ∞ ∞ f :=
      hpd.2.trans ((mul_le_mul_of_nonneg_left hfSeq.2
        (mul_nonneg (bernsteinConst_nonneg d k) (by positivity))).trans_eq (by ring))
    have h1_bd : dyadicNorm (β + k.degree) ∞ ∞ (momentBlockSeq hLP k (besovRep hLP hβ hg)) ≤
        (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose * lpBesovNorm χ ϱ β ∞ ∞ g :=
      hm_seq.2
    have h2_bd : dyadicNorm γ ∞ ∞ hSeq ≤ (2 : ℝ) ^ γ * lpBesovNorm χ ϱ γ ∞ ∞ h := hhSeq.2
    have hmul_bd := mul_le_mul (mul_le_mul h0_bd h1_bd (dyadicNorm_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg (bernsteinConst_nonneg d k) (by positivity))
        (by positivity)) (lpBesovNorm_nonneg _ _ _ _ _ f))) h2_bd (dyadicNorm_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (bernsteinConst_nonneg d k) (by positivity))
        (by positivity)) (lpBesovNorm_nonneg _ _ _ _ _ f))
        (mul_nonneg (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.1
          (lpBesovNorm_nonneg _ _ _ _ _ g)))
    refine (mul_le_mul_of_nonneg_left hmul_bd (mul_nonneg hinv0 hC₀0)).trans_eq ?_
    ring
  have hrem_prop :
      Continuous (DFunc 1 (pairSeq (remainderBlockSeq hLP hα hf hg hβ) hSeq)
          (pairSeq (α + β) γ) 0 2 m) ∧
        ∀ x : CoordinateSpace d,
          ‖DFunc 1 (pairSeq (remainderBlockSeq hLP hα hf hg hβ) hSeq)
              (pairSeq (α + β) γ) 0 2 m x‖ ≤
            remC * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
              lpBesovNorm χ ϱ γ ∞ ∞ h := by
    have hr_seq := hrem_seq hf hg
    have hseq_r : ∀ i ∈ Finset.Ico 0 2,
        IsDyadicBlockSeq (pairSeq (8 / 3 : ℝ) (4 / 3 : ℝ) i) (pairSeq (α + β) γ i) ∞ ∞
          (pairSeq (remainderBlockSeq hLP hα hf hg hβ) hSeq i) := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hr_seq.1; exact hhSeq.1]
    have hres := hDFr hseq_r
    refine ⟨hres.2.2.1, fun x ↦ (hres.2.2.2 x).trans ?_⟩
    have hprod : ∏ i ∈ Finset.Ico 0 2,
          dyadicNorm (pairSeq (α + β) γ i) ∞ ∞
            (pairSeq (remainderBlockSeq hLP hα hf hg hβ) hSeq i) =
        dyadicNorm (α + β) ∞ ∞ (remainderBlockSeq hLP hα hf hg hβ) *
          dyadicNorm γ ∞ ∞ hSeq := by
      rw [show Finset.Ico 0 2 = {0, 1} from rfl, Finset.prod_pair (by decide)]
      simp only [pairSeq_zero, pairSeq_one]
    rw [hprod]
    have hmul_bd := mul_le_mul hr_seq.2 hhSeq.2 (dyadicNorm_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg hCR_seq0 (lpBesovNorm_nonneg _ _ _ _ _ f))
        (lpBesovNorm_nonneg _ _ _ _ _ g))
    refine (mul_le_mul_of_nonneg_left hmul_bd
      (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hrr.le)) hCr₀)).trans_eq ?_
    dsimp only [remC]; ring
  refine ⟨(continuous_finsetSum _ fun k hk ↦ (hterm_prop k hk).1).add hrem_prop.1, fun x ↦ ?_⟩
  rw [DThreeFunc_def]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k hk ↦ (hterm_prop k hk).2 x)) (hrem_prop.2 x)).trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- Auxiliary two-component remainder $\Omega_\ell^{\beta, \gamma}(g, h)$: equals
$\Omega^{\beta, \gamma}(g, h)$ at $\ell = 0$ and
$\Omega^{\beta + \gamma + |\ell|}(g \prec_\ell h)$ at $\ell \neq 0$. -/
def omegaTwoEll {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h)
    (ℓ : MultiIndex d) (y x : CoordinateSpace d) : ℂ :=
  if hℓ : ℓ = 0 then omegaTwo hLP hβ hγ hg hh y x
  else
    let hmem := ((momentParaproduct_memLPBesov hLP hβ hγ hℓ).choose_spec.2 hg hh).1
    taylorRemainder (β + γ + ℓ.degree)
      (besovRep hLP (by positivity : 0 < β + γ + ℓ.degree) hmem) y x

/-- At `ℓ = 0`, `omegaTwoEll hLP hβ hγ hg hh 0 y x = omegaTwo hLP hβ hγ hg hh y x`. -/
@[simp]
theorem omegaTwoEll_zero {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h)
    (y x : CoordinateSpace d) :
    omegaTwoEll hLP hβ hγ hg hh 0 y x = omegaTwo hLP hβ hγ hg hh y x :=
  dite_eq_left (rfl : (0 : MultiIndex d) = 0)

/-- At `ℓ ≠ 0`, `omegaTwoEll hLP hβ hγ hg hh ℓ y x` equals the Besov Taylor remainder
`taylorRemainder (β + γ + |ℓ|) (besovRep (g ≺_ℓ h)) y x`. -/
theorem omegaTwoEll_of_ne_zero {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h)
    {ℓ : MultiIndex d} (hℓ : ℓ ≠ 0) (y x : CoordinateSpace d) :
    omegaTwoEll hLP hβ hγ hg hh ℓ y x =
      taylorRemainder (β + γ + ℓ.degree)
        (besovRep hLP (by positivity : 0 < β + γ + ℓ.degree)
          ((momentParaproduct_memLPBesov hLP hβ hγ hℓ).choose_spec.2 hg hh).1) y x :=
  dite_eq_right hℓ

/-- Three-component Taylor remainder $\Omega^{\alpha, \beta, \gamma}(f, g, h)(y, x)$ of the
iterated paraproduct $(f \prec g) \prec h$. -/
def omegaThree {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {f g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hh : MemLPBesov χ ϱ γ ∞ ∞ h) (y x : CoordinateSpace d) : ℂ :=
  let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) :=
    ((bonyParaproduct_memLPBesov_of_pos hLP hα (p₁ := ∞) (p₂ := ∞) (p := ∞)
      (q₁ := ∞) (q₂ := ∞)).choose_spec.2 hf hg).2.1
  let hfgh : MemLPBesov χ ϱ γ ∞ ∞ (bonyParaproduct χ ϱ (bonyParaproduct χ ϱ f g) h) :=
    ((bonyParaproduct_memLPBesov_of_pos hLP hβ (p₁ := ∞) (p₂ := ∞) (p := ∞)
      (q₁ := ∞) (q₂ := ∞)).choose_spec.2 hfg hh).2.1
  besovRep hLP hγ hfgh y -
    ∑ k ∈ multiIndexLt d (α + β + γ),
      ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
        DThreeFunc hLP hα hβ hf hg hh k x -
    ∑ p ∈ (multiIndexLt d α ×ˢ multiIndexLt d α).filter
        (fun p : MultiIndex d × MultiIndex d ↦ ((p.1 + p.2).degree : ℝ) < α),
      ((p.1.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p.1) •
        (partialDeriv (p.1 + p.2) (besovRep hLP hα hf) x *
          omegaTwoEll hLP hβ hγ hg hh p.2 y x) -
    ∑ k ∈ multiIndexLt d (α + β),
      ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
        (DTwoFunc hLP hf hg k x * taylorRemainder γ (besovRep hLP hγ hh) y x)

/-- Definition unfolding of `omegaThree`. -/
theorem omegaThree_def {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {f g h : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hh : MemLPBesov χ ϱ γ ∞ ∞ h) (y x : CoordinateSpace d) :
    omegaThree hLP hα hβ hγ hf hg hh y x =
      besovRep hLP hγ
          ((bonyParaproduct_memLPBesov_of_pos hLP hβ (p₁ := ∞) (p₂ := ∞) (p := ∞)
            (q₁ := ∞) (q₂ := ∞)).choose_spec.2
            ((bonyParaproduct_memLPBesov_of_pos hLP hα (p₁ := ∞) (p₂ := ∞) (p := ∞)
              (q₁ := ∞) (q₂ := ∞)).choose_spec.2 hf hg).2.1 hh).2.1 y -
        ∑ k ∈ multiIndexLt d (α + β + γ),
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            DThreeFunc hLP hα hβ hf hg hh k x -
        ∑ p ∈ (multiIndexLt d α ×ˢ multiIndexLt d α).filter
            (fun p : MultiIndex d × MultiIndex d ↦ ((p.1 + p.2).degree : ℝ) < α),
          ((p.1.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p.1) •
            (partialDeriv (p.1 + p.2) (besovRep hLP hα hf) x *
              omegaTwoEll hLP hβ hγ hg hh p.2 y x) -
        ∑ k ∈ multiIndexLt d (α + β),
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (DTwoFunc hLP hf hg k x * taylorRemainder γ (besovRep hLP hγ hh) y x) :=
  rfl

end ThreeComponentDefs

end Papers.arxiv_2409_10817
