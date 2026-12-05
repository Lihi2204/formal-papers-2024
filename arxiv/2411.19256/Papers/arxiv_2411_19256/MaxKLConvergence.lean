module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxi Jia, Kai Wang, "Convergence analysis
   of nonmonotone proximal gradient methods under local Lipschitz continuity and
   Kurdyka–Łojasiewicz property", arXiv:2411.19256v2, https://arxiv.org/abs/2411.19256v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19256.MaxLineSearch
public import Papers.arxiv_2411_19256.KLProperty
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Global KL Convergence for the Max Nonmonotone Proximal Gradient Method

This module formalizes Section 4.2 of `NMG.tex` (`arXiv:2411.19256`,
lines 1751–2262) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2411.19256».MaxNPGSeq.indexSetK`, `MaxNPGSeq.indexSetK_def`,
  `MaxNPGSeq.mem_indexSetK_iff`.
- `Papers.«arxiv-2411.19256».counterexample_lemma4_6_empty_Kbar`,
  `Papers.«arxiv-2411.19256».MaxNPGSeq.exists_small_radius_index`.
- `Papers.«arxiv-2411.19256».counterexample_theorem4_8_m_zero`,
  `Papers.«arxiv-2411.19256».MaxNPGSeq.sum_maxIdx_step_le`.
- `Papers.«arxiv-2411.19256».MaxNPGSeq.finite_length_and_tail_bound_of_KL`,
  `Papers.«arxiv-2411.19256».MaxNPGSeq.tendsto_of_hasKLPropertyAt`.

## Source correspondence

Anchored to `NMG.tex` (`arXiv:2411.19256`):
- Index set `K` (`\eqref{Eq:definition for a}`, line 1751): `MaxNPGSeq.indexSetK`.
- Lemma 4.6 (`\label{LemNon:maxalpha-small}`, lines 1809–1834): `counterexample_lemma4_6_empty_Kbar`
  and repaired `MaxNPGSeq.exists_small_radius_index`.
- Theorem 4.8 (`\label{Thmnon:maxauxConv}`, lines 1855–1943): `counterexample_theorem4_8_m_zero`
  and repaired ball-hypothesized `MaxNPGSeq.sum_maxIdx_step_le`.
- Theorem 4.9 (`\label{Thmnon:maxGlobConv}`, lines 1949–2262):
  `MaxNPGSeq.finite_length_and_tail_bound_of_KL`, `MaxNPGSeq.tendsto_of_hasKLPropertyAt`.

-/

public section

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19256

/-! ### 1. Index Set `K` -/

namespace MaxNPGSeq

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {f : X → ℝ} {g : X → EReal}

/-- Index set `{k | (μ / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 < q(S.x (S.maxIdx (k + 1))) -
q(S.x (k + 1))}` comparing the window-maximum drop to a scaled squared step length. -/
def indexSetK (S : MaxNPGSeq f g) (μ : ℝ) : Set ℕ :=
  {k | (μ / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 <
    (compositeObj f g (S.x (S.maxIdx (k + 1)))).toReal - (compositeObj f g (S.x (k + 1))).toReal}

/-- Definitional unfolding of `MaxNPGSeq.indexSetK`. -/
theorem indexSetK_def (S : MaxNPGSeq f g) (μ : ℝ) :
    S.indexSetK μ =
      {k | (μ / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 <
        (compositeObj f g (S.x (S.maxIdx (k + 1)))).toReal -
          (compositeObj f g (S.x (k + 1))).toReal} := by rfl

/-- Membership characterization for `MaxNPGSeq.indexSetK`. -/
@[grind =]
theorem mem_indexSetK_iff (S : MaxNPGSeq f g) {μ : ℝ} {k : ℕ} :
    k ∈ S.indexSetK μ ↔
      (μ / 2) * ‖S.x (k + 1) - S.x k‖ ^ 2 <
        (compositeObj f g (S.x (S.maxIdx (k + 1)))).toReal -
          (compositeObj f g (S.x (k + 1))).toReal := by rfl

end MaxNPGSeq

/-! ### 2. Counterexample and Repaired Formulation of Lemma 4.6 -/

private noncomputable abbrev fHalf : ℝ → ℝ := fun t ↦ t ^ 2 / 2
private noncomputable abbrev gZero : ℝ → EReal := fun _ ↦ (0 : EReal)

private lemma gradient_half_sq (x : ℝ) : gradient fHalf x = x := by
  have hd : HasDerivAt fHalf x x := by convert (hasDerivAt_pow 2 x).div_const (2 : ℝ) using 1; ring
  have hf : HasFDerivAt fHalf (InnerProductSpace.toDual ℝ ℝ x) x := by
    convert hd.hasFDerivAt using 1; ext; simp [InnerProductSpace.toDual_apply_apply]
  exact HasGradientAt.gradient hf

private lemma toReal_compositeObj_half_sq (x : ℝ) :
    (compositeObj fHalf gZero x).toReal = x ^ 2 / 2 := by
  rw [toReal_compositeObj (g := gZero) EReal.zero_ne_bot EReal.zero_ne_top,
    EReal.toReal_zero, add_zero]

private lemma proxGradAssumptions_half_sq : ProxGradAssumptions fHalf gZero := by
  rw [proxGradAssumptions_iff]
  refine ⟨(contDiff_id.pow 2).div_const 2, lowerSemicontinuous_const, ⟨0, ?_⟩,
    ⟨0, 0, fun _ ↦ by simp⟩,
    by rw [funext gradient_half_sq]; exact LipschitzWith.id.locallyLipschitz⟩
  rintro _ ⟨x, _, rfl⟩; dsimp only; rw [toReal_compositeObj_half_sq]; positivity

private lemma continuousOnEffDom_half_sq : ContinuousOnEffDom fHalf gZero := by
  rw [continuousOnEffDom_iff]
  exact ((continuous_pow 2).div_const 2).continuousOn.congr fun x _ ↦ toReal_compositeObj_half_sq x

private lemma innerLimitingSubdiff_zero_real (x : ℝ) :
    VariationalAnalysis.innerLimitingSubdiff gZero x = {0} := by
  have hconv : Convex ℝ (VariationalAnalysis.epigraph gZero) := by
    intro p hp q hq a b ha hb _
    rw [VariationalAnalysis.mem_epigraph_iff] at hp hq ⊢
    change (0 : EReal) ≤ ↑p.2 at hp; change (0 : EReal) ≤ ↑q.2 at hq; change (0 : EReal) ≤ _
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
    dsimp only [Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]; nlinarith
  rw [innerLimitingSubdiff_eq_convexSubdiff_of_convex hconv
    (fun _ ↦ EReal.zero_ne_bot) (by rw [mem_effDom_iff]; exact EReal.zero_lt_top)]
  ext η; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, EReal.toReal_zero, zero_add]
  refine ⟨fun h ↦ ?_, by rintro rfl _ _; simp⟩
  have h1 := h (x + η) (by rw [mem_effDom_iff]; exact EReal.zero_lt_top)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _)))

private lemma hasKLPropertyAt_half_sq : HasKLPropertyAt (compositeObj fHalf gZero) 0 := by
  have hf_c1 : ContDiff ℝ 1 fHalf := (contDiff_id.pow 2).div_const 2
  have hsub : ∀ x : ℝ, VariationalAnalysis.innerLimitingSubdiff
      (compositeObj fHalf gZero) x = {x} := fun x ↦ by
    ext ξ; rw [mem_innerLimitingSubdiff_compositeObj_iff hf_c1, innerLimitingSubdiff_zero_real,
      gradient_half_sq, Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
  rw [hasKLPropertyAt_iff]; refine ⟨1, Set.univ, powerDesingularizer 2 (1 / 2), ?_⟩
  rw [hasKLPropertyWith_iff]
  refine ⟨⟨0, by rw [hsub]; exact Set.mem_singleton 0⟩, Filter.univ_mem,
    isKLDesingularizer_powerDesingularizer zero_lt_one two_pos ⟨by norm_num, by norm_num⟩, ?_⟩
  intro x _ _ _ hlt1 _
  rw [toReal_compositeObj_half_sq x, toReal_compositeObj_half_sq 0] at hlt1 ⊢
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
    at hlt1 ⊢
  rw [hsub x, extInfDist_eq_coe_infDist_of_nonempty ⟨x, Set.mem_singleton x⟩,
    Metric.infDist_singleton, dist_zero_left, ← EReal.coe_mul, ← EReal.coe_one,
    EReal.coe_le_coe_iff, deriv_powerDesingularizer hlt1,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hlt1.le, ← Real.sqrt_eq_rpow,
    inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hlt1), one_mul, Real.norm_eq_abs]
  have hsqrt := Real.sqrt_le_sqrt (show x ^ 2 / 2 ≤ |x| ^ 2 by rw [sq_abs]; nlinarith [sq_nonneg x])
  rwa [Real.sqrt_sq (abs_nonneg x)] at hsqrt

private lemma isMinOn_proxLinearModel_half_sq {xk γ : ℝ} (hγ : 0 < γ) :
    IsMinOn (proxLinearModel fHalf gZero xk γ) Set.univ ((1 - 1 / γ) * xk) := fun y _ ↦ by
  change proxLinearModel fHalf gZero xk γ ((1 - 1 / γ) * xk) ≤ proxLinearModel fHalf gZero xk γ y
  rw [proxLinearModel_apply, proxLinearModel_apply]
  simp only [add_zero, EReal.coe_le_coe_iff, gradient_half_sq, Real.norm_eq_abs, sq_abs, inner,
    RCLike.re_to_real, star_trivial]
  have hdiff : (xk ^ 2 / 2 + (y - xk) * xk + γ / 2 * (y - xk) ^ 2) -
      (xk ^ 2 / 2 + ((1 - 1 / γ) * xk - xk) * xk + γ / 2 * ((1 - 1 / γ) * xk - xk) ^ 2) =
      (γ / 2) * (y - (1 - 1 / γ) * xk) ^ 2 := by field_simp [hγ.ne']; ring
  nlinarith [sq_nonneg (y - (1 - 1 / γ) * xk)]

private lemma half_pow_sq_antitone {a b : ℕ} (hab : a ≤ b) :
    (((1 / 2 : ℝ) ^ b) ^ 2) / 2 ≤ (((1 / 2 : ℝ) ^ a) ^ 2) / 2 := by
  have hle := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hab
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ b := by positivity
  nlinarith

private noncomputable def halfSeq (m : ℕ) : MaxNPGSeq fHalf gZero :=
  ⟨2, by norm_num, 1, 2, by norm_num, by norm_num, m, 1 / 2, ⟨by norm_num, by norm_num⟩,
    fun k ↦ (1 / 2 : ℝ) ^ k,
    by rw [mem_effDom_compositeObj_iff, mem_effDom_iff]; exact EReal.zero_lt_top,
    fun k ↦ k - min k m, fun _ ↦ le_rfl, fun k ↦ Nat.sub_le k _,
    fun k j hj ↦ by
      rw [toReal_compositeObj_half_sq, toReal_compositeObj_half_sq]
      exact half_pow_sq_antitone (by omega),
    fun _ ↦ 2, fun _ ↦ ⟨by norm_num, le_rfl⟩,
    fun k i ↦ (1 - 1 / ((2 : ℝ) ^ i * 2)) * (1 / 2 : ℝ) ^ k,
    fun _ _ ↦ isMinOn_proxLinearModel_half_sq (by positivity),
    fun _ ↦ 0, fun k ↦ by rw [pow_zero, one_mul, pow_succ']; ring,
    fun k ↦ by
      rw [toReal_compositeObj_half_sq, toReal_compositeObj_half_sq, pow_zero, one_mul]
      have hle := half_pow_sq_antitone (Nat.sub_le k (min k m))
      have hpow1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [pow_succ']; ring
      have hnorm : ‖(1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k‖ ^ 2 =
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by rw [Real.norm_eq_abs, sq_abs, pow_succ']; ring
      rw [hpow1, hnorm]; linarith [sq_nonneg ((1 / 2 : ℝ) ^ k)],
    fun _ _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩

private lemma halfSeq_q_pos (m k : ℕ) :
    (compositeObj fHalf gZero 0).toReal <
      (compositeObj fHalf gZero ((halfSeq m).x ((halfSeq m).maxIdx k))).toReal := by
  change (compositeObj fHalf gZero 0).toReal <
    (compositeObj fHalf gZero ((1 / 2 : ℝ) ^ ((halfSeq m).maxIdx k))).toReal
  rw [toReal_compositeObj_half_sq, toReal_compositeObj_half_sq]
  have hpos : (0 : ℝ) < (((1 / 2 : ℝ) ^ ((halfSeq m).maxIdx k)) ^ 2) / 2 := by positivity
  linarith [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]

/-- Counterexample showing that the complement `(S.indexSetK μ)ᶜ` can be empty even for a strictly
descending quadratic objective: for `f(x) = x ^ 2 / 2` and `g ≡ 0` on `ℝ` (satisfying
`ProxGradAssumptions`, `ContinuousOnEffDom`, and `HasKLPropertyAt` at `0`), there is a
max-line-search sequence with `m = 1`, `x k = (1 / 2) ^ k → 0`, and `q(0) < q(x (l k))` for all
`k`, such that for every `μ ∈ (0, δ * γMin)` every `k : ℕ` lies in `S.indexSetK μ`. -/
theorem counterexample_lemma4_6_empty_Kbar :
    ∃ S : MaxNPGSeq (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)),
      ProxGradAssumptions (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) ∧
      ContinuousOnEffDom (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) ∧
      HasKLPropertyAt (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal))) 0 ∧
      S.m = 1 ∧ (∀ k, S.x k = (1 / 2 : ℝ) ^ k) ∧ Tendsto S.x atTop (𝓝 0) ∧
      (∀ k, (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) 0).toReal <
        (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) (S.x (S.maxIdx k))).toReal) ∧
      ∀ μ ∈ Set.Ioo (0 : ℝ) (S.δ * S.γMin), ∀ k, k ∈ S.indexSetK μ := by
  refine ⟨halfSeq 1, proxGradAssumptions_half_sq, continuousOnEffDom_half_sq,
    hasKLPropertyAt_half_sq, rfl, fun _ ↦ rfl,
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), halfSeq_q_pos 1,
    fun μ hμ k ↦ ?_⟩
  rw [(halfSeq 1).mem_indexSetK_iff, toReal_compositeObj_half_sq, toReal_compositeObj_half_sq]
  have hmax1 : (halfSeq 1).maxIdx (k + 1) = k := by change k + 1 - min (k + 1) 1 = k; omega
  have hμ_lt : μ < 1 / 2 := by
    have h : (halfSeq 1).δ * (halfSeq 1).γMin = 1 / 2 := by change (1 / 2 : ℝ) * 1 = 1 / 2; norm_num
    linarith [hμ.2]
  have hpow1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
    rw [pow_succ']; ring
  have hnorm : ‖(1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k‖ ^ 2 =
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 := by rw [Real.norm_eq_abs, sq_abs, pow_succ']; ring
  have hsq_pos : 0 < ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
  change (μ / 2) * ‖(1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k‖ ^ 2 <
    ((1 / 2 : ℝ) ^ ((halfSeq 1).maxIdx (k + 1))) ^ 2 / 2 - ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 / 2
  rw [hmax1, hpow1, hnorm]; nlinarith

namespace MaxNPGSeq

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {f : X → ℝ} {g : X → EReal}

/-- Small-radius index selection for max-line-search sequences: for every window size `m : ℕ`,
shift `s : ℕ`, positive weights `C₁, C₂ > 0`, target radius `r > 0`, and threshold `N : ℕ`, there
exists a subsequence index `φ j ≥ N + s` making the shifted KL radius strictly smaller than `r`
without requiring `φ j ∈ (S.indexSetK μ)ᶜ`. -/
theorem exists_small_radius_index [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η : ℝ} {U : Set X} {χ : ℝ → ℝ} (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ)
    {C₁ C₂ r : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hr : 0 < r) (s N : ℕ) :
    ∃ j : ℕ, N + s ≤ φ j ∧
      (compositeObj f g (S.x (S.maxIdx (φ j - s)))).toReal - (compositeObj f g xBar).toReal < η ∧
      ‖S.x (φ j) - xBar‖ +
        C₁ * Real.sqrt ((compositeObj f g (S.x (S.maxIdx (φ j - s)))).toReal -
          (compositeObj f g xBar).toReal) +
        C₂ * χ ((compositeObj f g (S.x (S.maxIdx (φ j - s)))).toReal -
          (compositeObj f g xBar).toReal) < r := by
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  have hq_lim := (S.isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero hAss hCont hφ hlim).2.2
  have hq_ge : ∀ k, (compositeObj f g xBar).toReal ≤
      (compositeObj f g (S.x (S.maxIdx k))).toReal := fun k ↦
    le_of_tendsto hq_lim (eventually_atTop.2 ⟨k, fun _ hkm ↦ S.q_maxIdx_antitone hkm⟩)
  have hshift : Tendsto (fun j ↦ φ j - s) atTop atTop :=
    ((tendsto_atTop_atTop (f := fun k : ℕ ↦ k - s)).2 fun b ↦ ⟨b + s, fun k hk ↦ by omega⟩).comp
      hφ.tendsto_atTop
  let u : ℕ → ℝ := fun j ↦
    (compositeObj f g (S.x (S.maxIdx (φ j - s)))).toReal - (compositeObj f g xBar).toReal
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    simpa [u, Function.comp_def, sub_self] using
      (hq_lim.comp hshift).sub (tendsto_const_nhds (x := (compositeObj f g xBar).toReal))
  have hu_lt_η : ∀ᶠ j in atTop, u j < η := hu_lim.eventually (Iio_mem_nhds hχ.eta_pos)
  have hχ_lim : Tendsto (fun j ↦ χ (u j)) atTop (𝓝 0) := hχ.tendsto_zero_of_tendsto_Icc
    (hu_lt_η.mono fun j hj ↦ ⟨sub_nonneg.2 (hq_ge (φ j - s)), hj.le⟩) hu_lim
  have hsqrt_lim : Tendsto (fun j ↦ Real.sqrt (u j)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hu_lim
  have h1 : ∀ᶠ j in atTop, ‖S.x (φ j) - xBar‖ < r / 3 :=
    (hlim.eventually (Metric.ball_mem_nhds xBar (by positivity : 0 < r / 3))).mono fun _ hj ↦ by
      simpa [Function.comp_apply, Metric.mem_ball, dist_eq_norm] using hj
  obtain ⟨j, hjN, hjη, hj1, hj2, hj3⟩ :=
    ((hφ.tendsto_atTop.eventually (eventually_ge_atTop (N + s))).and
      (hu_lt_η.and (h1.and ((hsqrt_lim.eventually
        (Iio_mem_nhds (div_pos (show 0 < r / 3 by positivity) hC₁))).and
        (hχ_lim.eventually (Iio_mem_nhds (div_pos (show 0 < r / 3 by positivity) hC₂))))))).exists
  have hC₁_mul := (mul_lt_mul_of_pos_left hj2 hC₁).trans_eq (mul_div_cancel₀ (r / 3) hC₁.ne')
  have hC₂_mul := (mul_lt_mul_of_pos_left hj3 hC₂).trans_eq (mul_div_cancel₀ (r / 3) hC₂.ne')
  exact ⟨j, hjN, hjη, by linarith⟩

end MaxNPGSeq

/-! ### 3. Counterexample and Repaired Formulation of Theorem 4.8 -/

/-- Counterexample showing that a finite-sum bound with prefactor `4 * m / 3` fails at `m = 0`:
for `f(x) = x ^ 2 / 2`, `g ≡ 0`, and `x k = (1 / 2) ^ k`, `4 * m / 3 = 0` whereas
`∑ k ∈ Finset.Icc k₀ v, ‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖` is strictly positive for all
`v ≥ k₀ ≥ 1`. -/
theorem counterexample_theorem4_8_m_zero :
    ∃ S : MaxNPGSeq (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)),
      ProxGradAssumptions (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) ∧
      ContinuousOnEffDom (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) ∧
      HasKLPropertyAt (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal))) 0 ∧
      S.m = 0 ∧ (∀ k, S.x k = (1 / 2 : ℝ) ^ k) ∧ (∀ k, S.maxIdx k = k) ∧
      (∀ k, (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) 0).toReal <
        (compositeObj (fun x : ℝ ↦ x ^ 2 / 2) (fun _ ↦ (0 : EReal)) (S.x (S.maxIdx k))).toReal) ∧
      Tendsto S.x atTop (𝓝 0) ∧
      ∀ k₀ ≥ 1, ∀ v ≥ k₀, ∀ C : ℝ,
        (4 * (S.m : ℝ) / 3) * C <
          ∑ k ∈ Finset.Icc k₀ v, ‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖ := by
  refine ⟨halfSeq 0, proxGradAssumptions_half_sq, continuousOnEffDom_half_sq,
    hasKLPropertyAt_half_sq, rfl, fun _ ↦ rfl, fun k ↦ by change k - min k 0 = k; simp,
    halfSeq_q_pos 0, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    fun k₀ hk₀ v hv C ↦ ?_⟩
  have hlhs : (4 * ((halfSeq 0).m : ℝ) / 3) * C = 0 := by rw [show (halfSeq 0).m = 0 from rfl]; simp
  have hle := Finset.single_le_sum
    (f := fun k ↦ ‖(halfSeq 0).x ((halfSeq 0).maxIdx k) - (halfSeq 0).x ((halfSeq 0).maxIdx k - 1)‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_Icc.2 ⟨le_rfl, hv⟩)
  have hterm_pos : 0 < ‖(halfSeq 0).x ((halfSeq 0).maxIdx k₀) -
      (halfSeq 0).x ((halfSeq 0).maxIdx k₀ - 1)‖ := by
    have heq : k₀ = (k₀ - 1) + 1 := by omega
    change 0 < ‖(1 / 2 : ℝ) ^ (k₀ - min k₀ 0) - (1 / 2 : ℝ) ^ (k₀ - min k₀ 0 - 1)‖
    simp only [Nat.min_zero, Nat.sub_zero]; rw [heq, Nat.add_sub_cancel, pow_succ, Real.norm_eq_abs,
      show (1 / 2 : ℝ) ^ (k₀ - 1) * (1 / 2) - (1 / 2 : ℝ) ^ (k₀ - 1) =
        -((1 / 2 : ℝ) ^ (k₀ - 1) * (1 / 2)) by ring, abs_neg]; positivity
  linarith

section Helpers48

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {f : X → ℝ} {g : X → EReal}

private lemma sum_Icc_shift (f : ℕ → ℝ) (a b s : ℕ) :
    ∑ k ∈ Finset.Icc (a + s) (b + s), f k = ∑ j ∈ Finset.Icc a b, f (j + s) := by
  rw [show Finset.Icc (a + s) (b + s) = Finset.Ico (a + s) (b + 1 + s) by
    rw [show b + 1 + s = b + s + 1 by omega]; rfl,
    show Finset.Icc a b = Finset.Ico a (b + 1) from rfl, ← Finset.sum_Ico_add f a (b + 1) s]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm s j]

private lemma step_sq_le_q_diff_max (S : MaxNPGSeq f g) (p : ℕ) :
    (S.δ * (S.γMin / 2)) * ‖S.x (p + 1) - S.x p‖ ^ 2 ≤
      (compositeObj f g (S.x (S.maxIdx p))).toReal - (compositeObj f g (S.x (p + 1))).toReal := by
  have h1 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (S.γMin_le_γ p) zero_le_two) S.hδ.1.le
  linarith [S.haccept_γ p, mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖S.x (p + 1) - S.x p‖)]

private lemma maxIdx_step_sq_le_q_diff (S : MaxNPGSeq f g) {j a : ℕ}
    (hj : S.m + 1 ≤ j) (ha : a ≤ j - (S.m + 1)) :
    (S.δ * (S.γMin / 2)) * ‖S.x (S.maxIdx j) - S.x (S.maxIdx j - 1)‖ ^ 2 ≤
      (compositeObj f g (S.x (S.maxIdx a))).toReal -
        (compositeObj f g (S.x (S.maxIdx j))).toReal := by
  have hlo := S.hmaxIdx_lo j; let p := S.maxIdx j - 1
  have hp1 : p + 1 = S.maxIdx j := by dsimp [p]; omega
  have hstep := step_sq_le_q_diff_max S p; rw [hp1] at hstep
  linarith [S.q_maxIdx_antitone (show a ≤ p by dsimp [p]; omega)]

private lemma kl_one_step_maxIdx_le (S : MaxNPGSeq f g) (hAss : ProxGradAssumptions f g)
    {xBar : X} {η G : ℝ} {U : Set X} {χ : ℝ → ℝ}
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ) (hG : 0 < G)
    {a b : ℕ} (hab : a ≤ b)
    (hgt : (compositeObj f g xBar).toReal < (compositeObj f g (S.x (S.maxIdx a))).toReal)
    (hge_b : (compositeObj f g xBar).toReal ≤ (compositeObj f g (S.x (S.maxIdx b))).toReal)
    (hη : (compositeObj f g (S.x (S.maxIdx a))).toReal - (compositeObj f g xBar).toReal < η)
    (hxU : S.x (S.maxIdx a) ∈ U)
    (hsub : extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g)
        (S.x (S.maxIdx a))) ≤
      (((G * ‖S.x (S.maxIdx a) - S.x (S.maxIdx a - 1)‖ : ℝ) : EReal))) :
    (compositeObj f g (S.x (S.maxIdx a))).toReal - (compositeObj f g (S.x (S.maxIdx b))).toReal ≤
      G * ‖S.x (S.maxIdx a) - S.x (S.maxIdx a - 1)‖ *
        (χ ((compositeObj f g (S.x (S.maxIdx a))).toReal - (compositeObj f g xBar).toReal) -
          χ ((compositeObj f g (S.x (S.maxIdx b))).toReal - (compositeObj f g xBar).toReal)) := by
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  let qBar := (compositeObj f g xBar).toReal
  let Ma := (compositeObj f g (S.x (S.maxIdx a))).toReal - qBar
  let Mb := (compositeObj f g (S.x (S.maxIdx b))).toReal - qBar
  have htop : compositeObj f g (S.x (S.maxIdx a)) ≠ ⊤ :=
    mem_effDom_iff_ne_top.1 (mem_effDom_compositeObj_iff.2 (S.x_mem_effDom_g (S.maxIdx a)))
  obtain ⟨hne_sub, hinf_le⟩ := nonempty_and_infDist_le_of_extInfDist_le_coe hsub
  have hkl1 := hKL.one_le_deriv_mul_infDist hxU (hAss.q_ne_bot _) htop hgt
    (by change Ma < η at hη; linarith) hne_sub
  have hkl2 : 1 ≤ deriv χ Ma * (G * ‖S.x (S.maxIdx a) - S.x (S.maxIdx a - 1)‖) :=
    hkl1.trans (mul_le_mul_of_nonneg_left hinf_le (hχ.deriv_pos ⟨sub_pos.2 hgt, hη⟩).le)
  have hanti : Mb ≤ Ma := sub_le_sub_right (S.q_maxIdx_antitone hab) qBar
  have hconc := hχ.deriv_mul_sub_le_sub (sub_nonneg.2 hge_b) hanti (sub_pos.2 hgt) hη
  calc (compositeObj f g (S.x (S.maxIdx a))).toReal - (compositeObj f g (S.x (S.maxIdx b))).toReal
      = (Ma - Mb) * 1 := by simp only [Ma, Mb]; ring
    _ ≤ (Ma - Mb) * (deriv χ Ma * (G * ‖S.x (S.maxIdx a) - S.x (S.maxIdx a - 1)‖)) :=
          mul_le_mul_of_nonneg_left hkl2 (sub_nonneg.2 hanti)
    _ ≤ (χ Ma - χ Mb) * (G * ‖S.x (S.maxIdx a) - S.x (S.maxIdx a - 1)‖) := by
          have := mul_le_mul_of_nonneg_right hconc
            (mul_nonneg hG.le (norm_nonneg (S.x (S.maxIdx a) - S.x (S.maxIdx a - 1))))
          linarith
    _ = G * ‖S.x (S.maxIdx a) - S.x (S.maxIdx a - 1)‖ * (χ Ma - χ Mb) := by ring

private lemma sum_Icc_sub_succ_eq {ψ : ℕ → ℝ} {k₀ v : ℕ} (hkv : k₀ ≤ v) :
    ∑ k ∈ Finset.Icc k₀ v, (ψ k - ψ (k + 1)) = ψ k₀ - ψ (v + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkv; clear hkv
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show k₀ + (d + 1) = (k₀ + d) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : k₀ ≤ (k₀ + d) + 1), ih]; ring

private lemma sum_Icc_sub_shift_le {φ : ℕ → ℝ} {k₀ v : ℕ} (hnn : ∀ k ≥ k₀, 0 ≤ φ k)
    (hanti : ∀ a b, k₀ ≤ a → a ≤ b → φ b ≤ φ a) (hkv : k₀ ≤ v) (s : ℕ) :
    ∑ k ∈ Finset.Icc k₀ v, (φ k - φ (k + s)) ≤ (s : ℝ) * φ k₀ := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsplit : ∑ k ∈ Finset.Icc k₀ v, (φ k - φ (k + (s + 1))) =
        ∑ k ∈ Finset.Icc k₀ v, (φ k - φ (k + s)) +
          ∑ k ∈ Finset.Icc k₀ v, (φ (k + s) - φ (k + s + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Nat.add_assoc]; ring
    have htel : ∑ k ∈ Finset.Icc k₀ v, (φ (k + s) - φ (k + s + 1)) =
        φ (k₀ + s) - φ (v + 1 + s) := by
      simpa [Nat.add_right_comm] using sum_Icc_sub_succ_eq (ψ := fun k ↦ φ (k + s)) hkv
    have hle := hanti k₀ (k₀ + s) le_rfl (Nat.le_add_right k₀ s)
    have hnn1 := hnn (v + 1 + s) (by omega)
    rw [hsplit, htel, Nat.cast_succ]; linarith

private lemma sum_maxIdx_step_le_of_subdiff (S : MaxNPGSeq f g) (hAss : ProxGradAssumptions f g)
    {xBar : X} {η G : ℝ} {U : Set X} {χ : ℝ → ℝ}
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ)
    {k₀ v : ℕ} (hk₀ : S.m + 1 ≤ k₀) (hv : k₀ ≤ v) (hG : 0 < G)
    (hq_gt : ∀ k, (compositeObj f g xBar).toReal < (compositeObj f g (S.x (S.maxIdx k))).toReal)
    (hq_η : (compositeObj f g (S.x (S.maxIdx k₀))).toReal - (compositeObj f g xBar).toReal < η)
    (hsub : ∀ k ∈ Finset.Icc k₀ v, S.x (S.maxIdx k) ∈ U ∧
      extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g)
          (S.x (S.maxIdx k))) ≤
        (((G * ‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖ : ℝ) : EReal))) :
    ∑ k ∈ Finset.Icc k₀ (v + S.m + 1), ‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖ ≤
      (4 * ((S.m : ℝ) + 1) / 3) *
        (Real.sqrt (2 * ((compositeObj f g (S.x (S.maxIdx (k₀ - S.m - 1)))).toReal -
            (compositeObj f g xBar).toReal) / (S.δ * S.γMin)) +
          (2 * G / (S.δ * S.γMin)) * χ ((compositeObj f g (S.x (S.maxIdx k₀))).toReal -
            (compositeObj f g xBar).toReal)) := by
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  let qBar := (compositeObj f g xBar).toReal
  let M : ℕ → ℝ := fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal - qBar
  let d : ℕ → ℝ := fun k ↦ ‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖
  let c₀ := S.δ * (S.γMin / 2); let τ := 2 * G / (S.δ * S.γMin); let s := S.m + 1
  have hc₀_pos : 0 < c₀ := mul_pos S.hδ.1 (half_pos S.hγMin)
  have hτ_pos : 0 < τ := div_pos (mul_pos two_pos hG) (mul_pos S.hδ.1 S.hγMin)
  have hM_anti : Antitone M := fun _ _ hab ↦ sub_le_sub_right (S.q_maxIdx_antitone hab) qBar
  have hM_pos : ∀ k, 0 < M k := fun k ↦ sub_pos.2 (hq_gt k)
  have hM_η : ∀ k ≥ k₀, M k < η := fun k hk ↦ (hM_anti hk).trans_lt hq_η
  have hstep_one : ∀ k ∈ Finset.Icc k₀ v,
      d (k + s) ≤ (1 / 4 : ℝ) * d k + τ * (χ (M k) - χ (M (k + s))) := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.1 hk
    have hdesc := maxIdx_step_sq_le_q_diff S (j := k + s) (a := k) (by omega) (by dsimp [s]; omega)
    have hkl := kl_one_step_maxIdx_le S hAss hKL hG (Nat.le_add_right k s) (hq_gt k)
      (hq_gt (k + s)).le (hM_η k hk_mem.1) (hsub k hk).1 (hsub k hk).2
    have hτ_eq : τ = G / c₀ := by dsimp [τ, c₀]; field_simp [S.hδ.1.ne', S.hγMin.ne']
    have hsq : d (k + s) ^ 2 ≤ d k * (τ * (χ (M k) - χ (M (k + s)))) := by
      have hdiv : d (k + s) ^ 2 ≤ G * d k * (χ (M k) - χ (M (k + s))) / c₀ :=
        (le_div_iff₀ hc₀_pos).2 (by dsimp [c₀, d, M] at hdesc ⊢; linarith)
      rw [hτ_eq]; linarith [show G * d k * (χ (M k) - χ (M (k + s))) / c₀ =
        d k * ((G / c₀) * (χ (M k) - χ (M (k + s)))) by ring]
    have hΔ_nn : 0 ≤ χ (M k) - χ (M (k + s)) := sub_nonneg.2 <| hχ.monoOn
      ⟨(hM_pos _).le, (hM_η _ (by omega)).le⟩ ⟨(hM_pos k).le, (hM_η k hk_mem.1).le⟩
      (hM_anti (Nat.le_add_right k s))
    have hsq2 : d (k + s) ^ 2 ≤ ((1 / 4 : ℝ) * d k + τ * (χ (M k) - χ (M (k + s)))) ^ 2 := by
      nlinarith [norm_nonneg (S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)),
        mul_nonneg hτ_pos.le hΔ_nn, sq_nonneg ((1 / 4 : ℝ) * d k - τ * (χ (M k) - χ (M (k + s))))]
    have hsqrt := Real.sqrt_le_sqrt hsq2
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (add_nonneg
      (mul_nonneg (by norm_num) (norm_nonneg _)) (mul_nonneg hτ_pos.le hΔ_nn))] at hsqrt
  have hsum_step : ∑ k ∈ Finset.Icc k₀ v, d (k + s) ≤
      (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc k₀ v, d k + (s : ℝ) * τ * χ (M k₀) := by
    have h1 := Finset.sum_le_sum hstep_one
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h2 := sum_Icc_sub_shift_le (φ := fun k ↦ χ (M k))
      (fun k hk ↦ hχ.nonneg ⟨(hM_pos k).le, (hM_η k hk).le⟩)
      (fun a b ha hab ↦ hχ.monoOn ⟨(hM_pos b).le, (hM_η b (by omega)).le⟩
        ⟨(hM_pos a).le, (hM_η a ha).le⟩ (hM_anti hab)) hv s
    nlinarith [mul_le_mul_of_nonneg_left h2 hτ_pos.le]
  have hshift_sum : ∑ k ∈ Finset.Icc k₀ v, d (k + s) =
      ∑ j ∈ Finset.Icc (k₀ + s) (v + s), d j := (sum_Icc_shift d k₀ v s).symm
  have hsum_split : ∑ k ∈ Finset.Icc k₀ (v + s), d k =
      ∑ k ∈ Finset.Ico k₀ (k₀ + s), d k + ∑ k ∈ Finset.Icc (k₀ + s) (v + s), d k := by
    rw [show Finset.Icc k₀ (v + s) = Finset.Ico k₀ (v + s + 1) from rfl,
      show Finset.Icc (k₀ + s) (v + s) = Finset.Ico (k₀ + s) (v + s + 1) from rfl,
      ← Finset.sum_Ico_consecutive d (Nat.le_add_right k₀ s) (by omega)]
  have hsub_le : ∑ k ∈ Finset.Icc k₀ v, d k ≤ ∑ k ∈ Finset.Icc k₀ (v + s), d k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ norm_nonneg _
  have hinit_le : ∑ k ∈ Finset.Ico k₀ (k₀ + s), d k ≤
      (s : ℝ) * Real.sqrt (2 * M (k₀ - S.m - 1) / (S.δ * S.γMin)) := by
    rw [show 2 * M (k₀ - S.m - 1) / (S.δ * S.γMin) = M (k₀ - S.m - 1) / c₀ by
      dsimp [c₀]; field_simp [S.hδ.1.ne', S.hγMin.ne']]
    calc ∑ k ∈ Finset.Ico k₀ (k₀ + s), d k
        ≤ ∑ _ ∈ Finset.Ico k₀ (k₀ + s), Real.sqrt (M (k₀ - S.m - 1) / c₀) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk_ge := (Finset.mem_Ico.1 hk).1
            have hdesc := maxIdx_step_sq_le_q_diff S (j := k) (a := k₀ - S.m - 1)
              (by omega) (by omega)
            have hsq : d k ^ 2 ≤ M (k₀ - S.m - 1) / c₀ := (le_div_iff₀ hc₀_pos).2
              (by rw [mul_comm]; dsimp [c₀, d, M] at hdesc ⊢; linarith [hq_gt k])
            have hsqrt := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
      _ = (s : ℝ) * Real.sqrt (M (k₀ - S.m - 1) / c₀) := by simp
  rw [show Finset.Icc k₀ (v + S.m + 1) = Finset.Icc k₀ (v + s) by dsimp [s]; rw [Nat.add_assoc],
    ← show (s : ℝ) = (S.m : ℝ) + 1 by dsimp [s]; push_cast; ring]
  dsimp [d, M, τ] at hsum_split hshift_sum hsum_step hsub_le hinit_le ⊢; linarith

namespace MaxNPGSeq

/-- Finite-sum bound on window-maximum step lengths over a trajectory segment contained in a
closed ball around an accumulation point `xBar`: in a finite-dimensional real Hilbert space under
`ProxGradAssumptions f g`, `ContinuousOnEffDom f g`, `HasKLPropertyWith (compositeObj f g) xBar η
U χ`, local gradient Lipschitz constant `Lρ > 0` and stepsize bound `γBar > 0` on
`Metric.closedBall xBar (2 * ρ) ∩ sublevelSet (compositeObj f g) (S.x 0)`, and strict objective
gap `(compositeObj f g (S.x (S.maxIdx k))).toReal ≠ (compositeObj f g xBar).toReal` for all `k`,
for every `α ∈ (0, ρ)` with `Metric.closedBall xBar ρ ⊆ U` there exists a threshold `K₀` such that
whenever `K₀ ≤ k₀ ≤ v` and `S.x k ∈ Metric.closedBall xBar α` for all `k ∈ Finset.Icc k₀ v`, the
window-maximum steps satisfy the `4 * (S.m + 1) / 3` KL bound over `Finset.Icc k₀ (v + S.m + 1)`
(and hence over `Finset.Icc k₀ v`). -/
theorem sum_maxIdx_step_le [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η : ℝ} {U : Set X} {χ : ℝ → ℝ} (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ)
    {α ρ Lρ γBar : ℝ} (hα : 0 < α) (hαρ : α < ρ) (hρU : Metric.closedBall xBar ρ ⊆ U)
    (hLρ : 0 < Lρ) (hγBar : 0 < γBar)
    (hlip : LipschitzOnWith Lρ.toNNReal (gradient f)
      (Metric.closedBall xBar (2 * ρ) ∩ sublevelSet (compositeObj f g) (S.x 0)))
    (hγ_le : ∀ k, S.x k ∈ Metric.closedBall xBar (2 * ρ) ∩ sublevelSet (compositeObj f g) (S.x 0) →
      S.γ k ≤ γBar)
    (hq_ne : ∀ k, (compositeObj f g (S.x (S.maxIdx k))).toReal ≠ (compositeObj f g xBar).toReal) :
    ∃ K₀ : ℕ, S.m + 1 ≤ K₀ ∧ ∀ {k₀ v : ℕ}, K₀ ≤ k₀ → k₀ ≤ v →
      (∀ k ∈ Finset.Icc k₀ v, S.x k ∈ Metric.closedBall xBar α) →
      ∑ k ∈ Finset.Icc k₀ (v + S.m + 1), ‖S.x (S.maxIdx k) - S.x (S.maxIdx k - 1)‖ ≤
        (4 * ((S.m : ℝ) + 1) / 3) *
          (Real.sqrt (2 * ((compositeObj f g (S.x (S.maxIdx (k₀ - S.m - 1)))).toReal -
              (compositeObj f g xBar).toReal) / (S.δ * S.γMin)) +
            (2 * (γBar + Lρ) / (S.δ * S.γMin)) *
              χ ((compositeObj f g (S.x (S.maxIdx k₀))).toReal -
                (compositeObj f g xBar).toReal)) := by
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  have hq_lim := (S.isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero hAss hCont hφ hlim).2.2
  have hq_gt : ∀ k, (compositeObj f g xBar).toReal <
      (compositeObj f g (S.x (S.maxIdx k))).toReal := fun k ↦
    lt_of_le_of_ne
      (le_of_tendsto hq_lim (eventually_atTop.2 ⟨k, fun _ hkm ↦ S.q_maxIdx_antitone hkm⟩))
      (Ne.symm (hq_ne k))
  let W : ℕ := S.m + 1
  let ε : ℝ := (ρ - α) / ((W + 1 : ℕ) : ℝ)
  have hε_pos : 0 < ε := div_pos (sub_pos.2 hαρ) (by positivity)
  obtain ⟨N₁, _, hN₁⟩ := S.exists_window_step_le_of_mem_ball hAss hCont hq_lim xBar α W hε_pos
  obtain ⟨N₂, hN₂⟩ :=
    S.extInfDist_subdiff_le hAss hCont xBar (hα.trans hαρ) hLρ hlip hγ_le
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1
    (((hq_lim.sub (tendsto_const_nhds (x := (compositeObj f g xBar).toReal))).congr
      fun _ ↦ rfl).eventually (by rw [sub_self]; exact Iio_mem_nhds hχ.eta_pos))
  let K₀ : ℕ := max (max N₁ (N₂ + S.m + 1)) (max N₃ (S.m + 1))
  refine ⟨K₀, (le_max_right N₃ (S.m + 1)).trans (le_max_right _ _), fun {k₀ v} hk₀ hv hball ↦ ?_⟩
  have hpath_le : ∀ {k j : ℕ}, k₀ ≤ k → k ≤ v → k - W ≤ j → j ≤ k →
      S.x j ∈ Metric.closedBall xBar ρ := fun {k j} hkk₀ hkv hj_lo hj_hi ↦ by
    have hxkB := hball k (Finset.mem_Icc.2 ⟨hkk₀, hkv⟩)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hj_hi
    have ht_le : t ≤ W := by omega
    have hdiff : ‖S.x j - S.x k‖ ≤ (t : ℝ) * ε := by
      have htele : ∀ d ≤ t, ‖S.x (j + d) - S.x j‖ ≤ (d : ℝ) * ε := fun d ↦ by
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hstep := (hN₁ k (by dsimp [K₀] at hk₀; omega) hxkB (j + d) (by omega) (by omega)).1
          have htri := norm_sub_le_norm_sub_add_norm_sub (S.x (j + d + 1)) (S.x (j + d)) (S.x j)
          rw [← Nat.add_assoc]; push_cast; linarith [ih (Nat.le_of_succ_le hd)]
      rw [norm_sub_rev, ht]; exact htele t le_rfl
    have hprod : (t : ℝ) * ε ≤ ρ - α := by
      dsimp [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have htr : (t : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ W + 1 by omega)
      nlinarith [sub_pos.2 hαρ]
    rw [mem_closedBall_iff_norm_sub_le] at hxkB ⊢
    linarith [norm_sub_le_norm_sub_add_norm_sub (S.x j) (S.x k) xBar]
  refine sum_maxIdx_step_le_of_subdiff S hAss hKL (by dsimp [K₀] at hk₀; omega) hv
    (add_pos hγBar hLρ) hq_gt (hN₃ k₀ (by dsimp [K₀] at hk₀; omega)) fun k hk ↦ ?_
  have hk_mem := Finset.mem_Icc.1 hk
  have hlo := S.hmaxIdx_lo k; have hhi := S.hmaxIdx_hi k
  have hl_rho : S.x (S.maxIdx k) ∈ Metric.closedBall xBar ρ :=
    hpath_le hk_mem.1 hk_mem.2 (by dsimp [W]; omega) hhi
  have hl1_rho : S.x (S.maxIdx k - 1) ∈ Metric.closedBall xBar ρ :=
    hpath_le hk_mem.1 hk_mem.2 (by dsimp [W]; omega) (by omega)
  have hsub := hN₂ (S.maxIdx k - 1) (by dsimp [K₀] at hk₀; omega) hl1_rho
  rw [show (S.maxIdx k - 1) + 1 = S.maxIdx k by dsimp [K₀] at hk₀; omega] at hsub
  exact ⟨hρU hl_rho, hsub⟩

end MaxNPGSeq

end Helpers48

/-! ### 4. Theorem 4.9: Unconditional Global KL Convergence and Tail-Distance Bound -/

section Helpers49

private lemma norm_sub_le_sum_range {X : Type*} [NormedAddCommGroup X] (y : ℕ → X) (n : ℕ) :
    ‖y n - y 0‖ ≤ ∑ t ∈ Finset.range n, ‖y (t + 1) - y t‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have htri := norm_add_le (y (n + 1) - y n) (y n - y 0); rw [sub_add_sub_cancel] at htri
    linarith

private lemma sum_sq_le_sq_sum {z : ℕ → ℝ} (hz : ∀ s, 0 ≤ z s) (t : ℕ) :
    ∑ s ∈ Finset.range t, z s ^ 2 ≤ (∑ s ∈ Finset.range t, z s) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum_nn := Finset.sum_nonneg fun s (_ : s ∈ Finset.range t) ↦ hz s
    nlinarith [hz t]

private lemma strong_linear_recurrence_le {A : ℕ → ℝ} {E K : ℝ} {m : ℕ}
    (hK : 0 ≤ K) (h0 : A 0 ≤ E)
    (hrec : ∀ t ≤ m, 1 ≤ t → A t ≤ E + K * ∑ s ∈ Finset.range t, A s) :
    ∀ t ≤ m, A t ≤ (1 + K) ^ t * E := by
  have hgeom : ∀ t : ℕ, 1 + K * ∑ s ∈ Finset.range t, (1 + K) ^ s = (1 + K) ^ t := fun t ↦ by
    induction t with | zero => simp | succ t ih => rw [Finset.sum_range_succ]; linear_combination ih
  intro t; induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htm; cases t with
    | zero => simpa using h0
    | succ n =>
      have hsum : ∑ s ∈ Finset.range (n + 1), A s ≤ ∑ s ∈ Finset.range (n + 1), (1 + K) ^ s * E :=
        Finset.sum_le_sum fun s hs ↦
          ih s (Finset.mem_range.1 hs) (by have := Finset.mem_range.1 hs; omega)
      rw [← Finset.sum_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum hK
      have hstep := hrec (n + 1) htm (Nat.succ_pos n)
      nlinarith [show (1 + K) ^ (n + 1) * E =
        (1 + K * ∑ s ∈ Finset.range (n + 1), (1 + K) ^ s) * E by rw [hgeom (n + 1)]]

private lemma sum_range_eq_sum_Icc (f : ℕ → ℝ) (k n : ℕ) :
    ∑ t ∈ Finset.range (n + 1), f (k + t) = ∑ i ∈ Finset.Icc k (k + n), f i := by
  rw [Finset.range_eq_Ico (n + 1),
    show Finset.Icc k (k + n) = Finset.Ico (0 + k) (n + 1 + k) by
      rw [zero_add, show n + 1 + k = k + n + 1 by omega]; rfl, Finset.sum_Ico_add]

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {f : X → ℝ} {g : X → EReal}

private lemma eventually_const_of_q_maxIdx_eq (S : MaxNPGSeq f g) {qBar : ℝ}
    (hq_ge : ∀ k, qBar ≤ (compositeObj f g (S.x (S.maxIdx k))).toReal)
    {kBar : ℕ} (hkBar : (compositeObj f g (S.x (S.maxIdx kBar))).toReal = qBar) :
    ∀ j ≥ kBar, S.x (j + 1) = S.x j := by
  have hq_eq : ∀ k ≥ kBar, (compositeObj f g (S.x (S.maxIdx k))).toReal = qBar := fun k hk ↦
    le_antisymm ((S.q_maxIdx_antitone hk).trans_eq hkBar) (hq_ge k)
  intro j hj; by_contra hne
  have hc_pos : 0 < S.δ * (S.γMin / 2) := mul_pos S.hδ.1 (half_pos S.hγMin)
  have hq_lt0 : (compositeObj f g (S.x (j + 1))).toReal < qBar := by
    have h1 := step_sq_le_q_diff_max S j; rw [hq_eq j hj] at h1
    nlinarith [sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))]
  have hlt_all : ∀ t : ℕ, (compositeObj f g (S.x (j + 1 + t))).toReal < qBar := fun t ↦ by
    induction t with
    | zero => simpa using hq_lt0
    | succ t ih =>
      by_cases heq : S.x (j + 1 + (t + 1)) = S.x (j + 1 + t)
      · rwa [heq]
      · have h1 := step_sq_le_q_diff_max S (j + 1 + t)
        rw [hq_eq (j + 1 + t) (by omega), show j + 1 + t + 1 = j + 1 + (t + 1) by omega] at h1
        nlinarith [sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 heq))]
  let k' := j + 1 + S.m
  have hlo := S.hmaxIdx_lo k'; have hhi := S.hmaxIdx_hi k'
  have heq_idx : S.maxIdx k' = j + 1 + (S.maxIdx k' - (j + 1)) := by dsimp [k'] at hlo hhi ⊢; omega
  have hcontra := hlt_all (S.maxIdx k' - (j + 1))
  rw [← heq_idx, hq_eq k' (by dsimp [k']; omega)] at hcontra; exact lt_irrefl _ hcontra

private noncomputable def maxCorePrefactor (S : MaxNPGSeq f g) (L : ℝ) : ℝ :=
  ((S.m : ℝ) + 1) * (1 + Real.sqrt (L / (S.δ * S.γMin))) ^ S.m

private noncomputable def maxCoreC1 (S : MaxNPGSeq f g) (L : ℝ) : ℝ :=
  maxCorePrefactor S L * (4 * ((S.m : ℝ) + 1) / 3) * Real.sqrt (2 / (S.δ * S.γMin))

private noncomputable def maxCoreC2 (S : MaxNPGSeq f g) (L γBar : ℝ) : ℝ :=
  maxCorePrefactor S L *
    ((4 * ((S.m : ℝ) + 1) / 3) * (2 * (γBar + L) / (S.δ * S.γMin)) +
      (2 * (S.m : ℝ) + 1) * (2 * (γBar + L) / (S.δ * S.γMin)))

private lemma maxCorePrefactor_pos (S : MaxNPGSeq f g) (L : ℝ) : 0 < maxCorePrefactor S L := by
  dsimp [maxCorePrefactor]; positivity

private lemma maxCoreC1_pos (S : MaxNPGSeq f g) (L : ℝ) : 0 < maxCoreC1 S L := by
  have hδ := S.hδ.1; have hγ := S.hγMin; have hP := maxCorePrefactor_pos S L
  dsimp [maxCoreC1]; positivity

private lemma maxCoreC2_pos (S : MaxNPGSeq f g) {L γBar : ℝ} (hL : 0 < L) (hγBar : 0 < γBar) :
    0 < maxCoreC2 S L γBar := by
  have hδ := S.hδ.1; have hγ := S.hγMin; have hP := maxCorePrefactor_pos S L
  dsimp [maxCoreC2]; positivity

private lemma max_core_recurrence_step (S : MaxNPGSeq f g) (hAss : ProxGradAssumptions f g)
    {xBar : X} {η r L γBar : ℝ} {U : Set X} {χ : ℝ → ℝ}
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ)
    (hr_pos : 0 < r) (hL : 0 < L) (hγBar : 0 < γBar)
    (hlip : LipschitzOnWith L.toNNReal (gradient f) (Metric.closedBall xBar (4 * r)))
    (hq_gt : ∀ k, (compositeObj f g xBar).toReal < (compositeObj f g (S.x (S.maxIdx k))).toReal)
    {m₀ v : ℕ} (hm₀ : 2 * S.m + 3 ≤ m₀) (hmv : m₀ ≤ v)
    (hwin_all : ∀ j, m₀ - (2 * S.m + 3) ≤ j → j ≤ v + (2 * S.m + 3) + 1 →
      S.x j ∈ Metric.closedBall xBar (2 * r))
    (hM_η_all : ∀ j, m₀ - (2 * S.m + 3) ≤ j →
      (compositeObj f g (S.x (S.maxIdx j))).toReal - (compositeObj f g xBar).toReal < η)
    (hsub_max : ∀ j ∈ Finset.Icc (m₀ - S.m) v, S.x (S.maxIdx j) ∈ U ∧
      extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g)
          (S.x (S.maxIdx j))) ≤
        ((((γBar + L) * ‖S.x (S.maxIdx j) - S.x (S.maxIdx j - 1)‖ : ℝ) : EReal)))
    {t : ℕ} (htm : t ≤ S.m) :
    ∑ k ∈ Finset.Icc (m₀ + S.m + 1) (v + S.m + 1),
        ‖S.x (S.maxIdx k - 1 - t + 1) - S.x (S.maxIdx k - 1 - t)‖ ≤
      (∑ j ∈ Finset.Icc (m₀ - S.m) (v + S.m + 1),
          ‖S.x (S.maxIdx j - 1 + 1) - S.x (S.maxIdx j - 1)‖ +
        (2 * (S.m : ℝ) + 1) * ((γBar + L) / (S.δ * (S.γMin / 2))) *
          χ ((compositeObj f g (S.x (S.maxIdx (m₀ - S.m)))).toReal -
            (compositeObj f g xBar).toReal)) +
      Real.sqrt (L / (2 * (S.δ * (S.γMin / 2)))) *
        ∑ s ∈ Finset.range t, ∑ k ∈ Finset.Icc (m₀ + S.m + 1) (v + S.m + 1),
          ‖S.x (S.maxIdx k - 1 - s + 1) - S.x (S.maxIdx k - 1 - s)‖ := by
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  let qBar := (compositeObj f g xBar).toReal
  let M : ℕ → ℝ := fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal - qBar
  let d : ℕ → ℝ := fun i ↦ ‖S.x (i + 1) - S.x i‖
  let G := γBar + L; let c₀ := S.δ * (S.γMin / 2)
  let τ₁ := G / c₀; let K_lip := Real.sqrt (L / (2 * c₀))
  have hG_pos : 0 < G := by positivity
  have hc₀_pos : 0 < c₀ := mul_pos S.hδ.1 (half_pos S.hγMin)
  have hτ₁_pos : 0 < τ₁ := div_pos hG_pos hc₀_pos
  have hM_anti : Antitone M := fun _ _ hab ↦ sub_le_sub_right (S.q_maxIdx_antitone hab) qBar
  have hM_pos : ∀ k, 0 < M k := fun k ↦ sub_pos.2 (hq_gt k)
  have hpt : ∀ k ∈ Finset.Icc (m₀ + S.m + 1) (v + S.m + 1),
      d (S.maxIdx k - 1 - t) ≤
        d (S.maxIdx (k - S.m - t - 1) - 1) + τ₁ * (χ (M (k - (2 * S.m + 1))) - χ (M k)) +
          K_lip * ∑ s ∈ Finset.range t, d (S.maxIdx k - 1 - s) := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.1 hk
    have hlo := S.hmaxIdx_lo k; have hhi := S.hmaxIdx_hi k
    let p := S.maxIdx k - 1 - t; let a := k - S.m - t - 1
    have hp_add : p + 1 + t = S.maxIdx k := by dsimp [p]; omega
    have hap : a ≤ p := by dsimp [a, p]; omega
    have hstep := step_sq_le_q_diff_max S p
    have hMp : (compositeObj f g (S.x (S.maxIdx p))).toReal -
        (compositeObj f g (S.x (p + 1))).toReal =
        (M p - M k) + ((compositeObj f g (S.x (S.maxIdx k))).toReal -
          (compositeObj f g (S.x (p + 1))).toReal) := by dsimp [M]; ring
    have ha_mem : a ∈ Finset.Icc (m₀ - S.m) v :=
      Finset.mem_Icc.2 ⟨by dsimp [a]; omega, by dsimp [a]; omega⟩
    have hkl := kl_one_step_maxIdx_le S hAss hKL hG_pos (show a ≤ k by dsimp [a]; omega)
      (hq_gt a) (hq_gt k).le (hM_η_all a (by dsimp [a]; omega))
      (hsub_max a ha_mem).1 (hsub_max a ha_mem).2
    have hlo_a := S.hmaxIdx_lo a
    have h1a : (S.maxIdx a - 1) + 1 = S.maxIdx a := by dsimp [a] at hlo_a ⊢; omega
    have hkl' : M p - M k ≤ G * d (S.maxIdx a - 1) * (χ (M a) - χ (M k)) := by
      have hanti_ap := sub_le_sub_right (hM_anti hap) (M k)
      dsimp [M, d] at hanti_ap hkl ⊢; rw [h1a]; linarith
    have htele : (compositeObj f g (S.x (S.maxIdx k))).toReal -
        (compositeObj f g (S.x (p + 1))).toReal ≤
        (L / 2) * ∑ s ∈ Finset.range t, d (S.maxIdx k - 1 - s) ^ 2 := by
      have hsum_t : ∀ j ≤ t, (compositeObj f g (S.x (p + 1 + j))).toReal -
          (compositeObj f g (S.x (p + 1))).toReal ≤
          (L / 2) * ∑ u ∈ Finset.range j, d (p + 1 + u) ^ 2 := fun j ↦ by
        induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj; rw [Finset.sum_range_succ, mul_add]
          have hsub_ball :=
            Metric.closedBall_subset_closedBall (x := xBar) (by linarith : 2 * r ≤ 4 * r)
          have hinc := subproblem_value_increase_le hAss.differentiable_f hAss.g_ne_bot
            (S.x_mem_effDom_g (p + 1 + j)) (S.γ_pos (p + 1 + j)).le hL.le
            (convex_closedBall xBar (4 * r)) hlip
            (hsub_ball (hwin_all (p + 1 + j) (by dsimp [p]; omega) (by omega)))
            (hsub_ball (hwin_all (p + 1 + j + 1) (by dsimp [p]; omega) (by omega)))
            (S.x_min (p + 1 + j))
          rw [show p + 1 + (j + 1) = p + 1 + j + 1 by omega]; linarith [ihj (Nat.le_of_succ_le hj)]
      have hrefl : ∑ u ∈ Finset.range t, d (p + 1 + u) ^ 2 =
          ∑ s ∈ Finset.range t, d (S.maxIdx k - 1 - s) ^ 2 := by
        rw [← Finset.sum_range_reflect (fun s ↦ d (S.maxIdx k - 1 - s) ^ 2) t]
        exact Finset.sum_congr rfl fun u hu ↦ by
          have := Finset.mem_range.1 hu
          rw [show S.maxIdx k - 1 - (t - 1 - u) = p + 1 + u by omega]
      have h1 := hsum_t t le_rfl; rw [hrefl, ← hp_add] at h1; rwa [← hp_add]
    have hχ_mono : χ (M a) ≤ χ (M (k - (2 * S.m + 1))) :=
      hχ.monoOn ⟨(hM_pos a).le, (hM_η_all a (by dsimp [a]; omega)).le⟩
        ⟨(hM_pos _).le, (hM_η_all _ (by omega)).le⟩ (hM_anti (by dsimp [a]; omega))
    have hΔ_nn : 0 ≤ χ (M (k - (2 * S.m + 1))) - χ (M k) :=
      sub_nonneg.2 <| hχ.monoOn ⟨(hM_pos k).le, (hM_η_all k (by omega)).le⟩
        ⟨(hM_pos _).le, (hM_η_all _ (by omega)).le⟩ (hM_anti (Nat.sub_le k _))
    have hprod_le := mul_le_mul_of_nonneg_left (sub_le_sub_right hχ_mono (χ (M k)))
      (mul_nonneg hG_pos.le (norm_nonneg (S.x (S.maxIdx a - 1 + 1) - S.x (S.maxIdx a - 1))))
    have hdiv : d p ^ 2 ≤ τ₁ * d (S.maxIdx a - 1) * (χ (M (k - (2 * S.m + 1))) - χ (M k)) +
        (L / (2 * c₀)) * ∑ s ∈ Finset.range t, d (S.maxIdx k - 1 - s) ^ 2 := by
      have h1 : d p ^ 2 ≤ (G * d (S.maxIdx a - 1) * (χ (M (k - (2 * S.m + 1))) - χ (M k)) +
          (L / 2) * ∑ s ∈ Finset.range t, d (S.maxIdx k - 1 - s) ^ 2) / c₀ :=
        (le_div_iff₀ hc₀_pos).2 (by dsimp [c₀, d] at hstep htele ⊢; linarith)
      rwa [show (G * d (S.maxIdx a - 1) * (χ (M (k - (2 * S.m + 1))) - χ (M k)) +
          (L / 2) * ∑ s ∈ Finset.range t, d (S.maxIdx k - 1 - s) ^ 2) / c₀ =
          τ₁ * d (S.maxIdx a - 1) * (χ (M (k - (2 * S.m + 1))) - χ (M k)) +
          (L / (2 * c₀)) * ∑ s ∈ Finset.range t, d (S.maxIdx k - 1 - s) ^ 2 by
        dsimp [τ₁]; field_simp [hc₀_pos.ne']] at h1
    let U₁ := d (S.maxIdx a - 1) + τ₁ * (χ (M (k - (2 * S.m + 1))) - χ (M k))
    let U₂ := K_lip * ∑ s ∈ Finset.range t, d (S.maxIdx k - 1 - s)
    have hU₁_nn : 0 ≤ U₁ := add_nonneg (norm_nonneg _) (mul_nonneg hτ₁_pos.le hΔ_nn)
    have hU₂_nn : 0 ≤ U₂ :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hU₂_sq : (L / (2 * c₀)) * ∑ s ∈ Finset.range t, d (S.maxIdx k - 1 - s) ^ 2 ≤ U₂ ^ 2 := by
      dsimp [U₂, K_lip]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum (fun _ ↦ norm_nonneg _) t) (by positivity)
    have hsq_rhs : d p ^ 2 ≤ (U₁ + U₂) ^ 2 := by
      have h1 : τ₁ * d (S.maxIdx a - 1) * (χ (M (k - (2 * S.m + 1))) - χ (M k)) ≤ U₁ ^ 2 := by
        dsimp [U₁]; nlinarith [norm_nonneg (S.x (S.maxIdx a - 1 + 1) - S.x (S.maxIdx a - 1)),
          mul_nonneg hτ₁_pos.le hΔ_nn]
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq_rhs
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (add_nonneg hU₁_nn hU₂_nn)] at hsqrt
  have hsum1 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
  have hB_part : ∑ k ∈ Finset.Icc (m₀ + S.m + 1) (v + S.m + 1),
      d (S.maxIdx (k - S.m - t - 1) - 1) ≤
      ∑ j ∈ Finset.Icc (m₀ - S.m) (v + S.m + 1), d (S.maxIdx j - 1) := by
    rw [show Finset.Icc (m₀ + S.m + 1) (v + S.m + 1) =
        Finset.Icc ((m₀ - t) + (S.m + t + 1)) ((v - t) + (S.m + t + 1)) by
      rw [show (m₀ - t) + (S.m + t + 1) = m₀ + S.m + 1 by omega,
        show (v - t) + (S.m + t + 1) = v + S.m + 1 by omega],
      sum_Icc_shift _ (m₀ - t) (v - t) (S.m + t + 1)]
    calc ∑ j ∈ Finset.Icc (m₀ - t) (v - t), d (S.maxIdx (j + (S.m + t + 1) - S.m - t - 1) - 1)
        = ∑ j ∈ Finset.Icc (m₀ - t) (v - t), d (S.maxIdx j - 1) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [show j + (S.m + t + 1) - S.m - t - 1 = j by omega]
      _ ≤ ∑ j ∈ Finset.Icc (m₀ - S.m) (v + S.m + 1), d (S.maxIdx j - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc (by omega) (by omega)) fun _ _ _ ↦ norm_nonneg _
  have hχ_part : ∑ k ∈ Finset.Icc (m₀ + S.m + 1) (v + S.m + 1),
      (χ (M (k - (2 * S.m + 1))) - χ (M k)) ≤ (2 * (S.m : ℝ) + 1) * χ (M (m₀ - S.m)) := by
    rw [show Finset.Icc (m₀ + S.m + 1) (v + S.m + 1) =
        Finset.Icc ((m₀ - S.m) + (2 * S.m + 1)) ((v - S.m) + (2 * S.m + 1)) by
      rw [show (m₀ - S.m) + (2 * S.m + 1) = m₀ + S.m + 1 by omega,
        show (v - S.m) + (2 * S.m + 1) = v + S.m + 1 by omega],
      sum_Icc_shift _ (m₀ - S.m) (v - S.m) (2 * S.m + 1),
      show ∑ r ∈ Finset.Icc (m₀ - S.m) (v - S.m),
        (χ (M (r + (2 * S.m + 1) - (2 * S.m + 1))) - χ (M (r + (2 * S.m + 1)))) =
        ∑ r ∈ Finset.Icc (m₀ - S.m) (v - S.m), (χ (M r) - χ (M (r + (2 * S.m + 1)))) from
        Finset.sum_congr rfl fun r _ ↦ by rw [Nat.add_sub_cancel],
      show (2 * (S.m : ℝ) + 1) = ((2 * S.m + 1 : ℕ) : ℝ) by push_cast; ring]
    exact sum_Icc_sub_shift_le (φ := fun k ↦ χ (M k))
      (fun k hk ↦ hχ.nonneg ⟨(hM_pos k).le, (hM_η_all k (by omega)).le⟩)
      (fun a b ha hab ↦ hχ.monoOn ⟨(hM_pos b).le, (hM_η_all b (by omega)).le⟩
        ⟨(hM_pos a).le, (hM_η_all a (by omega)).le⟩ (hM_anti hab))
      (by omega) (2 * S.m + 1)
  rw [Finset.sum_comm] at hsum1; have hχ_mul := mul_le_mul_of_nonneg_left hχ_part hτ₁_pos.le
  dsimp [d, M, τ₁, G, c₀, K_lip] at hsum1 hB_part hχ_mul ⊢; linarith

private lemma max_core_finite_sum_bound (S : MaxNPGSeq f g) (hAss : ProxGradAssumptions f g)
    {xBar : X} {η r L γBar : ℝ} {U : Set X} {χ : ℝ → ℝ}
    (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ)
    (hr_pos : 0 < r) (hL : 0 < L) (hγBar : 0 < γBar) (hrU : Metric.closedBall xBar (2 * r) ⊆ U)
    (hlip : LipschitzOnWith L.toNNReal (gradient f) (Metric.closedBall xBar (4 * r)))
    (hq_gt : ∀ k, (compositeObj f g xBar).toReal < (compositeObj f g (S.x (S.maxIdx k))).toReal)
    {N₁ N₂ N₃ : ℕ}
    (hN₂ : ∀ k ≥ N₂, S.x k ∈ Metric.closedBall xBar (2 * r) →
      extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g) (S.x (k + 1))) ≤
        (((γBar + L) * ‖S.x (k + 1) - S.x k‖ : ℝ) : EReal))
    (hN₃ : ∀ k ≥ N₃,
      (compositeObj f g (S.x (S.maxIdx k))).toReal - (compositeObj f g xBar).toReal < η)
    (hball_win : ∀ {i j : ℕ}, N₁ ≤ i → S.x i ∈ Metric.closedBall xBar r →
      i - (2 * S.m + 3) ≤ j → j ≤ i + (2 * S.m + 3) + 1 →
      S.x j ∈ Metric.closedBall xBar (2 * r))
    {m₀ v : ℕ}
    (hm₀ : max (max N₁ (N₂ + (2 * S.m + 3) + 1)) (N₃ + (2 * S.m + 3) + 1) + (2 * S.m + 3) ≤ m₀)
    (hmv : m₀ ≤ v) (hball : ∀ i ∈ Finset.Icc m₀ v, S.x i ∈ Metric.closedBall xBar r) :
    ∑ i ∈ Finset.Icc m₀ v, ‖S.x (i + 1) - S.x i‖ ≤
      maxCoreC1 S L *
        Real.sqrt ((compositeObj f g (S.x (S.maxIdx (m₀ - (2 * S.m + 1))))).toReal -
          (compositeObj f g xBar).toReal) +
      maxCoreC2 S L γBar *
        χ ((compositeObj f g (S.x (S.maxIdx (m₀ - (2 * S.m + 1))))).toReal -
          (compositeObj f g xBar).toReal) := by
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  have hδ := S.hδ.1; have hγ := S.hγMin
  let qBar := (compositeObj f g xBar).toReal
  let M : ℕ → ℝ := fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal - qBar
  let d : ℕ → ℝ := fun i ↦ ‖S.x (i + 1) - S.x i‖
  let G := γBar + L; let c₀ := S.δ * (S.γMin / 2)
  let τ₁ := G / c₀; let K_lip := Real.sqrt (L / (2 * c₀))
  have hc₀_pos : 0 < c₀ := mul_pos hδ (half_pos hγ)
  have hτ₁_pos : 0 < τ₁ := div_pos (by positivity) hc₀_pos
  have hM_anti : Antitone M := fun _ _ hab ↦ sub_le_sub_right (S.q_maxIdx_antitone hab) qBar
  have hM_pos : ∀ k, 0 < M k := fun k ↦ sub_pos.2 (hq_gt k)
  have hwin_all : ∀ j, m₀ - (2 * S.m + 3) ≤ j → j ≤ v + (2 * S.m + 3) + 1 →
      S.x j ∈ Metric.closedBall xBar (2 * r) := fun j hj1 hj2 ↦ by
    let i := min (max j m₀) v
    exact hball_win (by dsimp [i] at hm₀ ⊢; omega)
      (hball i (Finset.mem_Icc.2 ⟨by dsimp [i]; omega, by dsimp [i]; omega⟩))
      (by dsimp [i]; omega) (by dsimp [i]; omega)
  have hM_η_all : ∀ j, m₀ - (2 * S.m + 3) ≤ j → M j < η := fun j hj ↦ hN₃ j (by omega)
  have hsub_max : ∀ j ∈ Finset.Icc (m₀ - S.m) v, S.x (S.maxIdx j) ∈ U ∧
      extInfDist 0 (VariationalAnalysis.innerLimitingSubdiff (compositeObj f g)
          (S.x (S.maxIdx j))) ≤
        (((G * ‖S.x (S.maxIdx j) - S.x (S.maxIdx j - 1)‖ : ℝ) : EReal)) := fun j hj ↦ by
    have hj_mem := Finset.mem_Icc.1 hj; have hlo := S.hmaxIdx_lo j; have hhi := S.hmaxIdx_hi j
    refine ⟨hrU (hwin_all (S.maxIdx j) (by omega) (by omega)), ?_⟩
    have h2 := hN₂ (S.maxIdx j - 1) (by omega) (hwin_all (S.maxIdx j - 1) (by omega) (by omega))
    rwa [show (S.maxIdx j - 1) + 1 = S.maxIdx j by omega] at h2
  have hB₀ := sum_maxIdx_step_le_of_subdiff S hAss hKL (k₀ := m₀ - S.m) (v := v)
    (by omega) (by omega) (by positivity : 0 < G) hq_gt (hM_η_all (m₀ - S.m) (by omega)) hsub_max
  let B₀ := ∑ j ∈ Finset.Icc (m₀ - S.m) (v + S.m + 1), d (S.maxIdx j - 1)
  have hB₀_eq : B₀ = ∑ j ∈ Finset.Icc (m₀ - S.m) (v + S.m + 1),
      ‖S.x (S.maxIdx j) - S.x (S.maxIdx j - 1)‖ :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj1 := (Finset.mem_Icc.1 hj).1; have hlo := S.hmaxIdx_lo j
      dsimp [d]; rw [show (S.maxIdx j - 1) + 1 = S.maxIdx j by omega]
  let A : ℕ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc (m₀ + S.m + 1) (v + S.m + 1), d (S.maxIdx k - 1 - t)
  let E := B₀ + (2 * (S.m : ℝ) + 1) * τ₁ * χ (M (m₀ - S.m))
  have hA0 : A 0 ≤ E := by
    have hsub_sum : A 0 ≤ B₀ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left (by omega)) fun _ _ _ ↦ norm_nonneg _
    have hχ0 := hχ.nonneg ⟨(hM_pos (m₀ - S.m)).le, (hM_η_all (m₀ - S.m) (by omega)).le⟩
    have hnn2 : (0 : ℝ) ≤ 2 * (S.m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.m]
    dsimp [E]; linarith [mul_nonneg (mul_nonneg hnn2 hτ₁_pos.le) hχ0]
  have hA_pow := strong_linear_recurrence_le (Real.sqrt_nonneg _) hA0 fun t htm _ ↦
    max_core_recurrence_step S hAss hKL hr_pos hL hγBar hlip hq_gt (by omega) hmv hwin_all
      hM_η_all hsub_max htm
  have hcover : ∑ i ∈ Finset.Icc m₀ v, d i ≤ ∑ t ∈ Finset.range (S.m + 1), A t := by
    have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.Icc m₀ v) ↦ by
      have hi_mem := Finset.mem_Icc.1 hi; let k := i + S.m + 1
      have hlo : i + 1 ≤ S.maxIdx k := by
        have h := S.hmaxIdx_lo k; rw [Nat.min_eq_right (by dsimp [k]; omega)] at h
        change i + S.m + 1 - S.m ≤ S.maxIdx k at h; omega
      have hhi := S.hmaxIdx_hi k
      have hle := Finset.single_le_sum (f := fun t ↦ d (S.maxIdx k - 1 - t))
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (show S.maxIdx k - 1 - i < S.m + 1 by omega))
      rwa [show S.maxIdx k - 1 - (S.maxIdx k - 1 - i) = i by omega] at hle
    rw [Finset.sum_comm] at hsum
    refine hsum.trans (Finset.sum_le_sum fun t _ ↦ le_of_eq ?_)
    dsimp [A]; rw [show Finset.Icc (m₀ + S.m + 1) (v + S.m + 1) =
        Finset.Icc (m₀ + (S.m + 1)) (v + (S.m + 1)) by
      rw [show m₀ + (S.m + 1) = m₀ + S.m + 1 by omega, show v + (S.m + 1) = v + S.m + 1 by omega],
      sum_Icc_shift _ m₀ v (S.m + 1)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show i + (S.m + 1) = i + S.m + 1 by omega]
  have hK_eq : K_lip = Real.sqrt (L / (S.δ * S.γMin)) := by
    dsimp [K_lip, c₀]; congr 1; field_simp [hδ.ne', hγ.ne']
  have hE_nn : 0 ≤ E := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hA0
  have hsum_A : ∑ t ∈ Finset.range (S.m + 1), A t ≤ maxCorePrefactor S L * E := by
    calc ∑ t ∈ Finset.range (S.m + 1), A t
        ≤ ∑ t ∈ Finset.range (S.m + 1), (1 + K_lip) ^ t * E :=
          Finset.sum_le_sum fun t ht ↦ hA_pow t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
      _ ≤ ∑ _ ∈ Finset.range (S.m + 1), (1 + K_lip) ^ S.m * E :=
          Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg (L / (2 * c₀))])
              (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))) hE_nn
      _ = maxCorePrefactor S L * E := by simp [maxCorePrefactor, hK_eq, mul_assoc]
  have hχ_mono : χ (M (m₀ - S.m)) ≤ χ (M (m₀ - (2 * S.m + 1))) :=
    hχ.monoOn ⟨(hM_pos _).le, (hM_η_all _ (by omega)).le⟩
      ⟨(hM_pos _).le, (hM_η_all _ (by omega)).le⟩ (hM_anti (by omega))
  have hsqrt_split : Real.sqrt (2 * M (m₀ - S.m - S.m - 1) / (S.δ * S.γMin)) =
      Real.sqrt (2 / (S.δ * S.γMin)) * Real.sqrt (M (m₀ - (2 * S.m + 1))) := by
    rw [show m₀ - S.m - S.m - 1 = m₀ - (2 * S.m + 1) by omega,
      show 2 * M (m₀ - (2 * S.m + 1)) / (S.δ * S.γMin) =
        (2 / (S.δ * S.γMin)) * M (m₀ - (2 * S.m + 1)) by ring, Real.sqrt_mul (by positivity)]
  have hτ₁_eq : 2 * G / (S.δ * S.γMin) = τ₁ := by dsimp [τ₁, c₀]; field_simp [hδ.ne', hγ.ne']
  have hE_le : E ≤ (4 * ((S.m : ℝ) + 1) / 3) * Real.sqrt (2 / (S.δ * S.γMin)) *
      Real.sqrt (M (m₀ - (2 * S.m + 1))) +
      ((4 * ((S.m : ℝ) + 1) / 3) * τ₁ + (2 * (S.m : ℝ) + 1) * τ₁) *
        χ (M (m₀ - (2 * S.m + 1))) := by
    rw [← hB₀_eq, hsqrt_split, hτ₁_eq] at hB₀
    have hnn1 : (0 : ℝ) ≤ 4 * ((S.m : ℝ) + 1) / 3 := by linarith [Nat.cast_nonneg (α := ℝ) S.m]
    have hnn2 : (0 : ℝ) ≤ 2 * (S.m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.m]
    have hmul1 := mul_le_mul_of_nonneg_left hχ_mono (mul_nonneg hnn1 hτ₁_pos.le)
    have hmul2 := mul_le_mul_of_nonneg_left hχ_mono (mul_nonneg hnn2 hτ₁_pos.le)
    dsimp [E]; linarith
  calc ∑ i ∈ Finset.Icc m₀ v, d i ≤ maxCorePrefactor S L * E := hcover.trans hsum_A
    _ ≤ maxCorePrefactor S L *
          ((4 * ((S.m : ℝ) + 1) / 3) * Real.sqrt (2 / (S.δ * S.γMin)) *
            Real.sqrt (M (m₀ - (2 * S.m + 1))) +
            ((4 * ((S.m : ℝ) + 1) / 3) * τ₁ + (2 * (S.m : ℝ) + 1) * τ₁) *
              χ (M (m₀ - (2 * S.m + 1)))) :=
          mul_le_mul_of_nonneg_left hE_le (maxCorePrefactor_pos S L).le
    _ = maxCoreC1 S L * Real.sqrt (M (m₀ - (2 * S.m + 1))) +
          maxCoreC2 S L γBar * χ (M (m₀ - (2 * S.m + 1))) := by
        unfold maxCoreC1 maxCoreC2
        rw [show τ₁ = 2 * (γBar + L) / (S.δ * S.γMin) by
          dsimp [τ₁, G, c₀]; field_simp [hδ.ne', hγ.ne']]
        generalize maxCorePrefactor S L = P0; ring

namespace MaxNPGSeq

/-- Finite-length global convergence with an explicit KL tail-distance bound for max-line-search
sequences: in a finite-dimensional real Hilbert space under `ProxGradAssumptions f g` and
`ContinuousOnEffDom f g`, if `S : MaxNPGSeq f g` (with any window size `m : ℕ`) has an
accumulation point `xBar` at which `compositeObj f g` satisfies `HasKLPropertyWith` with
desingularizer `χ`, then `S.x` converges to `xBar`, has summable step lengths, and eventually
satisfies `‖S.x k - xBar‖ ≤ C₁ * √(q(x^{l(k-(2m+1))}) - q(xBar)) +
C₂ * χ(q(x^{l(k-(2m+1))}) - q(xBar))`. -/
theorem finite_length_and_tail_bound_of_KL [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    {η : ℝ} {U : Set X} {χ : ℝ → ℝ} (hKL : HasKLPropertyWith (compositeObj f g) xBar η U χ) :
    ∃ (C₁ C₂ : ℝ) (K₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 2 * S.m + 1 ≤ K₀ ∧
      Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) ∧
      Tendsto S.x atTop (𝓝 xBar) ∧
      (∀ k ≥ K₀, S.x k ∈ U ∧
        0 ≤ (compositeObj f g (S.x (S.maxIdx k))).toReal - (compositeObj f g xBar).toReal ∧
        (compositeObj f g (S.x (S.maxIdx k))).toReal - (compositeObj f g xBar).toReal < η ∧
        ‖S.x k - xBar‖ ≤
          C₁ * Real.sqrt ((compositeObj f g (S.x (S.maxIdx (k - (2 * S.m + 1))))).toReal -
            (compositeObj f g xBar).toReal) +
          C₂ * χ ((compositeObj f g (S.x (S.maxIdx (k - (2 * S.m + 1))))).toReal -
            (compositeObj f g xBar).toReal)) := by
  have hq_lim := (S.isMStationaryPoint_and_tendsto_gamma_mul_norm_sub_zero hAss hCont hφ hlim).2.2
  have hq_ge : ∀ k, (compositeObj f g xBar).toReal ≤
      (compositeObj f g (S.x (S.maxIdx k))).toReal := fun k ↦
    le_of_tendsto hq_lim (eventually_atTop.2 ⟨k, fun _ hkm ↦ S.q_maxIdx_antitone hkm⟩)
  have hU_nhds : U ∈ 𝓝 xBar := (hasKLPropertyWith_iff.1 hKL).2.1
  have hχ : IsKLDesingularizer η χ := (hasKLPropertyWith_iff.1 hKL).2.2.1
  by_cases hdeg : ∃ kBar : ℕ,
      (compositeObj f g (S.x (S.maxIdx kBar))).toReal = (compositeObj f g xBar).toReal
  · rcases hdeg with ⟨kBar, hkBar⟩
    have hx_step := eventually_const_of_q_maxIdx_eq S hq_ge hkBar
    have hx_const : ∀ k ≥ kBar, S.x k = S.x kBar := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simp
      | succ d ih => rw [← Nat.add_assoc, hx_step (kBar + d) (by omega), ih (by omega)]
    have hxBar_eq : S.x kBar = xBar := tendsto_nhds_unique
      (tendsto_const_nhds.congr' ((hφ.tendsto_atTop.eventually (eventually_ge_atTop kBar)).mono
        fun _ hj ↦ (hx_const _ hj).symm)) hlim
    have hx_eq : ∀ k ≥ kBar, S.x k = xBar := fun k hk ↦ (hx_const k hk).trans hxBar_eq
    have hq_eq : ∀ k ≥ kBar,
        (compositeObj f g (S.x (S.maxIdx k))).toReal = (compositeObj f g xBar).toReal :=
      fun k hk ↦ le_antisymm ((S.q_maxIdx_antitone hk).trans_eq hkBar) (hq_ge k)
    have hsum : Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) :=
      summable_of_ne_finset_zero (s := Finset.range kBar) fun k hk ↦ by
        have hge : kBar ≤ k := not_lt.1 (by simpa [Finset.mem_range] using hk)
        rw [hx_eq (k + 1) (by omega), hx_eq k hge, sub_self, norm_zero]
    refine ⟨1, 1, kBar + (2 * S.m + 1), zero_lt_one, zero_lt_one, by omega, hsum,
      tendsto_atTop_of_eventually_const (i₀ := kBar) hx_eq, fun k hk ↦ ?_⟩
    rw [hx_eq k (by omega), hq_eq k (by omega), hq_eq (k - (2 * S.m + 1)) (by omega),
      sub_self, sub_self, norm_zero, Real.sqrt_zero, hχ.map_zero]
    exact ⟨mem_of_mem_nhds hU_nhds, le_rfl, hχ.eta_pos, by norm_num⟩
  · push Not at hdeg
    have hq_gt : ∀ k, (compositeObj f g xBar).toReal <
        (compositeObj f g (S.x (S.maxIdx k))).toReal := fun k ↦
      lt_of_le_of_ne (hq_ge k) (Ne.symm (hdeg k))
    obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1 hU_nhds
    let r := min (r₀ / 4) 1; have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
    have hrU : Metric.closedBall xBar (2 * r) ⊆ U := fun _ hx ↦ hr₀U (Metric.mem_ball.2
      ((Metric.mem_closedBall.1 hx).trans_lt (by have := min_le_left (r₀ / 4) 1; linarith)))
    have h4r : 2 * (2 * r) = 4 * r := by ring
    obtain ⟨L, hL, hlip⟩ :=
      lipschitzOnWith_gradient_closedBall hAss.locallyLipschitz_grad xBar (4 * r)
    obtain ⟨γBar, hγBar_pos, hγBar⟩ :=
      S.exists_gamma_bound_on_ball hAss xBar (by positivity : 0 < 4 * r)
    let W := 2 * S.m + 3; let ε₀ := r / ((W + 2 : ℕ) : ℝ)
    have hε₀ : 0 < ε₀ := div_pos hr_pos (by positivity)
    obtain ⟨N₁, _, hN₁⟩ := S.exists_window_step_le_of_mem_ball hAss hCont hq_lim xBar r W hε₀
    obtain ⟨N₂, hN₂⟩ := S.extInfDist_subdiff_le hAss hCont xBar (ρ := 2 * r) (Lρ := L)
      (γBar := γBar) (by positivity) hL
      (by rw [h4r]; exact hlip.mono Set.inter_subset_left)
      (fun k hk ↦ by rw [h4r] at hk; exact hγBar k hk.1)
    let qBar := (compositeObj f g xBar).toReal
    let M : ℕ → ℝ := fun k ↦ (compositeObj f g (S.x (S.maxIdx k))).toReal - qBar
    let d : ℕ → ℝ := fun i ↦ ‖S.x (i + 1) - S.x i‖
    have hM_pos : ∀ k, 0 < M k := fun k ↦ sub_pos.2 (hq_gt k)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.1
      (((hq_lim.sub (tendsto_const_nhds (x := qBar))).congr fun _ ↦ rfl).eventually
        (by rw [sub_self]; exact Iio_mem_nhds hχ.eta_pos))
    let N₀ := max (max N₁ (N₂ + W + 1)) (N₃ + W + 1) + W
    have hball_win : ∀ {i j : ℕ}, N₁ ≤ i → S.x i ∈ Metric.closedBall xBar r →
        i - W ≤ j → j ≤ i + W + 1 → S.x j ∈ Metric.closedBall xBar (2 * r) :=
      fun {i j} hi hxi _ _ ↦ by
        have hw_prod : ((W + 1 : ℕ) : ℝ) * ε₀ ≤ r := by
          dsimp [ε₀]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have hle : ((W + 1 : ℕ) : ℝ) ≤ ((W + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ (W + 1)
          nlinarith
        have hdiff : ‖S.x j - S.x i‖ ≤ r := by
          by_cases hle : i ≤ j
          · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
            have hpath := norm_sub_le_sum_range (fun u ↦ S.x (i + u)) t
            dsimp only [Nat.add_zero] at hpath
            have hsum : ∑ u ∈ Finset.range t, ‖S.x (i + (u + 1)) - S.x (i + u)‖ ≤ (t : ℝ) * ε₀ :=
              calc ∑ u ∈ Finset.range t, ‖S.x (i + (u + 1)) - S.x (i + u)‖
                  ≤ ∑ _ ∈ Finset.range t, ε₀ := Finset.sum_le_sum fun u hu ↦ by
                    rw [← Nat.add_assoc]; exact (hN₁ i hi hxi (i + u) (by omega)
                      (by have := Finset.mem_range.1 hu; omega)).1
                _ = (t : ℝ) * ε₀ := by simp
            have ht_le : (t : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show t ≤ W + 1 by omega)
            nlinarith [mul_le_mul_of_nonneg_right ht_le hε₀.le]
          · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hle)
            have hpath := norm_sub_le_sum_range (fun u ↦ S.x (j + u)) t
            dsimp only [Nat.add_zero] at hpath
            have hsum : ∑ u ∈ Finset.range t, ‖S.x (j + (u + 1)) - S.x (j + u)‖ ≤ (t : ℝ) * ε₀ :=
              calc ∑ u ∈ Finset.range t, ‖S.x (j + (u + 1)) - S.x (j + u)‖
                  ≤ ∑ _ ∈ Finset.range t, ε₀ := Finset.sum_le_sum fun u hu ↦ by
                    rw [← Nat.add_assoc]; exact (hN₁ (j + t) hi hxi (j + u) (by omega)
                      (by have := Finset.mem_range.1 hu; omega)).1
                _ = (t : ℝ) * ε₀ := by simp
            have ht_le : (t : ℝ) ≤ ((W + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show t ≤ W + 1 by omega)
            rw [norm_sub_rev]
            nlinarith [mul_le_mul_of_nonneg_right ht_le hε₀.le]
        rw [mem_closedBall_iff_norm_sub_le] at hxi ⊢
        linarith [norm_sub_le_norm_sub_add_norm_sub (S.x j) (S.x i) xBar]
    obtain ⟨j₀, hk₀_ge, hk₀_η, hk₀_rad⟩ := S.exists_small_radius_index hAss hCont hφ hlim hKL
      (maxCoreC1_pos S L) (maxCoreC2_pos S hL hγBar_pos) hr_pos (2 * S.m + 1) N₀
    let k₀ := φ j₀
    let B_tot := maxCoreC1 S L * Real.sqrt (M (k₀ - (2 * S.m + 1))) +
      maxCoreC2 S L γBar * χ (M (k₀ - (2 * S.m + 1)))
    have hB_tot_nn : 0 ≤ B_tot := by
      have hχ0 := hχ.nonneg ⟨(hM_pos _).le, hk₀_η.le⟩
      have hC₁ := maxCoreC1_pos S L; have hC₂ := maxCoreC2_pos S hL hγBar_pos
      dsimp [B_tot]; positivity
    have hjoint : ∀ n : ℕ,
        (∀ t ≤ n, S.x (k₀ + t) ∈ Metric.closedBall xBar r) ∧
        ∑ t ∈ Finset.range (n + 1), d (k₀ + t) ≤ B_tot := fun n ↦ by
      induction n with
      | zero =>
        have hball0 : ∀ t ≤ 0, S.x (k₀ + t) ∈ Metric.closedBall xBar r := fun t ht ↦ by
          obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
          rw [Nat.add_zero, mem_closedBall_iff_norm_sub_le]
          dsimp [B_tot, M, k₀] at hB_tot_nn hk₀_rad ⊢; linarith
        refine ⟨hball0, ?_⟩
        rw [show ∑ t ∈ Finset.range 1, d (k₀ + t) = ∑ i ∈ Finset.Icc k₀ k₀, d i by simp [d]]
        exact max_core_finite_sum_bound S hAss hKL hr_pos hL hγBar_pos hrU hlip hq_gt
          hN₂ hN₃ hball_win (m₀ := k₀) (v := k₀) (by dsimp [k₀, N₀, W] at hk₀_ge ⊢; omega) le_rfl
          (fun i hi ↦ by
            have hik : i = k₀ := by have := Finset.mem_Icc.1 hi; omega
            rw [hik]; simpa using hball0 0 le_rfl)
      | succ n ih =>
        have hnext : S.x (k₀ + (n + 1)) ∈ Metric.closedBall xBar r := by
          rw [mem_closedBall_iff_norm_sub_le]
          have hpath := norm_sub_le_sum_range (fun t ↦ S.x (k₀ + t)) (n + 1)
          dsimp only [Nat.add_zero] at hpath
          have htri := norm_add_le (S.x (k₀ + (n + 1)) - S.x k₀) (S.x k₀ - xBar)
          rw [sub_add_sub_cancel] at htri
          rw [show ∑ t ∈ Finset.range (n + 1), ‖S.x (k₀ + (t + 1)) - S.x (k₀ + t)‖ =
              ∑ t ∈ Finset.range (n + 1), d (k₀ + t) from
            Finset.sum_congr rfl fun t _ ↦ by dsimp [d]; rw [Nat.add_assoc]] at hpath
          dsimp [B_tot, M, k₀] at hk₀_rad ⊢; linarith [ih.2]
        have hball_succ : ∀ t ≤ n + 1, S.x (k₀ + t) ∈ Metric.closedBall xBar r := fun t ht ↦
          (Nat.of_le_succ ht).elim (ih.1 t) (fun h ↦ h ▸ hnext)
        rw [sum_range_eq_sum_Icc d k₀ (n + 1)]
        exact ⟨hball_succ, max_core_finite_sum_bound S hAss hKL hr_pos hL hγBar_pos hrU hlip hq_gt
          hN₂ hN₃ hball_win (m₀ := k₀) (v := k₀ + (n + 1))
          (by dsimp [k₀, N₀, W] at hk₀_ge ⊢; omega) (by omega)
          (fun i hi ↦ by
            obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.1 hi).1
            have hi2 := (Finset.mem_Icc.1 hi).2; exact hball_succ t (by omega))⟩
    have hball_all : ∀ k ≥ k₀, S.x k ∈ Metric.closedBall xBar r := fun k hk ↦ by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk; exact (hjoint t).1 t le_rfl
    have hsum : Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) := by
      refine (summable_nat_add_iff k₀).1
        (summable_of_sum_range_le (c := B_tot) (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
      cases n with
      | zero => simpa using hB_tot_nn
      | succ m =>
        exact (Finset.sum_congr rfl fun t _ ↦ by dsimp [d]; rw [Nat.add_comm t k₀]).le.trans
          (hjoint m).2
    obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_summable_dist (f := S.x) (hsum.congr fun k ↦ by rw [dist_comm, dist_eq_norm]))
    have hlim_full : Tendsto S.x atTop (𝓝 xBar) :=
      (tendsto_nhds_unique (hxStar.comp hφ.tendsto_atTop) hlim) ▸ hxStar
    refine ⟨maxCoreC1 S L, maxCoreC2 S L γBar, k₀, maxCoreC1_pos S L,
      maxCoreC2_pos S hL hγBar_pos, by dsimp [k₀]; omega, hsum, hlim_full, fun k hk ↦
      ⟨hrU (Metric.closedBall_subset_closedBall (show r ≤ 2 * r by linarith) (hball_all k hk)),
        (hM_pos k).le, hN₃ k (by dsimp [k₀, N₀] at hk₀_ge hk; omega), ?_⟩⟩
    have htail_n : ∀ n : ℕ, ‖S.x (k + (n + 1)) - S.x k‖ ≤
        maxCoreC1 S L * Real.sqrt (M (k - (2 * S.m + 1))) +
          maxCoreC2 S L γBar * χ (M (k - (2 * S.m + 1))) := fun n ↦ by
      have hpath := norm_sub_le_sum_range (fun t ↦ S.x (k + t)) (n + 1)
      dsimp only [Nat.add_zero] at hpath
      rw [show ∑ t ∈ Finset.range (n + 1), ‖S.x (k + (t + 1)) - S.x (k + t)‖ =
          ∑ t ∈ Finset.range (n + 1), d (k + t) from
        Finset.sum_congr rfl fun t _ ↦ by dsimp [d]; rw [Nat.add_assoc],
        sum_range_eq_sum_Icc d k n] at hpath
      exact hpath.trans (max_core_finite_sum_bound S hAss hKL hr_pos hL hγBar_pos hrU hlip hq_gt
        hN₂ hN₃ hball_win (m₀ := k) (v := k + n)
        (by dsimp [k₀, N₀, W] at hk₀_ge hk ⊢; omega) (by omega)
        fun i hi ↦ hball_all i (by have := Finset.mem_Icc.1 hi; omega))
    have hshift : Tendsto (fun n ↦ ‖S.x (k + (n + 1)) - S.x k‖) atTop (𝓝 ‖xBar - S.x k‖) :=
      ((hlim_full.comp ((tendsto_add_atTop_nat 1).comp
        (tendsto_atTop_mono (fun n ↦ Nat.le_add_left n k) tendsto_id))).sub
        tendsto_const_nhds).norm
    rw [norm_sub_rev]; exact le_of_tendsto hshift (Eventually.of_forall htail_n)

/-- Global convergence and finite length for max-line-search sequences under the KL property: in a
finite-dimensional real Hilbert space under `ProxGradAssumptions f g` and
`ContinuousOnEffDom f g`, if `S : MaxNPGSeq f g` (with any window size `m : ℕ`) has an
accumulation point `xBar` at which `compositeObj f g` satisfies `HasKLPropertyAt`, then the entire
sequence `S.x` converges to `xBar` and has finite length
`Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖)`. -/
theorem tendsto_of_hasKLPropertyAt [FiniteDimensional ℝ X] (S : MaxNPGSeq f g)
    (hAss : ProxGradAssumptions f g) (hCont : ContinuousOnEffDom f g)
    {xBar : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (S.x ∘ φ) atTop (𝓝 xBar))
    (hKL : HasKLPropertyAt (compositeObj f g) xBar) :
    Tendsto S.x atTop (𝓝 xBar) ∧ Summable (fun k ↦ ‖S.x (k + 1) - S.x k‖) := by
  obtain ⟨_, _, _, hKLWith⟩ := hasKLPropertyAt_iff.1 hKL
  obtain ⟨_, _, _, _, _, _, hsum, hlim_full, _⟩ :=
    S.finite_length_and_tail_bound_of_KL hAss hCont hφ hlim hKLWith
  exact ⟨hlim_full, hsum⟩

end MaxNPGSeq

end Helpers49

end Papers.arxiv_2411_19256
