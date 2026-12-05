module

public import Papers.arxiv_2409_10817.BonyParaproduct

import PaperLib.Analysis.ParadifferentialPropagation.SpectralPairing
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bony Decomposition, Asymmetric Partial-Sum Bridge, and Dyadic Sequence Representation

This module proves Bony's decomposition $u v = u \prec v + v \prec u + u \odot v$, the
asymmetric partial-sum identity $u v = \sum_j u \Delta_j v$ used for Theorem 1.1 (`eq:D(f,g)`),
smoothness monotonicity of `MemLPBesov`, and the identification of `bonyParaproduct` with
dyadic block sequences $\mathbb{B}^\beta$ (`arXiv:2409.10817v1`, Section 2 & Remark 2.4):

* `memLPBesov_mono_smoothness`: embedding $B^s_{p, q} \hookrightarrow B^{s'}_{p, q}$ for
  $s' \le s$.
* `exists_lp_tendsto_sum_lpBlock_of_pos`: strong $L^p$ convergence of $\sum_{n < N} \Delta_{n-1} u$
  when $u \in B^\alpha_{p, q}$ with $\alpha > 0$.
* `bonyDecomp_eq_of_pos`: Bony decomposition $u \cdot v = u \prec v + v \prec u + u \odot v$.
* `tendsto_sum_distrMul_of_pos_add`: $\sum_{j < N} u \Delta_{j-1} v \to u v$ in $\mathcal{S}'$
  when $s_1 > 0$ and $s_1 + s_2 > 0$.
* `bonyParaproduct_toDistr_eq_dyadicSum`: identification of `bonyParaproduct` with `dyadicSumLp`
  on smooth block sequences.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section BonyDecompAndBridge

variable {d : ℕ}

private theorem opNorm_mul_le_one :
    ‖(ContinuousLinearMap.mul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
      simp

private theorem coeFn_lp_sum (s : Finset ℕ)
    (g : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    ((∑ j ∈ s, g j : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) =ᵐ[
      volume] fun x ↦ ∑ j ∈ s, (g j : CoordinateSpace d → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ ∞ volume] with x hx
    exact hx.trans (by simp)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (g j) (∑ i ∈ s, g i), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih, Finset.sum_insert hj]

/-- Smoothness monotonicity of Besov spaces: $B^s_{p, q} \hookrightarrow B^{s'}_{p, q}$ for
$s' \le s$. -/
theorem memLPBesov_mono_smoothness {χ ϱ : CoordinateSpace d → ℝ} {s' s : ℝ} (hs : s' ≤ s)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ s p q u) :
    MemLPBesov χ ϱ s' p q u ∧
      lpBesovNorm χ ϱ s' p q u ≤ (2 : ℝ) ^ (s - s') * lpBesovNorm χ ϱ s p q u := by
  obtain ⟨f, hf, _⟩ := memLPBesov_iff.1 hu
  let bf : lp (fun _ : ℕ ↦ ℝ) q :=
    ⟨fun n ↦ (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * s) * ‖f n‖,
      (memLPBesov_iff.1 hu).choose_spec.2.mono fun n ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have heq : f n = (memLPBesov_iff.1 hu).choose n :=
          LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
            rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
              Lp.toTemperedDistributionCLM_apply, ← hf n,
              ← (memLPBesov_iff.1 hu).choose_spec.1 n]
        rw [heq]⟩
  have hmem : MemLPBesov χ ϱ s' p q u ∧
      lpBesovNorm χ ϱ s' p q u ≤ ‖((2 : ℝ) ^ (s - s')) • bf‖ := by
    refine memLPBesov_and_norm_le_of_lp f hf (((2 : ℝ) ^ (s - s')) • bf) fun n ↦ ?_
    change (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * s') * ‖f n‖ ≤
      (2 : ℝ) ^ (s - s') * ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * s) * ‖f n‖)
    have hr : (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * s') ≤
        (2 : ℝ) ^ (s - s') * (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * s) := by
      rw [← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have h1 : (-1 : ℝ) ≤ ((n : ℤ) - 1 : ℝ) := by
        have h : (-1 : ℤ) ≤ (n : ℤ) - 1 := by omega
        exact_mod_cast h
      nlinarith [sub_nonneg.2 hs]
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans_eq (by ring)
  refine ⟨hmem.1, hmem.2.trans ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  let bf₀ : lp (fun _ : ℕ ↦ Lp ℂ p (volume : Measure (CoordinateSpace d))) q :=
    ⟨fun n ↦ (((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * s) : ℝ) : ℂ) • f n, by
      refine (memLPBesov_iff.1 hu).choose_spec.2.mono fun n ↦ le_of_eq ?_
      have heq : f n = (memLPBesov_iff.1 hu).choose n :=
        LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
          rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
            Lp.toTemperedDistributionCLM_apply, ← hf n,
            ← (memLPBesov_iff.1 hu).choose_spec.1 n]
      rw [heq, norm_smul, Complex.norm_of_nonneg (by positivity)]⟩
  rw [lpBesovNorm_eq_of_witness bf₀ fun n ↦ by
    rw [Lp.toTemperedDistribution_smul, hf n]]
  exact lp.norm_mono hq0 fun n ↦ by
    change ‖bf n‖ ≤ ‖(((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * s) : ℝ) : ℂ) • f n‖
    rw [norm_smul, Complex.norm_of_nonneg (by positivity)]
    dsimp only [bf]
    rw [Real.norm_of_nonneg (by positivity)]

/-- Strong $L^p$ convergence of the Littlewood–Paley series $\sum_{n < N} \Delta_{n - 1} u$ when
$u \in B^\alpha_{p, q}$ with $\alpha > 0$. -/
theorem exists_lp_tendsto_sum_lpBlock_of_pos {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α : ℝ} (hα : 0 < α) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {u : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ α p q u) {f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d))}
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n) :
    ∃ uL : Lp ℂ p (volume : Measure (CoordinateSpace d)),
      (uL : 𝓢'(CoordinateSpace d, ℂ)) = u ∧
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 uL) := by
  have hrα : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  have hsum : Summable (fun n : ℕ ↦ ‖f n‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) hrα).mul_left
      ((2 : ℝ) ^ α * lpBesovNorm χ ϱ α p q u)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    have hn := rpow_mul_norm_lpBlock_le hu hf n
    have hexp : (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * α)) = (2 : ℝ) ^ α * ((2 : ℝ) ^ (-α)) ^ n := by
      rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
    calc ‖f n‖ = (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * α)) *
            ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * α) * ‖f n‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
      _ ≤ (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * α)) * lpBesovNorm χ ϱ α p q u :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = (2 : ℝ) ^ α * lpBesovNorm χ ϱ α p q u * ((2 : ℝ) ^ (-α)) ^ n := by rw [hexp]; ring
  let uL : Lp ℂ p (volume : Measure (CoordinateSpace d)) := ∑' n : ℕ, f n
  have hlim_lp : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop (𝓝 uL) :=
    hsum.of_norm.hasSum.tendsto_sum_nat
  have hlim_d : Tendsto (fun N : ℕ ↦ ((∑ n ∈ Finset.range N, f n :
      Lp ℂ p (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (uL : 𝓢'(CoordinateSpace d, ℂ))) :=
    ((Lp.toTemperedDistributionCLM ℂ volume p).continuous.tendsto uL).comp hlim_lp
  have hlim_u : Tendsto (fun N : ℕ ↦ ((∑ n ∈ Finset.range N, f n :
      Lp ℂ p (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 u) :=
    (tendsto_sum_lpBlock hLP u).congr fun N ↦ by
      rw [Lp.toTemperedDistribution_sum]
      exact Finset.sum_congr rfl fun n _ ↦ hf n
  exact ⟨uL, tendsto_nhds_unique hlim_d hlim_u, hlim_lp⟩

private theorem bonySquare_eq {χ ϱ : CoordinateSpace d → ℝ}
    {p₁ p₂ p : ℝ≥0∞} [p₁.HolderTriple p₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    {u v : 𝓢'(CoordinateSpace d, ℂ)}
    {f : ℕ → Lp ℂ p₁ (volume : Measure (CoordinateSpace d))}
    {g : ℕ → Lp ℂ p₂ (volume : Measure (CoordinateSpace d))}
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n)
    (hg : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) v = g n) (N : ℕ) :
    (((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p
        (∑ m ∈ Finset.range N, f m) (∑ n ∈ Finset.range N, g n) :
      Lp ℂ p (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) =
    ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ u v n +
      ∑ m ∈ Finset.range N, bonyParaproductTerm χ ϱ v u m +
      (∑ n ∈ Finset.range N, bonyResonantTerm χ ϱ u v n -
        if N = 0 then 0
        else distrMul (lpBlock χ ϱ (((N - 1 : ℕ) : ℤ) - 1) u)
          (lpBlock χ ϱ ((N : ℤ) - 1) v)) := by
  have : p₂.HolderTriple p₁ p :=
    ⟨by rw [add_comm, ‹p₁.HolderTriple p₂ p›.inv_add_inv_eq_inv]⟩
  let pair : ℕ → ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)) :=
    fun m n ↦ (ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p (f m) (g n)
  have h1 : (((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p
        (∑ m ∈ Finset.range N, f m) (∑ n ∈ Finset.range N, g n) :
          Lp ℂ p (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, (pair m n : 𝓢'(CoordinateSpace d, ℂ)) := by
    rw [map_sum ((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p)]
    simp_rw [_root_.sum_apply, map_sum, Lp.toTemperedDistribution_sum]
    rfl
  have hp1 : ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ u v n =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n - 1), (pair m n : 𝓢'(CoordinateSpace d, ℂ)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [bonyParaproductTerm_def]
    split_ifs with hn
    · have h0 : n - 1 = 0 := by omega
      rw [h0, Finset.range_zero, Finset.sum_empty]
    · rw [distrMul_eq_holderL (p₁ := p₁) (p₂ := p₂) (p := p)
        (by rw [Lp.toTemperedDistribution_sum]; exact Finset.sum_congr rfl fun m _ ↦ (hf m).symm)
        (hg n).symm, map_sum, _root_.sum_apply, Lp.toTemperedDistribution_sum]
  have hp2 : ∑ m ∈ Finset.range N, bonyParaproductTerm χ ϱ v u m =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range (m - 1), (pair m n : 𝓢'(CoordinateSpace d, ℂ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [bonyParaproductTerm_def]
    split_ifs with hm
    · have h0 : m - 1 = 0 := by omega
      rw [h0, Finset.range_zero, Finset.sum_empty]
    · rw [distrMul_eq_holderL (p₁ := p₂) (p₂ := p₁) (p := p)
        (by rw [Lp.toTemperedDistribution_sum]; exact Finset.sum_congr rfl fun n _ ↦ (hg n).symm)
        (hf m).symm, map_sum, _root_.sum_apply, Lp.toTemperedDistribution_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← distrMul_eq_holderL (p := p) (hg n).symm (hf m).symm, distrMul_comm,
        distrMul_eq_holderL (p := p) (hf m).symm (hg n).symm]
  have hres_diff : ∑ n ∈ Finset.range N, bonyResonantTerm χ ϱ u v n -
      (if N = 0 then (0 : 𝓢'(CoordinateSpace d, ℂ))
       else distrMul (lpBlock χ ϱ (((N - 1 : ℕ) : ℤ) - 1) u)
         (lpBlock χ ϱ ((N : ℤ) - 1) v)) =
      ∑ n ∈ Finset.range N, ∑ m ∈ (Finset.Ico (n - 1) (n + 2)).filter (· < N),
        (pair n m : 𝓢'(CoordinateSpace d, ℂ)) := by
    have hsplit : ∑ n ∈ Finset.range N, bonyResonantTerm χ ϱ u v n =
        ∑ n ∈ Finset.range N, ∑ m ∈ (Finset.Ico (n - 1) (n + 2)).filter (· < N),
          (pair n m : 𝓢'(CoordinateSpace d, ℂ)) +
        ∑ n ∈ Finset.range N, ∑ m ∈ (Finset.Ico (n - 1) (n + 2)).filter (fun m ↦ ¬m < N),
          (pair n m : 𝓢'(CoordinateSpace d, ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hterm : bonyResonantTerm χ ϱ u v n =
          ∑ m ∈ Finset.Ico (n - 1) (n + 2), (pair n m : 𝓢'(CoordinateSpace d, ℂ)) := by
        rw [bonyResonantTerm_def]
        exact Finset.sum_congr rfl fun m _ ↦ distrMul_eq_holderL (p := p) (hf n).symm (hg m).symm
      rw [hterm, ← Finset.sum_filter_add_sum_filter_not (Finset.Ico (n - 1) (n + 2)) (· < N)]
    have htail : ∑ n ∈ Finset.range N,
        ∑ m ∈ (Finset.Ico (n - 1) (n + 2)).filter (fun m ↦ ¬m < N),
          (pair n m : 𝓢'(CoordinateSpace d, ℂ)) =
        if N = 0 then (0 : 𝓢'(CoordinateSpace d, ℂ))
        else distrMul (lpBlock χ ϱ (((N - 1 : ℕ) : ℤ) - 1) u)
          (lpBlock χ ϱ ((N : ℤ) - 1) v) := by
      cases N with
      | zero => simp
      | succ K =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ by
            have := Finset.mem_range.1 hn
            have := Finset.mem_Ico.1 (Finset.mem_filter.1 hm).1
            have := (Finset.mem_filter.1 hm).2
            omega), zero_add]
        have hflt : (Finset.Ico (K - 1) (K + 2)).filter (fun m ↦ ¬m < K + 1) = {K + 1} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hflt, Finset.sum_singleton,
          ← distrMul_eq_holderL (p := p) (hf K).symm (hg (K + 1)).symm]
    rw [hsplit, htail, add_sub_cancel_right]
  have h1_swap : ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n - 1),
      (pair m n : 𝓢'(CoordinateSpace d, ℂ)) =
      ∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (fun n ↦ m + 2 ≤ n),
        (pair m n : 𝓢'(CoordinateSpace d, ℂ)) := by
    calc ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n - 1), (pair m n : 𝓢'(CoordinateSpace d, ℂ))
        = ∑ n ∈ Finset.range N, ∑ m ∈ (Finset.range N).filter (fun m ↦ m + 2 ≤ n),
            (pair m n : 𝓢'(CoordinateSpace d, ℂ)) := by
          refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          have := Finset.mem_range.1 hn
          ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
      _ = _ := by
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
  have h2_rew : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range (m - 1),
      (pair m n : 𝓢'(CoordinateSpace d, ℂ)) =
      ∑ m ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (fun n ↦ n + 2 ≤ m),
        (pair m n : 𝓢'(CoordinateSpace d, ℂ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    have := Finset.mem_range.1 hm
    ext n; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [h1, hp1, hp2, hres_diff, h1_swap, h2_rew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hd1 : Disjoint ((Finset.range N).filter (fun n ↦ m + 2 ≤ n))
      ((Finset.range N).filter (fun n ↦ n + 2 ≤ m)) := by
    rw [Finset.disjoint_filter]; intro n _ h1 h2; omega
  have hd2 : Disjoint (((Finset.range N).filter (fun n ↦ m + 2 ≤ n)) ∪
        ((Finset.range N).filter (fun n ↦ n + 2 ≤ m)))
      ((Finset.Ico (m - 1) (m + 2)).filter (· < N)) := by
    rw [Finset.disjoint_left]; intro n hn1 hn2
    have h2 := Finset.mem_Ico.1 (Finset.mem_filter.1 hn2).1
    rcases Finset.mem_union.1 hn1 with h | h <;> · have := (Finset.mem_filter.1 h).2; omega
  rw [← Finset.sum_union hd1, ← Finset.sum_union hd2]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]; omega

private theorem bonyCorner_tendsto_zero {χ ϱ : CoordinateSpace d → ℝ}
    {α β : ℝ} (hαβ : 0 < α + β) {p₁ p₂ p q₁ q₂ : ℝ≥0∞}
    [p₁.HolderTriple p₂ p] [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] {u v : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ α p₁ q₁ u) (hv : MemLPBesov χ ϱ β p₂ q₂ v)
    {f : ℕ → Lp ℂ p₁ (volume : Measure (CoordinateSpace d))}
    {g : ℕ → Lp ℂ p₂ (volume : Measure (CoordinateSpace d))}
    (hf : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) u = f n)
    (hg : ∀ n : ℕ, lpBlock χ ϱ ((n : ℤ) - 1) v = g n) :
    Tendsto (fun N : ℕ ↦
        if N = 0 then (0 : 𝓢'(CoordinateSpace d, ℂ))
        else distrMul (lpBlock χ ϱ (((N - 1 : ℕ) : ℤ) - 1) u)
          (lpBlock χ ϱ ((N : ℤ) - 1) v))
      atTop (𝓝 0) := by
  let pair : ℕ → ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)) :=
    fun m n ↦ (ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p (f m) (g n)
  have hnorm_zero : Tendsto (fun N : ℕ ↦
      if N = 0 then (0 : Lp ℂ p (volume : Measure (CoordinateSpace d)))
      else pair (N - 1) N) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    let C₁ : ℝ := 2 ^ (α + β + α) * lpBesovNorm χ ϱ α p₁ q₁ u * lpBesovNorm χ ϱ β p₂ q₂ v
    have hgeom : Tendsto (fun N : ℕ ↦ C₁ * ((2 : ℝ) ^ (-(α + β))) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hαβ))).const_mul C₁
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hgeom
    split_ifs with hN
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (lpBesovNorm_nonneg χ ϱ α p₁ q₁ u))
        (lpBesovNorm_nonneg χ ϱ β p₂ q₂ v)) (by positivity)
    · dsimp only [pair]
      rw [ContinuousLinearMap.holderL_apply_apply]
      have hbd := ((ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := p)
        (f (N - 1)) (g N)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right opNorm_mul_le_one (norm_nonneg _)) (norm_nonneg _))
      rw [one_mul] at hbd
      have hfn : ‖f (N - 1)‖ ≤ (2 : ℝ) ^ (-((((N - 1 : ℕ) : ℤ) - 1 : ℝ) * α)) *
          lpBesovNorm χ ϱ α p₁ q₁ u := by
        calc ‖f (N - 1)‖ = (2 : ℝ) ^ (-((((N - 1 : ℕ) : ℤ) - 1 : ℝ) * α)) *
                ((2 : ℝ) ^ ((((N - 1 : ℕ) : ℤ) - 1 : ℝ) * α) * ‖f (N - 1)‖) := by
              rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_norm_lpBlock_le hu hf (N - 1))
              (by positivity)
      have hgn : ‖g N‖ ≤ (2 : ℝ) ^ (-(((N : ℤ) - 1 : ℝ) * β)) *
          lpBesovNorm χ ϱ β p₂ q₂ v := by
        calc ‖g N‖ = (2 : ℝ) ^ (-(((N : ℤ) - 1 : ℝ) * β)) *
                ((2 : ℝ) ^ (((N : ℤ) - 1 : ℝ) * β) * ‖g N‖) := by
              rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mul_norm_lpBlock_le hv hg N)
              (by positivity)
      refine hbd.trans ((mul_le_mul hfn hgn (norm_nonneg _)
        (mul_nonneg (by positivity) (lpBesovNorm_nonneg _ _ _ _ _ u))).trans_eq ?_)
      rw [← Real.rpow_mul_natCast zero_le_two]
      have hexp : (2 : ℝ) ^ (-((((N - 1 : ℕ) : ℤ) - 1 : ℝ) * α)) *
            (2 : ℝ) ^ (-(((N : ℤ) - 1 : ℝ) * β)) =
          (2 : ℝ) ^ (α + β + α) * (2 : ℝ) ^ (-(α + β) * (N : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          exact_mod_cast (by omega : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1)
        push_cast
        rw [hcast]
        ring
      calc (2 : ℝ) ^ (-((((N - 1 : ℕ) : ℤ) - 1 : ℝ) * α)) * lpBesovNorm χ ϱ α p₁ q₁ u *
            ((2 : ℝ) ^ (-(((N : ℤ) - 1 : ℝ) * β)) * lpBesovNorm χ ϱ β p₂ q₂ v)
          = ((2 : ℝ) ^ (-((((N - 1 : ℕ) : ℤ) - 1 : ℝ) * α)) *
              (2 : ℝ) ^ (-(((N : ℤ) - 1 : ℝ) * β))) *
              (lpBesovNorm χ ϱ α p₁ q₁ u * lpBesovNorm χ ϱ β p₂ q₂ v) := by ring
        _ = C₁ * (2 : ℝ) ^ (-(α + β) * (N : ℝ)) := by rw [hexp]; dsimp only [C₁]; ring
  have hlim_zero : Tendsto (fun N : ℕ ↦
      ((if N = 0 then (0 : Lp ℂ p (volume : Measure (CoordinateSpace d)))
        else pair (N - 1) N : Lp ℂ p (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 0) := by
    have h0 : ((Lp.toTemperedDistributionCLM ℂ volume p) 0) = (0 : 𝓢'(CoordinateSpace d, ℂ)) :=
      map_zero _
    simpa only [h0, Function.comp_def, Lp.toTemperedDistributionCLM_apply] using
      ((Lp.toTemperedDistributionCLM ℂ volume p).continuous.tendsto 0).comp hnorm_zero
  refine hlim_zero.congr fun N ↦ ?_
  split_ifs with hN
  · rw [Lp.toTemperedDistribution_zero]
  · exact (distrMul_eq_holderL (p := p) (hf (N - 1)).symm (hg N).symm).symm

/-- **Bony's decomposition** $u \cdot v = u \prec v + v \prec u + u \odot v$ for
$u \in B^\alpha_{p_1, q_1}$ and $v \in B^\beta_{p_2, q_2}$ with $\alpha, \beta > 0$. -/
theorem bonyDecomp_eq_of_pos {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p₁ p₂ p q₁ q₂ : ℝ≥0∞} [p₁.HolderTriple p₂ p]
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ p)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    {u v : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ α p₁ q₁ u) (hv : MemLPBesov χ ϱ β p₂ q₂ v) :
    distrMul u v = bonyMul χ ϱ u v := by
  obtain ⟨f, hf, _⟩ := memLPBesov_iff.1 hu
  obtain ⟨g, hg, _⟩ := memLPBesov_iff.1 hv
  obtain ⟨uL, huL_eq, hSu_lim⟩ := exists_lp_tendsto_sum_lpBlock_of_pos hLP hα hu hf
  obtain ⟨vL, hvL_eq, hSv_lim⟩ := exists_lp_tendsto_sum_lpBlock_of_pos hLP hβ hv hg
  have hmul_cont : Tendsto (fun N : ℕ ↦
      ((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p
        (∑ m ∈ Finset.range N, f m) (∑ n ∈ Finset.range N, g n) :
          Lp ℂ p (volume : Measure (CoordinateSpace d))))
      atTop (𝓝 ((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p uL vL)) := by
    let B : Lp ℂ p₁ (volume : Measure (CoordinateSpace d)) →L[ℂ]
        Lp ℂ p₂ (volume : Measure (CoordinateSpace d)) →L[ℂ]
        Lp ℂ p (volume : Measure (CoordinateSpace d)) :=
      (ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsu0 : Tendsto (fun N ↦ ‖∑ m ∈ Finset.range N, f m - uL‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hSu_lim
    have hsv0 : Tendsto (fun N ↦ ‖∑ n ∈ Finset.range N, g n - vL‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hSv_lim
    have hlim_rhs : Tendsto (fun N ↦ ‖B‖ * ‖∑ m ∈ Finset.range N, f m - uL‖ *
          ‖∑ n ∈ Finset.range N, g n‖ + ‖B‖ * ‖uL‖ * ‖∑ n ∈ Finset.range N, g n - vL‖)
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul hsu0).mul hSv_lim.norm).add
        (tendsto_const_nhds.mul hsv0)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim_rhs
    have hsplit : B (∑ m ∈ Finset.range N, f m) (∑ n ∈ Finset.range N, g n) - B uL vL =
        B (∑ m ∈ Finset.range N, f m - uL) (∑ n ∈ Finset.range N, g n) +
          B uL (∑ n ∈ Finset.range N, g n - vL) := by
      rw [map_sub, sub_apply, map_sub]; abel
    change ‖B (∑ m ∈ Finset.range N, f m) (∑ n ∈ Finset.range N, g n) - B uL vL‖ ≤ _
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
  have hmul_d : Tendsto (fun N : ℕ ↦
      (((ContinuousLinearMap.mul ℂ ℂ).holderL volume p₁ p₂ p
        (∑ m ∈ Finset.range N, f m) (∑ n ∈ Finset.range N, g n) :
          Lp ℂ p (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (distrMul u v)) := by
    rw [distrMul_eq_holderL (p := p) huL_eq hvL_eq]
    simpa only [Function.comp_def, Lp.toTemperedDistributionCLM_apply] using
      ((Lp.toTemperedDistributionCLM ℂ volume p).continuous.tendsto _).comp hmul_cont
  have hpara1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ u v n)
      atTop (𝓝 (bonyParaproduct χ ϱ u v)) :=
    ((bonyParaproduct_memLPBesov_of_pos hLP hα (p₁ := p₁) (p₂ := p₂) (p := p)
      (q₁ := q₁) (q₂ := q₂)).choose_spec.2 hu hv).1
  have hpara2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, bonyParaproductTerm χ ϱ v u m)
      atTop (𝓝 (bonyParaproduct χ ϱ v u)) := by
    have : p₂.HolderTriple p₁ p :=
      ⟨by rw [add_comm, ‹p₁.HolderTriple p₂ p›.inv_add_inv_eq_inv]⟩
    exact ((bonyParaproduct_memLPBesov_of_pos hLP hβ (p₁ := p₂) (p₂ := p₁) (p := p)
      (q₁ := q₂) (q₂ := q₁)).choose_spec.2 hv hu).1
  have hres : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyResonantTerm χ ϱ u v n)
      atTop (𝓝 (bonyResonant χ ϱ u v)) := by
    have hu_top : MemLPBesov χ ϱ α p₁ ∞ u :=
      (memLPBesov_and_norm_le_of_top f hf fun n ↦ rpow_mul_norm_lpBlock_le hu hf n).1
    have hv_top : MemLPBesov χ ϱ β p₂ ∞ v :=
      (memLPBesov_and_norm_le_of_top g hg fun n ↦ rpow_mul_norm_lpBlock_le hv hg n).1
    exact ((bonyResonant_memLPBesov hLP (add_pos hα hβ) (p₁ := p₁) (p₂ := p₂)
      (p := p) (q₁ := ∞) (q₂ := ∞) (q := ∞)).choose_spec.2 hu_top hv_top).1
  have hdiff_res := bonyCorner_tendsto_zero (p := p) (add_pos hα hβ) hu hv hf hg
  have hrhs_lim : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ u v n +
        ∑ m ∈ Finset.range N, bonyParaproductTerm χ ϱ v u m +
        (∑ n ∈ Finset.range N, bonyResonantTerm χ ϱ u v n -
          if N = 0 then 0 else distrMul (lpBlock χ ϱ (((N - 1 : ℕ) : ℤ) - 1) u)
            (lpBlock χ ϱ ((N : ℤ) - 1) v)))
      atTop (𝓝 (bonyMul χ ϱ u v)) := by
    have hsub := hres.sub hdiff_res
    rw [sub_zero] at hsub
    rw [bonyMul_def]
    exact (hpara1.add hpara2).add hsub
  exact tendsto_nhds_unique hmul_d (hrhs_lim.congr fun N ↦ (bonySquare_eq hf hg N).symm)

/-- Asymmetric Bony partial-sum identity: if `u ∈ B^{s₁}_{∞, ∞}` (`s₁ > 0`) and
`v ∈ B^{s₂}_{∞, ∞}` with `s₁ + s₂ > 0`, then `∑_{j < N} distrMul u (Δ_{j - 1} v)` converges in
`𝓢'` to `bonyMul χ ϱ u v`. -/
theorem tendsto_sum_distrMul_of_pos_add {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : 0 < s₁ + s₂)
    {u v : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ s₁ ∞ ∞ u) (hv : MemLPBesov χ ϱ s₂ ∞ ∞ v)
    {vBlk : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (hvBlk : ∀ j : ℕ, lpBlock χ ϱ ((j : ℤ) - 1) v = vBlk j) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, distrMul u (vBlk j : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (bonyMul χ ϱ u v)) := by
  obtain ⟨uBlk, huBlk, _⟩ := memLPBesov_iff.1 hu
  obtain ⟨uL, huL_eq, hSu_lim⟩ := exists_lp_tendsto_sum_lpBlock_of_pos hLP hs₁ hu huBlk
  have hpara1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyParaproductTerm χ ϱ u v n)
      atTop (𝓝 (bonyParaproduct χ ϱ u v)) :=
    ((bonyParaproduct_memLPBesov_of_pos hLP hs₁ (p₁ := ∞) (p₂ := ∞) (p := ∞)
      (q₁ := ∞) (q₂ := ∞)).choose_spec.2 hu hv).1
  let σ₂ : ℝ := min s₂ (-(s₁ / 2))
  have hσ₂_le : σ₂ ≤ s₂ := min_le_left _ _
  have hσ₂_neg : σ₂ < 0 := (min_le_right _ _).trans_lt (by linarith)
  have hσ_sum : 0 < s₁ + σ₂ := by
    dsimp only [σ₂]
    rcases le_total s₂ (-(s₁ / 2)) with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;>
      linarith
  have hv_σ₂ : MemLPBesov χ ϱ σ₂ ∞ ∞ v := (memLPBesov_mono_smoothness hσ₂_le hv).1
  have hpara2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, bonyParaproductTerm χ ϱ v u m)
      atTop (𝓝 (bonyParaproduct χ ϱ v u)) := by
    by_cases hs₂ : 0 < s₂
    · exact ((bonyParaproduct_memLPBesov_of_pos hLP hs₂ (p₁ := ∞) (p₂ := ∞) (p := ∞)
        (q₁ := ∞) (q₂ := ∞)).choose_spec.2 hv hu).1
    · exact ((bonyParaproduct_memLPBesov_of_neg hLP hσ₂_neg (p₁ := ∞) (p₂ := ∞) (p := ∞)
        (q₁ := ∞) (q₂ := ∞) (q := ∞)).choose_spec.2 hv_σ₂ hu).1
  have hres : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, bonyResonantTerm χ ϱ u v n)
      atTop (𝓝 (bonyResonant χ ϱ u v)) :=
    ((bonyResonant_memLPBesov hLP hs (p₁ := ∞) (p₂ := ∞) (p := ∞)
      (q₁ := ∞) (q₂ := ∞) (q := ∞)).choose_spec.2 hu hv).1
  have hdiff_res := bonyCorner_tendsto_zero (p := ∞) hs hu hv huBlk hvBlk
  have hsq_lim : Tendsto (fun N : ℕ ↦
      (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
        (∑ m ∈ Finset.range N, uBlk m) (∑ j ∈ Finset.range N, vBlk j) :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (bonyMul χ ϱ u v)) := by
    have hsub := hres.sub hdiff_res
    rw [sub_zero] at hsub
    have h1 := (hpara1.add hpara2).add hsub
    rw [bonyMul_def]
    exact h1.congr fun N ↦ (bonySquare_eq (p₁ := ∞) (p₂ := ∞) (p := ∞) huBlk hvBlk N).symm
  have hr₁ : (2 : ℝ) ^ (-s₁) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs₁)
  have hsum_u : Summable (fun m : ℕ ↦ ‖uBlk m‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) hr₁).mul_left
      ((2 : ℝ) ^ s₁ * lpBesovNorm χ ϱ s₁ ∞ ∞ u)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun m ↦ ?_
    have hm := rpow_mul_norm_lpBlock_le hu huBlk m
    have hexp : (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℝ) * s₁)) = (2 : ℝ) ^ s₁ * ((2 : ℝ) ^ (-s₁)) ^ m := by
      rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
    calc ‖uBlk m‖ = (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℝ) * s₁)) *
            ((2 : ℝ) ^ (((m : ℤ) - 1 : ℝ) * s₁) * ‖uBlk m‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
      _ ≤ (2 : ℝ) ^ (-(((m : ℤ) - 1 : ℝ) * s₁)) * lpBesovNorm χ ϱ s₁ ∞ ∞ u :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (2 : ℝ) ^ s₁ * lpBesovNorm χ ϱ s₁ ∞ ∞ u * ((2 : ℝ) ^ (-s₁)) ^ m := by rw [hexp]; ring
  have hhasSum_u : HasSum uBlk uL := hasSum_iff_tendsto_nat_of_summable_norm hsum_u |>.2 hSu_lim
  let tail : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) :=
    fun N ↦ uL - ∑ m ∈ Finset.range N, uBlk m
  have htail_norm (N : ℕ) :
      ‖tail N‖ ≤ ((2 : ℝ) ^ s₁ * lpBesovNorm χ ϱ s₁ ∞ ∞ u * (1 - (2 : ℝ) ^ (-s₁))⁻¹) *
        ((2 : ℝ) ^ (-s₁)) ^ N := by
    have htsum_tail : tail N = ∑' k : ℕ, uBlk (N + k) := by
      dsimp only [tail]
      rw [sub_eq_iff_eq_add, add_comm, ← hhasSum_u.tsum_eq]
      simpa [Nat.add_comm] using (hsum_u.of_norm.sum_add_tsum_nat_add N).symm
    have hsum_shift : Summable (fun k : ℕ ↦ ‖uBlk (N + k)‖) :=
      hsum_u.comp_injective (add_right_injective N)
    rw [htsum_tail]
    refine (norm_tsum_le_tsum_norm hsum_shift).trans ?_
    have hgeom : Summable (fun k : ℕ ↦
        ((2 : ℝ) ^ s₁ * lpBesovNorm χ ϱ s₁ ∞ ∞ u * ((2 : ℝ) ^ (-s₁)) ^ N) *
          ((2 : ℝ) ^ (-s₁)) ^ k) :=
      (summable_geometric_of_lt_one (by positivity) hr₁).mul_left _
    have hpt (k : ℕ) : ‖uBlk (N + k)‖ ≤
        ((2 : ℝ) ^ s₁ * lpBesovNorm χ ϱ s₁ ∞ ∞ u * ((2 : ℝ) ^ (-s₁)) ^ N) *
          ((2 : ℝ) ^ (-s₁)) ^ k := by
      have hm := rpow_mul_norm_lpBlock_le hu huBlk (N + k)
      have hexp : (2 : ℝ) ^ (-((((N + k : ℕ) : ℤ) - 1 : ℝ) * s₁)) =
          (2 : ℝ) ^ s₁ * ((2 : ℝ) ^ (-s₁)) ^ N * ((2 : ℝ) ^ (-s₁)) ^ k := by
        rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_mul_natCast zero_le_two,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      calc ‖uBlk (N + k)‖ = (2 : ℝ) ^ (-((((N + k : ℕ) : ℤ) - 1 : ℝ) * s₁)) *
              ((2 : ℝ) ^ ((((N + k : ℕ) : ℤ) - 1 : ℝ) * s₁) * ‖uBlk (N + k)‖) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
        _ ≤ (2 : ℝ) ^ (-((((N + k : ℕ) : ℤ) - 1 : ℝ) * s₁)) * lpBesovNorm χ ϱ s₁ ∞ ∞ u :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by rw [hexp]; ring
    refine (hsum_shift.tsum_le_tsum hpt hgeom).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr₁]
    ring
  let err : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := fun N ↦
    ∑ j ∈ Finset.range N, (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞ (tail N) (vBlk j)
  have herr_lim : Tendsto (fun N : ℕ ↦ (err N : 𝓢'(CoordinateSpace d, ℂ))) atTop (𝓝 0) := by
    have herr_lp : Tendsto err atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      let Cu : ℝ := (2 : ℝ) ^ s₁ * lpBesovNorm χ ϱ s₁ ∞ ∞ u * (1 - (2 : ℝ) ^ (-s₁))⁻¹
      let Cv : ℝ := (2 : ℝ) ^ σ₂ * lpBesovNorm χ ϱ σ₂ ∞ ∞ v * ((2 : ℝ) ^ (-σ₂) - 1)⁻¹
      have h1_lt : 1 < (2 : ℝ) ^ (-σ₂) :=
        Real.one_lt_rpow one_lt_two (neg_pos.2 hσ₂_neg)
      have hCu0 : 0 ≤ Cu := mul_nonneg (mul_nonneg (by positivity)
          (lpBesovNorm_nonneg χ ϱ s₁ ∞ ∞ u))
        (inv_nonneg.2 (sub_nonneg.2 hr₁.le))
      have hCv0 : 0 ≤ Cv := mul_nonneg (mul_nonneg (by positivity)
          (lpBesovNorm_nonneg χ ϱ σ₂ ∞ ∞ v))
        (inv_nonneg.2 (sub_nonneg.2 h1_lt.le))
      have hgeom : Tendsto (fun N : ℕ ↦ (Cu * Cv) * ((2 : ℝ) ^ (-(s₁ + σ₂))) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hσ_sum))).const_mul
          (Cu * Cv)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hgeom
      have hsum_v : ∑ j ∈ Finset.range N, ‖vBlk j‖ ≤ Cv * ((2 : ℝ) ^ (-σ₂)) ^ N := by
        have hvj (j : ℕ) : ‖vBlk j‖ ≤
            (2 : ℝ) ^ σ₂ * lpBesovNorm χ ϱ σ₂ ∞ ∞ v * ((2 : ℝ) ^ (-σ₂)) ^ j := by
          have hj := rpow_mul_norm_lpBlock_le hv_σ₂ hvBlk j
          have hexp : (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * σ₂)) =
              (2 : ℝ) ^ σ₂ * ((2 : ℝ) ^ (-σ₂)) ^ j := by
            rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]
            congr 1; push_cast; ring
          calc ‖vBlk j‖ = (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * σ₂)) *
                  ((2 : ℝ) ^ (((j : ℤ) - 1 : ℝ) * σ₂) * ‖vBlk j‖) := by
                rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
            _ ≤ (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * σ₂)) * lpBesovNorm χ ϱ σ₂ ∞ ∞ v :=
                mul_le_mul_of_nonneg_left hj (by positivity)
            _ = _ := by rw [hexp]; ring
        calc ∑ j ∈ Finset.range N, ‖vBlk j‖
            ≤ ∑ j ∈ Finset.range N,
                (2 : ℝ) ^ σ₂ * lpBesovNorm χ ϱ σ₂ ∞ ∞ v * ((2 : ℝ) ^ (-σ₂)) ^ j :=
              Finset.sum_le_sum fun j _ ↦ hvj j
          _ = (2 : ℝ) ^ σ₂ * lpBesovNorm χ ϱ σ₂ ∞ ∞ v *
                ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (-σ₂)) ^ j := (Finset.mul_sum _ _ _).symm
          _ = (2 : ℝ) ^ σ₂ * lpBesovNorm χ ϱ σ₂ ∞ ∞ v *
                ((((2 : ℝ) ^ (-σ₂)) ^ N - 1) / ((2 : ℝ) ^ (-σ₂) - 1)) := by
              rw [geom_sum_eq h1_lt.ne']
          _ ≤ (2 : ℝ) ^ σ₂ * lpBesovNorm χ ϱ σ₂ ∞ ∞ v *
                (((2 : ℝ) ^ (-σ₂)) ^ N / ((2 : ℝ) ^ (-σ₂) - 1)) := by
              refine mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (sub_nonneg.2 h1_lt.le))
                (mul_nonneg (by positivity) (lpBesovNorm_nonneg χ ϱ σ₂ ∞ ∞ v))
          _ = Cv * ((2 : ℝ) ^ (-σ₂)) ^ N := by dsimp only [Cv]; ring
      have herr_bd : ‖err N‖ ≤ ‖tail N‖ * ∑ j ∈ Finset.range N, ‖vBlk j‖ := by
        dsimp only [err]
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [ContinuousLinearMap.holderL_apply_apply]
        have hbd := ((ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := ∞)
          (tail N) (vBlk j)).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right opNorm_mul_le_one (norm_nonneg _)) (norm_nonneg _))
        rwa [one_mul] at hbd
      calc ‖err N‖ ≤ ‖tail N‖ * ∑ j ∈ Finset.range N, ‖vBlk j‖ := herr_bd
        _ ≤ (Cu * ((2 : ℝ) ^ (-s₁)) ^ N) * (Cv * ((2 : ℝ) ^ (-σ₂)) ^ N) :=
            mul_le_mul (htail_norm N) hsum_v (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (mul_nonneg hCu0 (by positivity))
        _ = (Cu * Cv) * (((2 : ℝ) ^ (-s₁)) ^ N * ((2 : ℝ) ^ (-σ₂)) ^ N) := by ring
        _ = (Cu * Cv) * ((2 : ℝ) ^ (-(s₁ + σ₂))) ^ N := by
            rw [← mul_pow, ← Real.rpow_add two_pos, show -s₁ + -σ₂ = -(s₁ + σ₂) by ring]
    have h0 : ((Lp.toTemperedDistributionCLM ℂ volume ∞) 0) = (0 : 𝓢'(CoordinateSpace d, ℂ)) :=
      map_zero _
    simpa only [h0, Function.comp_def, Lp.toTemperedDistributionCLM_apply] using
      ((Lp.toTemperedDistributionCLM ℂ volume ∞).continuous.tendsto 0).comp herr_lp
  have hsum_eq : (fun N : ℕ ↦
        ∑ j ∈ Finset.range N, distrMul u (vBlk j : 𝓢'(CoordinateSpace d, ℂ))) =
      fun N : ℕ ↦
        (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
          (∑ m ∈ Finset.range N, uBlk m) (∑ j ∈ Finset.range N, vBlk j) :
            Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) +
          (err N : 𝓢'(CoordinateSpace d, ℂ)) := by
    funext N
    dsimp only [err, tail]
    rw [← Lp.toTemperedDistribution_add,
      map_sum ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
        (∑ m ∈ Finset.range N, uBlk m)), ← Finset.sum_add_distrib, Lp.toTemperedDistribution_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [distrMul_eq_holderL (p₁ := ∞) (p₂ := ∞) (p := ∞) huL_eq rfl]
    congr 1
    rw [map_sub, sub_apply, add_sub_cancel]
  rw [hsum_eq]
  simpa only [add_zero] using hsq_lim.add herr_lim

/-- Dyadic-sequence representation of Bony's paraproduct `bonyParaproduct χ ϱ u v` for
`u ∈ B^α_{∞, ∞}` (`α > 0`) and `v ∈ B^β_{∞, ∞}` (`β > 0`): the smooth sequence
`w j x := (∑ i ∈ Finset.range (j - 1), uSeq i x) * vSeq j x` lies in `𝔹^β` and
`(dyadicSumLp hβ hw : 𝓢') = bonyParaproduct χ ϱ u v` (so `dyadicSum w = besovRep ... (u ≺ v)`). -/
theorem bonyParaproduct_toDistr_eq_dyadicSum {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {u v : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ α ∞ ∞ u) (hv : MemLPBesov χ ϱ β ∞ ∞ v)
    {uBlk vBlk : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (huBlk : ∀ i : ℕ, lpBlock χ ϱ ((i : ℤ) - 1) u = uBlk i)
    (hvBlk : ∀ j : ℕ, lpBlock χ ϱ ((j : ℤ) - 1) v = vBlk j) :
    let uSeq := lpSmoothSeq hLP uBlk
    let vSeq := lpSmoothSeq hLP vBlk
    let w : ℕ → CoordinateSpace d → ℂ :=
      fun j x ↦ (∑ i ∈ Finset.range (j - 1), uSeq i x) * vSeq j x
    ∃ hw : IsDyadicBlockSeq (8 / 3) β ∞ ∞ w,
      ((dyadicSumLp hβ hw : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ)) = bonyParaproduct χ ϱ u v := by
  intro uSeq vSeq w
  have huSeq := isDyadicBlockSeq_lpSmoothSeq hLP hu huBlk
  have hvSeq := isDyadicBlockSeq_lpSmoothSeq hLP hv hvBlk
  have hrα : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hα)
  let Cu : ℝ := (1 - (2 : ℝ) ^ (-α))⁻¹ * dyadicNorm α ∞ ∞ uSeq
  have hCu0 : 0 ≤ Cu := mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hrα.le)) (dyadicNorm_nonneg _ _ _ _)
  have hsum_le (j : ℕ) (x : CoordinateSpace d) :
      ‖∑ i ∈ Finset.range (j - 1), uSeq i x‖ ≤ Cu := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.range (j - 1), ‖uSeq i x‖
        ≤ ∑ i ∈ Finset.range (j - 1), dyadicNorm α ∞ ∞ uSeq * ((2 : ℝ) ^ (-α)) ^ i := by
          refine Finset.sum_le_sum fun i _ ↦ (norm_dyadicBlock_le huSeq.1 i x).trans_eq ?_
          rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-α) (i : ℝ), mul_neg, mul_comm]
      _ ≤ ∑' i : ℕ, dyadicNorm α ∞ ∞ uSeq * ((2 : ℝ) ^ (-α)) ^ i :=
          ((summable_geometric_of_lt_one (by positivity) hrα).mul_left _).sum_le_tsum _
            fun _ _ ↦ mul_nonneg (dyadicNorm_nonneg _ _ _ _) (by positivity)
      _ = Cu := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hrα, mul_comm]
  have hw_cd (j : ℕ) : ContDiff ℝ ∞ (w j) :=
    (ContDiff.sum fun i _ ↦ huSeq.1.2.1 i).mul (hvSeq.1.2.1 j)
  have hw_mem (j : ℕ) : MemLp (w j) ∞ (volume : Measure (CoordinateSpace d)) :=
    memLp_top_of_bound (hw_cd j).continuous.aestronglyMeasurable
      (Cu * (2 : ℝ) ^ (-((j : ℝ) * β)) * dyadicNorm β ∞ ∞ vSeq) (.of_forall fun x ↦ by
        rw [norm_mul]
        exact (mul_le_mul (hsum_le j x) (norm_dyadicBlock_le hvSeq.1 j x) (norm_nonneg _)
          hCu0).trans_eq (by ring))
  have hv_ae (j : ℕ) : (vBlk j : CoordinateSpace d → ℂ) =ᵐ[volume] vSeq j := by
    have hvan_j : IsVanishingOn (𝓕 (vBlk j : 𝓢'(CoordinateSpace d, ℂ)) :
        𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ j))ᶜ := by
      rw [← hvBlk j]; exact isVanishingOn_fourier_lpBlock_shifted hLP j v
    dsimp only [vSeq]
    rw [lpSmoothSeq_apply]
    exact (smoothBandRep_ae_eq (by positivity : 0 < (4 / 3 : ℝ) * 2 ^ j) hvan_j).symm
  have hu_ae (i : ℕ) : (uBlk i : CoordinateSpace d → ℂ) =ᵐ[volume] uSeq i := by
    have hvan_i : IsVanishingOn (𝓕 (uBlk i : 𝓢'(CoordinateSpace d, ℂ)) :
        𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ i))ᶜ := by
      rw [← huBlk i]; exact isVanishingOn_fourier_lpBlock_shifted hLP i u
    dsimp only [uSeq]
    rw [lpSmoothSeq_apply]
    exact (smoothBandRep_ae_eq (by positivity : 0 < (4 / 3 : ℝ) * 2 ^ i) hvan_i).symm
  let wLp : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := fun j ↦ (hw_mem j).toLp (w j)
  have hw_van (j : ℕ) : IsVanishingOn
      (𝓕 (wLp j : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall (0 : CoordinateSpace d) ((8 / 3 : ℝ) * 2 ^ j))ᶜ := by
    have hw_holder : (wLp j : 𝓢'(CoordinateSpace d, ℂ)) =
        ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ ∞ ∞
          (∑ i ∈ Finset.range (j - 1), uBlk i) (vBlk j) : 𝓢'(CoordinateSpace d, ℂ)) := by
      congr 1
      refine Lp.ext ?_
      have hae_u : ∀ᵐ x ∂volume, ∀ i ∈ Finset.range (j - 1),
          (uBlk i : CoordinateSpace d → ℂ) x = uSeq i x :=
        ae_all_iff.2 fun i ↦ (hu_ae i).mono fun x hx _ ↦ hx
      filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := ∞)
        (∑ i ∈ Finset.range (j - 1), uBlk i) (vBlk j), (hw_mem j).coeFn_toLp,
        coeFn_lp_sum (Finset.range (j - 1)) uBlk, hv_ae j, hae_u] with
        x hx hwx hsum hvx hux
      dsimp only [ContinuousLinearMap.mul_apply', w] at hx hwx ⊢
      rw [hwx, ContinuousLinearMap.holderL_apply_apply, hx, hsum, hvx]
      congr 1
      exact (Finset.sum_congr rfl fun i hi ↦ hux i hi).symm
    have hlow_van : IsVanishingOn
        (𝓕 ((∑ i ∈ Finset.range (j - 1), uBlk i :
          Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) : 𝓢'(CoordinateSpace d, ℂ)) :
          𝓢'(CoordinateSpace d, ℂ))
        (closedBall 0 ((4 / 3 : ℝ) * 2 ^ j))ᶜ := by
      rw [Lp.toTemperedDistribution_sum,
        show (𝓕 (∑ i ∈ Finset.range (j - 1), (uBlk i : 𝓢'(CoordinateSpace d, ℂ))) :
          𝓢'(CoordinateSpace d, ℂ)) =
          ∑ i ∈ Finset.range (j - 1), (𝓕 (uBlk i : 𝓢'(CoordinateSpace d, ℂ)) :
            𝓢'(CoordinateSpace d, ℂ))
          from map_sum (fourierCLM ℂ 𝓢'(CoordinateSpace d, ℂ)) _ _]
      refine fun ψ hψ ↦ by
        rw [_root_.sum_apply]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hij : i ≤ j := by have := Finset.mem_range.1 hi; omega
        refine ((huBlk i ▸ isVanishingOn_fourier_lpBlock_shifted hLP i u).mono
          (Set.compl_subset_compl.2 (closedBall_subset_closedBall ?_))) ψ hψ
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hij) (by norm_num)
    have hv_van : IsVanishingOn (𝓕 (vBlk j : 𝓢'(CoordinateSpace d, ℂ)) :
        𝓢'(CoordinateSpace d, ℂ)) (closedBall 0 ((4 / 3 : ℝ) * 2 ^ j))ᶜ := by
      rw [← hvBlk j]; exact isVanishingOn_fourier_lpBlock_shifted hLP j v
    rw [hw_holder]
    refine (TemperedDistribution.isVanishingOn_fourier_holderL_closedBall_compl (p := ∞)
      (ContinuousLinearMap.mul ℂ ℂ) (by positivity) (by positivity) hlow_van hv_van).mono ?_
    exact Set.compl_subset_compl.2 (closedBall_subset_closedBall (le_of_eq (by ring)))
  have hw_ell : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * β) * ‖wLp j‖) ∞ := by
    refine memℓp_infty ⟨Cu * dyadicNorm β ∞ ∞ vSeq, Set.forall_mem_range.2 fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖wLp j‖ ≤ Cu * (2 : ℝ) ^ (-((j : ℝ) * β)) * dyadicNorm β ∞ ∞ vSeq :=
      Lp.norm_top_le_of_ae_bound (mul_nonneg (mul_nonneg hCu0 (by positivity))
          (dyadicNorm_nonneg _ _ _ _))
        ((hw_mem j).coeFn_toLp.mono fun x hx ↦ by
          rw [hx, norm_mul]
          exact (mul_le_mul (hsum_le j x) (norm_dyadicBlock_le hvSeq.1 j x) (norm_nonneg _)
            hCu0).trans_eq (by ring))
    calc (2 : ℝ) ^ ((j : ℝ) * β) * ‖wLp j‖
        ≤ (2 : ℝ) ^ ((j : ℝ) * β) *
            (Cu * (2 : ℝ) ^ (-((j : ℝ) * β)) * dyadicNorm β ∞ ∞ vSeq) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = Cu * ((2 : ℝ) ^ ((j : ℝ) * β) * (2 : ℝ) ^ (-((j : ℝ) * β))) *
            dyadicNorm β ∞ ∞ vSeq := by ring
      _ = Cu * dyadicNorm β ∞ ∞ vSeq := by
          rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hw : IsDyadicBlockSeq (8 / 3) β ∞ ∞ w :=
    ⟨by norm_num, hw_cd, wLp, fun j ↦ (hw_mem j).coeFn_toLp, hw_van, hw_ell⟩
  refine ⟨hw, ?_⟩
  have hlim1 := tendsto_sum_dyadicBlock_toDistr hβ hw
  have hlim2 := ((bonyParaproduct_memLPBesov_of_pos hLP hα (p₁ := ∞) (p₂ := ∞) (p := ∞)
    (q₁ := ∞) (q₂ := ∞)).choose_spec.2 hu hv).1
  have heq : (fun N : ℕ ↦ ∑ j ∈ Finset.range N,
      ((dyadicBlockLp hw j : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
        𝓢'(CoordinateSpace d, ℂ))) =
      fun N : ℕ ↦ ∑ j ∈ Finset.range N, bonyParaproductTerm χ ϱ u v j := by
    funext N
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw_ae : (dyadicBlockLp hw j : CoordinateSpace d → ℂ) =ᵐ[volume] w j :=
      dyadicBlockLp_ae_eq hw j
    have hw_eq_prod : (dyadicBlockLp hw j : 𝓢'(CoordinateSpace d, ℂ)) =
        distrMul (∑ i ∈ Finset.range (j - 1), lpBlock χ ϱ ((i : ℤ) - 1) u)
          (lpBlock χ ϱ ((j : ℤ) - 1) v) := by
      rw [distrMul_eq_holderL (p₁ := ∞) (p₂ := ∞) (p := ∞)
        (uL := ∑ i ∈ Finset.range (j - 1), uBlk i) (vL := vBlk j)
        (by
          rw [Lp.toTemperedDistribution_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (huBlk i).symm)
        (hvBlk j).symm]
      congr 1
      refine Lp.ext ?_
      have hae_u : ∀ᵐ x ∂volume, ∀ i ∈ Finset.range (j - 1),
          (uBlk i : CoordinateSpace d → ℂ) x = uSeq i x :=
        ae_all_iff.2 fun i ↦ (hu_ae i).mono fun x hx _ ↦ hx
      filter_upwards [hw_ae, (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := ∞)
        (∑ i ∈ Finset.range (j - 1), uBlk i) (vBlk j),
        coeFn_lp_sum (Finset.range (j - 1)) uBlk, hv_ae j, hae_u] with
        x hwx hx hsum hvx hux
      dsimp only [ContinuousLinearMap.mul_apply', w] at hx hwx ⊢
      rw [hwx, ContinuousLinearMap.holderL_apply_apply, hx, hsum, hvx]
      congr 1
      exact (Finset.sum_congr rfl fun i hi ↦ hux i hi).symm
    rw [bonyParaproductTerm_def]
    split_ifs with hj
    · have hj1 : j - 1 = 0 := by omega
      rw [hw_eq_prod, hj1, Finset.range_zero, Finset.sum_empty,
        distrMul_eq_holderL (p₁ := ∞) (p₂ := ∞) (p := ∞)
          (uL := (0 : Lp ℂ ∞ volume)) Lp.toTemperedDistribution_zero (hvBlk j).symm,
        map_zero, zero_apply, Lp.toTemperedDistribution_zero]
    · exact hw_eq_prod
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

end BonyDecompAndBridge

end Papers.arxiv_2409_10817
