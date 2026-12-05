module

public import Papers.arxiv_2409_10817.BesovRegularity

import PaperLib.Analysis.ParadifferentialPropagation.Paraproduct
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Annular and Ball Dyadic Synthesis for `MemLPBesov` (`arXiv:2409.10817v1`)

This module provides general dyadic synthesis and discrete Young convolution bounds directly on
`MemLPBesov` for arbitrary exponents $1 \le p, q \le \infty$ and arbitrary spectral constants
$0 < c_1 \le c_2$ (used to prove Proposition 2.2 `prp:paraproduct` of `arXiv:2409.10817v1` in
`BonyParaproduct.lean`):

* `exists_lp_forward_shift_le`, `exists_lp_backward_shift_le`: forward and backward discrete Young
  convolutions on $\ell^q(\mathbb{N}; \mathbb{R})$.
* `exists_annular_synthesis_memLPBesov`: synthesis into $B^\sigma_{p, q}$ for blocks supported in
  annuli $\{c_1 2^k \le |\xi| \le c_2 2^k\}$ across all $\sigma \in \mathbb{R}$.
* `exists_ball_synthesis_memLPBesov`: synthesis into $B^\sigma_{p, q}$ for blocks supported in
  balls $\{|\xi| \le c 2^k\}$ when $\sigma > 0$.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section DyadicSynthesis

variable {d : ℕ}

/-- Forward discrete Young convolution on `ℓ^q(ℕ; ℝ)`: majorizes
`k ↦ ∑_{m ≤ k - M} α (k - m) * b m` in `ℓ^q`. -/
theorem exists_lp_forward_shift_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {α : ℕ → ℝ}
    (hα_nonneg : ∀ r, 0 ≤ α r) (hα_sum : Summable α) (b : lp (fun _ : ℕ ↦ ℝ) q)
    (hb_nonneg : ∀ m, 0 ≤ b m) :
    ∃ W : lp (fun _ : ℕ ↦ ℝ) q, ‖W‖ ≤ (∑' r, α r) * ‖b‖ ∧
      ∀ (k M : ℕ), ∑ m ∈ Finset.range (k - M + 1), α (k - m) * b m ≤ W k := by
  have hinj (r : ℕ) : {k : ℕ | r ≤ k}.InjOn (fun k ↦ k - r) :=
    fun _ hk₁ _ hk₂ h ↦ tsub_inj_left hk₁ hk₂ h
  let S : ℕ → lp (fun _ : ℕ ↦ ℝ) q := fun r ↦
    ⟨{k : ℕ | r ≤ k}.indicator (b ∘ fun k ↦ k - r), (lp.memℓp b).indicator_comp (hinj r)⟩
  have hS_norm (r : ℕ) : ‖S r‖ ≤ ‖b‖ :=
    lp.norm_le_of_forall_eq_indicator_comp (hinj r) fun _ ↦ rfl
  have hsum_norm : Summable (fun r : ℕ ↦ ‖α r • S r‖) :=
    (hα_sum.mul_right ‖b‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hα_nonneg r)]
      exact mul_le_mul_of_nonneg_left (hS_norm r) (hα_nonneg r)
  let W : lp (fun _ : ℕ ↦ ℝ) q := ∑' r, α r • S r
  have hW_norm : ‖W‖ ≤ (∑' r, α r) * ‖b‖ :=
    calc ‖W‖ ≤ ∑' r, ‖α r • S r‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' r, α r * ‖b‖ := hsum_norm.tsum_le_tsum
          (fun r ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hα_nonneg r)]
            exact mul_le_mul_of_nonneg_left (hS_norm r) (hα_nonneg r))
          (hα_sum.mul_right ‖b‖)
      _ = (∑' r, α r) * ‖b‖ := tsum_mul_right
  refine ⟨W, hW_norm, fun k M ↦ ?_⟩
  have heval : HasSum (fun r : ℕ ↦ α r * S r k) (W k) := by
    have h1 := hsum_norm.of_norm.hasSum.map (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q k)
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q k).continuous
    exact h1.congr_fun fun r ↦ by simp [lp.evalCLM_apply]
  have hterm_nonneg (r : ℕ) : 0 ≤ α r * S r k := by
    refine mul_nonneg (hα_nonneg r) ?_
    change 0 ≤ {n : ℕ | r ≤ n}.indicator (b ∘ fun n ↦ n - r) k
    by_cases hr : r ≤ k <;> simp [hr, hb_nonneg]
  by_cases hMk : M ≤ k
  · classical
    let img : Finset ℕ := (Finset.range (k - M + 1)).image (fun m ↦ k - m)
    have hrew : ∑ m ∈ Finset.range (k - M + 1), α (k - m) * b m = ∑ r ∈ img, α r * S r k := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmk : m ≤ k := by have := Finset.mem_range.1 hm; omega
        have hr : k - m ≤ k := Nat.sub_le k m
        have hSr : S (k - m) k = b m := by
          change {n : ℕ | k - m ≤ n}.indicator (b ∘ fun n ↦ n - (k - m)) k = b m
          rw [Set.indicator_of_mem hr, Function.comp_apply, Nat.sub_sub_self hmk]
        rw [hSr]
      · intro m₁ hm₁ m₂ hm₂ h
        dsimp only at h
        have h₁ : m₁ ≤ k := by have := Finset.mem_range.1 hm₁; omega
        have h₂ : m₂ ≤ k := by have := Finset.mem_range.1 hm₂; omega
        omega
    rw [hrew]
    exact (heval.summable.sum_le_tsum img fun r _ ↦ hterm_nonneg r).trans_eq heval.tsum_eq
  · have hkM : k - M = 0 := Nat.sub_eq_zero_of_le (not_le.1 hMk).le
    rw [hkM, zero_add, Finset.sum_range_one, Nat.sub_zero]
    have hSk : S k k = b 0 := by
      change {n : ℕ | k ≤ n}.indicator (b ∘ fun n ↦ n - k) k = b 0; simp
    rw [← hSk]
    exact (heval.summable.le_tsum k fun r _ ↦ hterm_nonneg r).trans_eq heval.tsum_eq

/-- Backward discrete Young convolution on `ℓ^q(ℕ; ℝ)`: majorizes
`j ↦ ∑_{k ∈ [j - L, N)} α (k + L - j) * c k` in `ℓ^q`. -/
theorem exists_lp_backward_shift_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {α : ℕ → ℝ}
    (hα_nonneg : ∀ r, 0 ≤ α r) (hα_sum : Summable α) (c : lp (fun _ : ℕ ↦ ℝ) q)
    (hc_nonneg : ∀ k, 0 ≤ c k) (L : ℕ) :
    ∃ W : lp (fun _ : ℕ ↦ ℝ) q, ‖W‖ ≤ (∑' r, α r) * ‖c‖ ∧
      ∀ (j N : ℕ), ∑ k ∈ Finset.Ico (j - L) N, α (k + L - j) * c k ≤ W j := by
  have hinj (r : ℕ) : {j : ℕ | L ≤ j + r}.InjOn (fun j ↦ j + r - L) := fun j₁ hj₁ j₂ hj₂ h ↦ by
    change L ≤ j₁ + r at hj₁; change L ≤ j₂ + r at hj₂; dsimp only at h; omega
  let T : ℕ → lp (fun _ : ℕ ↦ ℝ) q := fun r ↦
    ⟨{j : ℕ | L ≤ j + r}.indicator (c ∘ fun j ↦ j + r - L), (lp.memℓp c).indicator_comp (hinj r)⟩
  have hT_norm (r : ℕ) : ‖T r‖ ≤ ‖c‖ :=
    lp.norm_le_of_forall_eq_indicator_comp (hinj r) fun _ ↦ rfl
  have hsum_norm : Summable (fun r : ℕ ↦ ‖α r • T r‖) :=
    (hα_sum.mul_right ‖c‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hα_nonneg r)]
      exact mul_le_mul_of_nonneg_left (hT_norm r) (hα_nonneg r)
  let W : lp (fun _ : ℕ ↦ ℝ) q := ∑' r, α r • T r
  have hW_norm : ‖W‖ ≤ (∑' r, α r) * ‖c‖ :=
    calc ‖W‖ ≤ ∑' r, ‖α r • T r‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' r, α r * ‖c‖ := hsum_norm.tsum_le_tsum
          (fun r ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hα_nonneg r)]
            exact mul_le_mul_of_nonneg_left (hT_norm r) (hα_nonneg r))
          (hα_sum.mul_right ‖c‖)
      _ = (∑' r, α r) * ‖c‖ := tsum_mul_right
  refine ⟨W, hW_norm, fun j N ↦ ?_⟩
  have heval : HasSum (fun r : ℕ ↦ α r * T r j) (W j) := by
    have h1 := hsum_norm.of_norm.hasSum.map (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q j)
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) q j).continuous
    exact h1.congr_fun fun r ↦ by simp [lp.evalCLM_apply]
  have hterm_nonneg (r : ℕ) : 0 ≤ α r * T r j := by
    refine mul_nonneg (hα_nonneg r) ?_
    change 0 ≤ {n : ℕ | L ≤ n + r}.indicator (c ∘ fun n ↦ n + r - L) j
    by_cases hr : L ≤ j + r <;> simp [hr, hc_nonneg]
  classical
  let img : Finset ℕ := (Finset.Ico (j - L) N).image (fun k ↦ k + L - j)
  have hrew : ∑ k ∈ Finset.Ico (j - L) N, α (k + L - j) * c k = ∑ r ∈ img, α r * T r j := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j - L ≤ k := (Finset.mem_Ico.1 hk).1
      have hr : L ≤ j + (k + L - j) := by omega
      have hidx : j + (k + L - j) - L = k := by omega
      have hTr : T (k + L - j) j = c k := by
        change {n : ℕ | L ≤ n + (k + L - j)}.indicator (c ∘ fun n ↦ n + (k + L - j) - L) j = c k
        rw [Set.indicator_of_mem hr, Function.comp_apply, hidx]
      rw [hTr]
    · intro k₁ hk₁ k₂ hk₂ h; dsimp only at h
      have := (Finset.mem_Ico.1 hk₁).1; have := (Finset.mem_Ico.1 hk₂).1; omega
  rw [hrew]
  exact (heval.summable.sum_le_tsum img fun r _ ↦ hterm_nonneg r).trans_eq heval.tsum_eq

/-- **Annular dyadic synthesis into `MemLPBesov`** for arbitrary spectral constants `0 < c₁`
and `c₂`, smoothness `σ : ℝ`, and `1 ≤ p, q ≤ ∞`. -/
theorem exists_annular_synthesis_memLPBesov {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (w : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)))
      (b : lp (fun _ : ℕ ↦ ℝ) q),
      w 0 = 0 →
      (∀ k : ℕ, IsVanishingOn (𝓕 (w k : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (ball 0 (c₁ * 2 ^ k) ∪ (closedBall 0 (c₂ * 2 ^ k))ᶜ)) →
      (∀ k : ℕ, (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ‖w k‖ ≤ b k) →
      ∃ U : 𝓢'(CoordinateSpace d, ℂ),
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (w k : 𝓢'(CoordinateSpace d, ℂ))) atTop (𝓝 U) ∧
          MemLPBesov χ ϱ σ p q U ∧ lpBesovNorm χ ϱ σ p q U ≤ C * ‖b‖ := by
  let φ₀ : ContDiffBump (0 : CoordinateSpace d) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨L₁, _, hL_lo, hL_hi⟩ :=
    TauCeti.BesovSpace.exists_annular_overlap_offset (c₁ := c₁) (c₂ := c₂) hc₁ φ₀
  obtain ⟨K, hK0, hK⟩ := Lp.exists_lp_block_norm_le φ₀
  obtain ⟨_, C₂, _, hC₂, hEqv, hNorm₂, _⟩ := exists_lpBesovNorm_equiv_besov hLP φ₀ σ
  let C : ℝ := C₂ * (K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁)) * (2 : ℝ) ^ σ
  refine ⟨C, by positivity, fun {p q} _ _ w b hw0 hvan hwb ↦ ?_⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hb_nonneg (k : ℕ) : 0 ≤ b k := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hwb k)
  let b' : lp (fun _ : ℕ ↦ ℝ) q := ((2 : ℝ) ^ σ) • b
  have hwb' (k : ℕ) : (2 : ℝ) ^ (σ * k) * ‖w k‖ ≤ b' k := by
    change (2 : ℝ) ^ (σ * k) * ‖w k‖ ≤ (2 : ℝ) ^ σ * b k
    have hexp : (2 : ℝ) ^ (σ * k) = (2 : ℝ) ^ σ * (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    rw [hexp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hwb k) (by positivity)
  have horth (j k : ℕ) (hsep : j + L₁ ≤ k ∨ k + L₁ ≤ j) :
      littlewoodPaleyBlock ℂ φ₀ j (w k : 𝓢'(CoordinateSpace d, ℂ)) = 0 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [hw0, Lp.toTemperedDistribution_zero, map_zero]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
    rw [littlewoodPaleyBlock_apply]
    refine TauCeti.BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn (hvan k) ?_
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    rcases hsep with hjk | hkj
    · exact (φ₀.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j).trans
        ((closedBall_subset_ball (hL_lo j k hjk)).trans Set.subset_union_left)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
      refine (φ₀.tsupport_inhomogeneousLittlewoodPaley_succ_subset j').trans fun ξ hξ ↦
        Or.inr fun hmem ↦ ?_
      have hgt := hL_hi (j' + 1) k hk1 hkj
      rw [Nat.add_sub_cancel] at hgt
      have hle := mem_closedBall_zero_iff.1 hmem
      linarith [hξ.1]
  have hw_rec (k : ℕ) : (w k : 𝓢'(CoordinateSpace d, ℂ)) =
      ∑ j ∈ Finset.Ico (k - L₁) (k + L₁),
        littlewoodPaleyBlock ℂ φ₀ j (w k : 𝓢'(CoordinateSpace d, ℂ)) := by
    refine tendsto_nhds_unique
      (tendsto_sum_littlewoodPaleyBlock φ₀ (w k : 𝓢'(CoordinateSpace d, ℂ)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (k + L₁)] with N hN
    refine Finset.sum_subset
      (fun j hj ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hj).2.trans_le hN)) fun j _ hj ↦ ?_
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    exact horth j k (hj.imp (by omega) id)
  choose g hg hgn using fun j k ↦ hK j (w k)
  let M : ℝ := max 0 (-σ) + 2
  obtain ⟨C_J, hCJ0, hJ⟩ :=
    exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := ℂ) φ₀ (-M)
  choose z₀ hz₀ hz₀_le using fun j k ↦ hJ j (w k : 𝓢'(CoordinateSpace d, ℂ)) (g j k) (hg j k)
  let z : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)) :=
    fun k ↦ ∑ j ∈ Finset.Ico (k - L₁) (k + L₁), z₀ j k
  have hz (k : ℕ) : besselPotential (CoordinateSpace d) ℂ (-M)
      (w k : 𝓢'(CoordinateSpace d, ℂ)) = (z k : 𝓢'(CoordinateSpace d, ℂ)) := by
    conv_lhs => rw [hw_rec k]
    rw [map_sum, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hz₀ j k
  let C_M : ℝ := 2 * L₁ * (C_J * K * (2 : ℝ) ^ (|-M| * L₁))
  have hCM0 : 0 ≤ C_M := by dsimp only [C_M]; positivity
  have hz_le (k : ℕ) : ‖z k‖ ≤ C_M * (2 : ℝ) ^ (-M * k) * ‖w k‖ := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (j : ℕ) (hj : j ∈ Finset.Ico (k - L₁) (k + L₁)) :
        ‖z₀ j k‖ ≤ C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖ := by
      have hj' := Finset.mem_Ico.1 hj
      have hrpow : (2 : ℝ) ^ (-M * j) ≤ (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) := by
        refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two (-M)
          (abs_sub_le_iff.2 ⟨?_, ?_⟩)
        all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
      calc ‖z₀ j k‖ ≤ C_J * (2 : ℝ) ^ (-M * j) * ‖g j k‖ := hz₀_le j k
        _ ≤ C_J * ((2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k)) * (K * ‖w k‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow hCJ0) (hgn j k)
              (norm_nonneg _) (by positivity)
        _ = C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖ := by ring
    have hcard : ((Finset.Ico (k - L₁) (k + L₁)).card : ℝ) ≤ 2 * L₁ := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : k + L₁ - (k - L₁) ≤ 2 * L₁)
    calc ∑ j ∈ Finset.Ico (k - L₁) (k + L₁), ‖z₀ j k‖
        ≤ ∑ _j ∈ Finset.Ico (k - L₁) (k + L₁),
            C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖ :=
          Finset.sum_le_sum hterm
      _ = (Finset.Ico (k - L₁) (k + L₁)).card *
            (C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖) := by simp
      _ ≤ 2 * L₁ * (C_J * K * (2 : ℝ) ^ (|-M| * L₁) * (2 : ℝ) ^ (-M * k) * ‖w k‖) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_M * (2 : ℝ) ^ (-M * k) * ‖w k‖ := by dsimp only [C_M]; ring
  have hσM : 0 < σ + M := by dsimp only [M]; linarith [le_max_right 0 (-σ)]
  have hr_lt : (2 : ℝ) ^ (-(σ + M)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hσM)
  have hz_sum : Summable (fun k : ℕ ↦ ‖z k‖) := by
    refine ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left
      (C_M * ‖b'‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hbk : b' k ≤ ‖b'‖ := (le_abs_self _).trans (by simpa using lp.norm_apply_le_norm hq0 b' k)
    have hwk : ‖w k‖ ≤ (2 : ℝ) ^ (-σ * k) * ‖b'‖ := by
      calc ‖w k‖ = (2 : ℝ) ^ (-σ * k) * ((2 : ℝ) ^ (σ * k) * ‖w k‖) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
        _ ≤ (2 : ℝ) ^ (-σ * k) * b' k := mul_le_mul_of_nonneg_left (hwb' k) (by positivity)
        _ ≤ (2 : ℝ) ^ (-σ * k) * ‖b'‖ := mul_le_mul_of_nonneg_left hbk (by positivity)
    calc ‖z k‖ ≤ C_M * (2 : ℝ) ^ (-M * k) * ((2 : ℝ) ^ (-σ * k) * ‖b'‖) :=
          (hz_le k).trans (mul_le_mul_of_nonneg_left hwk (mul_nonneg hCM0 (by positivity)))
      _ = C_M * ‖b'‖ * ((2 : ℝ) ^ (-(σ + M))) ^ k := by
          rw [← Real.rpow_mul_natCast zero_le_two,
            show -(σ + M) * (k : ℝ) = -M * k + -σ * k by ring, Real.rpow_add two_pos]
          ring
  let Z : Lp ℂ p (volume : Measure (CoordinateSpace d)) := ∑' k, z k
  let W_distr : 𝓢'(CoordinateSpace d, ℂ) :=
    besselPotential (CoordinateSpace d) ℂ M (Z : 𝓢'(CoordinateSpace d, ℂ))
  have hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (w k : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 W_distr) := by
    have hZ_lim := (hz_sum.of_norm.hasSum.map (Lp.toTemperedDistributionCLM ℂ volume p)
      (Lp.toTemperedDistributionCLM ℂ volume p).continuous).tendsto_sum_nat
    refine (((besselPotential (CoordinateSpace d) ℂ M).continuous.tendsto
      (Z : 𝓢'(CoordinateSpace d, ℂ))).comp hZ_lim).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Lp.toTemperedDistributionCLM_apply, ← hz k, besselPotential_besselPotential_apply,
      neg_add_cancel, besselPotential_zero, ContinuousLinearMap.id_apply]
  let f : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)) :=
    fun j ↦ ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), g j k
  have hf_coe (j : ℕ) :
      littlewoodPaleyBlock ℂ φ₀ j W_distr = (f j : 𝓢'(CoordinateSpace d, ℂ)) := by
    have hj_lim := ((littlewoodPaleyBlock ℂ φ₀ j).continuous.tendsto W_distr).comp hlim
    refine tendsto_nhds_unique hj_lim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (j + L₁)] with N hN
    dsimp only [Function.comp_apply, f]
    rw [map_sum, Lp.toTemperedDistribution_sum]
    calc (∑ k ∈ Finset.Ico (j - L₁) (j + L₁), (g j k : 𝓢'(CoordinateSpace d, ℂ)))
        = ∑ k ∈ Finset.Ico (j - L₁) (j + L₁),
            littlewoodPaleyBlock ℂ φ₀ j (w k : 𝓢'(CoordinateSpace d, ℂ)) :=
          Finset.sum_congr rfl fun k _ ↦ (hg j k).symm
      _ = ∑ k ∈ Finset.range N,
            littlewoodPaleyBlock ℂ φ₀ j (w k : 𝓢'(CoordinateSpace d, ℂ)) := by
          refine Finset.sum_subset
            (fun k hk ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hN))
            fun k _ hkIco ↦ ?_
          rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hkIco
          exact horth j k (hkIco.symm.imp id (by omega))
  have hf_bound (j : ℕ) :
      (2 : ℝ) ^ (σ * j) * ‖f j‖ ≤
        K * (2 : ℝ) ^ (|σ| * L₁) * ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), b' k := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_Ico.1 hk
    have hrpow : (2 : ℝ) ^ (σ * j) ≤ (2 : ℝ) ^ (|σ| * L₁) * (2 : ℝ) ^ (σ * k) := by
      refine Real.rpow_mul_le_rpow_abs_mul_mul_rpow_mul one_le_two σ (abs_sub_le_iff.2 ⟨?_, ?_⟩)
      all_goals rw [sub_le_iff_le_add']; exact_mod_cast (by omega)
    calc (2 : ℝ) ^ (σ * j) * ‖g j k‖
        ≤ ((2 : ℝ) ^ (|σ| * L₁) * (2 : ℝ) ^ (σ * k)) * (K * ‖w k‖) :=
          mul_le_mul hrpow (hgn j k) (norm_nonneg _) (by positivity)
      _ = K * (2 : ℝ) ^ (|σ| * L₁) * ((2 : ℝ) ^ (σ * k) * ‖w k‖) := by ring
      _ ≤ K * (2 : ℝ) ^ (|σ| * L₁) * b' k :=
          mul_le_mul_of_nonneg_left (hwb' k) (mul_nonneg hK0 (by positivity))
  have hb'_nonneg (k : ℕ) : 0 ≤ b' k := mul_nonneg (by positivity) (hb_nonneg k)
  let win : lp (fun _ : ℕ ↦ ℝ) q :=
    ⟨fun j ↦ ∑ k ∈ Finset.Ico (j - L₁) (j + L₁), b' k, (lp.memℓp b').sum_Ico_sub_add L₁⟩
  have hmem : W_distr.MemBesov φ₀ σ p q := by
    refine memBesov_iff.2 ⟨f, hf_coe,
      ((lp.memℓp win).const_mul (K * (2 : ℝ) ^ (|σ| * L₁))).mono fun j ↦ ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact hf_bound j
  let U : TauCeti.BesovSpace ℂ φ₀ σ p q := hmem.toBesovSpace
  have hU_blk (j : ℕ) : U.block j = f j :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, U.coe_block, hmem.toDistr_toBesovSpace, hf_coe]
  have hU_norm : ‖U‖ ≤ K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁) * ‖b'‖ := by
    rw [← U.norm_weightedBlocks]
    calc ‖U.weightedBlocks‖
        ≤ ‖(K * (2 : ℝ) ^ (|σ| * L₁)) • win‖ := lp.norm_mono hq0 fun j ↦ by
            have hwin_nn : 0 ≤ win j := Finset.sum_nonneg (s := Finset.Ico (j - L₁) (j + L₁))
              fun k _ ↦ hb'_nonneg k
            rw [U.norm_weightedBlocks_apply, hU_blk j, lp.coeFn_smul, Pi.smul_apply, norm_smul,
              Real.norm_of_nonneg (mul_nonneg hK0 (by positivity)), Real.norm_of_nonneg hwin_nn]
            exact hf_bound j
      _ = K * (2 : ℝ) ^ (|σ| * L₁) * ‖win‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hK0 (by positivity))]
      _ ≤ K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁ * ‖b'‖) :=
            mul_le_mul_of_nonneg_left (lp.norm_le_of_forall_eq_sum_Ico_sub_add L₁ fun _ ↦ rfl)
              (mul_nonneg hK0 (by positivity))
      _ = K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁) * ‖b'‖ := by ring
  have hb'_norm : ‖b'‖ = (2 : ℝ) ^ σ * ‖b‖ := by
    dsimp only [b']; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine ⟨W_distr, hlim, (hEqv W_distr).2 (hmem.toDistr_toBesovSpace ▸ hmem), ?_⟩
  calc lpBesovNorm χ ϱ σ p q W_distr
      = lpBesovNorm χ ϱ σ p q U.toDistr := by rw [hmem.toDistr_toBesovSpace]
    _ ≤ C₂ * ‖U‖ := hNorm₂ U
    _ ≤ C₂ * (K * (2 : ℝ) ^ (|σ| * L₁) * (2 * L₁) * ((2 : ℝ) ^ σ * ‖b‖)) :=
        mul_le_mul_of_nonneg_left (hb'_norm ▸ hU_norm) hC₂.le
    _ = C * ‖b‖ := by dsimp only [C]; ring

/-- **Ball dyadic synthesis into `MemLPBesov`** for positive smoothness `σ > 0`, arbitrary ball
coefficient `c : ℝ`, and `1 ≤ p, q ≤ ∞`. -/
theorem exists_ball_synthesis_memLPBesov {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {c σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
      (w : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)))
      (b : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ n : ℕ, IsVanishingOn (𝓕 (w n : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall 0 (c * 2 ^ n))ᶜ) →
      (∀ n : ℕ, (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * σ) * ‖w n‖ ≤ b n) →
      ∃ U : Lp ℂ p (volume : Measure (CoordinateSpace d)),
        Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (w n : 𝓢'(CoordinateSpace d, ℂ)))
          atTop (𝓝 (U : 𝓢'(CoordinateSpace d, ℂ))) ∧
          MemLPBesov χ ϱ σ p q (U : 𝓢'(CoordinateSpace d, ℂ)) ∧
          lpBesovNorm χ ϱ σ p q (U : 𝓢'(CoordinateSpace d, ℂ)) ≤ C * ‖b‖ := by
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt ((4 / 3 : ℝ) * c + 1) (one_lt_two (α := ℝ))
  have hc_lt : c < (3 / 4 : ℝ) * (2 : ℝ) ^ k₀ := by linarith
  obtain ⟨K, hK0, hK⟩ := exists_lpBlock_eq_and_norm_le hLP
  have hr : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hσ)
  have hsum_r : Summable (fun r : ℕ ↦ ((2 : ℝ) ^ (-σ)) ^ r) :=
    summable_geometric_of_lt_one (by positivity) hr
  have htsum_r : ∑' r : ℕ, ((2 : ℝ) ^ (-σ)) ^ r = (1 - (2 : ℝ) ^ (-σ))⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) hr
  let C : ℝ := K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * (1 - (2 : ℝ) ^ (-σ))⁻¹
  refine ⟨C, by positivity, fun {p q} _ _ w b hvan hwb ↦ ?_⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hb_nonneg (n : ℕ) : 0 ≤ b n := (mul_nonneg (by positivity) (norm_nonneg _)).trans (hwb n)
  have hw_sum : Summable (fun n : ℕ ↦ ‖w n‖) := by
    refine ((hsum_r.mul_left ((2 : ℝ) ^ σ * ‖b‖))).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
    have hbn : b n ≤ ‖b‖ := (le_abs_self _).trans (by simpa using lp.norm_apply_le_norm hq0 b n)
    have hwn : ‖w n‖ ≤ (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * σ)) * ‖b‖ := by
      calc ‖w n‖ = (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * σ)) *
              ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * σ) * ‖w n‖) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
        _ ≤ (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * σ)) * b n :=
            mul_le_mul_of_nonneg_left (hwb n) (by positivity)
        _ ≤ (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * σ)) * ‖b‖ :=
            mul_le_mul_of_nonneg_left hbn (by positivity)
    refine hwn.trans_eq ?_
    rw [← Real.rpow_mul_natCast zero_le_two]
    have hexp : (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℝ) * σ)) =
        (2 : ℝ) ^ σ * (2 : ℝ) ^ (-σ * (n : ℝ)) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    rw [hexp]; ring
  let U : Lp ℂ p (volume : Measure (CoordinateSpace d)) := ∑' n : ℕ, w n
  have hU_lim : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (w n : 𝓢'(CoordinateSpace d, ℂ)))
      atTop (𝓝 (U : 𝓢'(CoordinateSpace d, ℂ))) := by
    have h1 := (hw_sum.of_norm.hasSum.map (Lp.toTemperedDistributionCLM ℂ volume p)
      (Lp.toTemperedDistributionCLM ℂ volume p).continuous).tendsto_sum_nat
    exact h1.congr fun N ↦ by
      simp only [Function.comp_apply, Lp.toTemperedDistributionCLM_apply]
  have horth (k n : ℕ) (hkn : n + k₀ + 1 ≤ k) :
      lpBlock χ ϱ ((k : ℤ) - 1) (w n : 𝓢'(CoordinateSpace d, ℂ)) = 0 := by
    have hnn : (0 : ℤ) ≤ (k : ℤ) - 1 := by omega
    rw [lpBlock_apply]
    refine TauCeti.BesovSpace.fourierMultiplierCLM_eq_zero_of_isVanishingOn (hvan n) ?_
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (k - 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
    have hR_lt : c * (2 : ℝ) ^ n < (3 / 4 : ℝ) * (2 : ℝ) ^ (k - 1) := by
      calc c * (2 : ℝ) ^ n < ((3 / 4 : ℝ) * (2 : ℝ) ^ k₀) * (2 : ℝ) ^ n :=
            mul_lt_mul_of_pos_right hc_lt (by positivity)
        _ = (3 / 4 : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ k₀) := by ring
        _ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    refine (closure_minimal (t := (ball (0 : CoordinateSpace d) ((3 / 4 : ℝ) * 2 ^ (k - 1)))ᶜ)
      (fun ξ hξ hball ↦ ?_) isOpen_ball.isClosed_compl).trans
      (Set.compl_subset_compl.2 (closedBall_subset_ball hR_lt))
    rw [mem_ball_zero_iff] at hball
    have hle_z : ‖ξ‖ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 1) := by
      have hp : ((2 : ℝ) ^ (k - 1) : ℝ) = (2 : ℝ) ^ ((k : ℤ) - 1) := by
        rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact hball.le.trans_eq (by rw [hp])
    exact hξ (lpSymbol_nonneg_eq_zero_of_norm_le hLP hnn hle_z)
  choose fn hfn _ using fun k : ℕ ↦ hK (p := p) ((k : ℤ) - 1) U
  choose g hg hg_le using fun (k n : ℕ) ↦ hK (p := p) ((k : ℤ) - 1) (w n)
  obtain ⟨W, hW_norm, hW_pt⟩ := exists_lp_backward_shift_le
    (fun r ↦ pow_nonneg (by positivity) r) hsum_r b hb_nonneg k₀
  have hfn_bound (k : ℕ) :
      (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ‖fn k‖ ≤ K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * W k := by
    have hsum_g : Summable (fun n : ℕ ↦ ‖g k n‖) :=
      (hw_sum.mul_left K).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ hg_le k n
    have hg_d := (hsum_g.of_norm.hasSum.map (Lp.toTemperedDistributionCLM ℂ volume p)
      (Lp.toTemperedDistributionCLM ℂ volume p).continuous).tendsto_sum_nat
    have hblk_d := ((lpBlock χ ϱ ((k : ℤ) - 1)).continuous.tendsto
      (U : 𝓢'(CoordinateSpace d, ℂ))).comp hU_lim
    have hfn_eq_tsum : fn k = ∑' n : ℕ, g k n :=
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        refine tendsto_nhds_unique (hfn k ▸ hblk_d) (hg_d.congr fun N ↦ ?_)
        simp only [Function.comp_apply, map_sum, Lp.toTemperedDistributionCLM_apply]
        exact Finset.sum_congr rfl fun n _ ↦ (hg k n).symm
    have hg_zero : ∀ n < k - k₀, g k n = 0 := fun n hn ↦
      LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        rw [ContinuousLinearMap.coe_coe, map_zero, Lp.toTemperedDistributionCLM_apply, ← hg k n]
        exact horth k n (by omega)
    have hnorm_lim : Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.Ico (k - k₀) N,
          (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ‖g k n‖)
        atTop (𝓝 ((2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ∑' n : ℕ, ‖g k n‖)) := by
      simp_rw [← Finset.mul_sum]
      refine Tendsto.const_mul ((2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ)) ?_
      have htsum : (∑' n : ℕ, ‖g k n‖) = ∑' n : ℕ, if n < k - k₀ then 0 else ‖g k n‖ := by
        refine tsum_congr fun n ↦ ?_
        split_ifs with hn
        · rw [hg_zero n hn, norm_zero]
        · rfl
      have hsum_ite : Summable (fun n : ℕ ↦ if n < k - k₀ then (0 : ℝ) else ‖g k n‖) :=
        hsum_g.congr fun n ↦ by by_cases hn : n < k - k₀ <;> simp [hn, hg_zero]
      rw [htsum]
      refine hsum_ite.hasSum.tendsto_sum_nat.congr' ?_
      filter_upwards [eventually_ge_atTop (k - k₀)] with N _hN
      calc ∑ n ∈ Finset.range N, (if n < k - k₀ then (0 : ℝ) else ‖g k n‖)
          = ∑ n ∈ Finset.Ico (k - k₀) N, if n < k - k₀ then (0 : ℝ) else ‖g k n‖ := by
              refine (Finset.sum_subset (fun n hn ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hn).2)
                fun n hn hnIco ↦ ?_).symm
              rw [Finset.mem_range] at hn
              rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnIco
              rcases hnIco with h1 | h2
              · simp [h1]
              · omega
        _ = ∑ n ∈ Finset.Ico (k - k₀) N, ‖g k n‖ := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              simp [not_lt.2 (Finset.mem_Ico.1 hn).1]
    have hnorm_le_fin (N : ℕ) :
        ∑ n ∈ Finset.Ico (k - k₀) N, (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ‖g k n‖ ≤
          K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * W k := by
      calc ∑ n ∈ Finset.Ico (k - k₀) N, (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ‖g k n‖
          ≤ ∑ n ∈ Finset.Ico (k - k₀) N,
              K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) *
                (((2 : ℝ) ^ (-σ)) ^ (n + k₀ - k) * b n) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hkn : k - k₀ ≤ n := (Finset.mem_Ico.1 hn).1
            have hk_le : k ≤ n + k₀ := by omega
            have hexp : (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) =
                (2 : ℝ) ^ ((k₀ : ℝ) * σ) * ((2 : ℝ) ^ (-σ)) ^ (n + k₀ - k) *
                  (2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * σ) := by
              rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos,
                ← Real.rpow_add two_pos]
              congr 1
              have hcast : ((n + k₀ - k : ℕ) : ℝ) = (n : ℝ) + (k₀ : ℝ) - (k : ℝ) := by
                exact_mod_cast (by omega : (n + k₀ - k : ℕ) = (n : ℤ) + k₀ - k)
              rw [hcast]
              push_cast
              ring
            calc (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ‖g k n‖
                ≤ (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * (K * ‖w n‖) :=
                  mul_le_mul_of_nonneg_left (hg_le k n) (by positivity)
              _ = K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * ((2 : ℝ) ^ (-σ)) ^ (n + k₀ - k) *
                    ((2 : ℝ) ^ (((n : ℤ) - 1 : ℝ) * σ) * ‖w n‖) := by rw [hexp]; ring
              _ ≤ K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) *
                    (((2 : ℝ) ^ (-σ)) ^ (n + k₀ - k) * b n) := by
                  have hnn : 0 ≤ K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) *
                      ((2 : ℝ) ^ (-σ)) ^ (n + k₀ - k) :=
                    mul_nonneg (mul_nonneg hK0 (by positivity)) (by positivity)
                  exact (mul_le_mul_of_nonneg_left (hwb n) hnn).trans_eq (by ring)
        _ = K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) *
              ∑ n ∈ Finset.Ico (k - k₀) N, ((2 : ℝ) ^ (-σ)) ^ (n + k₀ - k) * b n :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * W k :=
            mul_le_mul_of_nonneg_left (hW_pt k N) (mul_nonneg hK0 (by positivity))
    have htsum_bd : (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ∑' n : ℕ, ‖g k n‖ ≤
        K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * W k :=
      le_of_tendsto hnorm_lim (.of_forall hnorm_le_fin)
    calc (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ‖fn k‖
        ≤ (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ∑' n : ℕ, ‖g k n‖ := by
          rw [hfn_eq_tsum]; exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_g)
            (by positivity)
      _ ≤ K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * W k := htsum_bd
  obtain ⟨hmem, hnorm⟩ :=
    memLPBesov_and_norm_le_of_lp fn hfn ((K * (2 : ℝ) ^ ((k₀ : ℝ) * σ)) • W) fun k ↦ by
      change (2 : ℝ) ^ (((k : ℤ) - 1 : ℝ) * σ) * ‖fn k‖ ≤ K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * W k
      exact hfn_bound k
  refine ⟨U, hU_lim, hmem, hnorm.trans ?_⟩
  rw [htsum_r] at hW_norm
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hK0 (by positivity))]
  calc K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * ‖W‖
      ≤ K * (2 : ℝ) ^ ((k₀ : ℝ) * σ) * ((1 - (2 : ℝ) ^ (-σ))⁻¹ * ‖b‖) :=
        mul_le_mul_of_nonneg_left hW_norm (mul_nonneg hK0 (by positivity))
    _ = C * ‖b‖ := by dsimp only [C]; ring

end DyadicSynthesis

end Papers.arxiv_2409_10817
