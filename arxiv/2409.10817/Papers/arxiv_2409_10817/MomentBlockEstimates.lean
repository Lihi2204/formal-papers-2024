module

public import Papers.arxiv_2409_10817.MomentBlocks

import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Scaling Estimates and Vanishing Sums for Moment Blocks (`arXiv:2409.10817v1`, Section 3)

This module proves the Besov scaling and vanishing-sum estimates for the moment blocks
$\Delta_{j-1}^k g$ used in Lemma 3.1 (`lmm:R`) and Theorem 1.1(2) (`mainthm`) of Masato
Hoshino's *"A note on the Taylor estimates of iterated paraproducts"* (`arXiv:2409.10817v1`):

* `momentBlock_contDiff`, `momentBlock_norm_le`, `memLp_momentBlock`, `momentBlock_toLp_eq`:
  smoothness, $L^\infty$ bounds, and distributional compatibility of $\Delta_j^k g$.
* `momentBlockDistr_eq_sum_comp_lpBlock`, `momentBlockSeq_eq_sum_lpBlock`: 3-term spectral
  disjointness expansion over $i \in [j - 1, j + 2)$.
* `momentBlockSeq_zero_eq_lpSmoothSeq`, `dyadicSum_momentBlockSeq_zero_eq`: equality
  $\Delta_{j-1}^0 g = \Delta_{j-1} g$ and reconstruction $\sum_j \Delta_{j-1}^0 g = g$.
* `isDyadicBlockSeq_momentBlockSeq`: dyadic block membership
  $\{\Delta_{j-1}^k g\}_{j=0}^\infty \in \mathbb{B}^{\beta + |k|}$ (`main.tex` line 622).
* `lpPartialSchwartz`, `tendsto_sum_momentBlockSeq_uniform`, `dyadicSum_momentBlockSeq_eq_zero`,
  `tendsto_sum_momentBlockDistr_zero`: exponential uniform vanishing $\sum_{j=0}^\infty
  \Delta_{j-1}^k g = 0$ when $k \neq 0$ (`main.tex` line 658).
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal LineDeriv NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section MomentBlockEstimates

variable {d : ℕ}

private lemma besovRep_ae_norm_le {χ ϱ : CoordinateSpace d → ℝ} {hLP : IsLPPartition d χ ϱ}
    {β : ℝ} (hβ : 0 < β) {g : 𝓢'(CoordinateSpace d, ℂ)} (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hmem_rep : MemLp (besovRep hLP hβ hg) ∞ (volume : Measure (CoordinateSpace d))) :
    ∀ᵐ t ∂volume, ‖besovRep hLP hβ hg t‖ ≤ ‖hmem_rep.toLp (besovRep hLP hβ hg)‖ := by
  filter_upwards [hmem_rep.coeFn_toLp,
    Lp.ae_norm_le_norm_top (hmem_rep.toLp (besovRep hLP hβ hg))] with t ht hnt
  rw [← ht]
  exact hnt

/-- Smoothness `ContDiff ℝ ∞` of `momentBlock hLP j k g` for essentially bounded `g`. -/
theorem momentBlock_contDiff {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (k : MultiIndex d) {g : CoordinateSpace d → ℂ} {M : ℝ}
    (hg_m : AEStronglyMeasurable g volume) (hg_b : ∀ᵐ t ∂volume, ‖g t‖ ≤ M) :
    ContDiff ℝ ∞ (momentBlock hLP j k g) :=
  contDiff_schwartz_convolution _ hg_m hg_b

/-- Uniform `L^∞` bound on `momentBlock hLP j k g` in terms of the `L^1` norm of its kernel. -/
theorem momentBlock_norm_le {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (k : MultiIndex d) {g : CoordinateSpace d → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_m : AEStronglyMeasurable g volume) (hg_b : ∀ᵐ t ∂volume, ‖g t‖ ≤ M)
    (x : CoordinateSpace d) :
    ‖momentBlock hLP j k g x‖ ≤
      (∫ t : CoordinateSpace d,
        ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP j)) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) t‖ ∂volume) * M := by
  have h := norm_partialDeriv_schwartz_convolution_le
    (𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP j))) hg_m hg_b 0 x
  simpa [momentBlock_def, max_eq_left hM] using h

/-- Almost-everywhere invariance of `momentBlock hLP j k g` under changes of `g` on null sets. -/
theorem momentBlock_congr_ae {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (k : MultiIndex d) {g₁ g₂ : CoordinateSpace d → ℂ} (h : g₁ =ᵐ[volume] g₂) :
    momentBlock hLP j k g₁ = momentBlock hLP j k g₂ := by
  ext x
  simp only [momentBlock_def, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae h]
    with t ht
  rw [ht]

/-- `MemLp (momentBlock hLP j k g) ∞` for any `MemLp g ∞`. -/
theorem memLp_momentBlock {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (k : MultiIndex d) {g : CoordinateSpace d → ℂ} (hg : MemLp g ∞ volume) :
    MemLp (momentBlock hLP j k g) ∞ volume := by
  let u : Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := hg.toLp g
  have hgb : ∀ᵐ t ∂volume, ‖g t‖ ≤ ‖u‖ := by
    filter_upwards [hg.coeFn_toLp, Lp.ae_norm_le_norm_top u] with t ht hnt
    rw [← ht]
    exact hnt
  exact memLp_top_of_bound
    ((momentBlock_contDiff hLP j k hg.aestronglyMeasurable hgb).continuous).aestronglyMeasurable
    _ (.of_forall (momentBlock_norm_le hLP j k (norm_nonneg u) hg.aestronglyMeasurable hgb))

/-- Distributional compatibility: `momentBlockDistr hLP j k (hg.toLp g : 𝓢')` is represented by
`momentBlock hLP j k g`. -/
theorem momentBlock_toLp_eq {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (j : ℤ) (k : MultiIndex d) {g : CoordinateSpace d → ℂ} (hg : MemLp g ∞ volume)
    (hm : MemLp (momentBlock hLP j k g) ∞ volume) :
    momentBlockDistr hLP j k (hg.toLp g : 𝓢'(CoordinateSpace d, ℂ)) =
      (hm.toLp (momentBlock hLP j k g) : 𝓢'(CoordinateSpace d, ℂ)) := by
  obtain ⟨w, hw_eq, hw_ae, _⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq
    (momentSymbol k (lpSymbolSchwartz hLP j)) (hg.toLp g) (q := ∞) (r := 1) le_rfl (by simp)
  have hae_m : (w : CoordinateSpace d → ℂ) =ᵐ[volume] momentBlock hLP j k g := by
    refine hw_ae.trans ?_
    have hconv : (𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP j) : CoordinateSpace d → ℂ) ⋆[
        ContinuousLinearMap.lsmul ℂ ℂ, volume] (hg.toLp g : CoordinateSpace d → ℂ)) =
        momentBlock hLP j k (hg.toLp g : CoordinateSpace d → ℂ) := by
      ext x
      simp only [momentBlock_def, SchwartzMap.fourierInv_coe, MeasureTheory.convolution_def,
        ContinuousLinearMap.lsmul_apply]
    rw [hconv, momentBlock_congr_ae hLP j k hg.coeFn_toLp]
  have hw_lp : w = hm.toLp (momentBlock hLP j k g) := Lp.ext (hae_m.trans hm.coeFn_toLp.symm)
  rw [momentBlockDistr_def, hw_eq, hw_lp]

/-- Spectral disjointness expansion of `Δ_{j-1}^k u` as a 3-term sum over `i ∈ [j - 1, j + 2)`. -/
theorem momentBlockDistr_eq_sum_comp_lpBlock {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) (j : ℕ) (k : MultiIndex d) (u : 𝓢'(CoordinateSpace d, ℂ)) :
    momentBlockDistr hLP ((j : ℤ) - 1) k u =
      ∑ i ∈ Finset.Ico (j - 1) (j + 2),
        momentBlockDistr hLP ((j : ℤ) - 1) k (lpBlock χ ϱ ((i : ℤ) - 1) u) := by
  have hlim : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
      momentBlockDistr hLP ((j : ℤ) - 1) k (lpBlock χ ϱ ((i : ℤ) - 1) u))
      atTop (𝓝 (momentBlockDistr hLP ((j : ℤ) - 1) k u)) := by
    have hc := ((momentBlockDistr hLP ((j : ℤ) - 1) k).continuous.tendsto u).comp
      (tendsto_sum_lpBlock hLP u)
    simpa only [Function.comp_def, map_sum] using hc
  have hev : ∀ᶠ N : ℕ in atTop,
      ∑ i ∈ Finset.range N, momentBlockDistr hLP ((j : ℤ) - 1) k (lpBlock χ ϱ ((i : ℤ) - 1) u) =
        ∑ i ∈ Finset.Ico (j - 1) (j + 2),
          momentBlockDistr hLP ((j : ℤ) - 1) k (lpBlock χ ϱ ((i : ℤ) - 1) u) := by
    filter_upwards [eventually_ge_atTop (j + 2)] with N hN
    have hsub : Finset.Ico (j - 1) (j + 2) ⊆ Finset.range N := fun i hi ↦
      Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hi).2; omega)
    refine (Finset.sum_subset hsub fun i _ hi_not ↦ ?_).symm
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hi_not
    have hij : 2 ≤ |((i : ℤ) - 1) - ((j : ℤ) - 1)| := by
      rcases hi_not with hi1 | hi2
      · have hj0 : 1 ≤ j := by omega
        rw [abs_of_nonpos (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    exact congrFun (congrArg DFunLike.coe (momentBlockDistr_compL_lpBlock_eq_zero hLP hij k).1) u
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

private theorem momentBlock_besovRep_toDistr {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {β : ℝ} (hβ : 0 < β) {g : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) (j : ℤ) (k : MultiIndex d)
    (hm : MemLp (momentBlock hLP j k (besovRep hLP hβ hg)) ∞ volume) :
    (hm.toLp (momentBlock hLP j k (besovRep hLP hβ hg)) : 𝓢'(CoordinateSpace d, ℂ)) =
      momentBlockDistr hLP j k g := by
  obtain ⟨hmem_rep, hrep_eq⟩ := memLp_besovRep_and_toDistr_eq hLP hβ hg
  rw [← momentBlock_toLp_eq hLP j k hmem_rep hm, hrep_eq]

/-- Pointwise 3-term Littlewood–Paley expansion of `momentBlockSeq hLP k (besovRep hLP hβ hg) j`
over `i ∈ [j - 1, j + 2)`. -/
theorem momentBlockSeq_eq_sum_lpBlock {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {β : ℝ} (hβ : 0 < β) {g : 𝓢'(CoordinateSpace d, ℂ)} (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    {gBlk : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (hgBlk : ∀ i : ℕ, lpBlock χ ϱ ((i : ℤ) - 1) g = gBlk i)
    (k : MultiIndex d) (j : ℕ) (x : CoordinateSpace d) :
    momentBlockSeq hLP k (besovRep hLP hβ hg) j x =
      ∑ i ∈ Finset.Ico (j - 1) (j + 2),
        momentBlock hLP ((j : ℤ) - 1) k (gBlk i : CoordinateSpace d → ℂ) x := by
  obtain ⟨hmem_rep, _⟩ := memLp_besovRep_and_toDistr_eq hLP hβ hg
  let rhs : CoordinateSpace d → ℂ :=
    fun y ↦ ∑ i ∈ Finset.Ico (j - 1) (j + 2),
      momentBlock hLP ((j : ℤ) - 1) k (gBlk i : CoordinateSpace d → ℂ) y
  have hmem_l : MemLp (momentBlockSeq hLP k (besovRep hLP hβ hg) j) ∞ volume :=
    memLp_momentBlock hLP ((j : ℤ) - 1) k hmem_rep
  have hmem_i (i : ℕ) : MemLp (momentBlock hLP ((j : ℤ) - 1) k
      (gBlk i : CoordinateSpace d → ℂ)) ∞ volume :=
    memLp_momentBlock hLP ((j : ℤ) - 1) k (Lp.memLp (gBlk i))
  have hcont_l : Continuous (momentBlockSeq hLP k (besovRep hLP hβ hg) j) :=
    (momentBlock_contDiff hLP ((j : ℤ) - 1) k
      hmem_rep.aestronglyMeasurable (besovRep_ae_norm_le hβ hg hmem_rep)).continuous
  have hcont_r : Continuous rhs :=
    continuous_finsetSum _ fun i _ ↦ (momentBlock_contDiff hLP ((j : ℤ) - 1) k
      (Lp.aestronglyMeasurable (gBlk i)) (Lp.ae_norm_le_norm_top (gBlk i))).continuous
  let K₁ : ℝ := ∫ t : CoordinateSpace d,
    ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP ((j : ℤ) - 1))) : 𝓢(CoordinateSpace d, ℂ)) :
      CoordinateSpace d → ℂ) t‖ ∂volume
  have hmem_r : MemLp rhs ∞ volume :=
    memLp_top_of_bound hcont_r.aestronglyMeasurable
      (∑ i ∈ Finset.Ico (j - 1) (j + 2), K₁ * ‖gBlk i‖) (.of_forall fun y ↦ by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        exact momentBlock_norm_le hLP ((j : ℤ) - 1) k (norm_nonneg (gBlk i))
          (Lp.aestronglyMeasurable (gBlk i)) (Lp.ae_norm_le_norm_top (gBlk i)) y)
  have hto_r : (hmem_r.toLp rhs : 𝓢'(CoordinateSpace d, ℂ)) =
      momentBlockDistr hLP ((j : ℤ) - 1) k g := by
    have hr_lp : hmem_r.toLp rhs =
        ∑ i ∈ Finset.Ico (j - 1) (j + 2), (hmem_i i).toLp _ := by
      refine Lp.ext ?_
      have hae : ∀ᵐ y ∂volume, ∀ i ∈ Finset.Ico (j - 1) (j + 2),
          ((hmem_i i).toLp _ : CoordinateSpace d → ℂ) y =
            momentBlock hLP ((j : ℤ) - 1) k (gBlk i : CoordinateSpace d → ℂ) y :=
        ae_all_iff.2 fun i ↦ (hmem_i i).coeFn_toLp.mono fun y hy _ ↦ hy
      filter_upwards [hmem_r.coeFn_toLp,
        coeFn_lp_finsetSum (Finset.Ico (j - 1) (j + 2)) (fun i ↦ (hmem_i i).toLp _), hae] with
        y hy hsum hyi
      rw [hy, hsum]
      exact Finset.sum_congr rfl fun i hi ↦ (hyi i hi).symm
    rw [hr_lp, Lp.toTemperedDistribution_sum, momentBlockDistr_eq_sum_comp_lpBlock hLP j k g]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : ((Lp.memLp (gBlk i)).toLp (gBlk i : CoordinateSpace d → ℂ) :
        𝓢'(CoordinateSpace d, ℂ)) = lpBlock χ ϱ ((i : ℤ) - 1) g := by
      rw [hgBlk i]
      congr 1
      exact Lp.ext (Lp.memLp (gBlk i)).coeFn_toLp
    rw [← momentBlock_toLp_eq hLP ((j : ℤ) - 1) k (Lp.memLp (gBlk i)) (hmem_i i), hgi]
  have hlhs_lp : hmem_l.toLp (momentBlockSeq hLP k (besovRep hLP hβ hg) j) =
      hmem_r.toLp rhs :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply]
      change (hmem_l.toLp (momentBlock hLP ((j : ℤ) - 1) k (besovRep hLP hβ hg)) :
          𝓢'(CoordinateSpace d, ℂ)) = _
      rw [momentBlock_besovRep_toDistr hLP hβ hg _ k hmem_l, hto_r]
  have hae : momentBlockSeq hLP k (besovRep hLP hβ hg) j =ᵐ[volume] rhs :=
    hmem_l.coeFn_toLp.symm.trans
      ((EventuallyEq.of_eq (congrArg (fun z : Lp ℂ ∞ volume ↦ (z : CoordinateSpace d → ℂ))
        hlhs_lp)).trans hmem_r.coeFn_toLp)
  exact congrFun ((hcont_l.ae_eq_iff_eq volume hcont_r).1 hae) x

/-- At `k = 0`, `momentBlockSeq hLP 0 (besovRep hLP hβ hg)` agrees pointwise with `lpSmoothSeq`. -/
theorem momentBlockSeq_zero_eq_lpSmoothSeq {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {β : ℝ} (hβ : 0 < β) {g : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    {gBlk : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (hgBlk : ∀ j : ℕ, lpBlock χ ϱ ((j : ℤ) - 1) g = gBlk j) (j : ℕ) :
    momentBlockSeq hLP (0 : MultiIndex d) (besovRep hLP hβ hg) j =
      lpSmoothSeq hLP gBlk j := by
  obtain ⟨hmem_rep, _⟩ := memLp_besovRep_and_toDistr_eq hLP hβ hg
  have hmem_m : MemLp (momentBlockSeq hLP 0 (besovRep hLP hβ hg) j) ∞ volume :=
    memLp_momentBlock hLP ((j : ℤ) - 1) 0 hmem_rep
  have hseq := (isDyadicBlockSeq_lpSmoothSeq hLP hg hgBlk).1
  have hmem_s : MemLp (lpSmoothSeq hLP gBlk j) ∞ volume := memLp_dyadicBlock hseq j
  have hcont_m : Continuous (momentBlockSeq hLP 0 (besovRep hLP hβ hg) j) :=
    (momentBlock_contDiff hLP ((j : ℤ) - 1) 0
      hmem_rep.aestronglyMeasurable (besovRep_ae_norm_le hβ hg hmem_rep)).continuous
  have hcont_s : Continuous (lpSmoothSeq hLP gBlk j) := (hseq.2.1 j).continuous
  have hs_van : IsVanishingOn (𝓕 (gBlk j : 𝓢'(CoordinateSpace d, ℂ)) :
      𝓢'(CoordinateSpace d, ℂ)) (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ j))ᶜ := by
    rw [← hgBlk j]; exact isVanishingOn_fourier_lpBlock_shifted hLP j g
  have hae_s : (lpSmoothSeq hLP gBlk j : CoordinateSpace d → ℂ) =ᵐ[volume] gBlk j := by
    rw [lpSmoothSeq_apply]
    exact smoothBandRep_ae_eq (by positivity : 0 < (4 / 3 : ℝ) * 2 ^ j) hs_van
  have hs_lp : hmem_s.toLp (lpSmoothSeq hLP gBlk j) = gBlk j :=
    Lp.ext (hmem_s.coeFn_toLp.trans hae_s)
  have hm_lp : hmem_m.toLp (momentBlockSeq hLP 0 (besovRep hLP hβ hg) j) = gBlk j :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply]
      change (hmem_m.toLp (momentBlock hLP ((j : ℤ) - 1) 0 (besovRep hLP hβ hg)) :
          𝓢'(CoordinateSpace d, ℂ)) = _
      rw [momentBlock_besovRep_toDistr hLP hβ hg _ 0 hmem_m, momentBlockDistr_zero, hgBlk j]
  have hae : momentBlockSeq hLP 0 (besovRep hLP hβ hg) j =ᵐ[volume] lpSmoothSeq hLP gBlk j :=
    hmem_m.coeFn_toLp.symm.trans
      ((EventuallyEq.of_eq (congrArg (fun z : Lp ℂ ∞ volume ↦ (z : CoordinateSpace d → ℂ))
        (hm_lp.trans hs_lp.symm))).trans hmem_s.coeFn_toLp)
  exact (hcont_m.ae_eq_iff_eq volume hcont_s).1 hae

/-- At `k = 0`, `dyadicSum (momentBlockSeq hLP 0 (besovRep hLP hβ hg)) = besovRep hLP hβ hg`. -/
theorem dyadicSum_momentBlockSeq_zero_eq {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {β : ℝ} (hβ : 0 < β) {g : 𝓢'(CoordinateSpace d, ℂ)}
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) :
    dyadicSum (momentBlockSeq hLP (0 : MultiIndex d) (besovRep hLP hβ hg)) =
      besovRep hLP hβ hg := by
  have hseq_eq : momentBlockSeq hLP (0 : MultiIndex d) (besovRep hLP hβ hg) =
      lpSmoothSeq hLP (memLPBesov_iff.1 hg).choose :=
    funext fun j ↦ momentBlockSeq_zero_eq_lpSmoothSeq hLP hβ hg
      (memLPBesov_iff.1 hg).choose_spec.1 j
  rw [hseq_eq, besovRep_eq_dyadicSum hLP hβ hg (memLPBesov_iff.1 hg).choose_spec.1]

private theorem integral_norm_fourierInv_momentSymbol_comp_smul (k : MultiIndex d)
    {σ σ₀ : 𝓢(CoordinateSpace d, ℂ)} {c : ℝ} (hc : 0 < c)
    (hσ : ∀ ξ : CoordinateSpace d, (σ : CoordinateSpace d → ℂ) ξ = (σ₀ : CoordinateSpace d → ℂ)
      (c • ξ)) :
    ∫ z : CoordinateSpace d,
        ‖((𝓕⁻ (momentSymbol k σ) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z‖ ∂volume =
      c ^ k.degree * ∫ z : CoordinateSpace d,
        ‖((𝓕⁻ (momentSymbol k σ₀) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z‖
          ∂volume := by
  have hsym : ∀ ξ : CoordinateSpace d,
      (momentSymbol k σ : CoordinateSpace d → ℂ) ξ =
        (c ^ k.degree : ℂ) • (momentSymbol k σ₀ : CoordinateSpace d → ℂ) (c • ξ) := by
    intro ξ
    have hfun : (σ : CoordinateSpace d → ℂ) = fun y ↦ (σ₀ : CoordinateSpace d → ℂ) (c • y) :=
      funext hσ
    have hpd : (partialDerivSchwartz k σ : CoordinateSpace d → ℂ) ξ =
        (c ^ k.degree : ℂ) * (partialDerivSchwartz k σ₀ : CoordinateSpace d → ℂ) (c • ξ) := by
      rw [coe_partialDerivSchwartz, coe_partialDerivSchwartz, hfun,
        partialDeriv_comp_smul k c ((σ₀.smooth ⊤).of_le (by exact_mod_cast le_top)) ξ,
        Complex.real_smul, Complex.ofReal_pow]
    rw [momentSymbol_apply, hpd, momentSymbol_apply, smul_eq_mul]
    ring
  have hinv : ∀ z : CoordinateSpace d,
      ((𝓕⁻ (momentSymbol k σ) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z =
        (c ^ k.degree : ℂ) *
          𝓕⁻ (fun y : CoordinateSpace d ↦ (momentSymbol k σ₀ : CoordinateSpace d → ℂ) (c • y))
            z := by
    intro z
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    simp only [hsym y, Circle.smul_def, smul_eq_mul]
    ring
  calc ∫ z : CoordinateSpace d,
        ‖((𝓕⁻ (momentSymbol k σ) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z‖ ∂volume
      = ∫ z : CoordinateSpace d, c ^ k.degree *
          ‖𝓕⁻ (fun y : CoordinateSpace d ↦ (momentSymbol k σ₀ : CoordinateSpace d → ℂ) (c • y))
            z‖ ∂volume := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [hinv z, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
    _ = c ^ k.degree * ∫ z : CoordinateSpace d,
          ‖𝓕⁻ (fun y : CoordinateSpace d ↦ (momentSymbol k σ₀ : CoordinateSpace d → ℂ) (c • y))
            z‖ ∂volume := integral_const_mul _ _
    _ = c ^ k.degree * ∫ z : CoordinateSpace d,
          ‖((𝓕⁻ (momentSymbol k σ₀) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z‖
            ∂volume := by
        rw [TauCeti.integral_norm_fourierInv_comp_smul _ hc.ne']
        simp only [SchwartzMap.fourierInv_coe]

private theorem integral_norm_fourierInv_momentSymbol_le {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) (k : MultiIndex d) (j : ℕ) :
    ∫ z : CoordinateSpace d,
        ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP ((j : ℤ) - 1))) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) z‖ ∂volume ≤
      max (∫ z : CoordinateSpace d, ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP (-1))) :
            𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z‖ ∂volume)
          (∫ z : CoordinateSpace d, ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP 0)) :
            𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z‖ ∂volume) *
        (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * k.degree)) := by
  set I₁ : ℝ := ∫ z : CoordinateSpace d, ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP (-1))) :
    𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z‖ ∂volume
  set I₀ : ℝ := ∫ z : CoordinateSpace d, ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP 0)) :
    𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z‖ ∂volume
  rcases j with _ | n
  · rw [show (-((((0 : ℕ) : ℤ) - 1 : ℝ) * k.degree)) = (k.degree : ℝ) by norm_num,
      Real.rpow_natCast]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k.degree := one_le_pow₀ one_le_two
    calc I₁ ≤ max I₁ I₀ := le_max_left I₁ I₀
      _ ≤ max I₁ I₀ * (2 : ℝ) ^ k.degree :=
          le_mul_of_one_le_right (le_max_of_le_left (integral_nonneg fun _ ↦ norm_nonneg _)) h1
  · have hn0 : (0 : ℤ) ≤ (((n + 1 : ℕ) : ℤ) - 1 : ℤ) := by omega
    have hsm : ∀ ξ : CoordinateSpace d,
        (lpSymbolSchwartz hLP (((n + 1 : ℕ) : ℤ) - 1) : CoordinateSpace d → ℂ) ξ =
          (lpSymbolSchwartz hLP 0 : CoordinateSpace d → ℂ)
            (((2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) - 1))) • ξ) := by
      intro ξ
      rw [coe_lpSymbolSchwartz, coe_lpSymbolSchwartz, lpSymbol_of_nonneg χ ϱ hn0,
        lpSymbol_of_nonneg χ ϱ le_rfl]
      simp
    rw [integral_norm_fourierInv_momentSymbol_comp_smul k (zpow_pos two_pos _) hsm]
    have hpow : ((2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) - 1))) ^ k.degree =
        (2 : ℝ) ^ (-((((n + 1 : ℕ) : ℤ) - 1 : ℝ) * k.degree)) := by
      rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul_natCast zero_le_two]
      congr 1; push_cast; ring
    rw [hpow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right I₁ I₀) (by positivity)

/-- **Dyadic block scaling for moment blocks**: for any `g ∈ B^β_{∞, ∞}` (`β > 0`) and
multi-index `k`, `{Δ_{j-1}^k g}_{j=0}^∞ ∈ 𝔹^{β + |k|}` with norm bound
`C_k * ‖g‖_{B^β_{∞,∞}}`. -/
theorem isDyadicBlockSeq_momentBlockSeq {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {β : ℝ} (hβ : 0 < β) (k : MultiIndex d) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g : 𝓢'(CoordinateSpace d, ℂ)} (hg : MemLPBesov χ ϱ β ∞ ∞ g),
        IsDyadicBlockSeq (4 / 3) (β + k.degree) ∞ ∞
            (momentBlockSeq hLP k (besovRep hLP hβ hg)) ∧
          dyadicNorm (β + k.degree) ∞ ∞ (momentBlockSeq hLP k (besovRep hLP hβ hg)) ≤
            C * lpBesovNorm χ ϱ β ∞ ∞ g := by
  let M : ℝ := max (∫ z : CoordinateSpace d,
        ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP (-1))) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) z‖ ∂volume)
      (∫ z : CoordinateSpace d,
        ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP 0)) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) z‖ ∂volume)
  have hM0 : 0 ≤ M := le_max_of_le_left (integral_nonneg fun _ ↦ norm_nonneg _)
  let C : ℝ := 3 * (2 : ℝ) ^ |β| * (2 : ℝ) ^ (β + k.degree) * M
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun {g} hg ↦ ?_⟩
  obtain ⟨gBlk, hgBlk, _⟩ := memLPBesov_iff.1 hg
  obtain ⟨hmem_rep, _⟩ := memLp_besovRep_and_toDistr_eq hLP hβ hg
  have hcd (j : ℕ) : ContDiff ℝ ∞ (momentBlockSeq hLP k (besovRep hLP hβ hg) j) :=
    momentBlock_contDiff hLP ((j : ℤ) - 1) k hmem_rep.aestronglyMeasurable
      (besovRep_ae_norm_le hβ hg hmem_rep)
  have hbd (j : ℕ) (x : CoordinateSpace d) :
      ‖momentBlockSeq hLP k (besovRep hLP hβ hg) j x‖ ≤
        (C * lpBesovNorm χ ϱ β ∞ ∞ g) * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := by
    rw [momentBlockSeq_eq_sum_lpBlock hLP hβ hg hgBlk k j x]
    refine (norm_sum_le _ _).trans ?_
    have hterm (i : ℕ) (hi : i ∈ Finset.Ico (j - 1) (j + 2)) :
        ‖momentBlock hLP ((j : ℤ) - 1) k (gBlk i : CoordinateSpace d → ℂ) x‖ ≤
          (2 : ℝ) ^ |β| * (2 : ℝ) ^ (β + k.degree) * M * lpBesovNorm χ ϱ β ∞ ∞ g *
            (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := by
      have hm1 := momentBlock_norm_le hLP ((j : ℤ) - 1) k (norm_nonneg (gBlk i))
        (Lp.aestronglyMeasurable (gBlk i)) (Lp.ae_norm_le_norm_top (gBlk i)) x
      have hi_mem := Finset.mem_Ico.1 hi
      have hm2 := integral_norm_fourierInv_momentSymbol_le hLP k j
      have hm3 := rpow_mul_norm_lpBlock_le hg hgBlk i
      have hgi : ‖gBlk i‖ ≤
          (2 : ℝ) ^ (-(((i : ℤ) - 1 : ℝ) * β)) * lpBesovNorm χ ϱ β ∞ ∞ g := by
        calc ‖gBlk i‖ = (2 : ℝ) ^ (-(((i : ℤ) - 1 : ℝ) * β)) *
              ((2 : ℝ) ^ (((i : ℤ) - 1 : ℝ) * β) * ‖gBlk i‖) := by
              rw [← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left hm3 (by positivity)
      have hpow_i : (2 : ℝ) ^ (-(((i : ℤ) - 1 : ℝ) * β)) ≤
          (2 : ℝ) ^ |β| * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * β)) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hdiff : -(((i : ℤ) - 1 : ℝ) * β) - -(((j : ℤ) - 1 : ℝ) * β) =
            β * (((j : ℤ) - (i : ℤ) : ℝ)) := by ring
        have hj_i : |((j : ℤ) - (i : ℤ) : ℝ)| ≤ 1 := by
          rw [abs_le]
          have hj_lo : (-1 : ℤ) ≤ (j : ℤ) - i := by cases j <;> omega
          have hj_hi : (j : ℤ) - i ≤ 1 := by cases j <;> omega
          exact ⟨by exact_mod_cast hj_lo, by exact_mod_cast hj_hi⟩
        have hmul : β * ((j : ℤ) - (i : ℤ) : ℝ) ≤ |β| := by
          calc β * ((j : ℤ) - (i : ℤ) : ℝ) ≤ |β * ((j : ℤ) - (i : ℤ) : ℝ)| := le_abs_self _
            _ = |β| * |((j : ℤ) - (i : ℤ) : ℝ)| := abs_mul _ _
            _ ≤ |β| * 1 := mul_le_mul_of_nonneg_left hj_i (abs_nonneg _)
            _ = |β| := mul_one _
        linarith
      have hpow_j : (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * k.degree)) *
            (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * β)) =
          (2 : ℝ) ^ (β + k.degree) * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      calc ‖momentBlock hLP ((j : ℤ) - 1) k (gBlk i : CoordinateSpace d → ℂ) x‖
          ≤ (M * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * k.degree))) *
              ((2 : ℝ) ^ |β| * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * β)) *
                lpBesovNorm χ ϱ β ∞ ∞ g) :=
            hm1.trans (mul_le_mul hm2 (hgi.trans (mul_le_mul_of_nonneg_right hpow_i
              (lpBesovNorm_nonneg _ _ _ _ _ g))) (norm_nonneg _) (by positivity))
        _ = (2 : ℝ) ^ |β| * M * lpBesovNorm χ ϱ β ∞ ∞ g *
              ((2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * k.degree)) *
                (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℝ) * β))) := by ring
        _ = _ := by rw [hpow_j]; ring
    have hcard : ((Finset.Ico (j - 1) (j + 2)).card : ℝ) ≤ 3 := by
      exact_mod_cast (by simp [Nat.card_Ico]; omega : (Finset.Ico (j - 1) (j + 2)).card ≤ 3)
    calc ∑ i ∈ Finset.Ico (j - 1) (j + 2),
          ‖momentBlock hLP ((j : ℤ) - 1) k (gBlk i : CoordinateSpace d → ℂ) x‖
        ≤ ∑ _i ∈ Finset.Ico (j - 1) (j + 2),
            (2 : ℝ) ^ |β| * (2 : ℝ) ^ (β + k.degree) * M * lpBesovNorm χ ϱ β ∞ ∞ g *
              (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := Finset.sum_le_sum hterm
      _ = ((Finset.Ico (j - 1) (j + 2)).card : ℝ) *
            ((2 : ℝ) ^ |β| * (2 : ℝ) ^ (β + k.degree) * M * lpBesovNorm χ ϱ β ∞ ∞ g *
              (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree)))) := by simp
      _ ≤ 3 * ((2 : ℝ) ^ |β| * (2 : ℝ) ^ (β + k.degree) * M * lpBesovNorm χ ϱ β ∞ ∞ g *
            (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree)))) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg (by positivity)
            (lpBesovNorm_nonneg _ _ _ _ _ g)) (by positivity))
      _ = (C * lpBesovNorm χ ϱ β ∞ ∞ g) * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := by
          dsimp only [C]; ring
  have hvan : ∀ (j : ℕ) (w : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))),
      (w : CoordinateSpace d → ℂ) =ᵐ[volume] momentBlockSeq hLP k (besovRep hLP hβ hg) j →
      IsVanishingOn (𝓕 (w : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ j))ᶜ := by
    intro j w hw
    have hm := memLp_momentBlock hLP ((j : ℤ) - 1) k hmem_rep
    have hw_lp : w = hm.toLp (momentBlock hLP ((j : ℤ) - 1) k (besovRep hLP hβ hg)) :=
      Lp.ext (hw.trans hm.coeFn_toLp.symm)
    rw [hw_lp, momentBlock_besovRep_toDistr hLP hβ hg ((j : ℤ) - 1) k hm]
    exact isVanishingOn_fourier_momentBlockDistr_shifted hLP j k g
  exact isDyadicBlockSeq_and_dyadicNorm_le_of_top (by norm_num)
    (mul_nonneg hC0 (lpBesovNorm_nonneg _ _ _ _ _ g)) hcd hbd hvan

/-- Partial Littlewood–Paley sum `∑_{n < N} ρ_{n-1}` bundled as a Schwartz function. -/
def lpPartialSchwartz {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (N : ℕ) : 𝓢(CoordinateSpace d, ℂ) :=
  ∑ n ∈ Finset.range N, lpSymbolSchwartz hLP ((n : ℤ) - 1)

private theorem chi_add_rho_eq_chi_smul {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) (ξ : CoordinateSpace d) :
    χ ξ + ϱ ξ = χ (((2 : ℝ) ^ (-1 : ℤ)) • ξ) := by
  have h1 := hLP.2.2.2.2.2.2.2.2 ξ
  have h2 := hLP.2.2.2.2.2.2.2.2 (((2 : ℝ) ^ (-1 : ℤ)) • ξ)
  have htsum : HasSum (fun j : ℕ ↦ ϱ (((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) • ξ))
      (1 - χ ξ - ϱ ξ) := by
    have hs := (hasSum_nat_add_iff' 1).2 h1
    simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, zpow_zero, one_smul] at hs
    exact hs.congr_fun fun _ ↦ rfl
  have htsum2 : HasSum (fun j : ℕ ↦ ϱ (((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) • ξ))
      (1 - χ (((2 : ℝ) ^ (-1 : ℤ)) • ξ)) := by
    refine h2.congr_fun fun j ↦ ?_
    congr 1
    rw [smul_smul, ← zpow_add₀ two_ne_zero]
    congr 2
    omega
  linarith [htsum.unique htsum2]

/-- Scaling identity for `lpPartialSchwartz`: for `1 ≤ N`, `lpPartialSchwartz hLP N ξ` equals
`χ (2^{-(N-1)} ξ)`. -/
theorem coe_lpPartialSchwartz_of_pos {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {N : ℕ} (hN : 1 ≤ N) (ξ : CoordinateSpace d) :
    (lpPartialSchwartz hLP N : CoordinateSpace d → ℂ) ξ =
      (lpSymbolSchwartz hLP (-1) : CoordinateSpace d → ℂ)
        (((2 : ℝ) ^ (-((N : ℤ) - 1))) • ξ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  have hcoe (k : ℕ) : (lpPartialSchwartz hLP (k + 1) : CoordinateSpace d → ℂ) ξ =
      (lpSymbolSchwartz hLP (-1) : CoordinateSpace d → ℂ) (((2 : ℝ) ^ (-(k : ℤ))) • ξ) := by
    induction k with
    | zero => simp [lpPartialSchwartz]
    | succ k ih =>
      rw [lpPartialSchwartz, Finset.sum_range_succ, add_apply, ← lpPartialSchwartz, ih]
      have hk0 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - 1 := by omega
      have hk1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
      rw [coe_lpSymbolSchwartz, coe_lpSymbolSchwartz, coe_lpSymbolSchwartz, lpSymbol_neg_one,
        lpSymbol_neg_one, lpSymbol_of_nonneg χ ϱ hk0, hk1, ← Complex.ofReal_add,
        chi_add_rho_eq_chi_smul hLP, smul_smul, ← zpow_add₀ two_ne_zero,
        show (-1 : ℤ) + -(k : ℤ) = -((k + 1 : ℕ) : ℤ) by omega]
  simpa using hcoe m

/-- Partial sums of `momentBlockSeq hLP k g` equal convolution with
`𝓕⁻ (momentSymbol k (lpPartialSchwartz hLP N))`. -/
theorem sum_momentBlockSeq_eq_conv_lpPartialSchwartz {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) (k : MultiIndex d) {g : CoordinateSpace d → ℂ} {M : ℝ}
    (hg_m : AEStronglyMeasurable g volume) (hg_b : ∀ᵐ t ∂volume, ‖g t‖ ≤ M)
    (N : ℕ) (x : CoordinateSpace d) :
    ∑ n ∈ Finset.range N, momentBlockSeq hLP k g n x =
      ((𝓕⁻ (momentSymbol k (lpPartialSchwartz hLP N)) : 𝓢(CoordinateSpace d, ℂ)) ⋆[
        ContinuousLinearMap.lsmul ℂ ℂ, volume] g) x := by
  have hsum_sym : momentSymbol k (lpPartialSchwartz hLP N) =
      ∑ n ∈ Finset.range N, momentSymbol k (lpSymbolSchwartz hLP ((n : ℤ) - 1)) := by
    rw [lpPartialSchwartz, momentSymbol_sum]
  have hinv_sum (s : Finset ℕ) (σ : ℕ → 𝓢(CoordinateSpace d, ℂ)) :
      𝓕⁻ (∑ n ∈ s, σ n) = ∑ n ∈ s, 𝓕⁻ (σ n) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FourierTransform.fourierInv_add, ih]
  have hint (n : ℕ) : Integrable (fun t : CoordinateSpace d ↦
      ((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP ((n : ℤ) - 1))) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) t * g (x - t)) volume := by
    let K := 𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP ((n : ℤ) - 1)))
    have hae : AEStronglyMeasurable (fun t : CoordinateSpace d ↦ (K : CoordinateSpace d → ℂ) t *
        g (x - t)) volume :=
      K.continuous.aestronglyMeasurable.mul
        (hg_m.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
    have hgb : ∀ᵐ t ∂volume, ‖g (x - t)‖ ≤ M :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hg_b
    refine ((K.integrable.norm).mul_const (max M 0)).mono' hae ?_
    filter_upwards [hgb] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (ht.trans (le_max_left M 0)) (norm_nonneg _)
  rw [hsum_sym, hinv_sum, MeasureTheory.convolution_def]
  have hcoe_sum : ∀ t : CoordinateSpace d,
      ((∑ n ∈ Finset.range N,
          𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP ((n : ℤ) - 1))) :
          𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) t =
        ∑ n ∈ Finset.range N,
          ((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP ((n : ℤ) - 1))) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) t := by
    intro t
    induction Finset.range N using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc ∑ n ∈ Finset.range N, momentBlockSeq hLP k g n x
      = ∑ n ∈ Finset.range N, ∫ t : CoordinateSpace d,
          ((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP ((n : ℤ) - 1))) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) t * g (x - t) ∂volume := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [momentBlockSeq_apply, momentBlock_def, MeasureTheory.convolution_def]
        simp [ContinuousLinearMap.lsmul_apply]
    _ = ∫ t : CoordinateSpace d, ∑ n ∈ Finset.range N,
          ((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP ((n : ℤ) - 1))) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) t * g (x - t) ∂volume :=
        (integral_finsetSum (Finset.range N) fun n _ ↦ hint n).symm
    _ = ∫ t : CoordinateSpace d,
          (((∑ n ∈ Finset.range N,
            𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP ((n : ℤ) - 1))) :
            𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) t) * g (x - t) ∂volume := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        rw [hcoe_sum t, Finset.sum_mul]

/-- Uniform exponential decay of partial sums of `momentBlockSeq hLP k g` when `1 ≤ N`. -/
theorem norm_sum_momentBlockSeq_le {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    (k : MultiIndex d) {g : CoordinateSpace d → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg_m : AEStronglyMeasurable g volume) (hg_b : ∀ᵐ t ∂volume, ‖g t‖ ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (x : CoordinateSpace d) :
    ‖∑ n ∈ Finset.range N, momentBlockSeq hLP k g n x‖ ≤
      (2 : ℝ) ^ (-(((N : ℤ) - 1 : ℝ) * k.degree)) *
        (∫ z : CoordinateSpace d,
          ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP (-1))) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) z‖ ∂volume) * M := by
  rw [sum_momentBlockSeq_eq_conv_lpPartialSchwartz hLP k hg_m hg_b N x]
  have hbd := norm_partialDeriv_schwartz_convolution_le
    (𝓕⁻ (momentSymbol k (lpPartialSchwartz hLP N))) hg_m hg_b 0 x
  simp only [partialDeriv_zero, max_eq_left hM] at hbd
  refine hbd.trans ?_
  rw [integral_norm_fourierInv_momentSymbol_comp_smul k (zpow_pos two_pos _)
    (coe_lpPartialSchwartz_of_pos hLP hN)]
  have hpow : ((2 : ℝ) ^ (-((N : ℤ) - 1))) ^ k.degree =
      (2 : ℝ) ^ (-(((N : ℤ) - 1 : ℝ) * k.degree)) := by
    rw [← Real.rpow_intCast (2 : ℝ), ← Real.rpow_mul_natCast zero_le_two]
    congr 1; push_cast; ring
  rw [hpow]

/-- Uniform convergence of `∑_{n < N} Δ_{n-1}^k g → 0` for `k ≠ 0`. -/
theorem tendsto_sum_momentBlockSeq_uniform {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {k : MultiIndex d} (hk : k ≠ 0) {g : CoordinateSpace d → ℂ}
    {M : ℝ} (hM : 0 ≤ M) (hg_m : AEStronglyMeasurable g volume)
    (hg_b : ∀ᵐ t ∂volume, ‖g t‖ ≤ M) (x : CoordinateSpace d) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, momentBlockSeq hLP k g n x) atTop (𝓝 0) := by
  have hk_pos : 0 < k.degree := by
    by_contra! h0
    exact hk (MultiIndex.degree_eq_zero_iff.1 (Nat.eq_zero_of_le_zero h0))
  let I₁ : ℝ := ∫ z : CoordinateSpace d,
    ‖((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP (-1))) : 𝓢(CoordinateSpace d, ℂ)) :
      CoordinateSpace d → ℂ) z‖ ∂volume
  have hr : (2 : ℝ) ^ (-(k.degree : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (Nat.cast_pos.2 hk_pos))
  have hlim : Tendsto (fun N : ℕ ↦ ((2 : ℝ) ^ (k.degree : ℝ) * I₁ * M) *
      ((2 : ℝ) ^ (-(k.degree : ℝ))) ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  refine (norm_sum_momentBlockSeq_le hLP k hM hg_m hg_b hN x).trans_eq ?_
  calc (2 : ℝ) ^ (-(((N : ℤ) - 1 : ℝ) * (k.degree : ℝ))) * I₁ * M
      = (2 : ℝ) ^ ((k.degree : ℝ) + -(k.degree : ℝ) * (N : ℝ)) * I₁ * M := by
          congr 3; push_cast; ring
    _ = ((2 : ℝ) ^ (k.degree : ℝ) * (2 : ℝ) ^ (-(k.degree : ℝ) * (N : ℝ))) * I₁ * M := by
          rw [Real.rpow_add two_pos]
    _ = (2 : ℝ) ^ (k.degree : ℝ) * I₁ * M * ((2 : ℝ) ^ (-(k.degree : ℝ))) ^ N := by
          rw [← Real.rpow_mul_natCast zero_le_two]; ring

/-- Vanishing of the canonical sum `dyadicSum (momentBlockSeq hLP k (besovRep hLP hβ hg)) = 0`
whenever `k ≠ 0`. -/
theorem dyadicSum_momentBlockSeq_eq_zero {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {β : ℝ} (hβ : 0 < β) {k : MultiIndex d} (hk : k ≠ 0)
    {g : 𝓢'(CoordinateSpace d, ℂ)} (hg : MemLPBesov χ ϱ β ∞ ∞ g) :
    dyadicSum (momentBlockSeq hLP k (besovRep hLP hβ hg)) = 0 := by
  ext x
  have hseq := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg |>.1
  have hβk : 0 < β + k.degree := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
  have hr : (2 : ℝ) ^ (-(β + k.degree)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hβk)
  have hsum : Summable fun j : ℕ ↦ momentBlockSeq hLP k (besovRep hLP hβ hg) j x := by
    refine ((summable_geometric_of_lt_one (by positivity) hr).mul_left
      (dyadicNorm (β + k.degree) ∞ ∞
        (momentBlockSeq hLP k (besovRep hLP hβ hg)))).of_norm_bounded fun j ↦ ?_
    refine (norm_dyadicBlock_le hseq j x).trans_eq ?_
    rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-(β + k.degree)) (j : ℝ), mul_neg, mul_comm]
  have hhs : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, momentBlockSeq hLP k (besovRep hLP hβ hg) j x)
      atTop (𝓝 (dyadicSum (momentBlockSeq hLP k (besovRep hLP hβ hg)) x)) := by
    rw [dyadicSum_apply]
    exact hsum.hasSum.tendsto_sum_nat
  obtain ⟨hmem_rep, _⟩ := memLp_besovRep_and_toDistr_eq hLP hβ hg
  have hzero := tendsto_sum_momentBlockSeq_uniform hLP hk
    (norm_nonneg (hmem_rep.toLp (besovRep hLP hβ hg))) hmem_rep.aestronglyMeasurable
    (besovRep_ae_norm_le hβ hg hmem_rep) x
  exact tendsto_nhds_unique hhs hzero

/-- Distributional vanishing `∑_{j < N} Δ_{j-1}^k g → 0` in `𝓢'` whenever `k ≠ 0` and
`g ∈ B^β_{∞, ∞}` (`β > 0`). -/
theorem tendsto_sum_momentBlockDistr_zero {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {β : ℝ} (hβ : 0 < β) {k : MultiIndex d} (hk : k ≠ 0)
    {g : 𝓢'(CoordinateSpace d, ℂ)} (hg : MemLPBesov χ ϱ β ∞ ∞ g) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, momentBlockDistr hLP ((j : ℤ) - 1) k g)
      atTop (𝓝 0) := by
  have hseq := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg |>.1
  have hβk : 0 < β + k.degree := add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
  have hlim := tendsto_sum_dyadicBlock_toDistr hβk hseq
  have hsum0 : dyadicSumLp hβk hseq = 0 :=
    Lp.ext ((dyadicSumLp_ae_eq hβk hseq).trans (by
      rw [dyadicSum_momentBlockSeq_eq_zero hLP hβ hk hg]; exact (Lp.coeFn_zero ℂ ∞ volume).symm))
  rw [hsum0, Lp.toTemperedDistribution_zero] at hlim
  refine hlim.congr fun N ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨hmem_rep, _⟩ := memLp_besovRep_and_toDistr_eq hLP hβ hg
  have hm := memLp_momentBlock hLP ((j : ℤ) - 1) k hmem_rep
  have hblk : dyadicBlockLp hseq j =
      hm.toLp (momentBlock hLP ((j : ℤ) - 1) k (besovRep hLP hβ hg)) :=
    Lp.ext ((dyadicBlockLp_ae_eq hseq j).trans hm.coeFn_toLp.symm)
  rw [hblk, momentBlock_besovRep_toDistr hLP hβ hg _ k hm]

end MomentBlockEstimates

end Papers.arxiv_2409_10817
