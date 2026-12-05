module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.RelativeSmooth
import PaperLib.Optimization.FirstOrder.DescentRecurrence
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Relative Coordinate Descent: Limit Points and `q`-Growth / KL Convergence

This module formalizes Subsection 5.2 (`Relative coordinate descent: q-growth case`, lines
1715–1809) of Chorobura and Necoara, *Coordinate descent methods beyond smoothness and
separability* (`arXiv:2401.04640`).

## Main declarations

- `clusterPts`, `isCompact_and_nonempty_clusterPts_of_isBounded`,
  `tendsto_infDist_clusterPts_of_isBounded`, `rrcdIter_dualWeightedNorm_tendsto_zero_ae`,
  `lemma_rrcd_kl_limitPts`: Lemma 4 (`LemmaKL`), almost-sure convergence and optimality of cluster
  points for bounded RRCD trajectories.
- `klBarSet`, `dualNormLowerConst`, `kl_of_convex_qgrowth`, `weighted_kl_of_convex_qgrowth`:
  local KL neighborhood `X̄` and deduction of the Euclidean and dual-weighted Kurdyka–Łojasiewicz
  inequalities (`KL:alpha`) from convex functional `q`-growth.
- `theorem_rrcd_kl_egorov_step`, `theorem_rrcd_kl`: Theorem 11 (`the:KL`, `eq:139`, `eq:29`,
  `ineq:KL`), Egorov uniform localization and high-probability linear contraction up to a
  `O(√δ)` floor.

## Source correspondence

- `Revision1-COAP.tex`, Subsection 5.2 (lines 1715–1809).
-/

public section

namespace Papers.arxiv_2401_04640

open MeasureTheory ProbabilityTheory Filter Topology PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace BigOperators ENNReal

private lemma integral_const_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) : ∫ _ : Ω, c ∂μ = c := by
  rw [integral_const, probReal_univ, one_smul]

private lemma erealMinimizers_coe_eq_minimizers {n : ℕ} (F : Euc n → ℝ) :
    erealMinimizers (fun x ↦ (F x : EReal)) = minimizers F := by
  ext x
  exact ⟨fun h y _ ↦ EReal.coe_le_coe_iff.mp (h y),
    fun h y ↦ EReal.coe_le_coe_iff.mpr (h (Set.mem_univ y))⟩

private lemma integrable_comp_rrcdIter {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob) (P : BlockPartition n N)
    (stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i)) (x₀ : Euc n) (g : Euc n → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ g (rrcdIter P stepDir x₀ idx k ω)) μ :=
  integrable_comp_randIterate hs (rrcdStep P stepDir) x₀ g k

private lemma stronglyMeasurable_comp_rrcdIter {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {idx : ℕ → Ω → Fin N} (hmeas : ∀ k, Measurable (idx k)) (P : BlockPartition n N)
    (stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i)) (x₀ : Euc n) (g : Euc n → ℝ) (k : ℕ) :
    StronglyMeasurable (fun ω ↦ g (rrcdIter P stepDir x₀ idx k ω)) :=
  stronglyMeasurable_comp_randIterate hmeas (rrcdStep P stepDir) x₀ g k

section KLConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
  {P : BlockPartition n N} {F φ : Euc n → ℝ} {L H : Fin N → ℝ} {x₀ : Euc n} {S : Set (Euc n)}
  {α FStar : ℝ} {μ : Measure Ω} {idx : ℕ → Ω → Fin N}
  {stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i)}

/-- Set of cluster (limit) points `X(x_0)` of a trajectory `u : ℕ → Euc n`. -/
def clusterPts {m : ℕ} (u : ℕ → Euc m) : Set (Euc m) :=
  {y | MapClusterPt y atTop u}

lemma clusterPts_eq_iInter_closure {m : ℕ} (u : ℕ → Euc m) :
    clusterPts u = ⋂ i : ℕ, closure (u '' Set.Ici i) := by
  ext y; simp [clusterPts, mapClusterPt_atTop_iff_forall_mem_closure]

/-- Every bounded sequence in `ℝ^n` has a nonempty compact set of cluster points. -/
theorem isCompact_and_nonempty_clusterPts_of_isBounded {m : ℕ} {u : ℕ → Euc m}
    (hbdd : Bornology.IsBounded (Set.range u)) :
    IsCompact (clusterPts u) ∧ (clusterPts u).Nonempty := by
  have hsub : clusterPts u ⊆ closure (Set.range u) := fun y hy ↦ by
    rw [clusterPts_eq_iInter_closure] at hy
    exact closure_mono (Set.image_subset_range u (Set.Ici 0)) (Set.mem_iInter.mp hy 0)
  have hcl : IsClosed (clusterPts u) := by
    rw [clusterPts_eq_iInter_closure]; exact isClosed_iInter fun _ ↦ isClosed_closure
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ :=
    tendsto_subseq_of_bounded hbdd (fun k ↦ Set.mem_range_self k)
  exact ⟨hbdd.isCompact_closure.of_isClosed_subset hcl hsub,
    ⟨y, hφ_tend.mapClusterPt.of_comp hφ_mono.tendsto_atTop⟩⟩

/-- Distance from a bounded sequence in `ℝ^n` to its cluster-point set vanishes. -/
theorem tendsto_infDist_clusterPts_of_isBounded {m : ℕ} {u : ℕ → Euc m}
    (hbdd : Bornology.IsBounded (Set.range u)) :
    Tendsto (fun k ↦ Metric.infDist (u k) (clusterPts u)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
  have hfreq : ∃ᶠ k in atTop, ε ≤ Metric.infDist (u k) (clusterPts u) := by
    rw [Filter.frequently_atTop]; intro M; rcases hnot M with ⟨k, hk, hdist⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdist
    exact ⟨k, hk, hdist⟩
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨y, _, ψ, hψ_mono, hψ_tend⟩ := tendsto_subseq_of_bounded hbdd (fun j ↦ ⟨φ j, rfl⟩)
  have hy_mem : y ∈ clusterPts u :=
    hψ_tend.mapClusterPt.of_comp (hφ_mono.comp hψ_mono).tendsto_atTop
  rcases Metric.tendsto_atTop.mp (tendsto_iff_dist_tendsto_zero.mp hψ_tend) ε hε with ⟨M, hM⟩
  have hlt := hM M le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
  dsimp only [Function.comp_apply] at hlt
  linarith [Metric.infDist_le_dist_of_mem hy_mem (x := u (φ (ψ M))), hφ_ge (ψ M)]

/-- Almost-sure convergence `‖∇F(x_k)‖_{1-α}^* → 0` for RRCD via telescoping + Tonelli. -/
theorem rrcdIter_dualWeightedNorm_tendsto_zero_ae (hA : IsRelSmoothAssump P F φ L H x₀ S)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (hs : IsCoordSampler μ idx (coordProb L α))
    (hFStar : ∃ xStar ∈ minimizers F, F xStar = FStar) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ P.dualWeightedNorm L (1 - α)
      (gradient F (rrcdIter P stepDir x₀ idx k ω))) atTop (𝓝 0) := by
  have := hs.isProb
  rcases hFStar with ⟨xOpt, hxOpt_min, hxOpt_val⟩
  have hFStar_le : ∀ z : Euc n, FStar ≤ F z := fun z ↦ hxOpt_val ▸ hxOpt_min (Set.mem_univ z)
  have hC_pos : 0 < rrcdConst L H α := rrcdConst_pos hA.relSmooth.1 hA.block_lip_φ.1 α
  let g : ℕ → Ω → ℝ := fun k ω ↦
    P.dualWeightedNormSq L (1 - α) (gradient F (rrcdIter P stepDir x₀ idx k ω))
  have hg_nn : ∀ k ω, 0 ≤ g k ω := fun k ω ↦ P.dualWeightedNormSq_nonneg hA.relSmooth.1 (1 - α) _
  have hsum_le : ∀ K : ℕ,
      ∑ k ∈ Finset.range K, ∫ ω, g k ω ∂μ ≤ (F x₀ - FStar) / rrcdConst L H α := by
    intro K; refine (le_div_iff₀' hC_pos).mpr ?_; rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range K, rrcdConst L H α * ∫ ω, g k ω ∂μ
        ≤ ∑ k ∈ Finset.range K, ((∫ ω, F (rrcdIter P stepDir x₀ idx k ω) ∂μ) -
            ∫ ω, F (rrcdIter P stepDir x₀ idx (k + 1) ω) ∂μ) :=
          Finset.sum_le_sum fun k _ ↦ by linarith [lemma_rrcd_expected_descent hA hsol hs k]
      _ = (∫ ω, F (rrcdIter P stepDir x₀ idx 0 ω) ∂μ) -
            ∫ ω, F (rrcdIter P stepDir x₀ idx K ω) ∂μ :=
          Finset.sum_range_sub' (fun k ↦ ∫ ω, F (rrcdIter P stepDir x₀ idx k ω) ∂μ) K
      _ ≤ F x₀ - FStar := by
          have h0 : ∫ ω, F (rrcdIter P stepDir x₀ idx 0 ω) ∂μ = F x₀ := by simp
          have hK : FStar ≤ ∫ ω, F (rrcdIter P stepDir x₀ idx K ω) ∂μ :=
            (integral_const_prob FStar).symm.trans_le (integral_mono (integrable_const FStar)
              (integrable_comp_rrcdIter hs P stepDir x₀ F K) fun ω ↦ hFStar_le _)
          linarith
  have hmeas_g : ∀ k, Measurable (fun ω ↦ ENNReal.ofReal (g k ω)) := fun k ↦
    (stronglyMeasurable_comp_rrcdIter hs.measurable P stepDir x₀
      (fun z ↦ P.dualWeightedNormSq L (1 - α) (gradient F z)) k).measurable.ennreal_ofReal
  have htsum_lt : ∫⁻ ω, (∑' k, ENNReal.ofReal (g k ω)) ∂μ < ⊤ := by
    rw [lintegral_tsum (fun k ↦ (hmeas_g k).aemeasurable)]
    refine (ENNReal.tsum_le_of_sum_range_le
      (c := ENNReal.ofReal ((F x₀ - FStar) / rrcdConst L H α)) fun K ↦ ?_).trans_lt
      ENNReal.ofReal_lt_top
    have heq : ∀ k, ∫⁻ ω, ENNReal.ofReal (g k ω) ∂μ = ENNReal.ofReal (∫ ω, g k ω ∂μ) := fun k ↦
      (ofReal_integral_eq_lintegral_ofReal
        (integrable_comp_rrcdIter hs P stepDir x₀
          (fun z ↦ P.dualWeightedNormSq L (1 - α) (gradient F z)) k)
        (Eventually.of_forall fun ω ↦ hg_nn k ω)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ integral_nonneg (hg_nn k))]
    exact ENNReal.ofReal_le_ofReal (hsum_le K)
  filter_upwards [ae_lt_top (Measurable.tsum hmeas_g) htsum_lt.ne] with ω hω
  have hsumm : Summable (fun k ↦ g k ω) := by
    convert ENNReal.summable_toReal hω.ne using 1
    ext k; exact (ENNReal.toReal_ofReal (hg_nn k ω)).symm
  have hsqrt : (fun k ↦ P.dualWeightedNorm L (1 - α)
      (gradient F (rrcdIter P stepDir x₀ idx k ω))) = fun k ↦ Real.sqrt (g k ω) :=
    funext fun _ ↦ rfl
  rw [hsqrt]
  simpa only [Real.sqrt_zero, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsumm.tendsto_atTop_zero

/-- Lemma 4 (`LemmaKL`, lines 1724–1727): if the RRCD sequence is bounded along each trajectory
and Assumption 5 holds, then:
1. `X(x_0)(ω)` is compact and nonempty for every `ω`,
2. Almost surely, `F(x_k) → F*`, `‖∇F(x_k)‖_{1-α}^* → 0`, `dist(x_k, X*) → 0`, and every cluster
   point `y ∈ X(x_0)(ω)` satisfies `F(y) = F*` and `∇F(y) = 0`. -/
theorem lemma_rrcd_kl_limitPts (hA : IsRelSmoothAssump P F φ L H x₀ S)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (hs : IsCoordSampler μ idx (coordProb L α))
    (hFStar : ∃ xStar ∈ minimizers F, F xStar = FStar)
    (hbdd : ∀ ω, Bornology.IsBounded (Set.range (fun k ↦ rrcdIter P stepDir x₀ idx k ω))) :
    (∀ ω, IsCompact (clusterPts (fun k ↦ rrcdIter P stepDir x₀ idx k ω)) ∧
      (clusterPts (fun k ↦ rrcdIter P stepDir x₀ idx k ω)).Nonempty) ∧
    (∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ F (rrcdIter P stepDir x₀ idx k ω)) atTop (𝓝 FStar) ∧
      Tendsto (fun k ↦ P.dualWeightedNorm L (1 - α)
        (gradient F (rrcdIter P stepDir x₀ idx k ω))) atTop (𝓝 0) ∧
      (∀ y ∈ clusterPts (fun k ↦ rrcdIter P stepDir x₀ idx k ω),
        F y = FStar ∧ gradient F y = 0) ∧
      Tendsto (fun k ↦ Metric.infDist (rrcdIter P stepDir x₀ idx k ω) (minimizers F))
        atTop (𝓝 0)) := by
  rcases hFStar with ⟨xOpt, hxOpt_min, hxOpt_val⟩
  have hFStar_le : ∀ z : Euc n, FStar ≤ F z := fun z ↦ hxOpt_val ▸ hxOpt_min (Set.mem_univ z)
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hA.relSmooth.2.1 z).hasGradientAt)).mp hA.convex_F
  let M_L : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦ (L i) ^ (1 - α))
  have hML_pos : 0 < M_L := (Real.rpow_pos_of_pos (hA.relSmooth.1 0) _).trans_le
    (Finset.le_sup' (fun i : Fin N ↦ (L i) ^ (1 - α)) (Finset.mem_univ 0))
  have hW_le : ∀ v : Euc n, P.weightedNorm L (1 - α) v ≤ Real.sqrt M_L * ‖v‖ := fun v ↦ by
    have hsq : P.weightedNorm L (1 - α) v ^ 2 ≤ (Real.sqrt M_L * ‖v‖) ^ 2 := by
      rw [P.weightedNorm_sq hA.relSmooth.1, mul_pow, Real.sq_sqrt hML_pos.le,
        P.weightedNormSq_def, P.norm_sq_eq_sum_proj, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun j : Fin N ↦ (L j) ^ (1 - α)) (Finset.mem_univ i)) (sq_nonneg _)
    nlinarith [P.weightedNorm_nonneg L (1 - α) v, mul_nonneg (Real.sqrt_nonneg M_L) (norm_nonneg v)]
  refine ⟨fun ω ↦ isCompact_and_nonempty_clusterPts_of_isBounded (hbdd ω), ?_⟩
  filter_upwards [rrcdIter_dualWeightedNorm_tendsto_zero_ae hA hsol hs ⟨xOpt, hxOpt_min, hxOpt_val⟩]
    with ω hgrad_tend
  obtain ⟨M, hM⟩ := (hbdd ω).subset_closedBall (0 : Euc n)
  let Rω : ℝ := Real.sqrt M_L * (max M 0 + ‖xOpt‖)
  have hF_tend : Tendsto (fun k ↦ F (rrcdIter P stepDir x₀ idx k ω)) atTop (𝓝 FStar) := by
    have hgap_tend : Tendsto (fun k ↦ F (rrcdIter P stepDir x₀ idx k ω) - FStar) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ sub_nonneg.mpr (hFStar_le _)) (fun k ↦ ?_)
        (by simpa using hgrad_tend.const_mul Rω)
      let z := rrcdIter P stepDir x₀ idx k ω
      have hz_norm : ‖z‖ ≤ max M 0 := by
        have h1 : dist z 0 ≤ M := Metric.mem_closedBall.mp (hM ⟨k, rfl⟩)
        rw [dist_zero_right] at h1; exact h1.trans (le_max_left M 0)
      have hdist : P.weightedNorm L (1 - α) (z - xOpt) ≤ Rω :=
        (hW_le _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le z xOpt).trans (by linarith))
          (Real.sqrt_nonneg _))
      have ht := htan z (Set.mem_univ _) xOpt (Set.mem_univ _)
      rw [show ⟪gradient F z, xOpt - z⟫ = -⟪gradient F z, z - xOpt⟫ by
        rw [← neg_sub z xOpt, inner_neg_right], hxOpt_val] at ht
      have hcs := P.inner_le_dualWeightedNorm_mul_weightedNorm hA.relSmooth.1 (1 - α)
        (gradient F z) (z - xOpt)
      nlinarith [P.dualWeightedNorm_nonneg L (1 - α) (gradient F z)]
    simpa using hgap_tend.add_const FStar
  have hclust_opt : ∀ y ∈ clusterPts (fun k ↦ rrcdIter P stepDir x₀ idx k ω),
      F y = FStar ∧ gradient F y = 0 := fun y hy ↦ by
    obtain ⟨φ, hφ_mono, hφ_tend⟩ := hy.tendsto_subseq
    have hFy : F y = FStar := tendsto_nhds_unique
      ((hA.relSmooth.2.1.continuous.tendsto y).comp hφ_tend) (hF_tend.comp hφ_mono.tendsto_atTop)
    exact ⟨hFy, (isMinOn_iff_gradient_eq_zero_of_convexOn hA.convex_F
      (fun z ↦ (hA.relSmooth.2.1 z).hasGradientAt) y).mp (fun z _ ↦ hFy ▸ hFStar_le z)⟩
  have hclust_sub : clusterPts (fun k ↦ rrcdIter P stepDir x₀ idx k ω) ⊆ minimizers F :=
    fun y hy z _ ↦ (hclust_opt y hy).1 ▸ hFStar_le z
  exact ⟨hF_tend, hgrad_tend, hclust_opt,
    squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun k ↦ Metric.infDist_le_infDist_of_subset hclust_sub
        (isCompact_and_nonempty_clusterPts_of_isBounded (hbdd ω)).2)
      (tendsto_infDist_clusterPts_of_isBounded (hbdd ω))⟩

/-- Local KL neighborhood `X̄ = {x | 0 < F(x) - F* < r} ∩ {x | dist(x, X*) ≤ γ}` (line 1719). -/
def klBarSet {m : ℕ} (F : Euc m → ℝ) (FStar r γ : ℝ) : Set (Euc m) :=
  {x | FStar < F x ∧ F x < FStar + r ∧ Metric.infDist x (minimizers F) ≤ γ}

@[simp]
lemma mem_klBarSet {m : ℕ} {F : Euc m → ℝ} {FStar r γ : ℝ} {x : Euc m} :
    x ∈ klBarSet F FStar r γ ↔
      FStar < F x ∧ F x < FStar + r ∧ Metric.infDist x (minimizers F) ≤ γ := Iff.rfl

/-- Equivalence constant transferring Euclidean norm to dual weighted norm `‖·‖_{1-α}^*`:
`c_α = (min_i L_i^{-(1-α)})^{1/2}`. -/
noncomputable def dualNormLowerConst {M : ℕ} [NeZero M] (L : Fin M → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin M ↦ (L i) ^ (-(1 - α))))

lemma dualNormLowerConst_pos {M : ℕ} [NeZero M] {L : Fin M → ℝ} (hL : ∀ i, 0 < L i) (α : ℝ) :
    0 < dualNormLowerConst L α := by
  unfold dualNormLowerConst
  exact Real.sqrt_pos.mpr ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun i _ ↦ Real.rpow_pos_of_pos (hL i) _)

lemma dualNormLowerConst_mul_norm_le (hL : ∀ i, 0 < L i) (g : Euc n) :
    dualNormLowerConst L α * ‖g‖ ≤ P.dualWeightedNorm L (1 - α) g := by
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin N ↦ (L i) ^ (-(1 - α)))
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun i _ ↦ Real.rpow_pos_of_pos (hL i) _
  have hsq : (dualNormLowerConst L α * ‖g‖) ^ 2 ≤ P.dualWeightedNorm L (1 - α) g ^ 2 := by
    rw [mul_pow, dualNormLowerConst, Real.sq_sqrt hm_pos.le, P.dualWeightedNorm_sq hL,
      P.dualWeightedNormSq_eq_weightedNormSq_neg, P.weightedNormSq_def, P.norm_sq_eq_sum_proj,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le (fun j : Fin N ↦ (L j) ^ (-(1 - α))) (Finset.mem_univ i)) (sq_nonneg _)
  nlinarith [dualNormLowerConst_pos hL α, norm_nonneg g, P.dualWeightedNorm_nonneg L (1 - α) g]

/-- Convex `q`-growth implies the Kurdyka–Łojasiewicz inequality (`BolNgu:16`, lines 1721 & 1752):
`(κ / q)^{1/q} (F(x) - F*)^{(q - 1) / q} ≤ ‖∇F(x)‖`. -/
theorem kl_of_convex_qgrowth {κ q : ℝ} {X : Set (Euc n)}
    (hconv : ConvexOn ℝ Set.univ F) (hdiff : Differentiable ℝ F)
    (hFStar : ∃ xStar ∈ minimizers F, F xStar = FStar)
    (hq : HasFunctionalQGrowthOn (fun x ↦ (F x : EReal)) FStar X κ q)
    {x : Euc n} (hx : x ∈ X) (hgt : FStar < F x) :
    (κ / q) ^ (1 / q) * (F x - FStar) ^ ((q - 1) / q) ≤ ‖gradient F x‖ := by
  rcases hFStar with ⟨xOpt, hxOpt_min, hxOpt_val⟩
  have hFStar_le : ∀ z : Euc n, FStar ≤ F z := fun z ↦ hxOpt_val ▸ hxOpt_min (Set.mem_univ z)
  have hmin_eq_sub : minimizers F = {z | F z ≤ FStar} := by
    ext z; exact ⟨fun h ↦ hxOpt_val ▸ h (Set.mem_univ xOpt), fun h w _ ↦ h.trans (hFStar_le w)⟩
  have hmin_cl : IsClosed (minimizers F) :=
    hmin_eq_sub ▸ isClosed_le hdiff.continuous continuous_const
  have hmin_conv : Convex ℝ (minimizers F) := by simpa [hmin_eq_sub] using hconv.convex_le FStar
  rcases exists_isEuclProj ⟨xOpt, hxOpt_min⟩ hmin_cl hmin_conv x with ⟨xBar, hxBar⟩
  have hgrow := EReal.coe_le_coe_iff.mp
    (hq.2.2.2 x hx xBar (by rwa [erealMinimizers_coe_eq_minimizers]))
  have hκ : 0 < κ := hq.1
  have hq_pos : 0 < q := by linarith [hq.2.1.1]
  have hgap_pos : 0 < F x - FStar := sub_pos.mpr hgt
  have hnorm_pow : ‖x - xBar‖ ^ q ≤ (q / κ) * (F x - FStar) := by
    calc ‖x - xBar‖ ^ q = (q / κ) * ((κ / q) * ‖x - xBar‖ ^ q) := by field_simp [hκ.ne', hq_pos.ne']
      _ ≤ (q / κ) * (F x - FStar) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hnorm_le : ‖x - xBar‖ ≤ (q / κ) ^ (1 / q) * (F x - FStar) ^ (1 / q) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) q) hnorm_pow
      (by positivity : (0 : ℝ) ≤ 1 / q)
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hgap_pos.le] at hpow
    exact hpow
  have hFxBar : F xBar = FStar :=
    le_antisymm (hxOpt_val ▸ hxBar.1 (Set.mem_univ xOpt)) (hFStar_le xBar)
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hdiff z).hasGradientAt)).mp hconv x (Set.mem_univ _) xBar (Set.mem_univ _)
  rw [show ⟪gradient F x, xBar - x⟫ = -⟪gradient F x, x - xBar⟫ by
    rw [← neg_sub x xBar, inner_neg_right], hFxBar] at htan
  have hcomb : F x - FStar ≤ ‖gradient F x‖ * ((q / κ) ^ (1 / q) * (F x - FStar) ^ (1 / q)) :=
    ((by linarith : F x - FStar ≤ ⟪gradient F x, x - xBar⟫).trans (real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _))
  have hlhs_eq : (κ / q) ^ (1 / q) * (F x - FStar) ^ ((q - 1) / q) =
      (F x - FStar) / ((q / κ) ^ (1 / q) * (F x - FStar) ^ (1 / q)) := by
    rw [show (κ / q) ^ (1 / q) = ((q / κ) ^ (1 / q))⁻¹ by
      rw [← Real.inv_rpow (by positivity), inv_div],
      show (F x - FStar) ^ ((q - 1) / q) = (F x - FStar) / (F x - FStar) ^ (1 / q) by
        rw [show (q - 1) / q = 1 - 1 / q by field_simp [hq_pos.ne'], Real.rpow_sub hgap_pos,
          Real.rpow_one]]
    ring
  rw [hlhs_eq]; exact (div_le_iff₀ (by positivity)).mpr hcomb

/-- Weighted KL inequality (`KL:alpha`, line 1738) deduced from convex `q`-growth:
`μ_α (F(x) - F*)^p ≤ ‖∇F(x)‖_{1-α}^*` with `μ_α = c_α (κ / q)^{1/q}` and `p = (q - 1) / q`. -/
theorem weighted_kl_of_convex_qgrowth {κ q : ℝ} {X : Set (Euc n)}
    (hL : ∀ i, 0 < L i) (hconv : ConvexOn ℝ Set.univ F) (hdiff : Differentiable ℝ F)
    (hFStar : ∃ xStar ∈ minimizers F, F xStar = FStar)
    (hq : HasFunctionalQGrowthOn (fun x ↦ (F x : EReal)) FStar X κ q)
    {x : Euc n} (hx : x ∈ X) (hgt : FStar < F x) :
    (dualNormLowerConst L α * (κ / q) ^ (1 / q)) * (F x - FStar) ^ ((q - 1) / q) ≤
      P.dualWeightedNorm L (1 - α) (gradient F x) := by
  calc (dualNormLowerConst L α * (κ / q) ^ (1 / q)) * (F x - FStar) ^ ((q - 1) / q)
      = dualNormLowerConst L α * ((κ / q) ^ (1 / q) * (F x - FStar) ^ ((q - 1) / q)) := by ring
    _ ≤ dualNormLowerConst L α * ‖gradient F x‖ :=
        mul_le_mul_of_nonneg_left (kl_of_convex_qgrowth hconv hdiff hFStar hq hx hgt)
          (dualNormLowerConst_pos hL α).le
    _ ≤ P.dualWeightedNorm L (1 - α) (gradient F x) :=
        dualNormLowerConst_mul_norm_le hL (gradient F x)

private lemma exists_segment_kl_near {xOpt : Euc n} {r γ : ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hdiff : Differentiable ℝ F)
    (hxOpt : xOpt ∈ minimizers F) (hxOpt_val : F xOpt = FStar) (hr : 0 < r) (hγ : 0 < γ)
    (hgt : FStar < F x₀) :
    ∃ z₀ ∈ minimizers F,
      ∀ ε > 0, ∃ z ∈ levelSet F x₀, z ∈ klBarSet F FStar r γ ∧ dist z z₀ < ε := by
  have hFStar_le : ∀ z : Euc n, FStar ≤ F z := fun z ↦ hxOpt_val ▸ hxOpt (Set.mem_univ z)
  let seg : ℝ → Euc n := fun t ↦ (1 - t) • xOpt + t • x₀
  have hseg_cont : Continuous (F ∘ seg) := hdiff.continuous.comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | F (seg t) ≤ FStar}
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := (isClosed_Icc.inter (isClosed_le hseg_cont continuous_const)).csSup_mem
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg, hxOpt_val]⟩ hT_bdd
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦ by
    have := ht₀_mem.2; rw [h1] at this; simp [seg] at this; linarith
  have hseg_t₀_min : seg t₀ ∈ minimizers F := fun w _ ↦ ht₀_mem.2.trans (hFStar_le w)
  have hseg_t₀_val : F (seg t₀) = FStar := le_antisymm ht₀_mem.2 (hFStar_le _)
  have hF_ev : ∀ᶠ s in 𝓝 t₀, dist (F (seg s)) FStar < r :=
    Metric.tendsto_nhds.mp (hseg_t₀_val ▸ hseg_cont.tendsto t₀) r hr
  rcases Metric.eventually_nhds_iff.mp hF_ev with ⟨δ₁, hδ₁, hF_near⟩
  refine ⟨seg t₀, hseg_t₀_min, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (min (1 - t₀) (δ₁ / 2)) (min γ ε / (‖x₀ - xOpt‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  let t : ℝ := t₀ + δ / 2
  have ht_gt : t₀ < t := by dsimp only [t]; linarith
  have ht_le1 : t ≤ 1 := by
    have : δ ≤ 1 - t₀ := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [t]; linarith
  have ht_nn : 0 ≤ t := ht₀_mem.1.1.trans ht_gt.le
  have hFt_gt : FStar < F (seg t) := by
    by_contra hle; push Not at hle
    exact not_lt.mpr (le_csSup hT_bdd ⟨⟨ht_nn, ht_le1⟩, hle⟩) ht_gt
  have hFt_lt : F (seg t) < FStar + r := by
    have h1 : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := hF_near (by
      rw [Real.dist_eq, show t - t₀ = δ / 2 by dsimp only [t]; ring,
        abs_of_pos (half_pos hδ_pos)]; linarith)
    rw [Real.dist_eq] at h2; linarith [(abs_lt.mp h2).2]
  have hdist_z₀ : dist (seg t) (seg t₀) < min γ ε := by
    have h2 : δ * (‖x₀ - xOpt‖ + 1) ≤ min γ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    rw [dist_eq_norm, show seg t - seg t₀ = (δ / 2) • (x₀ - xOpt) by dsimp only [seg, t]; module,
      norm_smul, Real.norm_of_nonneg (half_pos hδ_pos).le]
    nlinarith [norm_nonneg (x₀ - xOpt)]
  have hmem_lev : seg t ∈ levelSet F x₀ := by
    have hc := hconv.2 (Set.mem_univ xOpt) (Set.mem_univ x₀) (by linarith : 0 ≤ 1 - t) ht_nn
      (by ring)
    simp only [smul_eq_mul, hxOpt_val] at hc
    change F ((1 - t) • xOpt + t • x₀) ≤ F x₀; nlinarith
  exact ⟨seg t, hmem_lev, ⟨hFt_gt, hFt_lt,
    (Metric.infDist_le_dist_of_mem hseg_t₀_min).trans (hdist_z₀.le.trans (min_le_left _ _))⟩,
    hdist_z₀.trans_le (min_le_right _ _)⟩

private lemma eq_FStar_of_convex_one_growth {κ r γ : ℝ} (hconv : ConvexOn ℝ Set.univ F)
    (hdiff : Differentiable ℝ F) (hFStar : ∃ xStar ∈ minimizers F, F xStar = FStar)
    (hr : 0 < r) (hγ : 0 < γ)
    (hq : HasFunctionalQGrowthOn (fun x ↦ (F x : EReal)) FStar (klBarSet F FStar r γ) κ 1) :
    F x₀ = FStar := by
  rcases hFStar with ⟨xOpt, hxOpt_min, hxOpt_val⟩
  by_contra hne
  have hgt : FStar < F x₀ := lt_of_le_of_ne (hxOpt_val ▸ hxOpt_min (Set.mem_univ x₀)) (Ne.symm hne)
  obtain ⟨z₀, hz₀_min, hnear⟩ :=
    exists_segment_kl_near hconv hdiff hxOpt_min hxOpt_val hr hγ hgt
  have hgrad0 : gradient F z₀ = 0 :=
    (isMinOn_iff_gradient_eq_zero_of_convexOn hconv (fun z ↦ (hdiff z).hasGradientAt) z₀).mp hz₀_min
  have hgrad_cont : Continuous (gradient F) :=
    continuous_of_convexOn_of_hasGradientAt hconv (fun z ↦ (hdiff z).hasGradientAt)
  have hgnorm_ev : ∀ᶠ z in 𝓝 z₀, dist ‖gradient F z‖ 0 < κ :=
    Metric.tendsto_nhds.mp (by simpa [hgrad0] using hgrad_cont.norm.tendsto z₀) κ hq.1
  rcases Metric.eventually_nhds_iff.mp hgnorm_ev with ⟨ε, hε, hg_lt⟩
  obtain ⟨z, _, hz_kl, hz_dist⟩ := hnear ε hε
  have hkl := kl_of_convex_qgrowth hconv hdiff ⟨xOpt, hxOpt_min, hxOpt_val⟩ hq hz_kl hz_kl.1
  simp only [div_one, sub_self, Real.rpow_one, Real.rpow_zero, mul_one] at hkl
  have hg := hg_lt hz_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hg
  linarith

/-- Theorem 11 (`the:KL`, Egorov + `eq:139` + `eq:29` + exact unrolled contraction):
under Assumptions 2 (`ass:qgrowth` on `X̄`) and 5 (`ass:relSmooth`) with bounded trajectories and
`FStar < F x₀`, for any `δ > 0` there exist measurable `Ω_δ` with `ℙ[Ω_δ] ≥ 1 - δ` and `k₀ > 0`
such that `eq:139`, `eq:29`, automatic `C_2 ≤ 1`, and the unrolled linear contraction with floor
`Δ_0 √δ` hold for all `k ≥ k₀`. -/
theorem theorem_rrcd_kl_egorov_step {κ q r γ δ : ℝ} (hA : IsRelSmoothAssump P F φ L H x₀ S)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (hs : IsCoordSampler μ idx (coordProb L α))
    (hFStar : ∃ xStar ∈ minimizers F, F xStar = FStar)
    (hbdd : ∀ ω, Bornology.IsBounded (Set.range (fun k ↦ rrcdIter P stepDir x₀ idx k ω)))
    (hr : 0 < r) (hγ : 0 < γ) (hδ : 0 < δ) (hΔ₀_pos : FStar < F x₀)
    (hq : HasFunctionalQGrowthOn (fun x ↦ (F x : EReal)) FStar (klBarSet F FStar r γ) κ q) :
    let p := (q - 1) / q
    let μ_α := dualNormLowerConst L α * (κ / q) ^ (1 / q)
    let Δ₀ := F x₀ - FStar
    let C₂ := rrcdConst L H α * μ_α ^ 2 * Δ₀ ^ (2 * p - 1)
    let C₃ := rrcdConst L H α * μ_α ^ 2 * Δ₀ ^ (2 * p)
    ∃ (Ωδ : Set Ω) (k₀ : ℕ),
      MeasurableSet Ωδ ∧ 1 - δ ≤ μ.real Ωδ ∧ 0 < k₀ ∧
      (∀ k ≥ k₀, ∀ ω ∈ Ωδ,
        μ_α * (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ^ p ≤
          P.dualWeightedNorm L (1 - α) (gradient F (rrcdIter P stepDir x₀ idx k ω))) ∧
      (∀ k ≥ k₀,
        C₂ * (∫ ω, (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ∂μ) - C₃ * Real.sqrt δ ≤
          (∫ ω, (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ∂μ) -
            (∫ ω, (F (rrcdIter P stepDir x₀ idx (k + 1) ω) - FStar) ∂μ)) ∧
      C₂ ≤ 1 ∧
      (∀ k ≥ k₀,
        ∫ ω, (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ∂μ ≤
          (1 - C₂) ^ (k - k₀) * (∫ ω, (F (rrcdIter P stepDir x₀ idx k₀ ω) - FStar) ∂μ) +
            Δ₀ * Real.sqrt δ) := by
  intro p μ_α Δ₀ C₂ C₃
  have := hs.isProb
  rcases hFStar with ⟨xOpt, hxOpt_min, hxOpt_val⟩
  have hFStar_le : ∀ z : Euc n, FStar ≤ F z := fun z ↦ hxOpt_val ▸ hxOpt_min (Set.mem_univ z)
  have hC_pos : 0 < rrcdConst L H α := rrcdConst_pos hA.relSmooth.1 hA.block_lip_φ.1 α
  have hq_pos : 0 < q := by linarith [hq.2.1.1]
  have hμα_pos : 0 < μ_α := mul_pos (dualNormLowerConst_pos hA.relSmooth.1 α)
    (Real.rpow_pos_of_pos (div_pos hq.1 hq_pos) _)
  have h2p_le1 : 2 * p ≤ 1 := by
    dsimp only [p]; rw [mul_div_assoc', div_le_one hq_pos]; linarith [hq.2.1.2]
  have hΔ₀_gt : 0 < Δ₀ := sub_pos.mpr hΔ₀_pos
  have hq_gt1 : 1 < q := lt_of_le_of_ne hq.2.1.1 fun hq1 ↦ by
    linarith [eq_FStar_of_convex_one_growth (x₀ := x₀) hA.convex_F hA.relSmooth.2.1
      ⟨xOpt, hxOpt_min, hxOpt_val⟩ hr hγ (hq1 ▸ hq)]
  have hp_pos : 0 < p := div_pos (by linarith) hq_pos
  have hsq_kl : ∀ {z : Euc n},
      μ_α * (F z - FStar) ^ p ≤ P.dualWeightedNorm L (1 - α) (gradient F z) →
      μ_α ^ 2 * (F z - FStar) ^ (2 * p) ≤ P.dualWeightedNormSq L (1 - α) (gradient F z) := by
    intro z hkl
    have h1 := pow_le_pow_left₀
      (mul_nonneg hμα_pos.le (Real.rpow_nonneg (sub_nonneg.mpr (hFStar_le z)) _)) hkl 2
    rw [P.dualWeightedNorm_sq hA.relSmooth.1, mul_pow,
      ← Real.rpow_natCast ((F z - FStar) ^ p) 2,
      ← Real.rpow_mul (sub_nonneg.mpr (hFStar_le z))] at h1
    rwa [show p * (2 : ℕ) = 2 * p by push_cast; ring] at h1
  have hC₂_le1 : C₂ ≤ 1 := by
    obtain ⟨_, _, hnear⟩ := exists_segment_kl_near hA.convex_F hA.relSmooth.2.1
      hxOpt_min hxOpt_val hr hγ hΔ₀_pos
    obtain ⟨z, hz_lev, hz_kl, _⟩ := hnear 1 one_pos
    have hsq_z := hsq_kl (weighted_kl_of_convex_qgrowth hA.relSmooth.1 hA.convex_F hA.relSmooth.2.1
      ⟨xOpt, hxOpt_min, hxOpt_val⟩ hq hz_kl hz_kl.1)
    have hdesc_z := rrcdStep_weighted_sum_descent hA hsol α hz_lev
    have hsum_ge : FStar ≤ ∑ i : Fin N, coordProb L α i * F (rrcdStep P stepDir z i) := by
      calc FStar = ∑ i : Fin N, coordProb L α i * FStar := by
            rw [← Finset.sum_mul, sum_coordProb hA.relSmooth.1 α, one_mul]
        _ ≤ ∑ i : Fin N, coordProb L α i * F (rrcdStep P stepDir z i) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hFStar_le _) (coordProb_nonneg hA.relSmooth.1 α i)
    have hy_pos : 0 < F z - FStar := sub_pos.mpr hz_kl.1
    have hprod_le : rrcdConst L H α * (μ_α ^ 2 * (F z - FStar) ^ (2 * p)) ≤ F z - FStar :=
      (mul_le_mul_of_nonneg_left hsq_z hC_pos.le).trans (by linarith)
    have hsplit : (F z - FStar) ^ (2 * p) = (F z - FStar) * (F z - FStar) ^ (2 * p - 1) := by
      calc (F z - FStar) ^ (2 * p) = (F z - FStar) ^ (1 + (2 * p - 1)) := by congr 1; ring
        _ = (F z - FStar) * (F z - FStar) ^ (2 * p - 1) := by
            rw [Real.rpow_add hy_pos, Real.rpow_one]
    rw [hsplit] at hprod_le
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hy_pos (sub_le_sub_right hz_lev FStar) (by linarith))
      (by positivity)).trans (le_of_mul_le_mul_right (by linarith) hy_pos)
  have hlim := (lemma_rrcd_kl_limitPts hA hsol hs ⟨xOpt, hxOpt_min, hxOpt_val⟩ hbdd).2
  have hδ_half : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (half_pos hδ)
  obtain ⟨t₁, ht₁_meas, ht₁_le, ht₁_unif⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun k ↦ (stronglyMeasurable_comp_rrcdIter hs.measurable P stepDir x₀ F k).aestronglyMeasurable)
    (hlim.mono fun _ h ↦ h.1) hδ_half
  obtain ⟨t₂, ht₂_meas, ht₂_le, ht₂_unif⟩ := tendstoUniformlyOn_of_ae_tendsto'
    (fun k ↦ (stronglyMeasurable_comp_rrcdIter hs.measurable P stepDir x₀
      (fun z ↦ Metric.infDist z (minimizers F)) k).aestronglyMeasurable)
    (hlim.mono fun _ h ↦ h.2.2.2) hδ_half
  let Ωδ : Set Ω := (t₁ ∪ t₂)ᶜ
  have hΩδ_meas : MeasurableSet Ωδ := (ht₁_meas.union ht₂_meas).compl
  have hΩδ_prob : 1 - δ ≤ μ.real Ωδ := by
    have hcompl_le : μ (t₁ ∪ t₂) ≤ ENNReal.ofReal δ :=
      (measure_union_le t₁ t₂).trans ((add_le_add ht₁_le ht₂_le).trans_eq (by
        rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le]; ring_nf))
    have hreal_compl : μ.real (t₁ ∪ t₂) ≤ δ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcompl_le).trans_eq (ENNReal.toReal_ofReal hδ.le)
    rw [show Ωδ = (t₁ ∪ t₂)ᶜ from rfl, probReal_compl_eq_one_sub (ht₁_meas.union ht₂_meas)]
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht₁_unif r hr)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht₂_unif γ hγ)
  let k₀ : ℕ := max (max N₁ N₂) 1
  have h139 : ∀ k ≥ k₀, ∀ ω ∈ Ωδ,
      μ_α * (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ^ p ≤
        P.dualWeightedNorm L (1 - α) (gradient F (rrcdIter P stepDir x₀ idx k ω)) := by
    intro k hk ω hω
    rcases eq_or_lt_of_le (hFStar_le (rrcdIter P stepDir x₀ idx k ω)) with hEq | hGt
    · rw [← hEq, sub_self, Real.zero_rpow hp_pos.ne', mul_zero]
      exact P.dualWeightedNorm_nonneg L (1 - α) _
    · have hFr : F (rrcdIter P stepDir x₀ idx k ω) < FStar + r := by
        have hd := hN₁ k (((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans hk) ω
          (fun h ↦ hω (Or.inl h))
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
      have hdg : Metric.infDist (rrcdIter P stepDir x₀ idx k ω) (minimizers F) ≤ γ := by
        have hd := hN₂ k (((le_max_right N₁ N₂).trans (le_max_left _ 1)).trans hk) ω
          (fun h ↦ hω (Or.inr h))
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg Metric.infDist_nonneg] at hd; exact hd.le
      exact weighted_kl_of_convex_qgrowth hA.relSmooth.1 hA.convex_F hA.relSmooth.2.1
        ⟨xOpt, hxOpt_min, hxOpt_val⟩ hq ⟨hGt, hFr, hdg⟩ hGt
  let u : ℕ → ℝ := fun k ↦ ∫ ω, (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ∂μ
  have h29 : ∀ k ≥ k₀, C₂ * u k - C₃ * Real.sqrt δ ≤ u k - u (k + 1) := by
    intro k hk
    let X : Ω → ℝ := fun ω ↦ μ_α ^ 2 * (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ^ (2 * p)
    let G : Ω → ℝ := fun ω ↦
      P.dualWeightedNormSq L (1 - α) (gradient F (rrcdIter P stepDir x₀ idx k ω))
    have hX_int : Integrable X μ := integrable_comp_rrcdIter hs P stepDir x₀
      (fun z ↦ μ_α ^ 2 * (F z - FStar) ^ (2 * p)) k
    have hG_int : Integrable G μ := integrable_comp_rrcdIter hs P stepDir x₀
      (fun z ↦ P.dualWeightedNormSq L (1 - α) (gradient F z)) k
    have hind_lb := Optimization.integral_sub_mul_sqrt_le_integral_indicator hX_int
      (Eventually.of_forall fun ω ↦
        mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr (hFStar_le _)) _))
      (Eventually.of_forall fun ω ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sub_nonneg.mpr (hFStar_le _))
          (sub_le_sub_right (rrcdIter_mem_levelSet hA.relSmooth hA.strictConvex_φ hsol idx k ω)
            FStar) (by linarith)) (sq_nonneg _)) hΩδ_meas hΩδ_prob
    have hind_le_G : ∫ ω, Ωδ.indicator X ω ∂μ ≤ ∫ ω, G ω ∂μ :=
      (integral_mono (hX_int.indicator hΩδ_meas) (hG_int.indicator hΩδ_meas) fun ω ↦ by
        by_cases hω : ω ∈ Ωδ
        · simp only [Set.indicator_of_mem hω, X, G]; exact hsq_kl (h139 k hk ω hω)
        · simp [Set.indicator_of_notMem hω]).trans
      (Optimization.integral_indicator_le_integral_of_nonneg
        (Eventually.of_forall fun ω ↦ P.dualWeightedNormSq_nonneg hA.relSmooth.1 (1 - α) _)
        hG_int hΩδ_meas)
    have hlin_X : μ_α ^ 2 * Δ₀ ^ (2 * p - 1) * u k ≤ ∫ ω, X ω ∂μ := by
      rw [show μ_α ^ 2 * Δ₀ ^ (2 * p - 1) * u k =
        ∫ ω, (μ_α ^ 2 * Δ₀ ^ (2 * p - 1)) * (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ∂μ by
        rw [integral_const_mul]]
      refine integral_mono
        ((integrable_comp_rrcdIter hs P stepDir x₀ (fun z ↦ F z - FStar) k).const_mul _)
        hX_int fun ω ↦ ?_
      dsimp only [X]
      have hy_nn : 0 ≤ F (rrcdIter P stepDir x₀ idx k ω) - FStar := sub_nonneg.mpr (hFStar_le _)
      have hy_le : F (rrcdIter P stepDir x₀ idx k ω) - FStar ≤ Δ₀ :=
        sub_le_sub_right (rrcdIter_mem_levelSet hA.relSmooth hA.strictConvex_φ hsol idx k ω) FStar
      have hpow : Δ₀ ^ (2 * p - 1) * (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ≤
          (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ^ (2 * p) := by
        rcases eq_or_lt_of_le hy_nn with h0 | hy_pos
        · rw [← h0, mul_zero, Real.zero_rpow (by linarith)]
        · have hrew : (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ^ (2 * p) =
              (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ^ (2 * p - 1) *
                (F (rrcdIter P stepDir x₀ idx k ω) - FStar) := by
            calc (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ^ (2 * p)
                = (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ^ ((2 * p - 1) + 1) := by
                  congr 1; ring
              _ = _ := by rw [Real.rpow_add hy_pos, Real.rpow_one]
          rw [hrew]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hy_pos hy_le (by linarith)) hy_pos.le
      nlinarith [sq_nonneg μ_α]
    have hdesc := lemma_rrcd_expected_descent hA hsol hs k
    have hu_diff : u k - u (k + 1) = (∫ ω, F (rrcdIter P stepDir x₀ idx k ω) ∂μ) -
        ∫ ω, F (rrcdIter P stepDir x₀ idx (k + 1) ω) ∂μ := by
      dsimp only [u]
      rw [integral_sub (integrable_comp_rrcdIter hs P stepDir x₀ F k) (integrable_const FStar),
        integral_sub (integrable_comp_rrcdIter hs P stepDir x₀ F (k + 1)) (integrable_const FStar),
        integral_const_prob]; ring
    have hcomb := mul_le_mul_of_nonneg_left (hind_lb.trans hind_le_G) hC_pos.le
    have h1 : C₂ * u k = rrcdConst L H α * (μ_α ^ 2 * Δ₀ ^ (2 * p - 1) * u k) := by
      dsimp only [C₂]; ring
    have h2 : C₃ * Real.sqrt δ = rrcdConst L H α * (μ_α ^ 2 * Δ₀ ^ (2 * p) * Real.sqrt δ) := by
      dsimp only [C₃]; ring
    nlinarith [mul_le_mul_of_nonneg_left hlin_X hC_pos.le]
  have hunroll : ∀ k ≥ k₀, u k ≤ (1 - C₂) ^ (k - k₀) * u k₀ + Δ₀ * Real.sqrt δ := by
    intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_sub_cancel_left]
    have hC₃_eq : C₃ = C₂ * Δ₀ := by
      have hsplit : Δ₀ ^ (2 * p) = Δ₀ ^ (2 * p - 1) * Δ₀ := by
        calc Δ₀ ^ (2 * p) = Δ₀ ^ ((2 * p - 1) + 1) := by congr 1; ring
          _ = Δ₀ ^ (2 * p - 1) * Δ₀ := by rw [Real.rpow_add hΔ₀_gt, Real.rpow_one]
      dsimp only [C₃, C₂]; rw [hsplit]; ring
    have hshift : ∀ m, u (k₀ + m) - Δ₀ * Real.sqrt δ ≤
        (1 - C₂) ^ m * (u k₀ - Δ₀ * Real.sqrt δ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := h29 (k₀ + m) (Nat.le_add_right k₀ m); rw [hC₃_eq] at hstep; rw [← add_assoc]
        calc u (k₀ + m + 1) - Δ₀ * Real.sqrt δ
            ≤ (1 - C₂) * (u (k₀ + m) - Δ₀ * Real.sqrt δ) := by linarith
          _ ≤ (1 - C₂) * ((1 - C₂) ^ m * (u k₀ - Δ₀ * Real.sqrt δ)) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - C₂) ^ (m + 1) * (u k₀ - Δ₀ * Real.sqrt δ) := by ring
    have hnn : 0 ≤ (1 - C₂) ^ m * (Δ₀ * Real.sqrt δ) :=
      mul_nonneg (pow_nonneg (by linarith) m) (mul_nonneg hΔ₀_gt.le (Real.sqrt_nonneg δ))
    linarith [hshift m]
  exact ⟨Ωδ, k₀, hΩδ_meas, hΩδ_prob, lt_of_lt_of_le Nat.one_pos (le_max_right _ _),
    h139, h29, hC₂_le1, hunroll⟩

/-- Theorem 11 (`the:KL`, literal `ineq:KL` statement, lines 1741–1748):
under Assumptions 2 and 5 with bounded trajectories, for any `δ > 0` there exist measurable
`Ω_δ` with `ℙ[Ω_δ] ≥ 1 - δ` and `k_{δ,γ,r} > 0` such that for all `k ≥ k_{δ,γ,r}`,
`𝔼[F(x_k) - F*] ≤ (1 - C_2)^{k - k₀} (𝔼[F(x_{k₀}) - F*] + C_3 √δ) + C_3 √δ` and
pointwise on `Ω_δ`:
`𝔼[F(x_k) - F*] ≤ (1 - C_2)^{k - k₀} (F(x_{k₀}(ω)) - F* + C_3 √δ) + C_3 √δ`. -/
theorem theorem_rrcd_kl {κ q r γ δ : ℝ} (hA : IsRelSmoothAssump P F φ L H x₀ S)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (hs : IsCoordSampler μ idx (coordProb L α))
    (hFStar : ∃ xStar ∈ minimizers F, F xStar = FStar)
    (hbdd : ∀ ω, Bornology.IsBounded (Set.range (fun k ↦ rrcdIter P stepDir x₀ idx k ω)))
    (hr : 0 < r) (hγ : 0 < γ) (hδ : 0 < δ)
    (hq : HasFunctionalQGrowthOn (fun x ↦ (F x : EReal)) FStar (klBarSet F FStar r γ) κ q) :
    let p := (q - 1) / q
    let μ_α := dualNormLowerConst L α * (κ / q) ^ (1 / q)
    let Δ₀ := F x₀ - FStar
    let C₂ := rrcdConst L H α * μ_α ^ 2 * Δ₀ ^ (2 * p - 1)
    let C₃ := rrcdConst L H α * μ_α ^ 2 * Δ₀ ^ (2 * p)
    ∃ (Ωδ : Set Ω) (k₀ : ℕ),
      MeasurableSet Ωδ ∧ 1 - δ ≤ μ.real Ωδ ∧ 0 < k₀ ∧
      (∀ k ≥ k₀,
        ∫ ω, (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ∂μ ≤
          (1 - C₂) ^ (k - k₀) *
            ((∫ ω, (F (rrcdIter P stepDir x₀ idx k₀ ω) - FStar) ∂μ) + C₃ * Real.sqrt δ) +
            C₃ * Real.sqrt δ) ∧
      (∀ k ≥ k₀, ∀ ω ∈ Ωδ,
        ∫ ω', (F (rrcdIter P stepDir x₀ idx k ω') - FStar) ∂μ ≤
          (1 - C₂) ^ (k - k₀) *
            ((F (rrcdIter P stepDir x₀ idx k₀ ω) - FStar) + C₃ * Real.sqrt δ) +
            C₃ * Real.sqrt δ) := by
  intro p μ_α Δ₀ C₂ C₃
  have := hs.isProb
  rcases hFStar with ⟨xOpt, hxOpt_min, hxOpt_val⟩
  have hFStar_le : ∀ z : Euc n, FStar ≤ F z := fun z ↦ hxOpt_val ▸ hxOpt_min (Set.mem_univ z)
  have hC_pos : 0 < rrcdConst L H α := rrcdConst_pos hA.relSmooth.1 hA.block_lip_φ.1 α
  have hq_pos : 0 < q := by linarith [hq.2.1.1]
  have hμα_pos : 0 < μ_α := mul_pos (dualNormLowerConst_pos hA.relSmooth.1 α)
    (Real.rpow_pos_of_pos (div_pos hq.1 hq_pos) _)
  rcases eq_or_lt_of_le (sub_nonneg.mpr (hFStar_le x₀)) with hΔ₀_zero | hΔ₀_pos
  · have hF_eq : ∀ k ω, F (rrcdIter P stepDir x₀ idx k ω) = FStar := fun k ω ↦ by
      have hle : F (rrcdIter P stepDir x₀ idx k ω) ≤ F x₀ :=
        rrcdIter_mem_levelSet hA.relSmooth hA.strictConvex_φ hsol idx k ω
      exact le_antisymm (by linarith) (hFStar_le _)
    have hrhs_nn : ∀ k : ℕ, 0 ≤ (1 - C₂) ^ (k - 1) * (C₃ * Real.sqrt δ) + C₃ * Real.sqrt δ := by
      intro k
      by_cases hp0 : p = 0
      · have hC₂0 : C₂ = 0 := by
          dsimp only [C₂, Δ₀]; rw [← hΔ₀_zero, hp0, mul_zero, zero_sub,
            Real.zero_rpow (by norm_num : (-1 : ℝ) ≠ 0), mul_zero]
        have hC₃_nn : 0 ≤ C₃ := by
          dsimp only [C₃]; rw [hp0, mul_zero, Real.rpow_zero, mul_one]; positivity
        rw [hC₂0, sub_zero, one_pow, one_mul]; positivity
      · have hp_pos : 0 < p := lt_of_le_of_ne (div_nonneg (by linarith [hq.2.1.1]) hq_pos.le)
          (Ne.symm hp0)
        have hC₃0 : C₃ = 0 := by
          dsimp only [C₃, Δ₀]; rw [← hΔ₀_zero, Real.zero_rpow (by linarith), mul_zero]
        rw [hC₃0]; simp
    have hF1 : ∀ ω, F (rrcdStep P stepDir x₀ (idx 0 ω)) = FStar := hF_eq 1
    refine ⟨Set.univ, 1, MeasurableSet.univ, by simp [hδ.le], Nat.one_pos,
      fun k _ ↦ by simpa [hF_eq, hF1] using hrhs_nn k,
      fun k _ _ _ ↦ by simpa [hF_eq, hF1] using hrhs_nn k⟩
  · obtain ⟨Ωδ, k₁, hΩδ_meas, hΩδ_prob, hk₁_pos, _, _, hC₂_le1, _⟩ :=
      theorem_rrcd_kl_egorov_step hA hsol hs ⟨xOpt, hxOpt_min, hxOpt_val⟩ hbdd hr hγ hδ
        (sub_pos.mp hΔ₀_pos) hq
    have h1C₂_nn : 0 ≤ 1 - C₂ := by linarith [hC₂_le1]
    have hC₃_pos : 0 < C₃ * Real.sqrt δ :=
      mul_pos (mul_pos (mul_pos hC_pos (sq_pos_of_pos hμα_pos))
        (Real.rpow_pos_of_pos hΔ₀_pos _)) (Real.sqrt_pos.mpr hδ)
    have hu_tend : Tendsto (fun k ↦ ∫ ω, (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ∂μ)
        atTop (𝓝 0) := by
      have h := tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ Δ₀)
        (fun k ↦ (stronglyMeasurable_comp_rrcdIter hs.measurable P stepDir x₀
          (fun z ↦ F z - FStar) k).aestronglyMeasurable)
        (integrable_const Δ₀)
        (fun k ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (hFStar_le _))]
          exact sub_le_sub_right
            (rrcdIter_mem_levelSet hA.relSmooth hA.strictConvex_φ hsol idx k ω) FStar)
        ((lemma_rrcd_kl_limitPts hA hsol hs ⟨xOpt, hxOpt_min, hxOpt_val⟩ hbdd).2.mono fun _ hω ↦ by
          simpa using hω.1.sub_const FStar)
      rwa [integral_zero] at h
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (hu_tend.eventually (Iio_mem_nhds hC₃_pos))
    let k₀ : ℕ := max k₁ k₂
    have hu_anti : ∀ {a b : ℕ}, a ≤ b →
        ∫ ω, (F (rrcdIter P stepDir x₀ idx b ω) - FStar) ∂μ ≤
          ∫ ω, (F (rrcdIter P stepDir x₀ idx a ω) - FStar) ∂μ := fun hab ↦
      integral_mono (integrable_comp_rrcdIter hs P stepDir x₀ (fun z ↦ F z - FStar) _)
        (integrable_comp_rrcdIter hs P stepDir x₀ (fun z ↦ F z - FStar) _) fun ω ↦
        sub_le_sub_right (rrcdIter_antitone hA.relSmooth hA.strictConvex_φ hsol idx ω hab) FStar
    have hu_k₀ : ∫ ω, (F (rrcdIter P stepDir x₀ idx k₀ ω) - FStar) ∂μ ≤ C₃ * Real.sqrt δ :=
      (hk₂ k₀ (le_max_right _ _)).le
    refine ⟨Ωδ, k₀, hΩδ_meas, hΩδ_prob, lt_of_lt_of_le hk₁_pos (le_max_left _ _),
      fun k hk ↦ ?_, fun k hk ω _ ↦ ?_⟩
    · have h1 : 0 ≤ (1 - C₂) ^ (k - k₀) *
          ((∫ ω, (F (rrcdIter P stepDir x₀ idx k₀ ω) - FStar) ∂μ) + C₃ * Real.sqrt δ) :=
        mul_nonneg (pow_nonneg h1C₂_nn _)
          (add_nonneg (integral_nonneg fun _ ↦ sub_nonneg.mpr (hFStar_le _)) hC₃_pos.le)
      linarith [hu_anti hk]
    · have h1 : 0 ≤ (1 - C₂) ^ (k - k₀) *
          ((F (rrcdIter P stepDir x₀ idx k₀ ω) - FStar) + C₃ * Real.sqrt δ) :=
        mul_nonneg (pow_nonneg h1C₂_nn _)
          (add_nonneg (sub_nonneg.mpr (hFStar_le _)) hC₃_pos.le)
      linarith [hu_anti hk]

end KLConvergence

end Papers.arxiv_2401_04640
