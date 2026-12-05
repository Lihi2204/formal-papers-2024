module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.BilevelFormulations

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothed KKT Conditions and Subsequential Stationarity Convergence

Exact and approximate smoothed KKT systems (`IsSmoothedVFPKKTAt`, `IsApproxSmoothedVFPKKTAt`),
smoothed `ENNAMCQ` (`SatisfiesSmoothedENNAMCQAt`), subsequential stationarity convergence under
bounded multipliers or `ENNAMCQ`, and non-vacuity witnesses.
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

private lemma prodLp_ext {E F : Type*} {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-! ### 5. Smoothed Problem `(VFP_ε^μ)` and Subsequential Stationarity Convergence -/
section SmoothedKKTDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Exact Karush–Kuhn–Tucker (`KKT`) conditions for the smoothed problem `(VFP_ε^μ)`. -/
@[expose] def IsSmoothedVFPKKTAt (X : Set E) (Y : Set F) (fμ gμ : ℝ → WithLp 2 (E × F) → ℝ)
    (vμ : ℝ → E → ℝ) (ε μ : ℝ) (z : WithLp 2 (E × F)) (lam : ℝ) : Prop :=
  z ∈ prodLpSet X Y ∧ 0 ≤ lam ∧ gμ μ z - vμ μ z.fst - ε ≤ 0 ∧
    lam * (gμ μ z - vμ μ z.fst - ε) = 0 ∧
    -(gradient (fμ μ) z + lam • gradient (gμ μ) z -
      lam • WithLp.toLp 2 (gradient (vμ μ) z.fst, 0)) ∈
      VariationalAnalysis.convexNormalCone (prodLpSet X Y) z

/-- Logical characterization of `IsSmoothedVFPKKTAt`. -/
@[grind =] theorem isSmoothedVFPKKTAt_iff {X : Set E} {Y : Set F}
    {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {vμ : ℝ → E → ℝ} {ε μ : ℝ}
    {z : WithLp 2 (E × F)} {lam : ℝ} : IsSmoothedVFPKKTAt X Y fμ gμ vμ ε μ z lam ↔
      z ∈ prodLpSet X Y ∧ 0 ≤ lam ∧ gμ μ z - vμ μ z.fst - ε ≤ 0 ∧
        lam * (gμ μ z - vμ μ z.fst - ε) = 0 ∧
        -(gradient (fμ μ) z + lam • gradient (gμ μ) z -
          lam • WithLp.toLp 2 (gradient (vμ μ) z.fst, 0)) ∈
          VariationalAnalysis.convexNormalCone (prodLpSet X Y) z := Iff.rfl

/-- Approximate `KKT` conditions for `(VFP_ε^μ)` with tolerances `(ε₁, ε₂, ε₃)`. -/
@[expose] def IsApproxSmoothedVFPKKTAt (X : Set E) (Y : Set F) (fμ gμ : ℝ → WithLp 2 (E × F) → ℝ)
    (vμ : ℝ → E → ℝ) (ε μ : ℝ) (z : WithLp 2 (E × F)) (lam ε₁ ε₂ ε₃ : ℝ) : Prop :=
  z ∈ prodLpSet X Y ∧ -ε₂ ≤ lam ∧ gμ μ z - vμ μ z.fst - ε ≤ 0 ∧
    lam * (gμ μ z - vμ μ z.fst - ε) = ε₃ ∧
    Metric.infDist (-(gradient (fμ μ) z + lam • gradient (gμ μ) z -
        lam • WithLp.toLp 2 (gradient (vμ μ) z.fst, 0)))
      (VariationalAnalysis.convexNormalCone (prodLpSet X Y) z) ≤ ε₁

/-- Logical characterization of `IsApproxSmoothedVFPKKTAt`. -/
@[grind =] theorem isApproxSmoothedVFPKKTAt_iff {X : Set E} {Y : Set F}
    {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {vμ : ℝ → E → ℝ} {ε μ : ℝ}
    {z : WithLp 2 (E × F)} {lam ε₁ ε₂ ε₃ : ℝ} :
    IsApproxSmoothedVFPKKTAt X Y fμ gμ vμ ε μ z lam ε₁ ε₂ ε₃ ↔
      z ∈ prodLpSet X Y ∧ -ε₂ ≤ lam ∧ gμ μ z - vμ μ z.fst - ε ≤ 0 ∧
        lam * (gμ μ z - vμ μ z.fst - ε) = ε₃ ∧
        Metric.infDist (-(gradient (fμ μ) z + lam • gradient (gμ μ) z -
            lam • WithLp.toLp 2 (gradient (vμ μ) z.fst, 0)))
          (VariationalAnalysis.convexNormalCone (prodLpSet X Y) z) ≤ ε₁ := Iff.rfl

/-- Every exact smoothed `KKT` point is an approximate smoothed `KKT` point. -/
theorem IsSmoothedVFPKKTAt.isApproxSmoothedVFPKKTAt {X : Set E} {Y : Set F}
    {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {vμ : ℝ → E → ℝ} {ε μ : ℝ}
    {z : WithLp 2 (E × F)} {lam ε₁ ε₂ ε₃ : ℝ}
    (hkkt : IsSmoothedVFPKKTAt X Y fμ gμ vμ ε μ z lam)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₃ : ε₃ = 0) :
    IsApproxSmoothedVFPKKTAt X Y fμ gμ vμ ε μ z lam ε₁ ε₂ ε₃ := by
  obtain ⟨hz, hlam, hfeas, hcomp, hnorm⟩ := hkkt
  refine ⟨hz, by linarith, hfeas, hcomp.trans hε₃.symm, ?_⟩
  rw [Metric.infDist_zero_of_mem hnorm]; exact hε₁

/-- Extended `ENNAMCQ` for the smoothed problem `(VFP_ε^μ)` at `z₀ ∈ prodLpSet X Y`. -/
@[expose] def SatisfiesSmoothedENNAMCQAt (X : Set E) (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ)
    (vμ : ℝ → E → ℝ) (ε μ : ℝ) (z₀ : WithLp 2 (E × F)) : Prop :=
  z₀ ∈ prodLpSet X Y ∧ (gμ μ z₀ - vμ μ z₀.fst < ε ∨ (ε ≤ gμ μ z₀ - vμ μ z₀.fst ∧
    -(gradient (gμ μ) z₀ - WithLp.toLp 2 (gradient (vμ μ) z₀.fst, 0)) ∉
      VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀))

/-- Logical characterization of `SatisfiesSmoothedENNAMCQAt`. -/
@[grind =] theorem satisfiesSmoothedENNAMCQAt_iff {X : Set E} {Y : Set F}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {vμ : ℝ → E → ℝ} {ε μ : ℝ} {z₀ : WithLp 2 (E × F)} :
    SatisfiesSmoothedENNAMCQAt X Y gμ vμ ε μ z₀ ↔ z₀ ∈ prodLpSet X Y ∧
      (gμ μ z₀ - vμ μ z₀.fst < ε ∨ (ε ≤ gμ μ z₀ - vμ μ z₀.fst ∧
        -(gradient (gμ μ) z₀ - WithLp.toLp 2 (gradient (vμ μ) z₀.fst, 0)) ∉
          VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀)) := Iff.rfl

end SmoothedKKTDefs

private lemma exists_subseq_clarkeGradSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {O : Set H} {φ : H → ℝ} {φμ : ℝ → H → ℝ} (hgc : IsGradientConsistentOn O φ φμ)
    {z₀ : H} (hz₀ : z₀ ∈ O) (hlip : VariationalAnalysis.IsLocallyLipschitzAt φ z₀)
    {z : ℕ → H} {μ : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 z₀))
    (hμ_pos : ∀ k, 0 < μ k) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ ξ ∈ VariationalAnalysis.clarkeGradSubdiff φ z₀, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun j ↦ gradient (φμ (μ (ns j))) (z (ns j))) atTop (𝓝 ξ) := by
  obtain ⟨hbdd, hcl⟩ :=
    isBounded_and_clusterPt_mem_clarkeGradSubdiff_of_isGradientConsistentOn
      hgc hz₀ hlip hz hμ_pos hμ
  obtain ⟨ξ, _, ns, hns, hlim⟩ := hbdd.isCompact_closure.tendsto_subseq
    fun k ↦ subset_closure (Set.mem_range_self k)
  exact ⟨ξ, hcl ξ (hlim.mapClusterPt.of_comp hns.tendsto_atTop), ns, hns, hlim⟩

private lemma normalCone_limit_of_infDist_tendsto {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set E} {Y : Set F} (hprod_cl : IsClosed (prodLpSet X Y))
    {z u : ℕ → WithLp 2 (E × F)} {z₀ w₀ : WithLp 2 (E × F)}
    (hz : Tendsto z atTop (𝓝 z₀)) (hu : Tendsto u atTop (𝓝 w₀))
    (hmem : ∀ j, z j ∈ prodLpSet X Y) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hdist : ∀ j,
      Metric.infDist (u j) (VariationalAnalysis.convexNormalCone (prodLpSet X Y) (z j)) ≤ r j) :
    w₀ ∈ VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀ := by
  have hex : ∀ j, ∃ νj ∈ VariationalAnalysis.convexNormalCone (prodLpSet X Y) (z j),
      dist (u j) νj < r j + (1 / ((j : ℝ) + 1)) := fun j ↦
    (Metric.infDist_lt_iff ⟨0, VariationalAnalysis.zero_mem_convexNormalCone (hmem j)⟩).1
      ((hdist j).trans_lt (lt_add_of_pos_right _ (by positivity)))
  choose ν hν_mem hν_dist using hex
  have hdist0 : Tendsto (fun j ↦ dist (ν j) (u j)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ (dist_comm (ν j) (u j)).symm ▸ (hν_dist j).le)
      (by simpa [one_div] using hr.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hsub0 : Tendsto (fun j ↦ ν j - u j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hdist0.congr fun j ↦ dist_eq_norm (ν j) (u j)
  exact VariationalAnalysis.convexNormalCone_closed_graph hprod_cl hz
    (by simpa using hu.add hsub0) (Eventually.of_forall hν_mem)

private lemma exists_strictMono_unbounded_pos_subseq {a ε₂ : ℕ → ℝ}
    (ha_bdd : ¬ Bornology.IsBounded (Set.range a))
    (ha_lo : ∀ j, -ε₂ j ≤ a j) (hε₂ : Tendsto ε₂ atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ k : ℕ, ((k : ℝ) + 1) < a (ns k) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ j, B ≤ a j := by
    have hneg_lim : Tendsto (fun j ↦ -ε₂ j) atTop (𝓝 0) := by simpa using hε₂.neg
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hneg_lim.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
    refine ⟨min (-1) (Finset.inf' (Finset.range (N + 1))
      ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ a), fun j ↦ ?_⟩
    by_cases hj : N ≤ j
    · exact (min_le_left _ _).trans ((le_of_lt (hN j hj)).trans (ha_lo j))
    · exact (min_le_right _ _).trans <| Finset.inf'_le _ <|
        Finset.mem_range.2 (Nat.lt_succ_of_lt (not_le.1 hj))
  have hex_large : ∀ (prev : ℕ) (M : ℝ), ∃ j : ℕ, prev < j ∧ M < a j := fun prev M ↦ by
    by_contra! hall
    refine ha_bdd (isBounded_iff_forall_norm_le.2 ⟨max |B| (max |M|
      (∑ i ∈ Finset.range (prev + 1), |a i|)), ?_⟩)
    rintro _ ⟨j, rfl⟩; rw [Real.norm_eq_abs]
    by_cases hj : prev < j
    · have hlo := hB j; have hhi := hall j hj
      have h1 : -(max |B| (max |M| (∑ i ∈ Finset.range (prev + 1), |a i|))) ≤ a j := by
        have := (neg_le_abs B).trans (le_max_left |B|
          (max |M| (∑ i ∈ Finset.range (prev + 1), |a i|)))
        linarith
      exact abs_le.2 ⟨h1,
        hhi.trans ((le_abs_self M).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩
    · exact (Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hj)))).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  classical
  let ns : ℕ → ℕ := fun k ↦
    Nat.rec (hex_large 0 1).choose (fun j prev ↦ (hex_large prev ((j : ℝ) + 2)).choose) k
  have hstep : ∀ k, ns k < ns (k + 1) ∧ ((k : ℝ) + 2) < a (ns (k + 1)) :=
    fun k ↦ (hex_large (ns k) ((k : ℝ) + 2)).choose_spec
  refine ⟨ns, strictMono_nat_of_lt_succ fun k ↦ (hstep k).1, ?_⟩
  rintro (_ | k)
  · simpa [ns] using (hex_large 0 1).choose_spec.2
  · have h := (hstep k).2; push_cast; linarith

private lemma exists_subseq_grad_gv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Set F} {O_Z : Set (WithLp 2 (E × F))} {O_X : Set E}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {vμ : ℝ → E → ℝ}
    (hg_gc : IsGradientConsistentOn O_Z g gμ)
    (hv_gc : IsGradientConsistentOn O_X (bilevelValueFun Y g) vμ)
    {z₀ : WithLp 2 (E × F)} (hz₀_OZ : z₀ ∈ O_Z) (hz₀_OX : z₀.fst ∈ O_X)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    {z : ℕ → WithLp 2 (E × F)} {μ : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 z₀))
    (hμ_pos : ∀ k, 0 < μ k) (hμ : Tendsto μ atTop (𝓝 0)) :
    ∃ ζg ∈ VariationalAnalysis.clarkeGradSubdiff g z₀,
      ∃ ξv ∈ VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) z₀.fst,
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        Tendsto (fun j ↦ gradient (gμ (μ (ns j))) (z (ns j))) atTop (𝓝 ζg) ∧
        Tendsto (fun j ↦ gradient (vμ (μ (ns j))) (z (ns j)).fst) atTop (𝓝 ξv) ∧
        Tendsto (fun j ↦ gμ (μ (ns j)) (z (ns j)) - vμ (μ (ns j)) (z (ns j)).fst) atTop
          (𝓝 (g z₀ - bilevelValueFun Y g z₀.fst)) := by
  obtain ⟨ζg, hζg, n₁, hn₁, hζg_lim⟩ :=
    exists_subseq_clarkeGradSubdiff hg_gc hz₀_OZ hg_lip hz hμ_pos hμ
  have hfst_cont : Continuous (fun w : WithLp 2 (E × F) ↦ w.fst) :=
    (ContinuousLinearMap.fst ℝ E F).continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous
  have hzfst : Tendsto (fun j ↦ (z (n₁ j)).fst) atTop (𝓝 z₀.fst) :=
    (hfst_cont.tendsto z₀).comp (hz.comp hn₁.tendsto_atTop)
  obtain ⟨ξv, hξv, n₂, hn₂, hξv_lim⟩ := exists_subseq_clarkeGradSubdiff hv_gc hz₀_OX hv_lip
    hzfst (fun j ↦ hμ_pos (n₁ j)) (hμ.comp hn₁.tendsto_atTop)
  let ns : ℕ → ℕ := n₁ ∘ n₂; have hns : StrictMono ns := hn₁.comp hn₂
  have hz_ns := hz.comp hns.tendsto_atTop; have hzfst_ns := hzfst.comp hn₂.tendsto_atTop
  have hμ_ns := hμ.comp hns.tendsto_atTop
  refine ⟨ζg, hζg, ξv, hξv, ns, hns, hζg_lim.comp hn₂.tendsto_atTop, hξv_lim, ?_⟩
  exact (hg_gc.2.2.1.tendsto_seq hz₀_OZ hz_ns (fun j ↦ hμ_pos (ns j)) hμ_ns).sub
    (hv_gc.2.2.1.tendsto_seq hz₀_OX hzfst_ns (fun j ↦ hμ_pos (ns j)) hμ_ns)

section SmoothedConvergence
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Subsequential stationarity of approximate smoothed `KKT` points under bounded multipliers:
if `fμ, gμ, vμ` are gradient-consistent smooth approximations of locally Lipschitz `f, g, v`,
`X, Y` are closed, `(z k, lam k)` satisfies `IsApproxSmoothedVFPKKTAt` with `0 < μ k → 0` and
`(ε₁ k, ε₂ k, ε₃ k) → 0`, and `lam` is bounded, then every cluster point `z₀` of `z` with
`z₀ ∈ O_Z` and `z₀.fst ∈ O_X` satisfies `IsVFPStationaryAt X Y f g ε z₀`. -/
theorem isVFPStationaryAt_of_approxSmoothedVFPKKT_bounded
    {X : Set E} {Y : Set F} (hX_closed : IsClosed X) (hY_closed : IsClosed Y)
    {O_Z : Set (WithLp 2 (E × F))} {O_X : Set E}
    {f g : WithLp 2 (E × F) → ℝ} {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {vμ : ℝ → E → ℝ} {ε : ℝ}
    (hf_gc : IsGradientConsistentOn O_Z f fμ) (hg_gc : IsGradientConsistentOn O_Z g gμ)
    (hv_gc : IsGradientConsistentOn O_X (bilevelValueFun Y g) vμ)
    {z₀ : WithLp 2 (E × F)} (hz₀_OZ : z₀ ∈ O_Z) (hz₀_OX : z₀.fst ∈ O_X)
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {z : ℕ → WithLp 2 (E × F)} {lam ε₁ ε₂ ε₃ : ℕ → ℝ}
    (hkkt : ∀ k, IsApproxSmoothedVFPKKTAt X Y fμ gμ vμ ε (μ k) (z k) (lam k)
      (ε₁ k) (ε₂ k) (ε₃ k))
    (hε₁ : Tendsto ε₁ atTop (𝓝 0)) (hε₂ : Tendsto ε₂ atTop (𝓝 0)) (hε₃ : Tendsto ε₃ atTop (𝓝 0))
    (hlam_bdd : Bornology.IsBounded (Set.range lam)) (hz₀ : MapClusterPt z₀ atTop z) :
    IsVFPStationaryAt X Y f g ε z₀ := by
  have hprod_cl : IsClosed (prodLpSet X Y) := isClosed_prodLpSet hX_closed hY_closed
  obtain ⟨n₁, hn₁, hz_n₁⟩ := hz₀.tendsto_subseq
  obtain ⟨lam₀, _, n₂, hn₂, hlam_lim⟩ := hlam_bdd.isCompact_closure.tendsto_subseq
    fun j ↦ subset_closure (Set.mem_range_self (n₁ j))
  let m₀ : ℕ → ℕ := n₁ ∘ n₂; have hm₀ : StrictMono m₀ := hn₁.comp hn₂
  have hz_m₀ := hz_n₁.comp hn₂.tendsto_atTop; have hμ_m₀ := hμ_lim.comp hm₀.tendsto_atTop
  obtain ⟨ζf, hζf, n₃, hn₃, hζf_lim⟩ := exists_subseq_clarkeGradSubdiff hf_gc hz₀_OZ hf_lip
    hz_m₀ (fun j ↦ hμ_pos (m₀ j)) hμ_m₀
  let m₁ : ℕ → ℕ := m₀ ∘ n₃; have hm₁ : StrictMono m₁ := hm₀.comp hn₃
  obtain ⟨ζg, hζg, ξv, hξv, n₄, hn₄, hζg_lim, hξv_lim, hgv_lim⟩ := exists_subseq_grad_gv hg_gc hv_gc
    hz₀_OZ hz₀_OX hg_lip hv_lip (hz_m₀.comp hn₃.tendsto_atTop) (fun j ↦ hμ_pos (m₁ j))
    (hμ_lim.comp hm₁.tendsto_atTop)
  let m : ℕ → ℕ := m₁ ∘ n₄; have hm : StrictMono m := hm₁.comp hn₄
  have hz_m : Tendsto (z ∘ m) atTop (𝓝 z₀) := hz_n₁.comp (hn₂.comp (hn₃.comp hn₄)).tendsto_atTop
  have hlam_m : Tendsto (lam ∘ m) atTop (𝓝 lam₀) := hlam_lim.comp (hn₃.comp hn₄).tendsto_atTop
  have hζf_m : Tendsto (fun j ↦ gradient (fμ (μ (m j))) (z (m j))) atTop (𝓝 ζf) :=
    hζf_lim.comp hn₄.tendsto_atTop
  have hcon_lim : Tendsto (fun j ↦ gμ (μ (m j)) (z (m j)) - vμ (μ (m j)) (z (m j)).fst - ε)
      atTop (𝓝 (g z₀ - bilevelValueFun Y g z₀.fst - ε)) := hgv_lim.sub tendsto_const_nhds
  have hz₀_prod : z₀ ∈ prodLpSet X Y :=
    hprod_cl.mem_of_tendsto hz_m (Eventually.of_forall fun j ↦ (hkkt (m j)).1)
  have hcon_le : g z₀ - bilevelValueFun Y g z₀.fst - ε ≤ 0 :=
    le_of_tendsto hcon_lim (Eventually.of_forall fun j ↦ (hkkt (m j)).2.2.1)
  have hlam₀_nn : 0 ≤ lam₀ := tendsto_le_of_eventuallyLE
    (by simpa using (hε₂.comp hm.tendsto_atTop).neg) hlam_m
    (Eventually.of_forall fun j ↦ (hkkt (m j)).2.1)
  have hcomp₀ : lam₀ * (g z₀ - bilevelValueFun Y g z₀.fst - ε) = 0 :=
    tendsto_nhds_unique (hlam_m.mul hcon_lim) <| (hε₃.comp hm.tendsto_atTop).congr' <|
      Eventually.of_forall fun j ↦ ((hkkt (m j)).2.2.2.1).symm
  have hlift_cont : Continuous (fun u : E ↦ WithLp.toLp 2 (u, (0 : F))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  set w₀ : WithLp 2 (E × F) := -(ζf + lam₀ • ζg - lam₀ • WithLp.toLp 2 (ξv, 0))
  have hw₀_mem : w₀ ∈ VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀ :=
    normalCone_limit_of_infDist_tendsto hprod_cl hz_m
      (((hζf_m.add (hlam_m.smul hζg_lim)).sub
        (hlam_m.smul ((hlift_cont.tendsto ξv).comp hξv_lim))).neg)
      (fun j ↦ (hkkt (m j)).1) (hε₁.comp hm.tendsto_atTop) (fun j ↦ (hkkt (m j)).2.2.2.2)
  exact ⟨⟨(mem_prodLpSet_iff.1 hz₀_prod).1, (mem_prodLpSet_iff.1 hz₀_prod).2,
    sub_nonpos.1 hcon_le⟩, lam₀, hlam₀_nn, hcomp₀, ζf, hζf, ζg, hζg, ξv, hξv, w₀, hw₀_mem,
    add_neg_cancel _⟩

/-- Subsequential stationarity of approximate smoothed `KKT` points under `ENNAMCQ`: if `z₀` is a
cluster point of `z` at which `SatisfiesVFPsENNAMCQAt X Y g ε z₀` holds (with `z₀ ∈ O_Z` and
`z₀.fst ∈ O_X`), then the multiplier subsequence is automatically bounded and `z₀` satisfies
`IsVFPStationaryAt X Y f g ε z₀`. -/
theorem isVFPStationaryAt_of_approxSmoothedVFPKKT_ennamcq
    {X : Set E} {Y : Set F} (hX_closed : IsClosed X) (hY_closed : IsClosed Y)
    {O_Z : Set (WithLp 2 (E × F))} {O_X : Set E}
    {f g : WithLp 2 (E × F) → ℝ} {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {vμ : ℝ → E → ℝ} {ε : ℝ}
    (hf_gc : IsGradientConsistentOn O_Z f fμ) (hg_gc : IsGradientConsistentOn O_Z g gμ)
    (hv_gc : IsGradientConsistentOn O_X (bilevelValueFun Y g) vμ)
    {z₀ : WithLp 2 (E × F)} (hz₀_OZ : z₀ ∈ O_Z) (hz₀_OX : z₀.fst ∈ O_X)
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    (hcq : SatisfiesVFPsENNAMCQAt X Y g ε z₀)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {z : ℕ → WithLp 2 (E × F)} {lam ε₁ ε₂ ε₃ : ℕ → ℝ}
    (hkkt : ∀ k, IsApproxSmoothedVFPKKTAt X Y fμ gμ vμ ε (μ k) (z k) (lam k)
      (ε₁ k) (ε₂ k) (ε₃ k))
    (hε₁ : Tendsto ε₁ atTop (𝓝 0)) (hε₂ : Tendsto ε₂ atTop (𝓝 0)) (hε₃ : Tendsto ε₃ atTop (𝓝 0))
    (hz₀ : MapClusterPt z₀ atTop z) :
    IsVFPStationaryAt X Y f g ε z₀ := by
  obtain ⟨n₁, hn₁, hz_n₁⟩ := hz₀.tendsto_subseq
  have hlam_sub_bdd : Bornology.IsBounded (Set.range (lam ∘ n₁)) := by
    by_contra hnot_bdd
    obtain ⟨n₂, hn₂, hlam_gt⟩ := exists_strictMono_unbounded_pos_subseq hnot_bdd
      (fun j ↦ (hkkt (n₁ j)).2.1) (hε₂.comp hn₁.tendsto_atTop)
    let m₀ : ℕ → ℕ := n₁ ∘ n₂; have hm₀ : StrictMono m₀ := hn₁.comp hn₂
    have hlam_pos : ∀ k, 0 < lam (m₀ k) := fun k ↦
      (by positivity : (0 : ℝ) < k + 1).trans (hlam_gt k)
    have hinv_lim : Tendsto (fun k ↦ (lam (m₀ k))⁻¹) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ inv_nonneg.2 (hlam_pos k).le)
        (fun k ↦ (inv_anti₀ (by positivity) (hlam_gt k).le).trans_eq (one_div _).symm)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hz_m₀ : Tendsto (z ∘ m₀) atTop (𝓝 z₀) := hz_n₁.comp hn₂.tendsto_atTop
    obtain ⟨hbdd_f, _⟩ := isBounded_and_clusterPt_mem_clarkeGradSubdiff_of_isGradientConsistentOn
      hf_gc hz₀_OZ hf_lip hz_m₀ (fun k ↦ hμ_pos (m₀ k)) (hμ_lim.comp hm₀.tendsto_atTop)
    obtain ⟨ζg, hζg, ξv, hξv, n₃, hn₃, hζg_m, hξv_m, hgv_m⟩ := exists_subseq_grad_gv hg_gc hv_gc
      hz₀_OZ hz₀_OX hg_lip hv_lip hz_m₀ (fun k ↦ hμ_pos (m₀ k)) (hμ_lim.comp hm₀.tendsto_atTop)
    let m : ℕ → ℕ := m₀ ∘ n₃; have hm : StrictMono m := hm₀.comp hn₃
    have hz_m : Tendsto (z ∘ m) atTop (𝓝 z₀) := hz_m₀.comp hn₃.tendsto_atTop
    have hinv_m : Tendsto (fun j ↦ (lam (m j))⁻¹) atTop (𝓝 0) := hinv_lim.comp hn₃.tendsto_atTop
    have hcon_eq : g z₀ - bilevelValueFun Y g z₀.fst - ε = 0 := by
      refine tendsto_nhds_unique (hgv_m.sub tendsto_const_nhds) ?_
      have h0 : Tendsto (fun j ↦ (lam (m j))⁻¹ * ε₃ (m j)) atTop (𝓝 0) := by
        simpa using hinv_m.mul (hε₃.comp hm.tendsto_atTop)
      refine h0.congr fun j ↦ ?_
      have hcomp_j := (hkkt (m j)).2.2.2.1; have hne_j : lam (m j) ≠ 0 := (hlam_pos (n₃ j)).ne'
      rw [← hcomp_j, inv_mul_cancel_left₀ hne_j]; rfl
    obtain ⟨Mf, hMf⟩ := isBounded_iff_forall_norm_le.1 hbdd_f
    have hscaled_f : Tendsto (fun j ↦ (lam (m j))⁻¹ • gradient (fμ (μ (m j))) (z (m j)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa using hinv_m.mul_const (max Mf 0))
      have hnn : 0 ≤ (lam (m j))⁻¹ := inv_nonneg.2 (hlam_pos (n₃ j)).le
      rw [norm_smul, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left ((hMf _ ⟨n₃ j, rfl⟩).trans (le_max_left _ _)) hnn
    let w' : ℕ → WithLp 2 (E × F) := fun j ↦
      -((lam (m j))⁻¹ • gradient (fμ (μ (m j))) (z (m j)) + gradient (gμ (μ (m j))) (z (m j)) -
        WithLp.toLp 2 (gradient (vμ (μ (m j))) (z (m j)).fst, 0))
    set w₀ : WithLp 2 (E × F) := -(ζg - WithLp.toLp 2 (ξv, 0))
    have hw'_lim : Tendsto w' atTop (𝓝 w₀) := by
      have hsub := ((hscaled_f.add hζg_m).sub
        (((prodLp_continuous_toLp_left (0 : F)).tendsto ξv).comp hξv_m)).neg
      rw [zero_add] at hsub; exact hsub.congr fun _ ↦ rfl
    have hdist_w' : ∀ j, Metric.infDist (w' j)
        (VariationalAnalysis.convexNormalCone (prodLpSet X Y) (z (m j))) ≤
        (lam (m j))⁻¹ * ε₁ (m j) := fun j ↦ by
      have hpos_j : 0 < lam (m j) := hlam_pos (n₃ j)
      let u : WithLp 2 (E × F) :=
        -(gradient (fμ (μ (m j))) (z (m j)) + lam (m j) • gradient (gμ (μ (m j))) (z (m j)) -
          lam (m j) • WithLp.toLp 2 (gradient (vμ (μ (m j))) (z (m j)).fst, 0))
      rw [show w' j = (lam (m j))⁻¹ • u by
        simp only [w', u, smul_neg, smul_sub, smul_add, inv_smul_smul₀ hpos_j.ne']]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨νj, hνj, hlt⟩ := (Metric.infDist_lt_iff
          ⟨0, VariationalAnalysis.zero_mem_convexNormalCone (hkkt (m j)).1⟩).1
        (((hkkt (m j)).2.2.2.2).trans_lt (lt_add_of_pos_right _ (mul_pos hpos_j hδ)))
      refine (Metric.infDist_le_dist_of_mem
        (VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.2 hpos_j.le) hνj)).trans ?_
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos_j.le)]
      have hlt' : ‖u - νj‖ < ε₁ (m j) + lam (m j) * δ := by rwa [← dist_eq_norm]
      have hmul := mul_lt_mul_of_pos_left hlt' (inv_pos.2 hpos_j)
      have hid : (lam (m j))⁻¹ * (lam (m j) * δ) = δ := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos_j.ne', one_mul]
      rw [mul_add, hid] at hmul; exact hmul.le
    have hw₀_mem : w₀ ∈ VariationalAnalysis.convexNormalCone (prodLpSet X Y) z₀ :=
      normalCone_limit_of_infDist_tendsto (isClosed_prodLpSet hX_closed hY_closed) hz_m hw'_lim
        (fun j ↦ (hkkt (m j)).1) (by simpa using hinv_m.mul (hε₁.comp hm.tendsto_atTop)) hdist_w'
    have habn : IsAbnormalVFPZeroAt X Y g z₀ :=
      isAbnormalVFPZeroAt_iff_exists.2 ⟨ζg, hζg, ξv, hξv, w₀, hw₀_mem, add_neg_cancel _⟩
    rcases hcq.2 with hlt | ⟨_, hnot_abn⟩
    · linarith
    · exact hnot_abn habn
  exact isVFPStationaryAt_of_approxSmoothedVFPKKT_bounded hX_closed hY_closed
    hf_gc hg_gc hv_gc hz₀_OZ hz₀_OX hf_lip hg_lip hv_lip
    (fun j ↦ hμ_pos (n₁ j)) (hμ_lim.comp hn₁.tendsto_atTop) (fun j ↦ hkkt (n₁ j))
    (hε₁.comp hn₁.tendsto_atTop) (hε₂.comp hn₁.tendsto_atTop) (hε₃.comp hn₁.tendsto_atTop)
    hlam_sub_bdd hz_n₁.mapClusterPt

/-- Exact-`KKT` subsequential stationarity under bounded multipliers. -/
theorem isVFPStationaryAt_of_smoothedVFPKKT_bounded
    {X : Set E} {Y : Set F} (hX_closed : IsClosed X) (hY_closed : IsClosed Y)
    {O_Z : Set (WithLp 2 (E × F))} {O_X : Set E}
    {f g : WithLp 2 (E × F) → ℝ} {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {vμ : ℝ → E → ℝ} {ε : ℝ}
    (hf_gc : IsGradientConsistentOn O_Z f fμ) (hg_gc : IsGradientConsistentOn O_Z g gμ)
    (hv_gc : IsGradientConsistentOn O_X (bilevelValueFun Y g) vμ)
    {z₀ : WithLp 2 (E × F)} (hz₀_OZ : z₀ ∈ O_Z) (hz₀_OX : z₀.fst ∈ O_X)
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {z : ℕ → WithLp 2 (E × F)} {lam : ℕ → ℝ}
    (hkkt : ∀ k, IsSmoothedVFPKKTAt X Y fμ gμ vμ ε (μ k) (z k) (lam k))
    (hlam_bdd : Bornology.IsBounded (Set.range lam)) (hz₀ : MapClusterPt z₀ atTop z) :
    IsVFPStationaryAt X Y f g ε z₀ :=
  isVFPStationaryAt_of_approxSmoothedVFPKKT_bounded hX_closed hY_closed
    hf_gc hg_gc hv_gc hz₀_OZ hz₀_OX hf_lip hg_lip hv_lip hμ_pos hμ_lim
    (fun k ↦ (hkkt k).isApproxSmoothedVFPKKTAt le_rfl le_rfl rfl)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hlam_bdd hz₀

/-- Exact-`KKT` subsequential stationarity under `ENNAMCQ` at the cluster point `z₀`. -/
theorem isVFPStationaryAt_of_smoothedVFPKKT_ennamcq
    {X : Set E} {Y : Set F} (hX_closed : IsClosed X) (hY_closed : IsClosed Y)
    {O_Z : Set (WithLp 2 (E × F))} {O_X : Set E}
    {f g : WithLp 2 (E × F) → ℝ} {fμ gμ : ℝ → WithLp 2 (E × F) → ℝ} {vμ : ℝ → E → ℝ} {ε : ℝ}
    (hf_gc : IsGradientConsistentOn O_Z f fμ) (hg_gc : IsGradientConsistentOn O_Z g gμ)
    (hv_gc : IsGradientConsistentOn O_X (bilevelValueFun Y g) vμ)
    {z₀ : WithLp 2 (E × F)} (hz₀_OZ : z₀ ∈ O_Z) (hz₀_OX : z₀.fst ∈ O_X)
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    (hcq : SatisfiesVFPsENNAMCQAt X Y g ε z₀)
    {μ : ℕ → ℝ} (hμ_pos : ∀ k, 0 < μ k) (hμ_lim : Tendsto μ atTop (𝓝 0))
    {z : ℕ → WithLp 2 (E × F)} {lam : ℕ → ℝ}
    (hkkt : ∀ k, IsSmoothedVFPKKTAt X Y fμ gμ vμ ε (μ k) (z k) (lam k))
    (hz₀ : MapClusterPt z₀ atTop z) :
    IsVFPStationaryAt X Y f g ε z₀ :=
  isVFPStationaryAt_of_approxSmoothedVFPKKT_ennamcq hX_closed hY_closed
    hf_gc hg_gc hv_gc hz₀_OZ hz₀_OX hf_lip hg_lip hv_lip hcq hμ_pos hμ_lim
    (fun k ↦ (hkkt k).isApproxSmoothedVFPKKTAt le_rfl le_rfl rfl)
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hz₀

end SmoothedConvergence

/-! ### 6. Non-Vacuity Witnesses -/
private lemma clarkeGradSubdiff_inner_prodLp {E' F' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] (v₀ : E') (w₀ : F') (z₀ : WithLp 2 (E' × F')) :
    VariationalAnalysis.clarkeGradSubdiff
      (fun z : WithLp 2 (E' × F') ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ) z₀ =
      {WithLp.toLp 2 (v₀, w₀)} := by
  rw [show (fun z : WithLp 2 (E' × F') ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ) =
      innerSL ℝ (WithLp.toLp 2 (v₀, w₀)) by
    ext z; rw [innerSL_apply_apply, WithLp.prod_inner_apply]; rfl]
  exact ((innerSL ℝ (WithLp.toLp 2 (v₀, w₀))).hasStrictFDerivAt).clarkeGradSubdiff_eq_singleton

private lemma gradient_const_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : ℝ) (u : H) :
    gradient (fun _ : H ↦ c) u = 0 := by
  change (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (Function.const H c) u) = 0
  rw [fderiv_const]; simp

section Witnesses

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F]

/-- Positive witness for `IsVFPStationaryAt` on nontrivial real inner product spaces. -/
theorem exists_nontrivial_isVFPStationaryAt :
    ∃ (X : Set E) (Y : Set F) (f g : WithLp 2 (E × F) → ℝ) (ε : ℝ) (z₀ z₁ : WithLp 2 (E × F)),
      0 < ε ∧ z₀ ≠ z₁ ∧ g z₀ ≠ g z₁ ∧ IsVFPStationaryAt X Y f g ε z₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  let g : WithLp 2 (E × F) → ℝ := fun z ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ
  refine ⟨Set.univ, {0}, 0, g, 1, 0, WithLp.toLp 2 (v₀, w₀), zero_lt_one,
    fun h ↦ hv₀ (congr_arg WithLp.fst h).symm, ?_, ?_⟩
  · dsimp only [g]
    have h0 : ⟪v₀, (0 : WithLp 2 (E × F)).fst⟫_ℝ + ⟪w₀, (0 : WithLp 2 (E × F)).snd⟫_ℝ = 0 := by simp
    rw [h0]; change (0 : ℝ) ≠ ⟪v₀, v₀⟫_ℝ + ⟪w₀, w₀⟫_ℝ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [sq_pos_of_pos (norm_pos_iff.2 hv₀), sq_pos_of_pos (norm_pos_iff.2 hw₀)]
  · have hv_eq : bilevelValueFun {(0 : F)} g = innerSL ℝ v₀ := by
      ext x; rw [bilevelValueFun_singleton]; simp [g]
    refine ⟨⟨mem_univ _, rfl, by rw [hv_eq]; simp [g]⟩, 0, le_rfl, zero_mul _,
      0, by simp, WithLp.toLp 2 (v₀, w₀), by simp [g, clarkeGradSubdiff_inner_prodLp],
      v₀, ?_, 0, VariationalAnalysis.zero_mem_convexNormalCone (mem_prodLpSet_iff.2 ⟨trivial, rfl⟩),
      by simp⟩
    rw [hv_eq, ((innerSL ℝ v₀).hasStrictFDerivAt).clarkeGradSubdiff_eq_singleton]; rfl

/-- Negative witness for `IsVFPStationaryAt` at a strictly feasible point. -/
theorem exists_nontrivial_not_isVFPStationaryAt :
    ∃ (X : Set E) (Y : Set F) (f g : WithLp 2 (E × F) → ℝ) (ε : ℝ) (z₀ : WithLp 2 (E × F)),
      0 < ε ∧ z₀ ∈ vfpFeasibleSet X Y g ε ∧ z₀.fst ≠ 0 ∧ z₀.snd ≠ 0 ∧
        ¬ IsVFPStationaryAt X Y f g ε z₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  let f : WithLp 2 (E × F) → ℝ := fun z ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ
  let z₀ : WithLp 2 (E × F) := WithLp.toLp 2 (v₀, w₀)
  have hv0 : bilevelValueFun (Set.univ : Set F) (0 : WithLp 2 (E × F) → ℝ) z₀.fst = 0 := by
    rw [bilevelValueFun_apply, show ((fun y : F ↦ (0 : WithLp 2 (E × F) → ℝ)
      (WithLp.toLp 2 (z₀.fst, y))) '' Set.univ) = {0} from by ext x; simp, csInf_singleton]
  refine ⟨Set.univ, Set.univ, f, 0, 1, z₀, zero_lt_one,
    ⟨trivial, trivial, by rw [hv0]; norm_num⟩, hv₀, hw₀, ?_⟩
  rintro ⟨_, lam, _, hcomp, ζf, hζf, _, _, _, _, ν, hν, hsum⟩
  have hlam : lam = 0 := by rw [hv0] at hcomp; change lam * (0 - 0 - 1) = 0 at hcomp; linarith
  rw [show prodLpSet (Set.univ : Set E) (Set.univ : Set F) = Set.univ by ext; simp,
    VariationalAnalysis.convexNormalCone_univ, mem_singleton_iff] at hν
  rw [clarkeGradSubdiff_inner_prodLp, mem_singleton_iff] at hζf
  rw [hlam, hζf, hν, zero_smul, zero_smul, add_zero, sub_zero, add_zero] at hsum
  exact hv₀ (congr_arg WithLp.fst hsum)

/-- Positive witness for `SatisfiesVFPsNNAMCQAt` on nontrivial real inner product spaces. -/
theorem exists_nontrivial_satisfiesVFPsNNAMCQAt :
    ∃ (X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (ε : ℝ) (z₀ : WithLp 2 (E × F)),
      0 < ε ∧ z₀.fst ≠ 0 ∧ z₀.snd ≠ 0 ∧ SatisfiesVFPsNNAMCQAt X Y g ε z₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  let g : WithLp 2 (E × F) → ℝ := fun z ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ
  let z₀ : WithLp 2 (E × F) := WithLp.toLp 2 (v₀, w₀)
  refine ⟨Set.univ, {w₀}, g, 1, z₀, zero_lt_one, hv₀, hw₀, ?_⟩
  have hval : g z₀ - bilevelValueFun {w₀} g z₀.fst = 0 := by
    rw [bilevelValueFun_singleton]; simp [z₀]
  exact ⟨⟨trivial, rfl, by linarith⟩, Or.inl (by linarith)⟩

/-- Negative witness for `SatisfiesVFPsNNAMCQAt` at a feasible point. -/
theorem exists_nontrivial_not_satisfiesVFPsNNAMCQAt :
    ∃ (X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (z₀ : WithLp 2 (E × F)),
      z₀ ∈ vfpFeasibleSet X Y g 0 ∧ z₀.fst ≠ 0 ∧ z₀.snd ≠ 0 ∧
        ¬ SatisfiesVFPsNNAMCQAt X Y g 0 z₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  let z₀ : WithLp 2 (E × F) := WithLp.toLp 2 (v₀, w₀)
  have hv0 : bilevelValueFun {w₀} (0 : WithLp 2 (E × F) → ℝ) = 0 := by
    ext x; rw [bilevelValueFun_singleton]; rfl
  refine ⟨Set.univ, {w₀}, 0, z₀, ⟨trivial, rfl, by simp⟩, hv₀, hw₀, ?_⟩
  rintro ⟨_, hlt | ⟨_, hnot_abn⟩⟩
  · simp at hlt
  · refine hnot_abn (isAbnormalVFPZeroAt_iff_exists.2 ⟨0, by simp, 0, by simp [hv0], 0,
      VariationalAnalysis.zero_mem_convexNormalCone (mem_prodLpSet_iff.2 ⟨trivial, rfl⟩),
      prodLp_ext (by simp) (by simp)⟩)

/-- Positive witness for `SatisfiesVFPsENNAMCQAt` on nontrivial real inner product spaces. -/
theorem exists_nontrivial_satisfiesVFPsENNAMCQAt :
    ∃ (X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (ε : ℝ) (z₀ : WithLp 2 (E × F)),
      0 < ε ∧ z₀.fst ≠ 0 ∧ z₀.snd ≠ 0 ∧ SatisfiesVFPsENNAMCQAt X Y g ε z₀ := by
  obtain ⟨X, Y, g, ε, z₀, hε, hfst, hsnd, hcq⟩ :=
    exists_nontrivial_satisfiesVFPsNNAMCQAt (E := E) (F := F)
  exact ⟨X, Y, g, ε, z₀, hε, hfst, hsnd,
    (satisfiesVFPsENNAMCQAt_iff_satisfiesVFPsNNAMCQAt hcq.1).2 hcq⟩

/-- Negative witness for `SatisfiesVFPsENNAMCQAt` on nontrivial real inner product spaces. -/
theorem exists_nontrivial_not_satisfiesVFPsENNAMCQAt :
    ∃ (X : Set E) (Y : Set F) (g : WithLp 2 (E × F) → ℝ) (z₀ : WithLp 2 (E × F)),
      z₀ ∈ prodLpSet X Y ∧ z₀.fst ≠ 0 ∧ z₀.snd ≠ 0 ∧
        ¬ SatisfiesVFPsENNAMCQAt X Y g 0 z₀ := by
  obtain ⟨X, Y, g, z₀, hfeas, hfst, hsnd, hnot⟩ :=
    exists_nontrivial_not_satisfiesVFPsNNAMCQAt (E := E) (F := F)
  exact ⟨X, Y, g, z₀, vfpFeasibleSet_subset_prodLpSet X Y g 0 hfeas, hfst, hsnd,
    fun h ↦ hnot ((satisfiesVFPsENNAMCQAt_iff_satisfiesVFPsNNAMCQAt hfeas).1 h)⟩

/-- Positive witness for `SatisfiesSmoothedENNAMCQAt` on nontrivial real Hilbert spaces. -/
theorem exists_nontrivial_satisfiesSmoothedENNAMCQAt [CompleteSpace E] [CompleteSpace F] :
    ∃ (X : Set E) (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (vμ : ℝ → E → ℝ)
      (ε μ : ℝ) (z₀ : WithLp 2 (E × F)),
      0 < ε ∧ 0 < μ ∧ z₀.fst ≠ 0 ∧ z₀.snd ≠ 0 ∧
        SatisfiesSmoothedENNAMCQAt X Y gμ vμ ε μ z₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  refine ⟨Set.univ, {w₀}, fun μ z ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ + μ,
    fun μ x ↦ ⟪v₀, x⟫_ℝ + ⟪w₀, w₀⟫_ℝ + μ, 1, 1, WithLp.toLp 2 (v₀, w₀),
    zero_lt_one, zero_lt_one, hv₀, hw₀, mem_prodLpSet_iff.2 ⟨trivial, rfl⟩, Or.inl (by simp)⟩

/-- Negative witness for `SatisfiesSmoothedENNAMCQAt` on nontrivial real Hilbert spaces. -/
theorem exists_nontrivial_not_satisfiesSmoothedENNAMCQAt [CompleteSpace E] [CompleteSpace F] :
    ∃ (X : Set E) (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (vμ : ℝ → E → ℝ)
      (ε μ : ℝ) (z₀ : WithLp 2 (E × F)),
      0 < ε ∧ 0 < μ ∧ z₀ ∈ prodLpSet X Y ∧ z₀.fst ≠ 0 ∧ z₀.snd ≠ 0 ∧
        ¬ SatisfiesSmoothedENNAMCQAt X Y gμ vμ ε μ z₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  let z₀ : WithLp 2 (E × F) := WithLp.toLp 2 (v₀, w₀)
  refine ⟨Set.univ, {w₀}, fun _ _ ↦ 0, fun _ _ ↦ -1, 1, 1, z₀,
    zero_lt_one, zero_lt_one, mem_prodLpSet_iff.2 ⟨trivial, rfl⟩, hv₀, hw₀, ?_⟩
  rintro ⟨_, hlt | ⟨_, hnot_mem⟩⟩
  · norm_num at hlt
  · refine hnot_mem ?_
    change -(gradient (fun _ : WithLp 2 (E × F) ↦ (0 : ℝ)) z₀ -
      WithLp.toLp 2 (gradient (fun _ : E ↦ (-1 : ℝ)) z₀.fst, 0)) ∈
      VariationalAnalysis.convexNormalCone (prodLpSet Set.univ {w₀}) z₀
    rw [gradient_const_zero, gradient_const_zero,
      show -(0 - WithLp.toLp 2 ((0 : E), (0 : F))) = 0 from prodLp_ext (by simp) (by simp)]
    exact VariationalAnalysis.zero_mem_convexNormalCone (mem_prodLpSet_iff.2 ⟨trivial, rfl⟩)

end Witnesses

end Papers.arxiv_2401_17852
