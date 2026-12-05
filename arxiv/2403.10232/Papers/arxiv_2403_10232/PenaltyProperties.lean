module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import Papers.arxiv_2403_10232.PenaltyObjective
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Regularity, Compact Sublevel Sets, and Quadratic-Penalty Convergence of $Q$

This module establishes the topological and variational properties of the nonsmooth regularized
objectives and the extended-real quadratic-penalty objective $Q$ (`totalObjectiveEReal`) from
Section IV and Appendix C of Faramarzi, Haddadi, Amini, Ahookhosh, and Chatzinotas
(`arXiv:2403.10232v1`) under standard Lean axioms: continuity, properness, and lower
semicontinuity of $r_h$, $r_v$, $\mathcal{P}$, $r_\theta$, and $Q$; closedness, boundedness, and
compactness of sublevel sets `sublevelSetQ`; global minimizer existence; and quadratic-penalty
convergence as $\mu_h, \mu_v \to 0^+$.

## Source correspondence

Read against `main.tex`:
- Section IV, `\label{eq23}`–`\label{eq_30}` (lines 364–415): `continuous_rH`,
  `lowerSemicontinuous_rH_coe`, `continuous_rV`, `lowerSemicontinuous_rV_coe`,
  `continuous_l1NuclearObjective`, `continuous_totalObjectiveReal`, `lowerSemicontinuous_rTheta`,
  `rTheta_zero_of_nonneg`, `exists_rTheta_ne_top`, `totalObjectiveEReal_zero_ne_top`,
  `exists_totalObjectiveEReal_ne_top`, `lowerSemicontinuous_totalObjectiveEReal`.
- Section IV-A & Appendix C, `\label{appendixC}` (lines 799–804, 1485–1506): `sublevelSetQ`,
  `mem_sublevelSetQ_iff`, `mem_sublevelSetQ_coe_iff`, `isClosed_sublevel_totalObjectiveEReal`,
  `isBounded_sublevel_totalObjectiveEReal`, `isCompact_sublevel_totalObjectiveEReal`.
- Section IV, `\label{eq27}`–`\label{eq28}` (lines 378–392):
  `exists_global_minimizer_totalObjectiveEReal`, `exists_minimizer_l1NuclearObjective`,
  `quadratic_penalty_clusterPoint_isMinOn`, `quadratic_penalty_tendsto_of_unique_minimizer`.
-/

public section

namespace TauCeti

open Set Filter
open scoped Topology NNReal RealInnerProductSpace

/-- The ω-limit set (cluster-point set) of a sequence `x : ℕ → X`. -/
def omegaLimitSet {X : Type*} [TopologicalSpace X] (x : ℕ → X) : Set X :=
  {y | MapClusterPt y Filter.atTop x}

/-- In a first-countable space, `y ∈ omegaLimitSet x` iff some strictly monotone subsequence
`x ∘ σ` converges to `y`. -/
theorem mem_omegaLimitSet_iff_exists_subseq {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {x : ℕ → X} {y : X} :
    y ∈ omegaLimitSet x ↔
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Filter.Tendsto (x ∘ σ) Filter.atTop (𝓝 y) := by
  constructor
  · intro hy
    obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 y)
    have hfreq : ∀ n N, ∃ k ≥ N, x k ∈ U n := by
      intro n N
      have hmem : U n ∈ 𝓝 y := hU.mem n
      exact Filter.frequently_atTop.mp ((mapClusterPt_iff_frequently.mp hy) (U n) hmem) N
    let build : ℕ → ℕ :=
      Nat.rec (hfreq 0 0).choose (fun n prev ↦ (hfreq (n + 1) (prev + 1)).choose)
    have hbuild_mem : ∀ n, x (build n) ∈ U n := by
      intro n
      cases n with
      | zero => exact (hfreq 0 0).choose_spec.2
      | succ m => exact (hfreq (m + 1) (build m + 1)).choose_spec.2
    have hbuild_mono : StrictMono build := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (hfreq (n + 1) (build n + 1)).choose_spec.1
    refine ⟨build, hbuild_mono, ?_⟩
    rw [hU.tendsto_right_iff]
    intro n _
    refine Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ hU.antitone hm (hbuild_mem m)⟩
  · rintro ⟨σ, hσ, hlim⟩
    rw [omegaLimitSet, Set.mem_ofPred_eq, mapClusterPt_iff_frequently]
    intro s hs
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually hs)
    exact ⟨σ (max M N), le_trans (le_max_right M N) (hσ.id_le _), hM _ (le_max_left M N)⟩

/-- Every bounded sequence in a proper metric space has a nonempty ω-limit set. -/
theorem nonempty_omegaLimitSet_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) :
    (omegaLimitSet x).Nonempty := by
  obtain ⟨y, _, σ, hσ, hlim⟩ := hbdd.isCompact_closure.tendsto_subseq
    (fun k ↦ subset_closure (Set.mem_range_self k))
  exact ⟨y, mem_omegaLimitSet_iff_exists_subseq.mpr ⟨σ, hσ, hlim⟩⟩

private lemma isCompact_omegaLimitSet_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) :
    IsCompact (omegaLimitSet x) := by
  have hcl : IsClosed (omegaLimitSet x) := by
    have heq : omegaLimitSet x = ⋂ N : ℕ, closure (x '' Set.Ici N) := by
      ext y
      simp only [omegaLimitSet, Set.mem_ofPred_eq, MapClusterPt,
        clusterPt_iff_forall_mem_closure, Set.mem_iInter]
      refine ⟨fun h N ↦ h _ (Filter.image_mem_map (Filter.Ici_mem_atTop N)), fun h s hs ↦ ?_⟩
      obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp (Filter.mem_map.mp hs)
      exact closure_mono (by rintro _ ⟨k, hk, rfl⟩; exact hN k hk) (h N)
    rw [heq]
    exact isClosed_iInter fun _ ↦ isClosed_closure
  have hsub : omegaLimitSet x ⊆ closure (Set.range x) := fun y hy ↦ by
    obtain ⟨σ, _, hlim⟩ := mem_omegaLimitSet_iff_exists_subseq.mp hy
    exact isClosed_closure.mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun m ↦ subset_closure (Set.mem_range_self (σ m)))
  exact hbdd.isCompact_closure.of_isClosed_subset hcl hsub

/-- Every bounded sequence in a proper metric space approaches its ω-limit set in
`Metric.infDist`. -/
theorem tendsto_infDist_omegaLimitSet_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {x : ℕ → X} (hbdd : Bornology.IsBounded (Set.range x)) :
    Filter.Tendsto (fun k ↦ Metric.infDist (x k) (omegaLimitSet x)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hstep : ∀ N, ∃ k ≥ N, ε ≤ Metric.infDist (x k) (omegaLimitSet x) := fun N ↦ by
    obtain ⟨k, hkN, hk⟩ := hnot N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk
    exact ⟨k, hkN, hk⟩
  let σ : ℕ → ℕ := Nat.rec (hstep 0).choose (fun _ prev ↦ (hstep (prev + 1)).choose)
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (hstep (σ m + 1)).choose_spec.1
  have hσ_ge : ∀ m, ε ≤ Metric.infDist (x (σ m)) (omegaLimitSet x) := fun m ↦ by
    cases m with
    | zero => exact (hstep 0).choose_spec.2
    | succ k => exact (hstep (σ k + 1)).choose_spec.2
  obtain ⟨y, _, τ, hτ, hlim⟩ := hbdd.isCompact_closure.tendsto_subseq
    (fun m ↦ subset_closure (Set.mem_range_self (σ m)))
  have hy : y ∈ omegaLimitSet x :=
    mem_omegaLimitSet_iff_exists_subseq.mpr ⟨σ ∘ τ, hσ_mono.comp hτ, hlim⟩
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  have hlt : Metric.infDist (x (σ (τ J))) (omegaLimitSet x) < ε :=
    (Metric.infDist_le_dist_of_mem hy).trans_lt (hJ J le_rfl)
  exact not_lt_of_ge (hσ_ge (τ J)) hlt

/-- Proximal optimality inclusion in the limiting subdifferential. -/
theorem toDual_prox_mem_limitingSubdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {α : ℝ} {x g y : H}
    (hα : 0 < α) (hbot : ∀ z, f z ≠ ⊥) (htop : f y ≠ ⊤)
    (hprox : y ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal α) (x - α • g)) :
    InnerProductSpace.toDual ℝ H ((1 / α) • (x - y) - g) ∈
      VariationalAnalysis.limitingSubdiff f y := by
  let τ : ℝ≥0 := Real.toNNReal α
  have hτ_pos : 0 < τ := Real.toNNReal_pos.mpr hα
  let w : H := x - α • g
  let q : H → ℝ := fun z ↦ (1 / (2 * α)) * ‖z - w‖ ^ 2
  have hmin : IsMinOn (fun z ↦ f z + (q z : EReal)) Set.univ y := by
    have hm := TauCeti.mem_moreauYosidaResolvent_iff_isMinOn.mp hprox
    intro z _
    have hle : f y + (((edist w y) ^ 2 / (2 * (τ : ENNReal)) : ENNReal) : EReal) ≤
        f z + (((edist w z) ^ 2 / (2 * (τ : ENNReal)) : ENNReal) : EReal) :=
      hm (Set.mem_univ z)
    have hrw : ∀ u : H,
        (((edist w u) ^ 2 / (2 * (τ : ENNReal)) : ENNReal) : EReal) = (q u : EReal) := fun u ↦ by
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos w u, Real.coe_toNNReal α hα.le,
        dist_comm, dist_eq_norm]
      congr 1
      dsimp only [q]
      ring
    change f y + (q y : EReal) ≤ f z + (q z : EReal)
    rwa [← hrw y, ← hrw z]
  have h0_mem : (0 : H →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun z ↦ f z + (q z : EReal)) y :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn
      (by intro h; exact (EReal.add_eq_bot_iff.mp h).elim (hbot y) (EReal.coe_ne_bot _))
      (by simp [htop])
      Filter.univ_mem hmin
  have hq_c1 : ContDiff ℝ 1 q :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hq_fderiv : HasFDerivAt q (InnerProductSpace.toDual ℝ H ((1 / α) • (y - w))) y := by
    have h1 := ((hasFDerivAt_id y).sub_const w).norm_sq.const_mul (1 / (2 * α))
    dsimp only [id_eq] at h1
    have hf' : (1 / (2 * α)) • (2 • (innerSL ℝ (y - w)).comp (ContinuousLinearMap.id ℝ H)) =
        InnerProductSpace.toDual ℝ H ((1 / α) • (y - w)) := by
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, inner_smul_left,
        RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hα.ne']
    rw [hf'] at h1
    exact h1
  have hsub := (VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    hq_c1.contDiffAt).mp h0_mem
  rw [hq_fderiv.fderiv] at hsub
  have heq_dual : (0 : H →L[ℝ] ℝ) - InnerProductSpace.toDual ℝ H ((1 / α) • (y - w)) =
      InnerProductSpace.toDual ℝ H ((1 / α) • (x - y) - g) := by
    ext v
    dsimp only [w]
    simp only [zero_sub, neg_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real]
    field_simp [hα.ne']
    ring
  rwa [heq_dual] at hsub

private lemma antitone_tendsto_of_subseq {f : ℕ → ℝ} (hf : Antitone f) {σ : ℕ → ℕ}
    (hσ : StrictMono σ) {c : ℝ} (hlim : Filter.Tendsto (f ∘ σ) Filter.atTop (𝓝 c)) :
    (∀ k, c ≤ f k) ∧ Filter.Tendsto f Filter.atTop (𝓝 c) := by
  have hle : ∀ k, c ≤ f k := fun k ↦ by
    refine le_of_tendsto hlim ?_
    obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hσ.tendsto_atTop k
    exact Filter.eventually_atTop.mpr ⟨M, fun m hm ↦ hf (hM m hm)⟩
  refine ⟨hle, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨σ M, fun k hk ↦ ?_⟩
  have h1 : f k ≤ f (σ M) := hf hk
  have h2 : f (σ M) - c < ε := by
    have hdist := hM M le_rfl
    dsimp only [Function.comp_apply] at hdist
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle (σ M)))] at hdist
    exact hdist
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle k))]
  linarith

/-- **Bolte–Sabach–Teboulle / Attouch–Bolte–Svaiter KL descent convergence theorem**:
a bounded sequence satisfying sufficient descent (`H1`), relative error (`H2`), continuity along
convergent subsequences (`H3`), and the subdifferential Kurdyka–Łojasiewicz property
(`IsSubdiffKLFun`) has finite length (`Summable (fun k ↦ ‖z (k + 1) - z k‖)`) and converges to a
critical point. -/
theorem summable_norm_sub_and_tendsto_of_kl_descent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {Φ : E → EReal} {z : ℕ → E}
    (hbot : ∀ p, Φ p ≠ ⊥)
    (hkl : VariationalAnalysis.IsSubdiffKLFun Φ)
    (hbdd : Bornology.IsBounded (Set.range z))
    (htop : ∀ k, Φ (z k) ≠ ⊤)
    (hH1 : ∃ a > (0 : ℝ), ∀ k,
      Φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ Φ (z k))
    (hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ u ∈ VariationalAnalysis.limitingSubdiff Φ (z (k + 1)), ‖u‖ ≤ b * ‖z (k + 1) - z k‖)
    (hH3 : ∀ p (σ : ℕ → ℕ), StrictMono σ → Filter.Tendsto (z ∘ σ) Filter.atTop (𝓝 p) →
      Φ p ≠ ⊤ ∧
        Filter.Tendsto (fun j ↦ (Φ (z (σ j))).toReal) Filter.atTop (𝓝 (Φ p).toReal)) :
    ∃ c_star : ℝ,
      Filter.Tendsto (fun k ↦ (Φ (z k)).toReal) Filter.atTop (𝓝 c_star) ∧
      Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ z_star : E,
        Filter.Tendsto z Filter.atTop (𝓝 z_star) ∧
        (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ z_star := by
  obtain ⟨a, ha_pos, hdesc_ereal⟩ := hH1
  obtain ⟨b, hb_pos, hsub_err⟩ := hH2
  let f : ℕ → ℝ := fun k ↦ (Φ (z k)).toReal
  have hdesc : ∀ k, f (k + 1) + a * ‖z (k + 1) - z k‖ ^ 2 ≤ f k := fun k ↦ by
    have h1 := hdesc_ereal k
    rw [← EReal.coe_toReal (htop (k + 1)) (hbot (z (k + 1))),
      ← EReal.coe_toReal (htop k) (hbot (z k)), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact h1
  have hf_anti : Antitone f := antitone_nat_of_succ_le fun k ↦ by
    have hnn : 0 ≤ a * ‖z (k + 1) - z k‖ ^ 2 := mul_nonneg ha_pos.le (sq_nonneg _)
    linarith [hdesc k]
  let Ω : Set E := omegaLimitSet z
  have hΩ_ne : Ω.Nonempty := nonempty_omegaLimitSet_of_isBounded hbdd
  have hΩ_comp : IsCompact Ω := isCompact_omegaLimitSet_of_isBounded hbdd
  obtain ⟨p₀, hp₀⟩ := hΩ_ne
  obtain ⟨σ₀, hσ₀, hlim₀⟩ := mem_omegaLimitSet_iff_exists_subseq.mp hp₀
  have hp₀_H3 := hH3 p₀ σ₀ hσ₀ hlim₀
  let c_star : ℝ := (Φ p₀).toReal
  obtain ⟨hf_ge, hf_lim⟩ := antitone_tendsto_of_subseq hf_anti hσ₀ hp₀_H3.2
  have hstep_zero : Filter.Tendsto (fun k ↦ ‖z (k + 1) - z k‖) Filter.atTop (𝓝 0) := by
    have hdiff : Filter.Tendsto (fun k ↦ (f k - f (k + 1)) / a) Filter.atTop (𝓝 0) := by
      have h1 := ((hf_lim.sub (hf_lim.comp (Filter.tendsto_add_atTop_nat 1))).div_const a)
      simpa only [sub_self, zero_div, Function.comp_apply] using h1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hdiff)
    have hsq : ‖z (k + 1) - z k‖ ^ 2 ≤ (f k - f (k + 1)) / a := by
      rw [le_div_iff₀ ha_pos]; linarith [hdesc k]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hΩ_const : ∀ p ∈ Ω, Φ p = (c_star : EReal) := fun p hp ↦ by
    obtain ⟨σ, hσ, hlim⟩ := mem_omegaLimitSet_iff_exists_subseq.mp hp
    have h3 := hH3 p σ hσ hlim
    have heq : (Φ p).toReal = c_star :=
      tendsto_nhds_unique h3.2 (hf_lim.comp hσ.tendsto_atTop)
    rw [← EReal.coe_toReal h3.1 (hbot p), heq]
  have hΩ_crit : ∀ p ∈ Ω, (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Φ p := fun p hp ↦ by
    obtain ⟨σ, hσ, hlim⟩ := mem_omegaLimitSet_iff_exists_subseq.mp hp
    have h3 := hH3 p σ hσ hlim
    have hσ_succ : ∀ j, ∃ m, σ (j + 1) = m + 1 := fun j ↦
      Nat.exists_eq_succ_of_ne_zero
        ((Nat.zero_le (σ 0)).trans_lt (hσ (Nat.succ_pos j))).ne'
    choose m hm using hσ_succ
    have hm_top : Filter.Tendsto m Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro N
      obtain ⟨J, hJ⟩ := Filter.tendsto_atTop_atTop.mp hσ.tendsto_atTop (N + 1)
      refine ⟨J, fun j hj ↦ ?_⟩
      have h1 : N + 1 ≤ σ (j + 1) := hJ (j + 1) (hj.trans (Nat.le_succ j))
      rw [hm j] at h1; omega
    choose u hu_mem hu_norm using hsub_err
    have hu_zero : Filter.Tendsto (fun j ↦ u (m j)) Filter.atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hu_norm (m j)) ?_
      simpa only [mul_zero, Function.comp_apply] using (hstep_zero.comp hm_top).const_mul b
    have hz_shift : Filter.Tendsto (fun j ↦ z (m j + 1)) Filter.atTop (𝓝 p) :=
      (hlim.comp (Filter.tendsto_add_atTop_nat 1)).congr fun j ↦ by
        dsimp only [Function.comp_apply]; rw [hm j]
    have hval_shift :
        Filter.Tendsto (fun j ↦ (Φ (z (m j + 1))).toReal) Filter.atTop (𝓝 (Φ p).toReal) :=
      (h3.2.comp (Filter.tendsto_add_atTop_nat 1)).congr fun j ↦ by
        dsimp only [Function.comp_apply]; rw [hm j]
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto (hbot p) h3.1
      (fun j ↦ hu_mem (m j)) hz_shift hval_shift hu_zero
  by_cases hfin : ∃ K, f K = c_star
  · obtain ⟨K, hK⟩ := hfin
    have hconst_tail : ∀ k ≥ K, z k = z K := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        have hfm : f m = c_star := le_antisymm ((hf_anti hm).trans_eq hK) (hf_ge m)
        have hfm1 : f (m + 1) = c_star :=
          le_antisymm ((hf_anti (hm.trans (Nat.le_succ m))).trans_eq hK) (hf_ge (m + 1))
        have hsq0 : ‖z (m + 1) - z m‖ ^ 2 ≤ 0 := by
          have := hdesc m; rw [hfm, hfm1] at this; nlinarith
        have hnorm0 : ‖z (m + 1) - z m‖ = 0 :=
          le_antisymm (by nlinarith [sq_nonneg ‖z (m + 1) - z m‖]) (norm_nonneg _)
        exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).trans ih
    have hsum : Summable (fun k ↦ ‖z (k + 1) - z k‖) := by
      refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
      rw [Finset.mem_range, not_lt] at hk
      rw [hconst_tail (k + 1) (hk.trans (Nat.le_succ k)), hconst_tail k hk, sub_self, norm_zero]
    have hlim_z : Filter.Tendsto z Filter.atTop (𝓝 (z K)) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ (hconst_tail k hk).symm⟩)
    have hzK_Ω : z K ∈ Ω :=
      mem_omegaLimitSet_iff_exists_subseq.mpr ⟨id, strictMono_id, hlim_z⟩
    exact ⟨c_star, hf_lim, hsum, z K, hlim_z, hΩ_crit (z K) hzK_Ω⟩
  · push Not at hfin
    have hf_gt : ∀ k, c_star < f k := fun k ↦ lt_of_le_of_ne (hf_ge k) (Ne.symm (hfin k))
    have hΩ_kl : ∀ p ∈ Ω, VariationalAnalysis.HasLocalSubdiffKLAt Φ p :=
      fun p hp ↦ hkl p ⟨0, hΩ_crit p hp⟩
    obtain ⟨ε, hε_pos, η, ψ, hKL⟩ := VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
      hΩ_comp ⟨p₀, hp₀⟩ hΩ_const hΩ_kl
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp (tendsto_infDist_omegaLimitSet_of_isBounded hbdd))
      ε hε_pos
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hf_lim) η hKL.1.eta_pos
    let K : ℕ := max 1 (max K₁ K₂)
    have hK_ge1 : 1 ≤ K := le_max_left _ _
    have hK_dist : ∀ k ≥ K, Metric.infDist (z k) Ω < ε := fun k hk ↦ by
      have h1 := hK₁ k ((le_max_left K₁ K₂).trans ((le_max_right 1 _).trans hk))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at h1
    have hK_val : ∀ k ≥ K, f k ∈ Set.Ioo c_star (c_star + η) := fun k hk ↦ by
      have h1 := hK₂ k ((le_max_right K₁ K₂).trans ((le_max_right 1 _).trans hk))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf_ge k))] at h1
      exact ⟨hf_gt k, by linarith⟩
    have hstep_ineq : ∀ k ≥ K,
        2 * ‖z (k + 1) - z k‖ ≤
          ‖z k - z (k - 1)‖ + (b / a) * (ψ (f k - c_star) - ψ (f (k + 1) - c_star)) := by
      intro k hk
      have hk1 : 1 ≤ k := hK_ge1.trans hk
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      obtain ⟨u, hu_mem, hu_norm⟩ := hsub_err (k - 1)
      rw [hk_eq] at hu_mem hu_norm
      have hkl_k : 1 ≤ deriv ψ (f k - c_star) * ‖u‖ :=
        hKL.2 (z k) (hK_dist k hk) (hbot (z k)) (htop k) (hK_val k hk) u hu_mem
      have hval_k := hK_val k hk
      have hderiv_pos : 0 < deriv ψ (f k - c_star) :=
        hKL.1.deriv_pos ⟨sub_pos.mpr hval_k.1, by linarith [hval_k.2]⟩
      have h1_le : 1 ≤ deriv ψ (f k - c_star) * (b * ‖z k - z (k - 1)‖) :=
        hkl_k.trans (mul_le_mul_of_nonneg_left hu_norm hderiv_pos.le)
      have hconc : deriv ψ (f k - c_star) * (f k - f (k + 1)) ≤
          ψ (f k - c_star) - ψ (f (k + 1) - c_star) := by
        have h := hKL.1.mul_sub_le_sub (sub_nonneg.mpr (hf_ge (k + 1)))
          (sub_le_sub_right (hf_anti (Nat.le_succ k)) c_star)
          (by linarith [hval_k.2]) (sub_pos.mpr hval_k.1)
        dsimp only [c_star] at h ⊢
        linarith
      have hΔ_nn : 0 ≤ ψ (f k - c_star) - ψ (f (k + 1) - c_star) :=
        (mul_nonneg hderiv_pos.le (sub_nonneg.mpr (hf_anti (Nat.le_succ k)))).trans hconc
      have hprod : ‖z (k + 1) - z k‖ ^ 2 ≤
          ‖z k - z (k - 1)‖ * ((b / a) * (ψ (f k - c_star) - ψ (f (k + 1) - c_star))) := by
        have hdesc_k : a * ‖z (k + 1) - z k‖ ^ 2 ≤ f k - f (k + 1) := by linarith [hdesc k]
        have hmul1 : a * ‖z (k + 1) - z k‖ ^ 2 ≤
            deriv ψ (f k - c_star) * (b * ‖z k - z (k - 1)‖) * (f k - f (k + 1)) := by
          calc a * ‖z (k + 1) - z k‖ ^ 2
              = 1 * (a * ‖z (k + 1) - z k‖ ^ 2) := (one_mul _).symm
            _ ≤ (deriv ψ (f k - c_star) * (b * ‖z k - z (k - 1)‖)) *
                  (a * ‖z (k + 1) - z k‖ ^ 2) :=
                mul_le_mul_of_nonneg_right h1_le (mul_nonneg ha_pos.le (sq_nonneg _))
            _ ≤ (deriv ψ (f k - c_star) * (b * ‖z k - z (k - 1)‖)) * (f k - f (k + 1)) :=
                mul_le_mul_of_nonneg_left hdesc_k (by positivity)
        have hmul2 : a * ‖z (k + 1) - z k‖ ^ 2 ≤
            b * ‖z k - z (k - 1)‖ * (ψ (f k - c_star) - ψ (f (k + 1) - c_star)) := by
          calc a * ‖z (k + 1) - z k‖ ^ 2
              ≤ b * ‖z k - z (k - 1)‖ * (deriv ψ (f k - c_star) * (f k - f (k + 1))) := by
                linarith [hmul1]
            _ ≤ b * ‖z k - z (k - 1)‖ * (ψ (f k - c_star) - ψ (f (k + 1) - c_star)) :=
                mul_le_mul_of_nonneg_left hconc (by positivity)
        have hdiv : ‖z (k + 1) - z k‖ ^ 2 ≤
            (b * ‖z k - z (k - 1)‖ * (ψ (f k - c_star) - ψ (f (k + 1) - c_star))) / a :=
          (le_div_iff₀ ha_pos).mpr (by linarith [hmul2])
        calc ‖z (k + 1) - z k‖ ^ 2
            ≤ (b * ‖z k - z (k - 1)‖ * (ψ (f k - c_star) - ψ (f (k + 1) - c_star))) / a := hdiv
          _ = ‖z k - z (k - 1)‖ * ((b / a) * (ψ (f k - c_star) - ψ (f (k + 1) - c_star))) := by
              ring
      have hsq : (2 * ‖z (k + 1) - z k‖) ^ 2 ≤
          (‖z k - z (k - 1)‖ + (b / a) * (ψ (f k - c_star) - ψ (f (k + 1) - c_star))) ^ 2 := by
        nlinarith [hprod, sq_nonneg (‖z k - z (k - 1)‖ -
          (b / a) * (ψ (f k - c_star) - ψ (f (k + 1) - c_star)))]
      have hrhs_nn : 0 ≤ ‖z k - z (k - 1)‖ +
          (b / a) * (ψ (f k - c_star) - ψ (f (k + 1) - c_star)) := by positivity
      nlinarith [hsq, norm_nonneg (z (k + 1) - z k), hrhs_nn]
    have hsum_bound : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, ‖z (K + j + 1) - z (K + j)‖ ≤
          ‖z K - z (K - 1)‖ + (b / a) * ψ (f K - c_star) := by
      intro m
      have htele : ∑ j ∈ Finset.range m,
          (ψ (f (K + j) - c_star) - ψ (f (K + j + 1) - c_star)) =
            ψ (f K - c_star) - ψ (f (K + m) - c_star) := by
        induction m with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have : K + n + 1 = K + (n + 1) := by omega
          rw [this]; ring
      have h1 : 2 * ∑ j ∈ Finset.range m, ‖z (K + j + 1) - z (K + j)‖ ≤
          (∑ j ∈ Finset.range m, ‖z (K + j) - z (K + j - 1)‖) +
            (b / a) * (∑ j ∈ Finset.range m,
              (ψ (f (K + j) - c_star) - ψ (f (K + j + 1) - c_star))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hstep_ineq (K + j) (Nat.le_add_right K j)
      have hψ_nn : 0 ≤ ψ (f (K + m) - c_star) := by
        have hv := hK_val (K + m) (Nat.le_add_right K m)
        exact hKL.1.nonneg ⟨sub_nonneg.mpr hv.1.le, by linarith [hv.2]⟩
      have hshift : ∑ j ∈ Finset.range m, ‖z (K + j) - z (K + j - 1)‖ ≤
          ‖z K - z (K - 1)‖ + ∑ j ∈ Finset.range m, ‖z (K + j + 1) - z (K + j)‖ := by
        cases m with
        | zero => simp [norm_nonneg]
        | succ n =>
          rw [Finset.sum_range_succ', Finset.sum_range_succ]
          simp only [add_zero]
          have heq : ∑ j ∈ Finset.range n, ‖z (K + (j + 1)) - z (K + (j + 1) - 1)‖ =
              ∑ j ∈ Finset.range n, ‖z (K + j + 1) - z (K + j)‖ :=
            Finset.sum_congr rfl fun j _ ↦ by
              have h1' : K + (j + 1) = K + j + 1 := by omega
              have h2' : K + (j + 1) - 1 = K + j := by omega
              rw [h2', h1']
          rw [heq]
          linarith [norm_nonneg (z (K + n + 1) - z (K + n))]
      have hba_nn : 0 ≤ b / a := div_nonneg hb_pos.le ha_pos.le
      rw [htele] at h1
      have h2 : (b / a) * (ψ (f K - c_star) - ψ (f (K + m) - c_star)) ≤
          (b / a) * ψ (f K - c_star) :=
        mul_le_mul_of_nonneg_left (by linarith) hba_nn
      linarith
    have hsum_tail : Summable (fun j ↦ ‖z (K + j + 1) - z (K + j)‖) :=
      summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum_bound
    have hsum : Summable (fun k ↦ ‖z (k + 1) - z k‖) :=
      (summable_nat_add_iff K).mp (by
        refine hsum_tail.congr fun j ↦ ?_
        have h1 : j + K = K + j := add_comm j K
        rw [h1])
    have hcauchy : CauchySeq z := cauchySeq_of_summable_dist (by
      refine hsum.congr fun k ↦ ?_
      rw [dist_comm, dist_eq_norm])
    obtain ⟨z_star, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hz_star_Ω : z_star ∈ Ω :=
      mem_omegaLimitSet_iff_exists_subseq.mpr ⟨id, strictMono_id, hz_lim⟩
    exact ⟨c_star, hf_lim, hsum, z_star, hz_lim, hΩ_crit z_star hz_star_Ω⟩

end TauCeti

namespace Papers.arxiv_2403_10232

open Set Filter Optimization
open scoped Topology Matrix NNReal RealInnerProductSpace

/-- Extended-real sublevel set `{ξ | Q(ξ) ≤ c}` of `totalObjectiveEReal`. -/
def sublevelSetQ (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (M : ℝ) (c : EReal) : Set (DNNNSRState l n d) :=
  {ξ | totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ ≤ c}

/-- Definitional expansion of `sublevelSetQ`. -/
theorem sublevelSetQ_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0) (lam : ℝ)
    (α : Fin l → ℝ) (β : Fin (l + 1) → ℝ) (μ_h : Fin l → ℝ) (μ_v : Fin (l + 1) → ℝ)
    (M : ℝ) (c : EReal) :
    sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M c =
      {ξ | totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ ≤ c} := by rfl

/-! ### 1. Continuity, Properness, and Lower Semicontinuity -/

variable {l n : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
  {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
  {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0}
  {lam : ℝ} {α : Fin l → ℝ} {β : Fin (l + 1) → ℝ}
  {μ_h : Fin l → ℝ} {μ_v : Fin (l + 1) → ℝ} {M : ℝ}

private lemma continuous_sum_finset {Y ι : Type*} [TopologicalSpace Y] (s : Finset ι)
    {f : ι → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Continuous.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_piLp_coord {ι : Type*} {γ : ι → Type*}
    [∀ i, TopologicalSpace (γ i)] (i : ι) :
    Continuous (fun x : PiLp 2 γ ↦ x i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 γ)

private lemma continuous_toPiLp {Y ι : Type*} [TopologicalSpace Y] {γ : ι → Type*}
    [∀ i, TopologicalSpace (γ i)] {f : Y → ∀ i, γ i}
    (hf : ∀ i, Continuous (fun y ↦ f y i)) :
    Continuous (fun y ↦ (WithLp.toLp 2 (f y) : PiLp 2 γ)) :=
  (PiLp.continuous_toLp 2 γ).comp (continuous_pi hf)

private lemma continuous_state_fst : Continuous (fun ξ : DNNNSRState l n d ↦ ξ.fst) :=
  (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
    (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).fst

private lemma continuous_state_snd_fst : Continuous (fun ξ : DNNNSRState l n d ↦ ξ.snd.fst) :=
  ((WithLp.prod_continuous_ofLp 2 (WeightSlackSpace l d) (FCNNParams l d)).comp
    (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
      (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).snd).fst

private lemma continuous_state_snd_snd : Continuous (fun ξ : DNNNSRState l n d ↦ ξ.snd.snd) :=
  ((WithLp.prod_continuous_ofLp 2 (WeightSlackSpace l d) (FCNNParams l d)).comp
    (WithLp.prod_continuous_ofLp 2 (HiddenSlackSpace l n d)
      (WithLp 2 (WeightSlackSpace l d × FCNNParams l d))).snd).snd

private lemma continuous_paramWeight (j : Fin (l + 1)) :
    Continuous (fun θ : FCNNParams l d ↦ paramWeight θ j) :=
  continuous_pi fun r ↦ continuous_pi fun c ↦ continuous_paramWeight_entry j r c

/-- Continuity of the matrix view `V ↦ slackMatrix V j` on `WeightSlackSpace l d`. -/
theorem continuous_slackMatrix (j : Fin (l + 1)) :
    Continuous (fun V : WeightSlackSpace l d ↦ slackMatrix V j) := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  simp only [slackMatrix_apply]
  exact (continuous_piLp_coord c).comp ((continuous_piLp_coord r).comp (continuous_piLp_coord j))

/-- Continuity of `canonicalHiddenSlack` on `FCNNParams l d` when every `act j` is continuous. -/
theorem continuous_canonicalHiddenSlack (hact : ∀ j, Continuous (act j)) :
    Continuous (canonicalHiddenSlack l d act X) := by
  change Continuous (fun θ : FCNNParams l d ↦ canonicalHiddenSlack l d act X θ)
  simp only [canonicalHiddenSlack_def]
  exact continuous_toPiLp fun q ↦ continuous_toPiLp fun i ↦ continuous_hiddenOutput hact

/-- Continuity of `canonicalWeightSlack` on `FCNNParams l d`. -/
theorem continuous_canonicalWeightSlack : Continuous (canonicalWeightSlack l d) := by
  change Continuous (fun θ : FCNNParams l d ↦ canonicalWeightSlack l d θ)
  simp only [canonicalWeightSlack_def]
  exact continuous_toPiLp fun j ↦
    ((WithLp.prod_continuous_ofLp 2 (LayerWeightSpace l d j) (LayerBias l d j)).comp
      (continuous_piLp_coord j)).fst

/-- Continuity of the hidden-layer `ℓ₁` regularizer `rH α i`. -/
theorem continuous_rH (α : Fin l → ℝ) (i : Fin l) : Continuous (rH (d := d) α i) := by
  change Continuous (fun hq ↦ rH (d := d) α i hq)
  simpa only [rH_def] using Optimization.continuous_weightedL1 (α i)

/-- Lower semicontinuity of `rH α i` coerced to `EReal`. -/
theorem lowerSemicontinuous_rH_coe (α : Fin l → ℝ) (i : Fin l) :
    LowerSemicontinuous
      (fun hq : EuclideanSpace ℝ (Fin (d i.castSucc.succ)) ↦ (rH α i hq : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_rH α i)).lowerSemicontinuous

/-- Continuity of the nuclear-norm weight-slack regularizer `V ↦ rV β j (slackMatrix V j)`. -/
theorem continuous_rV (β : Fin (l + 1) → ℝ) (j : Fin (l + 1)) :
    Continuous (fun V : WeightSlackSpace l d ↦ rV β j (slackMatrix V j)) := by
  simp only [rV_def]
  exact continuous_const.mul (Matrix.continuous_nuclearNorm.comp (continuous_slackMatrix j))

/-- Lower semicontinuity of `V ↦ (rV β j (slackMatrix V j) : EReal)`. -/
theorem lowerSemicontinuous_rV_coe (β : Fin (l + 1) → ℝ) (j : Fin (l + 1)) :
    LowerSemicontinuous (fun V : WeightSlackSpace l d ↦ (rV β j (slackMatrix V j) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_rV β j)).lowerSemicontinuous

/-- Continuity of the convex-surrogate `ℓ₁`/nuclear-norm objective `l1NuclearObjective`. -/
theorem continuous_l1NuclearObjective (hact : ∀ j, Continuous (act j)) :
    Continuous (l1NuclearObjective l d act Ω X hdim lam α β) := by
  change Continuous (fun θ : FCNNParams l d ↦ l1NuclearObjective l d act Ω X hdim lam α β θ)
  simp only [l1NuclearObjective_def]
  refine Continuous.add (Continuous.add (continuous_matrixRegLoss hact) ?_) ?_
  · exact continuous_sum_finset _ fun q _ ↦ continuous_sum_finset _ fun i _ ↦
      (Optimization.continuous_weightedL1 (α i)).comp (continuous_hiddenOutput hact)
  · exact continuous_sum_finset _ fun j _ ↦
      continuous_const.mul (Matrix.continuous_nuclearNorm.comp (continuous_paramWeight j))

/-- Continuity of the constrained slack objective `slackObjective` on `DNNNSRState l n d`. -/
theorem continuous_slackObjective (hact : ∀ j, Continuous (act j)) :
    Continuous (fun ξ : DNNNSRState l n d ↦
      slackObjective l d act Ω X hdim lam α β ξ.fst ξ.snd.fst ξ.snd.snd) := by
  simp only [slackObjective_def]
  refine Continuous.add (Continuous.add
    ((continuous_matrixRegLoss hact).comp continuous_state_snd_snd) ?_) ?_
  · exact continuous_sum_finset _ fun q _ ↦ continuous_sum_finset _ fun i _ ↦
      (Optimization.continuous_weightedL1 (α i)).comp
        ((continuous_piLp_coord i).comp ((continuous_piLp_coord q).comp continuous_state_fst))
  · exact continuous_sum_finset _ fun j _ ↦
      continuous_const.mul (Matrix.continuous_nuclearNorm.comp
        ((continuous_slackMatrix j).comp continuous_state_snd_fst))

/-- Joint continuity of `totalObjectiveReal` on `DNNNSRState l n d` under continuous activations. -/
theorem continuous_totalObjectiveReal (hact : ∀ j, Continuous (act j)) :
    Continuous (fun ξ : DNNNSRState l n d ↦
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd) := by
  simp only [totalObjectiveReal_def]
  refine Continuous.add (Continuous.add (continuous_smoothCoupling hact) ?_) ?_
  · exact continuous_sum_finset _ fun q _ ↦ continuous_sum_finset _ fun i _ ↦
      (continuous_rH α i).comp
        ((continuous_piLp_coord i).comp ((continuous_piLp_coord q).comp continuous_state_fst))
  · exact continuous_sum_finset _ fun j _ ↦ (continuous_rV β j).comp continuous_state_snd_fst

/-- Lower semicontinuity of the `ℓ_∞`-box indicator regularizer `rTheta M`. -/
theorem lowerSemicontinuous_rTheta (M : ℝ) :
    LowerSemicontinuous (rTheta (l := l) (d := d) M) := by
  rw [funext (rTheta_eq_charIndicator (l := l) (d := d) M)]
  exact VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_paramsLinfBall M)

/-- For `0 ≤ M`, `rTheta M` vanishes at the origin `0 : FCNNParams l d`. -/
@[simp, grind =]
theorem rTheta_zero_of_nonneg (hM : 0 ≤ M) : rTheta (l := l) (d := d) M 0 = 0 :=
  rTheta_of_le (by simpa only [paramsLinfNorm_zero] using hM)

/-- Properness witness for `rTheta M` when `0 ≤ M`. -/
theorem exists_rTheta_ne_top (hM : 0 ≤ M) : ∃ θ : FCNNParams l d, rTheta M θ ≠ ⊤ :=
  ⟨0, by simp [rTheta_zero_of_nonneg hM]⟩

/-- For `0 ≤ M`, the extended-real penalty objective `totalObjectiveEReal` is finite at `0`. -/
theorem totalObjectiveEReal_zero_ne_top (hM : 0 ≤ M) :
    totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M (0 : DNNNSRState l n d) ≠ ⊤ := by
  have h0_eq : (0 : DNNNSRState l n d).snd.snd = 0 := rfl
  have h0 : paramsLinfNorm (0 : DNNNSRState l n d).snd.snd ≤ M := by
    rw [h0_eq, paramsLinfNorm_zero]; exact hM
  rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v h0]
  exact EReal.coe_ne_top _

/-- Properness witness for `totalObjectiveEReal` when `0 ≤ M`. -/
theorem exists_totalObjectiveEReal_ne_top (hM : 0 ≤ M) :
    ∃ ξ : DNNNSRState l n d,
      totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ ≠ ⊤ :=
  ⟨0, totalObjectiveEReal_zero_ne_top hM⟩

/-- Lower semicontinuity of `totalObjectiveEReal` on `DNNNSRState l n d`. -/
theorem lowerSemicontinuous_totalObjectiveEReal (hact : ∀ j, Continuous (act j)) :
    LowerSemicontinuous (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) := by
  change LowerSemicontinuous (fun ξ : DNNNSRState l n d ↦
    totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ)
  simp only [totalObjectiveEReal_def]
  have h₁ : LowerSemicontinuous (fun ξ : DNNNSRState l n d ↦
      (totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v
        ξ.fst ξ.snd.fst ξ.snd.snd : EReal)) :=
    (continuous_coe_real_ereal.comp (continuous_totalObjectiveReal hact)).lowerSemicontinuous
  have h₂ : LowerSemicontinuous (fun ξ : DNNNSRState l n d ↦ rTheta M ξ.snd.snd) :=
    (lowerSemicontinuous_rTheta M).comp continuous_state_snd_snd
  exact h₁.add' h₂ fun _ ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))

/-! ### 2. Closedness, Boundedness, and Compactness of Sublevel Sets of $Q$ -/

/-- Membership characterization for `sublevelSetQ`. -/
@[simp, grind =]
theorem mem_sublevelSetQ_iff {c : EReal} {ξ : DNNNSRState l n d} :
    ξ ∈ sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M c ↔
      totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M ξ ≤ c := Iff.rfl

/-- Membership in a finite sublevel set `sublevelSetQ ... (c : EReal)` splits into box feasibility
`paramsLinfNorm ξ.snd.snd ≤ M` and the real objective bound `totalObjectiveReal ... ≤ c`. -/
theorem mem_sublevelSetQ_coe_iff {c : ℝ} {ξ : DNNNSRState l n d} :
    ξ ∈ sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M (c : EReal) ↔
      paramsLinfNorm ξ.snd.snd ≤ M ∧
        totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd ≤ c := by
  rw [mem_sublevelSetQ_iff]
  refine ⟨fun hle ↦ ?_, fun ⟨hM, hc⟩ ↦ ?_⟩
  · have hM : paramsLinfNorm ξ.snd.snd ≤ M := by
      by_contra hgt
      rw [totalObjectiveEReal_of_gt l d act Ω X hdim lam α β μ_h μ_v (lt_of_not_ge hgt),
        top_le_iff] at hle
      exact EReal.coe_ne_top c hle
    rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v hM, EReal.coe_le_coe_iff] at hle
    exact ⟨hM, hle⟩
  · rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v hM, EReal.coe_le_coe_iff]
    exact hc

/-- Under nonnegative penalty parameters, `slackObjective` is bounded by `totalObjectiveReal`. -/
theorem slackObjective_le_totalObjectiveReal (hμ_h : ∀ i, 0 ≤ μ_h i) (hμ_v : ∀ j, 0 ≤ μ_v j)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    slackObjective l d act Ω X hdim lam α β h V θ ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ := by
  rw [slackObjective_def, totalObjectiveReal_def, smoothCoupling_def]
  have hp₁ : 0 ≤ ∑ q : Fin n, ∑ i : Fin l,
      (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h q i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (hμ_h i))) (sq_nonneg _)
  have hp₂ := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (hμ_v j))) (sq_nonneg ‖V j - (θ j).fst‖)
  have hrH : (∑ q : Fin n, ∑ i : Fin l, weightedL1 (α i) (h q i)) =
      ∑ q : Fin n, ∑ i : Fin l, rH α i (h q i) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (rH_def _ _ _).symm
  have hrV : (∑ j : Fin (l + 1), β j * Matrix.nuclearNorm (slackMatrix V j)) =
      ∑ j : Fin (l + 1), rV β j (slackMatrix V j) :=
    Finset.sum_congr rfl fun _ _ ↦ (rV_def _ _ _).symm
  linarith

private lemma smoothCoupling_le_totalObjectiveReal (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d) :
    smoothCoupling l d act Ω X hdim lam μ_h μ_v h V θ ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ := by
  rw [totalObjectiveReal_def]
  have hr_h : 0 ≤ ∑ q : Fin n, ∑ i : Fin l, rH α i (h q i) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦ rH_nonneg (hα i) _
  have hr_v := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ rV_nonneg (hβ j) (slackMatrix V j)
  linarith

private lemma penalty_hidden_term_le (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 ≤ μ_h i) (hμ_v : ∀ j, 0 ≤ μ_v j)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d)
    (q : Fin n) (i : Fin l) :
    (1 / (2 * μ_h i)) * ‖h q i - hiddenOutput l d act θ (colVec X q) i‖ ^ 2 ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ := by
  refine le_trans ?_ (smoothCoupling_le_totalObjectiveReal hα hβ h V θ)
  rw [norm_sub_rev, smoothCoupling_def]
  have hloss := matrixRegLoss_nonneg l d act Ω X hdim hlam θ
  have hp_i := Finset.single_le_sum (f := fun i' : Fin l ↦
      (1 / (2 * μ_h i')) * ‖hiddenOutput l d act θ (colVec X q) i' - h q i'‖ ^ 2)
    (fun i' _ ↦ mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (hμ_h i'))) (sq_nonneg _))
    (Finset.mem_univ i)
  have hp_q := Finset.single_le_sum (f := fun q' : Fin n ↦ ∑ i' : Fin l,
      (1 / (2 * μ_h i')) * ‖hiddenOutput l d act θ (colVec X q') i' - h q' i'‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun i' _ ↦
      mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (hμ_h i'))) (sq_nonneg _))
    (Finset.mem_univ q)
  have hp_v := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (hμ_v j))) (sq_nonneg ‖V j - (θ j).fst‖)
  linarith

private lemma penalty_weight_term_le (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 ≤ μ_h i) (hμ_v : ∀ j, 0 ≤ μ_v j)
    (h : HiddenSlackSpace l n d) (V : WeightSlackSpace l d) (θ : FCNNParams l d)
    (j : Fin (l + 1)) :
    (1 / (2 * μ_v j)) * ‖V j - (θ j).fst‖ ^ 2 ≤
      totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v h V θ := by
  refine le_trans ?_ (smoothCoupling_le_totalObjectiveReal hα hβ h V θ)
  rw [smoothCoupling_def]
  have hloss := matrixRegLoss_nonneg l d act Ω X hdim hlam θ
  have hp_h : 0 ≤ ∑ q : Fin n, ∑ i : Fin l,
      (1 / (2 * μ_h i)) * ‖hiddenOutput l d act θ (colVec X q) i - h q i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (hμ_h i))) (sq_nonneg _)
  have hp_single := Finset.single_le_sum
    (f := fun j' : Fin (l + 1) ↦ (1 / (2 * μ_v j')) * ‖V j' - (θ j').fst‖ ^ 2)
    (fun j' _ ↦ mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (hμ_v j'))) (sq_nonneg _))
    (Finset.mem_univ j)
  linarith

private lemma sq_le_two_mul_of_div {μ s c : ℝ} (hμ : 0 < μ) (h : (1 / (2 * μ)) * s ≤ c) :
    s ≤ 2 * μ * c := by
  have hpos : 0 < 2 * μ := mul_pos two_pos hμ
  calc s = 2 * μ * ((1 / (2 * μ)) * s) := by rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]
    _ ≤ 2 * μ * c := mul_le_mul_of_nonneg_left h hpos.le

private lemma exists_norm_bound_of_isBounded {E : Type*} [SeminormedAddCommGroup E]
    {s : Set E} (hs : Bornology.IsBounded s) : ∃ R ≥ (0 : ℝ), ∀ x ∈ s, ‖x‖ ≤ R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hs
  refine ⟨max r 0, le_max_right r 0, fun x hx ↦ ?_⟩
  have h := hr hx; rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h.trans (le_max_left r 0)

private lemma norm_le_sub_add {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
  simpa only [sub_add_cancel] using norm_add_le (u - v) v

private lemma isBounded_of_slack_diff_le (hact : ∀ j, Continuous (act j))
    {S : Set (DNNNSRState l n d)} {B_h B_v : ℝ} (hθ : ∀ ξ ∈ S, paramsLinfNorm ξ.snd.snd ≤ M)
    (hh : ∀ ξ ∈ S, ‖ξ.fst - canonicalHiddenSlack l d act X ξ.snd.snd‖ ≤ B_h)
    (hv : ∀ ξ ∈ S, ‖ξ.snd.fst - canonicalWeightSlack l d ξ.snd.snd‖ ≤ B_v) :
    Bornology.IsBounded S := by
  obtain ⟨R_θ, _, hR_θ⟩ := exists_norm_bound_of_isBounded (isBounded_paramsLinfBall (l := l) M)
  obtain ⟨R_z, _, hR_z⟩ := exists_norm_bound_of_isBounded
    (((isCompact_paramsLinfBall M).image (continuous_canonicalHiddenSlack (X := X) hact)).isBounded)
  obtain ⟨R_w, _, hR_w⟩ := exists_norm_bound_of_isBounded
    (((isCompact_paramsLinfBall M).image (continuous_canonicalWeightSlack (l := l))).isBounded)
  let D_h : ℝ := max B_h 0 + R_z; let D_v : ℝ := max B_v 0 + R_w
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (D_h ^ 2 + (D_v ^ 2 + R_θ ^ 2)), fun ξ hξ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hθ_in : ξ.snd.snd ∈ ({θ | paramsLinfNorm θ ≤ M} : Set (FCNNParams l d)) := hθ ξ hξ
  have hnorm_h : ‖ξ.fst‖ ≤ D_h := (norm_le_sub_add _ _).trans
    (add_le_add ((hh ξ hξ).trans (le_max_left B_h 0)) (hR_z _ (Set.mem_image_of_mem _ hθ_in)))
  have hnorm_v : ‖ξ.snd.fst‖ ≤ D_v := (norm_le_sub_add _ _).trans
    (add_le_add ((hv ξ hξ).trans (le_max_left B_v 0)) (hR_w _ (Set.mem_image_of_mem _ hθ_in)))
  have hsq : ‖ξ‖ ^ 2 ≤ D_h ^ 2 + (D_v ^ 2 + R_θ ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnorm_h 2)
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnorm_v 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hR_θ _ hθ_in) 2))
  exact (Real.sqrt_sq (norm_nonneg ξ)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Every extended-real sublevel set `sublevelSetQ ... c` is closed when `act j` is continuous. -/
theorem isClosed_sublevel_totalObjectiveEReal (hact : ∀ j, Continuous (act j)) (c : EReal) :
    IsClosed (sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M c) :=
  (lowerSemicontinuous_totalObjectiveEReal hact).isClosed_preimage c

/-- Every finite sublevel set `sublevelSetQ ... (c : EReal)` is bounded when `0 ≤ lam`,
`0 ≤ α i`, `0 ≤ β j`, `0 < μ_h i`, `0 < μ_v j`, and every `act j` is continuous. -/
theorem isBounded_sublevel_totalObjectiveEReal
    (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (hact : ∀ j, Continuous (act j)) (c : ℝ) :
    Bornology.IsBounded (sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M (c : EReal)) := by
  let c_pos : ℝ := max c 0
  refine isBounded_of_slack_diff_le (X := X) (M := M) hact
    (B_h := Real.sqrt (∑ _q : Fin n, ∑ i : Fin l, 2 * μ_h i * c_pos))
    (B_v := Real.sqrt (∑ j : Fin (l + 1), 2 * μ_v j * c_pos))
    (fun ξ hξ ↦ (mem_sublevelSetQ_coe_iff.mp hξ).1) (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ ?_)
  · have hc_pos := (mem_sublevelSetQ_coe_iff.mp hξ).2.trans (le_max_left c 0)
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, canonicalHiddenSlack_apply]
    exact sq_le_two_mul_of_div (hμ_h i) ((penalty_hidden_term_le hlam hα hβ
      (fun i' ↦ (hμ_h i').le) (fun j' ↦ (hμ_v j').le) ξ.fst ξ.snd.fst ξ.snd.snd q i).trans hc_pos)
  · have hc_pos := (mem_sublevelSetQ_coe_iff.mp hξ).2.trans (le_max_left c 0)
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [WithLp.ofLp_sub, Pi.sub_apply, canonicalWeightSlack_apply]
    exact sq_le_two_mul_of_div (hμ_v j) ((penalty_weight_term_le hlam hα hβ
      (fun i' ↦ (hμ_h i').le) (fun j' ↦ (hμ_v j').le) ξ.fst ξ.snd.fst ξ.snd.snd j).trans hc_pos)

/-- Every finite sublevel set `sublevelSetQ ... (c : EReal)` is compact under positive penalties
and nonnegative regularization weights. -/
theorem isCompact_sublevel_totalObjectiveEReal
    (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (hact : ∀ j, Continuous (act j)) (c : ℝ) :
    IsCompact (sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M (c : EReal)) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_sublevel_totalObjectiveEReal hact (c : EReal))
    (isBounded_sublevel_totalObjectiveEReal hlam hα hβ hμ_h hμ_v hact c)

/-! ### 3. Global Minimizer Existence and Quadratic Penalty Convergence ($\mu_h, \mu_v \to 0^+$) -/

private def canonicalState (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) (θ : FCNNParams l d) : DNNNSRState l n d :=
  WithLp.toLp 2 (canonicalHiddenSlack l d act X θ,
    WithLp.toLp 2 (canonicalWeightSlack l d θ, θ))

private lemma dnnnsrState_ext {ξ₁ ξ₂ : DNNNSRState l n d}
    (h₁ : ξ₁.fst = ξ₂.fst) (h₂ : ξ₁.snd.fst = ξ₂.snd.fst) (h₃ : ξ₁.snd.snd = ξ₂.snd.snd) :
    ξ₁ = ξ₂ :=
  WithLp.ofLp_injective 2 (Prod.ext h₁ (WithLp.ofLp_injective 2 (Prod.ext h₂ h₃)))

private lemma tendsto_piLp_zero {ι : Type*} {γ : ι → Type*}
    [∀ i, SeminormedAddCommGroup (γ i)]
    {f : ℕ → PiLp 2 γ} (hf : ∀ i, Tendsto (fun k ↦ f k i) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) :=
  ((PiLp.continuous_toLp 2 γ).tendsto 0).comp (tendsto_pi_nhds.mpr hf)

private lemma tendsto_zero_of_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {μ : ℕ → ℝ} {C : ℝ} (hμ : Tendsto μ atTop (𝓝 0))
    (hsq : ∀ k, ‖u k‖ ^ 2 ≤ 2 * μ k * C) : Tendsto u atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun k ↦ Real.sqrt (2 * μ k * C))
    (fun k ↦ (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (hsq k))) ?_
  have h0 : Tendsto (fun k ↦ 2 * μ k * C) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hμ.const_mul 2).mul_const C
  simpa only [Real.sqrt_zero, Function.comp_def] using
    Real.continuous_sqrt.continuousAt.tendsto.comp h0

/-- Existence of a constrained global minimizer of `l1NuclearObjective` on `{θ | ‖θ‖_∞ ≤ M}`. -/
theorem exists_minimizer_l1NuclearObjective (hM : 0 ≤ M) (hact : ∀ j, Continuous (act j)) :
    ∃ θ_star : FCNNParams l d, paramsLinfNorm θ_star ≤ M ∧
      IsMinOn (l1NuclearObjective l d act Ω X hdim lam α β)
        {θ | paramsLinfNorm θ ≤ M} θ_star := by
  have h0_in : (0 : FCNNParams l d) ∈ {θ : FCNNParams l d | paramsLinfNorm θ ≤ M} := by
    change paramsLinfNorm (0 : FCNNParams l d) ≤ M; rw [paramsLinfNorm_zero]; exact hM
  obtain ⟨θ_star, hmem, hmin⟩ := (isCompact_paramsLinfBall M).exists_isMinOn ⟨0, h0_in⟩
    (continuous_l1NuclearObjective (Ω := Ω) (X := X) (hdim := hdim)
      (lam := lam) (α := α) (β := β) hact).continuousOn
  exact ⟨θ_star, hmem, hmin⟩

/-- Existence of a global minimizer of `totalObjectiveEReal` on `DNNNSRState l n d`. -/
theorem exists_global_minimizer_totalObjectiveEReal
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hμ_h : ∀ i, 0 < μ_h i) (hμ_v : ∀ j, 0 < μ_v j) (hact : ∀ j, Continuous (act j)) :
    ∃ ξ_min : DNNNSRState l n d,
      IsMinOn (totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M) Set.univ ξ_min := by
  let Q := totalObjectiveEReal l d act Ω X hdim lam α β μ_h μ_v M
  let Q_real : DNNNSRState l n d → ℝ := fun ξ ↦
    totalObjectiveReal l d act Ω X hdim lam α β μ_h μ_v ξ.fst ξ.snd.fst ξ.snd.snd
  let c₀ : ℝ := Q_real 0
  let S : Set (DNNNSRState l n d) := sublevelSetQ l d act Ω X hdim lam α β μ_h μ_v M (c₀ : EReal)
  have h0_eq : (0 : DNNNSRState l n d).snd.snd = 0 := rfl
  have h0_mem : (0 : DNNNSRState l n d) ∈ S := by
    rw [mem_sublevelSetQ_coe_iff, h0_eq, paramsLinfNorm_zero]; exact ⟨hM, le_rfl⟩
  obtain ⟨ξ_min, hξ_mem, hξ_min⟩ :=
    (isCompact_sublevel_totalObjectiveEReal hlam hα hβ hμ_h hμ_v hact c₀).exists_isMinOn
      ⟨0, h0_mem⟩ (continuous_totalObjectiveReal (Ω := Ω) (X := X) (hdim := hdim)
        (lam := lam) (α := α) (β := β) (μ_h := μ_h) (μ_v := μ_v) hact).continuousOn
  have hQ_min : Q ξ_min = (Q_real ξ_min : EReal) :=
    totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v
      (mem_sublevelSetQ_coe_iff.mp hξ_mem).1
  refine ⟨ξ_min, fun ξ _ ↦ ?_⟩; change Q ξ_min ≤ Q ξ
  by_cases hξ : ξ ∈ S
  · have hQ_ξ : Q ξ = (Q_real ξ : EReal) :=
      totalObjectiveEReal_of_le l d act Ω X hdim lam α β μ_h μ_v (mem_sublevelSetQ_coe_iff.mp hξ).1
    rw [hQ_min, hQ_ξ, EReal.coe_le_coe_iff]; exact hξ_min hξ
  · have hle_c₀ : Q ξ_min ≤ (c₀ : EReal) := by
      rw [hQ_min, EReal.coe_le_coe_iff]; exact hξ_min h0_mem
    exact hle_c₀.trans (not_le.mp hξ).le

/-- Quadratic-penalty convergence theorem (`\label{eq27}`–`\label{eq28}`): as `μ_h_seq k → 0` and
`μ_v_seq k → 0` from above, any sequence `ξ k` of global minimizers of `totalObjectiveEReal` is
bounded with a nonempty cluster-point set, has asymptotically vanishing slack residuals, and every
cluster point `ξ_bar` satisfies constraints `C1` and `C2` and minimizes `l1NuclearObjective` over
`{θ | paramsLinfNorm θ ≤ M}`. -/
theorem quadratic_penalty_clusterPoint_isMinOn
    {μ_h_seq : ℕ → Fin l → ℝ} {μ_v_seq : ℕ → Fin (l + 1) → ℝ} {ξ : ℕ → DNNNSRState l n d}
    (hμ_h_pos : ∀ k i, 0 < μ_h_seq k i) (hμ_v_pos : ∀ k j, 0 < μ_v_seq k j)
    (hμ_h_tendsto : ∀ i, Tendsto (fun k ↦ μ_h_seq k i) atTop (𝓝 0))
    (hμ_v_tendsto : ∀ j, Tendsto (fun k ↦ μ_v_seq k j) atTop (𝓝 0))
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hact : ∀ j, Continuous (act j))
    (hξ_min : ∀ k,
      IsMinOn (totalObjectiveEReal l d act Ω X hdim lam α β (μ_h_seq k) (μ_v_seq k) M)
        Set.univ (ξ k)) :
    (Bornology.IsBounded (Set.range ξ) ∧ (TauCeti.omegaLimitSet ξ).Nonempty) ∧
      ((∀ (q : Fin n) (i : Fin l),
          Tendsto (fun k ↦ (ξ k).fst q i - hiddenOutput l d act (ξ k).snd.snd (colVec X q) i)
            atTop (𝓝 0)) ∧
        (∀ j : Fin (l + 1),
          Tendsto (fun k ↦ (ξ k).snd.fst j - ((ξ k).snd.snd j).fst) atTop (𝓝 0))) ∧
      (∀ ξ_bar ∈ TauCeti.omegaLimitSet ξ,
        HiddenSlackConstraint l d act X ξ_bar.fst ξ_bar.snd.snd ∧
          WeightSlackConstraint l d ξ_bar.snd.fst ξ_bar.snd.snd ∧
          paramsLinfNorm ξ_bar.snd.snd ≤ M ∧
          IsMinOn (l1NuclearObjective l d act Ω X hdim lam α β)
            {θ | paramsLinfNorm θ ≤ M} ξ_bar.snd.snd) := by
  have hbound_all : ∀ (k : ℕ) {θ : FCNNParams l d}, paramsLinfNorm θ ≤ M →
      paramsLinfNorm (ξ k).snd.snd ≤ M ∧
        totalObjectiveReal l d act Ω X hdim lam α β (μ_h_seq k) (μ_v_seq k)
          (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd ≤
        l1NuclearObjective l d act Ω X hdim lam α β θ := fun k {θ} hθ ↦ by
    rw [← mem_sublevelSetQ_coe_iff, mem_sublevelSetQ_iff]
    have hcan_le : paramsLinfNorm (canonicalState l d act X θ).snd.snd ≤ M := hθ
    have hcan_eq : totalObjectiveEReal l d act Ω X hdim lam α β (μ_h_seq k) (μ_v_seq k) M
        (canonicalState l d act X θ) =
        (l1NuclearObjective l d act Ω X hdim lam α β θ : EReal) := by
      rw [totalObjectiveEReal_of_le l d act Ω X hdim lam α β (μ_h_seq k) (μ_v_seq k) hcan_le]
      exact congrArg (fun r : ℝ ↦ (r : EReal))
        (totalObjectiveReal_canonical_eq_l1NuclearObjective
          l d act Ω X hdim lam α β (μ_h_seq k) (μ_v_seq k) θ)
    rw [← hcan_eq]; exact hξ_min k (mem_univ _)
  have h0_mem : paramsLinfNorm (0 : FCNNParams l d) ≤ M := by
    simpa only [paramsLinfNorm_zero] using hM
  let C₀ : ℝ := l1NuclearObjective l d act Ω X hdim lam α β 0
  have hθ_seq : ∀ k, (ξ k).snd.snd ∈ ({θ | paramsLinfNorm θ ≤ M} : Set (FCNNParams l d)) :=
    fun k ↦ (hbound_all k h0_mem).1
  have hreal_C₀ : ∀ k, totalObjectiveReal l d act Ω X hdim lam α β (μ_h_seq k) (μ_v_seq k)
      (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd ≤ C₀ := fun k ↦ (hbound_all k h0_mem).2
  have hres_h : ∀ (q : Fin n) (i : Fin l),
      Tendsto (fun k ↦ (ξ k).fst q i - hiddenOutput l d act (ξ k).snd.snd (colVec X q) i)
        atTop (𝓝 0) := fun q i ↦
    tendsto_zero_of_norm_sq_le (hμ_h_tendsto i) fun k ↦ sq_le_two_mul_of_div (hμ_h_pos k i)
      ((penalty_hidden_term_le hlam hα hβ (fun i' ↦ (hμ_h_pos k i').le)
        (fun j' ↦ (hμ_v_pos k j').le) (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd q i).trans (hreal_C₀ k))
  have hres_v : ∀ j : Fin (l + 1),
      Tendsto (fun k ↦ (ξ k).snd.fst j - ((ξ k).snd.snd j).fst) atTop (𝓝 0) := fun j ↦
    tendsto_zero_of_norm_sq_le (hμ_v_tendsto j) fun k ↦ sq_le_two_mul_of_div (hμ_v_pos k j)
      ((penalty_weight_term_le hlam hα hβ (fun i' ↦ (hμ_h_pos k i').le)
        (fun j' ↦ (hμ_v_pos k j').le) (ξ k).fst (ξ k).snd.fst (ξ k).snd.snd j).trans (hreal_C₀ k))
  have hbdd : Bornology.IsBounded (Set.range ξ) := by
    have hdiff_h : Tendsto (fun k ↦ (ξ k).fst - canonicalHiddenSlack l d act X (ξ k).snd.snd)
        atTop (𝓝 0) := tendsto_piLp_zero fun q ↦ tendsto_piLp_zero fun i ↦ by
      simpa only [WithLp.ofLp_sub, Pi.sub_apply, canonicalHiddenSlack_apply] using hres_h q i
    have hdiff_v : Tendsto (fun k ↦ (ξ k).snd.fst - canonicalWeightSlack l d (ξ k).snd.snd)
        atTop (𝓝 0) := tendsto_piLp_zero fun j ↦ by
      simpa only [WithLp.ofLp_sub, Pi.sub_apply, canonicalWeightSlack_apply] using hres_v j
    obtain ⟨R_dh, _, hR_dh⟩ := exists_norm_bound_of_isBounded
      (Metric.isBounded_range_of_tendsto _ hdiff_h)
    obtain ⟨R_dv, _, hR_dv⟩ := exists_norm_bound_of_isBounded
      (Metric.isBounded_range_of_tendsto _ hdiff_v)
    refine isBounded_of_slack_diff_le (X := X) (M := M) hact (B_h := R_dh) (B_v := R_dv) ?_ ?_ ?_
    · rintro _ ⟨k, rfl⟩; exact hθ_seq k
    · rintro _ ⟨k, rfl⟩; exact hR_dh _ (Set.mem_range_self k)
    · rintro _ ⟨k, rfl⟩; exact hR_dv _ (Set.mem_range_self k)
  refine ⟨⟨hbdd, TauCeti.nonempty_omegaLimitSet_of_isBounded hbdd⟩, ⟨hres_h, hres_v⟩, ?_⟩
  intro ξ_bar hξ_bar
  obtain ⟨σ, hσ, hlim⟩ := TauCeti.mem_omegaLimitSet_iff_exists_subseq.mp hξ_bar
  have hlim_θ := (continuous_state_snd_snd.tendsto ξ_bar).comp hlim
  have hlim_h : ∀ (q : Fin n) (i : Fin l),
      Tendsto (fun m ↦ (ξ (σ m)).fst q i) atTop (𝓝 (ξ_bar.fst q i)) := fun q i ↦
    (((continuous_piLp_coord i).comp
      ((continuous_piLp_coord q).comp continuous_state_fst)).tendsto ξ_bar).comp hlim
  have hlim_v : ∀ j : Fin (l + 1),
      Tendsto (fun m ↦ (ξ (σ m)).snd.fst j) atTop (𝓝 (ξ_bar.snd.fst j)) := fun j ↦
    (((continuous_piLp_coord j).comp continuous_state_snd_fst).tendsto ξ_bar).comp hlim
  have hbar_box : paramsLinfNorm ξ_bar.snd.snd ≤ M :=
    (isClosed_paramsLinfBall M).mem_of_tendsto hlim_θ
      (Filter.Eventually.of_forall fun m ↦ hθ_seq (σ m))
  have hC1 : HiddenSlackConstraint l d act X ξ_bar.fst ξ_bar.snd.snd :=
    hiddenSlackConstraint_iff.mpr fun q i ↦ sub_eq_zero.mp <| tendsto_nhds_unique
      ((hlim_h q i).sub (((continuous_hiddenOutput (x := colVec X q) (i := i) hact).tendsto
        ξ_bar.snd.snd).comp hlim_θ))
      ((hres_h q i).comp hσ.tendsto_atTop)
  have hC2 : WeightSlackConstraint l d ξ_bar.snd.fst ξ_bar.snd.snd :=
    (weightSlackConstraint_iff_eq_fst _ _).mpr fun j ↦ sub_eq_zero.mp <| tendsto_nhds_unique
      ((hlim_v j).sub ((((WithLp.prod_continuous_ofLp 2 (LayerWeightSpace l d j)
        (LayerBias l d j)).comp (continuous_piLp_coord j)).fst.tendsto ξ_bar.snd.snd).comp hlim_θ))
      ((hres_v j).comp hσ.tendsto_atTop)
  refine ⟨hC1, hC2, hbar_box, fun θ hθ ↦ ?_⟩
  rw [← slackObjective_eq_l1NuclearObjective_of_constraints l d act Ω X hdim lam α β hC1 hC2]
  have hslack_lim := ((continuous_slackObjective (Ω := Ω) (X := X) (hdim := hdim)
    (lam := lam) (α := α) (β := β) hact).tendsto ξ_bar).comp hlim
  exact le_of_tendsto_of_tendsto' hslack_lim tendsto_const_nhds fun m ↦
    (slackObjective_le_totalObjectiveReal (fun i ↦ (hμ_h_pos (σ m) i).le)
      (fun j ↦ (hμ_v_pos (σ m) j).le) _ _ _).trans (hbound_all (σ m) hθ).2

/-- Full-sequence quadratic-penalty convergence: when `θ_star` is the unique
minimizer of `l1NuclearObjective` over `{θ | paramsLinfNorm θ ≤ M}`, the parameter sequence
`(ξ k).snd.snd` converges to `θ_star` and the full state sequence `ξ k` converges to the canonical
lifted state `(canonicalHiddenSlack X θ_star, canonicalWeightSlack θ_star, θ_star)`. -/
theorem quadratic_penalty_tendsto_of_unique_minimizer
    {μ_h_seq : ℕ → Fin l → ℝ} {μ_v_seq : ℕ → Fin (l + 1) → ℝ}
    {ξ : ℕ → DNNNSRState l n d} {θ_star : FCNNParams l d}
    (hμ_h_pos : ∀ k i, 0 < μ_h_seq k i) (hμ_v_pos : ∀ k j, 0 < μ_v_seq k j)
    (hμ_h_tendsto : ∀ i, Tendsto (fun k ↦ μ_h_seq k i) atTop (𝓝 0))
    (hμ_v_tendsto : ∀ j, Tendsto (fun k ↦ μ_v_seq k j) atTop (𝓝 0))
    (hM : 0 ≤ M) (hlam : 0 ≤ lam) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hact : ∀ j, Continuous (act j))
    (hξ_min : ∀ k,
      IsMinOn (totalObjectiveEReal l d act Ω X hdim lam α β (μ_h_seq k) (μ_v_seq k) M)
        Set.univ (ξ k))
    (hθ_star_mem : paramsLinfNorm θ_star ≤ M)
    (hθ_star_uniq : ∀ θ : FCNNParams l d, paramsLinfNorm θ ≤ M →
      l1NuclearObjective l d act Ω X hdim lam α β θ ≤
        l1NuclearObjective l d act Ω X hdim lam α β θ_star → θ = θ_star) :
    Tendsto (fun k ↦ (ξ k).snd.snd) atTop (𝓝 θ_star) ∧
      Tendsto ξ atTop (𝓝 (WithLp.toLp 2 (canonicalHiddenSlack l d act X θ_star,
        WithLp.toLp 2 (canonicalWeightSlack l d θ_star, θ_star)))) := by
  obtain ⟨⟨hbdd, hne⟩, _, hcluster⟩ := quadratic_penalty_clusterPoint_isMinOn
    hμ_h_pos hμ_v_pos hμ_h_tendsto hμ_v_tendsto hM hlam hα hβ hact hξ_min
  let ξ_star : DNNNSRState l n d := WithLp.toLp 2 (canonicalHiddenSlack l d act X θ_star,
    WithLp.toLp 2 (canonicalWeightSlack l d θ_star, θ_star))
  have heq_star : ∀ ξ_bar ∈ TauCeti.omegaLimitSet ξ, ξ_bar = ξ_star := fun ξ_bar hbar ↦ by
    obtain ⟨hC1, hC2, hbox, hmin⟩ := hcluster ξ_bar hbar
    have hθ_eq : ξ_bar.snd.snd = θ_star := hθ_star_uniq ξ_bar.snd.snd hbox (hmin hθ_star_mem)
    have hh_eq : ξ_bar.fst = canonicalHiddenSlack l d act X θ_star := by
      ext q i r; rw [hiddenSlackConstraint_iff.mp hC1 q i, hθ_eq, canonicalHiddenSlack_apply]
    have hv_eq : ξ_bar.snd.fst = canonicalWeightSlack l d θ_star := by
      ext j r c
      rw [(weightSlackConstraint_iff_eq_fst _ _).mp hC2 j, hθ_eq, canonicalWeightSlack_apply]
    exact dnnnsrState_ext hh_eq hv_eq hθ_eq
  have homega_eq : TauCeti.omegaLimitSet ξ = {ξ_star} := by
    refine Set.Subset.antisymm (fun ξ_bar hbar ↦ Set.mem_singleton_iff.mpr (heq_star ξ_bar hbar)) ?_
    obtain ⟨ξ₀, hξ₀⟩ := hne
    rintro x hx; rw [Set.mem_singleton_iff.mp hx, ← heq_star ξ₀ hξ₀]; exact hξ₀
  have hdist : Tendsto (fun k ↦ dist (ξ k) ξ_star) atTop (𝓝 0) := by
    simpa only [homega_eq, Metric.infDist_singleton] using
      TauCeti.tendsto_infDist_omegaLimitSet_of_isBounded hbdd
  have htendsto : Tendsto ξ atTop (𝓝 ξ_star) := tendsto_iff_dist_tendsto_zero.mpr hdist
  exact ⟨(continuous_state_snd_snd.tendsto ξ_star).comp htendsto, htendsto⟩

end Papers.arxiv_2403_10232
