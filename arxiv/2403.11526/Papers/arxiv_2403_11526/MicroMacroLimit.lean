module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11526.EntropyPassage
public import Papers.arxiv_2403_11526.ModifiedAtomization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Continuum Micro-Macro Limit, Wasserstein Convergence, and Non-Vacuity Witnesses

This module completes the Follow-the-Leader to Lighthill--Whitham--Richards continuum limit theory,
full-sequence $1$-Wasserstein convergence of the Eulerian and empirical measures, weak-star initial
equivalence of perturbed atomization schemes, and concrete end-to-end non-vacuity witnesses for both
branches `(H1)` and `(H2)`.

## Main declarations

* `Papers.arxiv_2403_11526.tendsto_eulerianDensity_lwr_of_init_tv_bdd`: full-sequence
  $L^1([0, T] \times \mathbb{R})$ and $L^1_{\mathrm{loc}}([0, +\infty) \times \mathbb{R})$
  convergence of Follow-the-Leader Eulerian densities $\rho^{E,N}$ to the unique global Kružkov
  entropy solution $\rho$ of the LWR Cauchy problem under uniform initial discrete total-variation
  boundedness `(H1)` (proved under standard Lean axioms).
* `Papers.arxiv_2403_11526.tendsto_eulerianDensity_lwr_of_isVelocityV2`: full-sequence
  $L^1([0, T] \times \mathbb{R})$ and $L^1_{\mathrm{loc}}([0, +\infty) \times \mathbb{R})$
  convergence of $\rho^{E,N}$ to the unique LWR Kružkov entropy solution $\rho$ under strictly
  concave flux regularity `IsVelocityV2 v` (`(H2)`), requiring only initial weak-star $L^\infty$
  convergence without any initial total-variation bound.
* `Papers.arxiv_2403_11526.tendsto_eulerianDensity_lwr`: unified full-sequence micro-macro limit
  theorem under `(H1) ∨ (H2)`.
* `Papers.arxiv_2403_11526.tendsto_wasserstein1_empiricalMeasure_lwr`: full-sequence convergence
  in $L^1([0, T]; W_1(\mathcal{P}_c(\mathbb{R})))$ of both the Eulerian measures $\rho^{E,N}(t)$
  and the empirical Dirac measures $\rho^{D,N}(t)$ to `densityMeasure (ρ t)`.
* `Papers.arxiv_2403_11526.tendstoWeakStarLInf_of_init_gap_diff`,
  `Papers.arxiv_2403_11526.tendsto_eulerianDensity_lwr_pair_of_gap_diff`: preservation of initial
  weak-star $L^\infty(\mathbb{R})$ convergence across two discretization schemes with aligned leader
  and vanishing $\ell^1$ initial gap difference, and resulting convergence of both schemes to the
  same LWR entropy solution.
* `Papers.arxiv_2403_11526.isVelocityV1_greenshields`,
  `Papers.arxiv_2403_11526.isVelocityV2_greenshields`,
  `Papers.arxiv_2403_11526.micromacro_nonvacuity_witness_h1`,
  `Papers.arxiv_2403_11526.micromacro_nonvacuity_witness_h2`: concrete end-to-end non-vacuity
  witnesses instantiating $v(\rho) = 1 - \rho$ and $\bar{\rho} = \frac{1}{2}\mathbf{1}_{[1/2, 5/2]}$
  for both `(H1)` (Di Francesco--Rosini, under standard Lean axioms) and `(H2)` (oscillating
  modified atomization with unbounded initial total variation).

## Source correspondence (`arXiv:2403.11526v1`)

* `\label{thm:micromacrointro}` (`main.tex` lines 439--466, 1775--2144):
  `tendsto_eulerianDensity_lwr`, `tendsto_eulerianDensity_lwr_of_init_tv_bdd`,
  `tendsto_eulerianDensity_lwr_of_isVelocityV2`.
* Remark following `\label{thm:stabilitytheoremintro}` (`main.tex` lines 561--598):
  `tendstoWeakStarLInf_of_init_gap_diff`, `tendsto_eulerianDensity_lwr_pair_of_gap_diff`.
* Full-sequence $W_1$ consequence:
  `tendsto_wasserstein1_empiricalMeasure_lwr`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

/-! ### Section 1: Urysohn Subsequence-to-Full-Sequence Upgrade and Main Limit Theorems -/

private lemma extract_strictMono_pos {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ StrictMono (fun k ↦ ns (α k)) ∧ ∀ k, 0 < ns (α k) := by
  have hstep : ∀ i M : ℕ, ∃ j : ℕ, i < j ∧ M < ns j := fun i M ↦ by
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hns.eventually_gt_atTop M)
    exact ⟨max J (i + 1), by omega, hJ _ (le_max_left _ _)⟩
  choose nxt hnxt_idx hnxt_val using hstep
  let α : ℕ → ℕ := Nat.rec (nxt 0 0) fun k prev ↦ nxt prev (ns prev)
  refine ⟨α, strictMono_nat_of_lt_succ fun k ↦ hnxt_idx (α k) (ns (α k)),
    strictMono_nat_of_lt_succ fun k ↦ hnxt_val (α k) (ns (α k)), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnxt_val 0 0
  | succ k => exact (Nat.zero_le _).trans_lt (hnxt_val (α k) (ns (α k)))

private lemma eLpNorm_one_eq_ofReal_integral_abs_mm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hf : Integrable (fun x ↦ |f x|) μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, |f x| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf_m,
    ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal_abs (f x)

private lemma integrableOn_abs_eulerianDensity_sub_mm {v : ℝ → ℝ}
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {ρ : ℝ → ℝ → ℝ} (hρ_meas : Measurable (Function.uncurry ρ))
    (hρ_bds : ∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) (T a b : ℝ)
    (hout : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 T → p.2 ∉ Icc a b →
      eulerianDensity N (x N) p.1 p.2 = 0 ∧ ρ p.1 p.2 = 0) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2)
      (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) ∧
    IntegrableOn (fun p : ℝ × ℝ ↦ |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|)
      (Icc 0 T ×ˢ (univ : Set ℝ)) volume := by
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2)
      (volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))) :=
    ((measurable_if_eulerianDensity hx hN).sub hρ_meas).aestronglyMeasurable.restrict.congr
      ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun p hp ↦ by
        dsimp only [Pi.sub_apply, Function.uncurry]; rw [ite_eq_left hp.1.1])
  refine ⟨hm, ?_⟩
  let rect : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc a b
  have hind : Integrable (rect.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ)) volume :=
    (integrableOn_const (C := 1)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  refine hind.restrict.mono' hm.norm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
  by_cases hpR : p ∈ rect
  · rw [indicator_of_mem hpR, Real.norm_of_nonneg (abs_nonneg _)]
    have hb1 := eulerianDensity_mem_Icc hN
      ((isInitialVehicleConfig_iff _ _).mpr ((hx N hN).gap_ge hp.1.1)) p.2
    have hb2 := hρ_bds p.1 p.2
    exact abs_sub_le_iff.mpr ⟨by linarith [hb1.2, hb2.1], by linarith [hb2.2, hb1.1]⟩
  · obtain ⟨h0e, h0r⟩ := hout p hp.1 (fun hm2 ↦ hpR ⟨hp.1, hm2⟩)
    rw [indicator_of_notMem hpR, h0e, h0r, sub_self, abs_zero, norm_zero]

private lemma tendsto_eulerianDensity_lwr_core {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    (hws0 : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho)
    (hH : (∃ C > 0, ∀ N, 0 < N → discreteTotalVariation N (x N) 0 < C) ∨ IsVelocityV2 v)
    (hsub_ent : ∀ (φ_seq : ℕ → ℕ), StrictMono φ_seq → (∀ m, 0 < φ_seq m) →
      ∀ (ρ_lim : ℝ → ℝ → ℝ), Measurable (Function.uncurry ρ_lim) →
        (∀ t ξ, ρ_lim t ξ ∈ Icc (0 : ℝ) 1) →
        TendstoL1LocSpaceTime (fun m ↦ eulerianDensity (φ_seq m) (x (φ_seq m))) ρ_lim →
        IsLWREntropySolution v barRho ρ_lim) :
    ∃ ρ : ℝ → ℝ → ℝ,
      IsLWREntropySolution v barRho ρ ∧
      IsLWRWeakSolution v barRho ρ ∧
      Measurable (Function.uncurry ρ) ∧
      (∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∫ ξ, ρ t ξ = 1) ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ ξ ∉ Icc (sInf (closure K))
        (max (sInf (closure K) + 1) (sSup (closure K) + T * vmax v)), ρ t ξ = 0) ∧
      (∀ T ≥ 0, Tendsto (fun N ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) ∧
      TendstoL1LocSpaceTime (fun N ↦ eulerianDensity N (x N)) ρ := by
  have hσ0_mono : StrictMono (fun k : ℕ ↦ k + 1) := fun _ _ hab ↦ Nat.add_lt_add_right hab 1
  obtain ⟨τ₀, ρ, hτ₀_mono, hρ_meas, hρ_bds, hρ_mass, hρ_out, _, hρ_l1loc₀⟩ :=
    exists_subsubseq_l1_eulerianDensity_limit hv1 hK hx hH hσ0_mono (fun _ ↦ Nat.succ_pos _)
  have hφ₀_mono : StrictMono (fun k ↦ τ₀ k + 1) := hσ0_mono.comp hτ₀_mono
  have hρ_ent : IsLWREntropySolution v barRho ρ :=
    hsub_ent (fun k ↦ τ₀ k + 1) hφ₀_mono (fun _ ↦ Nat.succ_pos _) ρ hρ_meas hρ_bds hρ_l1loc₀
  have hρ_weak : IsLWRWeakSolution v barRho ρ :=
    isLWRWeakSolution_of_subseq_l1_limit hv1 hK hx hbar_lp hws0 hφ₀_mono
      (fun _ ↦ Nat.succ_pos _) hρ_meas hρ_bds hρ_l1loc₀
  have hρ_ae : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), ρ p.1 p.2 ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun p ↦ hρ_bds p.1 p.2
  have hnull0 : volume (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hfull_conv : ∀ T ≥ 0, Tendsto (fun N ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
      |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0) := fun T hT ↦ by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨α, _, hσα_mono, hσα_pos⟩ := extract_strictMono_pos hns
    obtain ⟨τ, ρ_lim, hτ_mono, hρ_lim_meas, hρ_lim_bds, _, _, hρ_lim_conv, hρ_lim_l1loc⟩ :=
      exists_subsubseq_l1_eulerianDensity_limit hv1 hK hx hH hσα_mono hσα_pos
    have hρ_lim_ent : IsLWREntropySolution v barRho ρ_lim :=
      hsub_ent (fun k ↦ ns (α (τ k))) (hσα_mono.comp hτ_mono) (fun k ↦ hσα_pos (τ k))
        ρ_lim hρ_lim_meas hρ_lim_bds hρ_lim_l1loc
    have huniq := isLWREntropySolution_unique_ae hv1 hbar_lp hbar_mem
      (Eventually.of_forall fun p ↦ hρ_lim_bds p.1 p.2) hρ_ae hρ_lim_ent hρ_ent
    have hae_ioi := (ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).mp huniq
    have hae_icc : (fun p : ℝ × ℝ ↦ ρ_lim p.1 p.2) =ᵐ[volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))]
        fun p ↦ ρ p.1 p.2 :=
      (ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)).mpr
        ((hae_ioi.and (compl_mem_ae_iff.mpr hnull0)).mono fun p ⟨h1, h2⟩ hp ↦
          h1 ⟨lt_of_le_of_ne hp.1.1 fun h0 ↦ h2 ⟨h0.symm, trivial⟩, trivial⟩)
    refine ⟨fun k ↦ α (τ k), (hρ_lim_conv T hT).congr fun k ↦ ?_⟩
    exact integral_congr_ae (hae_icc.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
  refine ⟨ρ, hρ_ent, hρ_weak, hρ_meas, hρ_bds, hρ_mass, hρ_out, hfull_conv, ?_⟩
  rw [tendstoL1LocSpaceTime_iff]
  intro T hT Kc _
  obtain ⟨hK_bdd, _⟩ := (hasUniformBoundedInitialSupport_iff x K).mp hK
  let a₀ : ℝ := sInf (closure K)
  let b₀ : ℝ := sSup (closure K)
  let bT : ℝ := max (a₀ + 1) (b₀ + T * vmax v)
  have hK_sub : K ⊆ Icc a₀ b₀ := fun y hy ↦
    ⟨csInf_le hK_bdd.closure.bddBelow (subset_closure hy),
      le_csSup hK_bdd.closure.bddAbove (subset_closure hy)⟩
  have hsub_Kc : Icc 0 T ×ˢ Kc ⊆ Icc 0 T ×ˢ (univ : Set ℝ) := prod_mono le_rfl (subset_univ _)
  have heLp_le : ∀ᶠ N : ℕ in atTop,
      eLpNorm (fun p : ℝ × ℝ ↦ eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2) 1
        (volume.restrict (Icc 0 T ×ˢ Kc)) ≤
      ENNReal.ofReal (∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    obtain ⟨hm_N, hint_N⟩ :=
      integrableOn_abs_eulerianDensity_sub_mm hx hρ_meas hρ_bds hN T a₀ bT fun p hp1 hnot ↦
        ⟨hK.eulerianDensity_eq_zero_of_notMem_Icc hv1 hx hK_sub hN hp1
          (fun hm ↦ hnot ⟨hm.1, hm.2.trans (le_max_right _ _)⟩),
          hρ_out T hT p.1 hp1 p.2 hnot⟩
    exact (eLpNorm_mono_measure
      (fun p : ℝ × ℝ ↦ eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2)
      (Measure.restrict_mono hsub_Kc le_rfl)).trans_eq
      (eLpNorm_one_eq_ofReal_integral_abs_mm hm_N hint_N)
  have hofReal_lim : Tendsto (fun N ↦ ENNReal.ofReal
      (∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hfull_conv T hT)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hofReal_lim
    (Eventually.of_forall fun _ ↦ bot_le) heLp_le

/-- Full-sequence Follow-the-Leader to LWR continuum limit under uniform initial discrete
total-variation boundedness: when $\rho^{E,N}(0) \rightharpoonup^* \bar{\rho}$ in
$L^\infty(\mathbb{R})$ and $\mathrm{TV}(\rho^{E,N}(0); \mathbb{R}) < C$ for all $N > 0$, the full
sequence $\rho^{E,N}$ converges in $L^1([0, T] \times \mathbb{R})$ for every $T \ge 0$ (and hence
in $L^1_{\mathrm{loc}}([0, +\infty) \times \mathbb{R})$) to the unique global Kružkov entropy
solution $\rho$ of the LWR Cauchy problem. -/
theorem tendsto_eulerianDensity_lwr_of_init_tv_bdd {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    (hws0 : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho)
    {C : ℝ} (hC_pos : 0 < C)
    (hC_tv : ∀ N, 0 < N → discreteTotalVariation N (x N) 0 < C) :
    ∃ ρ : ℝ → ℝ → ℝ,
      IsLWREntropySolution v barRho ρ ∧
      IsLWRWeakSolution v barRho ρ ∧
      Measurable (Function.uncurry ρ) ∧
      (∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∫ ξ, ρ t ξ = 1) ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ ξ ∉ Icc (sInf (closure K))
        (max (sInf (closure K) + 1) (sSup (closure K) + T * vmax v)), ρ t ξ = 0) ∧
      (∀ T ≥ 0, Tendsto (fun N ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) ∧
      TendstoL1LocSpaceTime (fun N ↦ eulerianDensity N (x N)) ρ :=
  tendsto_eulerianDensity_lwr_core hv1 hK hx hbar_lp hbar_mem hws0 (Or.inl ⟨C, hC_pos, hC_tv⟩)
    fun _ hφ_mono hφ_pos _ hρ_meas hρ_bds hρ_l1loc ↦
      isLWREntropySolution_of_init_tv_bdd_limit hv1 hK hx hbar_lp hbar_mem hws0 hC_tv
        hφ_mono hφ_pos hρ_meas hρ_bds hρ_l1loc

/-- Full-sequence Follow-the-Leader to LWR continuum limit under strictly concave flux regularity
(`IsVelocityV1` and `IsVelocityV2`): when $\rho^{E,N}(0) \rightharpoonup^* \bar{\rho}$ in
$L^\infty(\mathbb{R})$, the full sequence $\rho^{E,N}$ converges in $L^1([0, T] \times \mathbb{R})$
for every $T \ge 0$ (and hence in $L^1_{\mathrm{loc}}([0, +\infty) \times \mathbb{R})$) to the
unique global Kružkov entropy solution $\rho$ of the LWR Cauchy problem, without any total-variation
assumption on the initial discretization. -/
theorem tendsto_eulerianDensity_lwr_of_isVelocityV2 {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    (hws0 : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho) :
    ∃ ρ : ℝ → ℝ → ℝ,
      IsLWREntropySolution v barRho ρ ∧
      IsLWRWeakSolution v barRho ρ ∧
      Measurable (Function.uncurry ρ) ∧
      (∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∫ ξ, ρ t ξ = 1) ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ ξ ∉ Icc (sInf (closure K))
        (max (sInf (closure K) + 1) (sSup (closure K) + T * vmax v)), ρ t ξ = 0) ∧
      (∀ T ≥ 0, Tendsto (fun N ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) ∧
      TendstoL1LocSpaceTime (fun N ↦ eulerianDensity N (x N)) ρ :=
  tendsto_eulerianDensity_lwr_core hv1 hK hx hbar_lp hbar_mem hws0 (Or.inr hv2)
    fun _ hφ_mono hφ_pos _ hρ_meas hρ_bds hρ_l1loc ↦
      isLWREntropySolution_of_isVelocityV2_limit hv1 hv2 hK hx hbar_lp hbar_mem hws0
        hφ_mono hφ_pos hρ_meas hρ_bds hρ_l1loc

/-- Unified Follow-the-Leader to LWR continuum limit under either uniform initial discrete
total-variation boundedness `(H1)` or strictly concave flux regularity `IsVelocityV2 v` (`(H2)`). -/
theorem tendsto_eulerianDensity_lwr {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    (hws0 : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho)
    (hH : (∃ C > 0, ∀ N, 0 < N → discreteTotalVariation N (x N) 0 < C) ∨ IsVelocityV2 v) :
    ∃ ρ : ℝ → ℝ → ℝ,
      IsLWREntropySolution v barRho ρ ∧
      IsLWRWeakSolution v barRho ρ ∧
      Measurable (Function.uncurry ρ) ∧
      (∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∫ ξ, ρ t ξ = 1) ∧
      (∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ ξ ∉ Icc (sInf (closure K))
        (max (sInf (closure K) + 1) (sSup (closure K) + T * vmax v)), ρ t ξ = 0) ∧
      (∀ T ≥ 0, Tendsto (fun N ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) ∧
      TendstoL1LocSpaceTime (fun N ↦ eulerianDensity N (x N)) ρ := by
  rcases hH with ⟨C, hC_pos, hC_tv⟩ | hv2
  · exact tendsto_eulerianDensity_lwr_of_init_tv_bdd hv1 hK hx hbar_lp hbar_mem hws0 hC_pos hC_tv
  · exact tendsto_eulerianDensity_lwr_of_isVelocityV2 hv1 hv2 hK hx hbar_lp hbar_mem hws0

/-! ### Section 2: Full-Sequence $1$-Wasserstein Convergence of Empirical and Eulerian Measures -/

private lemma isCompactProbMeasure_and_cdf_of_slice {a b : ℝ} {g : ℝ → ℝ}
    (hg_m : Measurable g) (hg_bds : ∀ y, g y ∈ Icc (0 : ℝ) 1) (hg_mass : ∫ y, g y = 1)
    (hg_out : ∀ y ∉ Icc a b, g y = 0) :
    IsCompactProbMeasure (densityMeasure g) ∧
      (∀ ξ, cumulDist (densityMeasure g) ξ = ∫ y in Iic ξ, g y) ∧
      (∀ ξ < a, cumulDist (densityMeasure g) ξ = 0) ∧
      (∀ ξ ≥ b, cumulDist (densityMeasure g) ξ = 1) := by
  have hg_int : Integrable g volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) (isCompact_Icc (a := a) (b := b)).measure_lt_top.ne)
      |>.integrable_indicator measurableSet_Icc).mono' hg_m.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Icc a b
    · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hg_bds y).1]; exact (hg_bds y).2
    · rw [indicator_of_notMem hy, hg_out y hy, norm_zero]
  have hprob : IsProbabilityMeasure (densityMeasure g) := by
    refine ⟨?_⟩
    rw [densityMeasure_apply_set _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun y ↦ (hg_bds y).1),
      hg_mass, ENNReal.ofReal_one]
  have hcompl0 : densityMeasure g (Icc a b)ᶜ = 0 := by
    rw [densityMeasure_apply_set _ isClosed_Icc.measurableSet.compl]
    exact (lintegral_eq_zero_iff hg_m.ennreal_ofReal).mpr <|
      (ae_restrict_mem isClosed_Icc.measurableSet.compl).mono fun y hy ↦ by
        simp [hg_out y hy]
  have hsupp_sub : Measure.support (densityMeasure g) ⊆ Icc a b :=
    Measure.support_subset_of_isClosed isClosed_Icc hcompl0
  have hcpm : IsCompactProbMeasure (densityMeasure g) :=
    (isCompactProbMeasure_iff _).mpr ⟨hprob, (Metric.isBounded_Icc a b).subset hsupp_sub⟩
  have hcdf_eq : ∀ ξ, cumulDist (densityMeasure g) ξ = ∫ y in Iic ξ, g y := fun ξ ↦ by
    rw [cumulDist_eq_measureReal_Iic, measureReal_def, densityMeasure_apply_set _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
        (Eventually.of_forall fun y ↦ (hg_bds y).1),
      ENNReal.toReal_ofReal (integral_nonneg fun y ↦ (hg_bds y).1)]
  refine ⟨hcpm, hcdf_eq, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [hcdf_eq ξ]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
      hg_out y fun hm ↦ not_lt_of_ge hm.1 (hy.trans_lt hξ)
  · rw [cumulDist_eq_measureReal_Iic, measureReal_def]
    have hioi_sub : Ioi ξ ⊆ (Icc a b)ᶜ := fun y (hy : ξ < y) hm ↦
      not_lt_of_ge (hm.2.trans hξ) hy
    have hioi0 : densityMeasure g (Ioi ξ) = 0 := measure_mono_null hioi_sub hcompl0
    have huniv : densityMeasure g (Iic ξ) + densityMeasure g (Ioi ξ) = 1 := by
      rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Iic_union_Ioi, measure_univ]
    rw [hioi0, add_zero] at huniv; simp [huniv]

/-- Full-sequence convergence in $L^1([0, T]; W_1(\mathcal{P}_c(\mathbb{R})))$ of both the Eulerian
discrete density measures $\rho^{E,N}(t)$ and the empirical Dirac measures $\rho^{D,N}(t)$ towards
`densityMeasure (ρ t)` whenever $\rho^{E,N} \to \rho$ in $L^1([0, T] \times \mathbb{R})$. -/
theorem tendsto_wasserstein1_empiricalMeasure_lwr {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {ρ : ℝ → ℝ → ℝ} (hρ_meas : Measurable (Function.uncurry ρ))
    (hρ_bds : ∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1)
    (hρ_mass : ∀ t, ∫ ξ, ρ t ξ = 1)
    (hρ_out : ∀ T ≥ 0, ∀ t ∈ Icc 0 T, ∀ ξ ∉ Icc (sInf (closure K))
      (max (sInf (closure K) + 1) (sSup (closure K) + T * vmax v)), ρ t ξ = 0)
    (hρ_conv : ∀ T ≥ 0, Tendsto (fun N ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
      |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) :
    ∀ T ≥ 0,
      (∀ t ∈ Icc 0 T, IsCompactProbMeasure (densityMeasure (ρ t))) ∧
      Tendsto (fun N ↦ ∫ t in Icc 0 T,
        wasserstein1 (eulerianMeasure N (x N) t) (densityMeasure (ρ t))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ∫ t in Icc 0 T,
        wasserstein1 (empiricalMeasure N (x N) t) (densityMeasure (ρ t))) atTop (𝓝 0) := by
  intro T hT
  obtain ⟨hK_bdd, hK_mem⟩ := (hasUniformBoundedInitialSupport_iff x K).mp hK
  let a₀ : ℝ := sInf (closure K)
  let b₀ : ℝ := sSup (closure K)
  let bT : ℝ := max (a₀ + 1) (b₀ + T * vmax v)
  have hab : a₀ ≤ bT := (by linarith : a₀ ≤ a₀ + 1).trans (le_max_left _ _)
  have hba_nn : 0 ≤ bT - a₀ := sub_nonneg.mpr hab
  have hK_sub : K ⊆ Icc a₀ b₀ := fun y hy ↦
    ⟨csInf_le hK_bdd.closure.bddBelow (subset_closure hy),
      le_csSup hK_bdd.closure.bddAbove (subset_closure hy)⟩
  have hρ_slice : ∀ t ∈ Icc 0 T, IsCompactProbMeasure (densityMeasure (ρ t)) ∧
      (∀ ξ, cumulDist (densityMeasure (ρ t)) ξ = ∫ y in Iic ξ, ρ t y) ∧
      (∀ ξ < a₀, cumulDist (densityMeasure (ρ t)) ξ = 0) ∧
      (∀ ξ ≥ bT, cumulDist (densityMeasure (ρ t)) ξ = 1) := fun t ht ↦
    isCompactProbMeasure_and_cdf_of_slice
      (hρ_meas.comp (measurable_const.prodMk measurable_id)) (hρ_bds t) (hρ_mass t)
      (hρ_out T hT t ht)
  have hw1_eul_pt : ∀ N : ℕ, 0 < N → ∀ t ∈ Icc 0 T,
      wasserstein1 (eulerianMeasure N (x N) t) (densityMeasure (ρ t)) ≤
        (bT - a₀) * ∫ y, |eulerianDensity N (x N) t y - ρ t y| := fun N hN t ht ↦ by
    have hdm_eq : eulerianMeasure N (x N) t = densityMeasure (eulerianDensity N (x N) t) := by
      rw [eulerianMeasure_def, densityMeasure_def]
    have he_out : ∀ y ∉ Icc a₀ bT, eulerianDensity N (x N) t y = 0 := fun y hy ↦
      hK.eulerianDensity_eq_zero_of_notMem_Icc hv1 hx hK_sub hN ht
        fun hm ↦ hy ⟨hm.1, hm.2.trans (le_max_right _ _)⟩
    obtain ⟨hcpm_e, hcdf_e, hlo_e, hhi_e⟩ := isCompactProbMeasure_and_cdf_of_slice
      (measurable_eulerianDensity_slice N (x N) t)
      (eulerianDensity_mem_Icc hN ((isInitialVehicleConfig_iff _ _).mpr ((hx N hN).gap_ge ht.1)))
      (integral_eulerianDensity_eq_one hN ((hx N hN).strictMono ht.1)) he_out
    obtain ⟨hcpm_r, hcdf_r, hlo_r, hhi_r⟩ := hρ_slice t ht
    have heq_set : (∫ ξ, |cumulDist (densityMeasure (eulerianDensity N (x N) t)) ξ -
          cumulDist (densityMeasure (ρ t)) ξ|) =
        ∫ ξ in Icc a₀ bT, |cumulDist (densityMeasure (eulerianDensity N (x N) t)) ξ -
          cumulDist (densityMeasure (ρ t)) ξ| := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).symm
      rw [mem_Icc, not_and_or, not_le, not_le] at hξ
      rcases hξ with hlt | hgt
      · rw [hlo_e ξ hlt, hlo_r ξ hlt, sub_self, abs_zero]
      · rw [hhi_e ξ hgt.le, hhi_r ξ hgt.le, sub_self, abs_zero]
    rw [hdm_eq, wasserstein1_eq_integral_abs_cumulDist_sub hcpm_e hcpm_r, heq_set]
    have hi_ρt : Integrable (ρ t) volume := by
      refine ((integrableOn_const (C := (1 : ℝ))
        (isCompact_Icc (a := a₀) (b := bT)).measure_lt_top.ne)
        |>.integrable_indicator measurableSet_Icc).mono'
        (hρ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Icc a₀ bT
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hρ_bds t y).1]
        exact (hρ_bds t y).2
      · rw [indicator_of_notMem hy, hρ_out T hT t ht y hy, norm_zero]
    have hi_diff : Integrable (fun y ↦ eulerianDensity N (x N) t y - ρ t y) volume :=
      (integrable_eulerianDensity N (x N) t).sub hi_ρt
    refine (setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun ξ _ ↦ ?_)
      (integrableOn_const (C := ∫ y, |eulerianDensity N (x N) t y - ρ t y|)
        (isCompact_Icc (a := a₀) (b := bT)).measure_lt_top.ne)).trans_eq
      (by rw [setIntegral_const, Real.volume_real_Icc, max_eq_left hba_nn, smul_eq_mul])
    rw [hcdf_e ξ, hcdf_r ξ, ← integral_sub (integrable_eulerianDensity N (x N) t).integrableOn
      hi_ρt.integrableOn]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral hi_diff.abs (Eventually.of_forall fun _ ↦ abs_nonneg _))
  have hfub_N : ∀ N : ℕ, 0 < N →
      IntegrableOn (fun t ↦ ∫ y, |eulerianDensity N (x N) t y - ρ t y|) (Icc 0 T) volume ∧
      (∫ t in Icc 0 T, ∫ y, |eulerianDensity N (x N) t y - ρ t y|) =
        ∫ p in Icc 0 T ×ˢ (univ : Set ℝ), |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2| :=
    fun N hN ↦ by
      have hint_prod : IntegrableOn
          (fun p : ℝ × ℝ ↦ |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|)
          (Icc 0 T ×ˢ (univ : Set ℝ)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (integrableOn_abs_eulerianDensity_sub_mm hx hρ_meas hρ_bds hN T a₀ bT fun p hp1 hnot ↦
          ⟨hK.eulerianDensity_eq_zero_of_notMem_Icc hv1 hx hK_sub hN hp1
            (fun hm ↦ hnot ⟨hm.1, hm.2.trans (le_max_right _ _)⟩),
            hρ_out T hT p.1 hp1 p.2 hnot⟩).2
      have hslice_int : IntegrableOn
          (fun t ↦ ∫ y in (univ : Set ℝ), |eulerianDensity N (x N) t y - ρ t y|)
          (Icc 0 T) volume := by
        rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
        exact hint_prod.integral_prod_left
      refine ⟨hslice_int.congr_fun (fun t _ ↦ setIntegral_univ) measurableSet_Icc, ?_⟩
      rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ setIntegral_univ.symm
  have heul_lim : Tendsto (fun N ↦ ∫ t in Icc 0 T,
      wasserstein1 (eulerianMeasure N (x N) t) (densityMeasure (ρ t))) atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun N ↦ (bT - a₀) * ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hρ_conv T hT).const_mul (bT - a₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ wasserstein1_nonneg _ _)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    obtain ⟨hint_sl, heq_sl⟩ := hfub_N N hN
    exact (setIntegral_mono_of_nonneg (fun _ _ ↦ wasserstein1_nonneg _ _) (hw1_eul_pt N hN)
      (hint_sl.const_mul (bT - a₀))).trans_eq (by rw [integral_const_mul, heq_sl])
  refine ⟨fun t ht ↦ (hρ_slice t ht).1, heul_lim, ?_⟩
  have hrhs_emp_lim : Tendsto (fun N : ℕ ↦ T * ((bT - a₀) / (2 * (N : ℝ))) +
      (bT - a₀) * ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (T * (bT - a₀) / 2) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1' : Tendsto (fun N : ℕ ↦ T * ((bT - a₀) / (2 * (N : ℝ)))) atTop (𝓝 0) :=
      h1.congr fun _ ↦ by ring
    have h2 : Tendsto (fun N ↦ (bT - a₀) * ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hρ_conv T hT).const_mul (bT - a₀)
    simpa only [add_zero] using h1'.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_emp_lim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ wasserstein1_nonneg _ _)
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  obtain ⟨hint_sl, heq_sl⟩ := hfub_N N hN
  have hspan_t : ∀ t ∈ Icc 0 T, x N t (Fin.last N) - x N t 0 ≤ bT - a₀ := fun t ht ↦ by
    have hx0_ge : a₀ ≤ x N t 0 := (hK_sub (hK_mem N hN 0)).1.trans
      ((hx N hN).coord_mono_and_lipschitz hv1 le_rfl ht.1 0).1
    have hxl_le : x N t (Fin.last N) ≤ bT := by
      rw [(hx N hN).last_eq ht.1, (hx N hN).init (Fin.last N)]
      have hl0 := (hK_sub (hK_mem N hN (Fin.last N))).2
      have htv_le : t * vmax v ≤ T * vmax v := mul_le_mul_of_nonneg_right ht.2 hv1.vmax_pos.le
      exact (add_le_add hl0 htv_le).trans (le_max_right _ _)
    linarith
  have hemp_pt : ∀ t ∈ Icc 0 T,
      wasserstein1 (empiricalMeasure N (x N) t) (densityMeasure (ρ t)) ≤
        (bT - a₀) / (2 * (N : ℝ)) +
          (bT - a₀) * ∫ y, |eulerianDensity N (x N) t y - ρ t y| := fun t ht ↦ by
    have htri := wasserstein1_triangle (isCompactProbMeasure_empiricalMeasure hN (x N) t)
      (isCompactProbMeasure_eulerianMeasure hN (x N) t ((hx N hN).strictMono ht.1))
      (hρ_slice t ht).1
    rw [wasserstein1_empiricalMeasure_eulerianMeasure hN ((hx N hN).strictMono ht.1)] at htri
    exact htri.trans (add_le_add
      (div_le_div_of_nonneg_right (hspan_t t ht) (by positivity)) (hw1_eul_pt N hN t ht))
  have hc_int : IntegrableOn (fun _ : ℝ ↦ (bT - a₀) / (2 * (N : ℝ))) (Icc 0 T) volume :=
    integrableOn_const (isCompact_Icc (a := (0 : ℝ)) (b := T)).measure_lt_top.ne
  exact (setIntegral_mono_of_nonneg (fun _ _ ↦ wasserstein1_nonneg _ _) hemp_pt
    (hc_int.add (hint_sl.const_mul (bT - a₀)))).trans_eq
    (by
      rw [integral_add hc_int (hint_sl.const_mul (bT - a₀)),
        setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hT, smul_eq_mul,
        integral_const_mul, heq_sl])

/-! ### Section 3: Perturbed Discretizations Sharing the Same Continuum Limit -/

private lemma abs_coord_sub_le_gap_sum {N : ℕ} {a b : Fin (N + 1) → ℝ}
    (hlast : a (Fin.last N) = b (Fin.last N)) (j : Fin N) :
    |a j.castSucc - b j.castSucc| ≤
      ∑ m : Fin N, |(a m.succ - a m.castSucc) - (b m.succ - b m.castSucc)| := by
  have htele : ∀ (k : ℕ) (y : Fin (k + 1) → ℝ) (i : Fin k),
      y (Fin.last k) - y i.castSucc =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i.val ≤ m.val),
          (y m.succ - y m.castSucc) := by
    intro k
    induction k with
    | zero => intro _ i; exact Fin.elim0 i
    | succ r ih =>
      intro y i
      refine Fin.lastCases ?_ (fun s ↦ ?_) i
      · have hfilt : Finset.univ.filter (fun m : Fin (r + 1) ↦ (Fin.last r).val ≤ m.val) =
            {Fin.last r} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ Fin.ext (by have := m.isLt; simp [Fin.val_last] at h ⊢; omega),
            fun h ↦ by subst h; exact le_rfl⟩
        rw [hfilt, Finset.sum_singleton, Fin.succ_last]
      · have hprev := ih (fun q ↦ y q.castSucc) s
        have hsplit : Finset.univ.filter
              (fun m : Fin (r + 1) ↦ s.castSucc.val ≤ m.val) =
            insert (Fin.last r)
              ((Finset.univ.filter (fun m : Fin r ↦ s.val ≤ m.val)).map
                ⟨Fin.castSucc, Fin.castSucc_injective r⟩) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_map, Function.Embedding.coeFn_mk]
          refine Fin.lastCases ?_ (fun q ↦ ?_) m
          · simp [Fin.val_last, Nat.le_of_lt s.isLt]
          · simp [Fin.castSucc_inj, show q.castSucc ≠ Fin.last r from Fin.castSucc_ne_last q]
        have hnot_mem : Fin.last r ∉
            (Finset.univ.filter (fun m : Fin r ↦ s.val ≤ m.val)).map
              ⟨Fin.castSucc, Fin.castSucc_injective r⟩ := by
          simp [Fin.castSucc_ne_last]
        rw [hsplit, Finset.sum_insert hnot_mem, Finset.sum_map, Function.Embedding.coeFn_mk]
        simp only [Fin.castSucc_succ] at hprev
        rw [Fin.succ_last r]
        linarith [hprev]
  have hdiff : a j.castSucc - b j.castSucc =
      -∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ j.val ≤ m.val),
        ((a m.succ - a m.castSucc) - (b m.succ - b m.castSucc)) := by
    rw [Finset.sum_sub_distrib, ← htele N a j, ← htele N b j, hlast]; ring
  rw [hdiff, abs_neg]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)

/-- Two Follow-the-Leader families with uniformly bounded initial support, aligned leading vehicles
$x_N^N(0) = \tilde{x}_N^N(0)$, and vanishing initial $\ell^1$ gap difference share the same initial
weak-star $L^\infty(\mathbb{R})$ limit. -/
theorem tendstoWeakStarLInf_of_init_gap_diff {v : ℝ → ℝ}
    {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {Kx KxTilde : Set ℝ}
    (hKx : HasUniformBoundedInitialSupport x Kx)
    (hKxTilde : HasUniformBoundedInitialSupport xTilde KxTilde)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N))
    (hlast : ∀ N, 0 < N → x N 0 (Fin.last N) = xTilde N 0 (Fin.last N))
    (hgap : Tendsto (fun N ↦ ∑ j : Fin N,
      |(x N 0 j.succ - x N 0 j.castSucc) - (xTilde N 0 j.succ - xTilde N 0 j.castSucc)|)
      atTop (𝓝 0))
    {barRho : ℝ → ℝ}
    (hws : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho) :
    TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (xTilde N) 0 ξ) barRho := by
  obtain ⟨_, hbar_lp, hws_int⟩ := (tendstoWeakStarLInf_iff _ _).mp hws
  rw [tendstoWeakStarLInf_iff]
  refine ⟨eventually_atTop.mpr ⟨1, fun N hN ↦ memLp_top_of_bounds
    (measurable_eulerianDensity_slice N (xTilde N) 0)
    (eulerianDensity_mem_Icc hN ((isInitialVehicleConfig_iff _ _).mpr
      ((hxTilde N hN).gap_ge le_rfl)))⟩, hbar_lp, fun φ hφ ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ψ, K_lip, hψ_lip, hψ_cs, hφ_ψ⟩ :=
    exists_lipschitz_compact_integral_sub_le hφ (by positivity : 0 < ε / 5)
  have hψ_int : Integrable ψ volume := hψ_lip.continuous.integrable_of_hasCompactSupport hψ_cs
  obtain ⟨hKx_bdd, hKx_mem⟩ := (hasUniformBoundedInitialSupport_iff x Kx).mp hKx
  obtain ⟨hKt_bdd, hKt_mem⟩ := (hasUniformBoundedInitialSupport_iff xTilde KxTilde).mp hKxTilde
  obtain ⟨Rx, hRx⟩ := hKx_bdd.subset_closedBall (0 : ℝ)
  obtain ⟨Rt, hRt⟩ := hKt_bdd.subset_closedBall (0 : ℝ)
  let D : ℝ := 2 * max (max Rx Rt) 0
  have hspan_x : ∀ N, 0 < N → x N 0 (Fin.last N) - x N 0 0 ≤ D := fun N hN ↦ by
    have h1 := hRx (hKx_mem N hN (Fin.last N)); have h0 := hRx (hKx_mem N hN 0)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h1 h0
    dsimp only [D]; linarith [le_max_left Rx Rt, le_max_left (max Rx Rt) 0]
  have hspan_t : ∀ N, 0 < N → xTilde N 0 (Fin.last N) - xTilde N 0 0 ≤ D := fun N hN ↦ by
    have h1 := hRt (hKt_mem N hN (Fin.last N)); have h0 := hRt (hKt_mem N hN 0)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h1 h0
    dsimp only [D]; linarith [le_max_right Rx Rt, le_max_left (max Rx Rt) 0]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hws_int φ hφ) (ε / 5) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp
    (tendsto_const_nhds (x := 2 * (K_lip : ℝ) * D) |>.div_atTop tendsto_natCast_atTop_atTop)
    (ε / 5) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp
    (by simpa only [mul_zero] using hgap.const_mul (K_lip : ℝ)) (ε / 5) (by positivity)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := (le_max_left 1 _).trans hN
  have hN1 : N₁ ≤ N := ((le_max_left N₁ _).trans (le_max_right 1 _)).trans hN
  have hN2 : N₂ ≤ N :=
    ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans (le_max_right 1 _))).trans hN
  have hN3 : N₃ ≤ N :=
    ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans (le_max_right 1 _))).trans hN
  have hbx : ∀ ξ, eulerianDensity N (x N) 0 ξ ∈ Icc (0 : ℝ) 1 :=
    eulerianDensity_mem_Icc hN_pos
      ((isInitialVehicleConfig_iff _ _).mpr ((hx N hN_pos).gap_ge le_rfl))
  have hbt : ∀ ξ, eulerianDensity N (xTilde N) 0 ξ ∈ Icc (0 : ℝ) 1 :=
    eulerianDensity_mem_Icc hN_pos
      ((isInitialVehicleConfig_iff _ _).mpr ((hxTilde N hN_pos).gap_ge le_rfl))
  have hint_mul : ∀ {f g : ℝ → ℝ}, Integrable f volume → Measurable g →
      (∀ ξ, g ξ ∈ Icc (0 : ℝ) 1) → Integrable (fun ξ ↦ f ξ * g ξ) volume :=
    fun {f g} hf hg hgb ↦ hf.mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hgb ξ).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hgb ξ).2)
  have hi_φ_t := hint_mul hφ (measurable_eulerianDensity_slice N (xTilde N) 0) hbt
  have hi_ψ_t := hint_mul hψ_int (measurable_eulerianDensity_slice N (xTilde N) 0) hbt
  have hi_φ_x := hint_mul hφ (measurable_eulerianDensity_slice N (x N) 0) hbx
  have hi_ψ_x := hint_mul hψ_int (measurable_eulerianDensity_slice N (x N) 0) hbx
  have herr_t : |(∫ ξ, φ ξ * eulerianDensity N (xTilde N) 0 ξ) -
      ∫ ξ, ψ ξ * eulerianDensity N (xTilde N) 0 ξ| ≤ ε / 5 := by
    rw [← integral_sub hi_φ_t hi_ψ_t]
    refine (abs_integral_le_integral_abs.trans ?_).trans hφ_ψ
    refine integral_mono (hi_φ_t.sub hi_ψ_t).abs (hφ.sub hψ_int).abs fun ξ ↦ ?_
    dsimp only [Pi.sub_apply]; rw [← sub_mul, abs_mul, abs_of_nonneg (hbt ξ).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hbt ξ).2
  have herr_x : |(∫ ξ, ψ ξ * eulerianDensity N (x N) 0 ξ) -
      ∫ ξ, φ ξ * eulerianDensity N (x N) 0 ξ| ≤ ε / 5 := by
    rw [← integral_sub hi_ψ_x hi_φ_x]
    refine (abs_integral_le_integral_abs.trans ?_).trans hφ_ψ
    refine integral_mono (hi_ψ_x.sub hi_φ_x).abs (hφ.sub hψ_int).abs fun ξ ↦ ?_
    dsimp only [Pi.sub_apply]; rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (hbx ξ).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hbx ξ).2
  have h_eul_eq : ∀ y : ℝ → Fin (N + 1) → ℝ,
      eulerianDensity N y 0 = eulerianDensity N (fun _ ↦ y 0) 0 := fun y ↦ by
    ext ξ; simp only [eulerianDensity_apply, discreteDensity_apply]
  have hriem_t : |(∫ ξ, ψ ξ * eulerianDensity N (xTilde N) 0 ξ) -
      ∑ j : Fin N, ((1 : ℝ) / N) * ψ (xTilde N 0 j.castSucc)| ≤
      (K_lip : ℝ) * D / N := by
    rw [h_eul_eq (xTilde N)]
    exact (abs_integral_mul_eulerian_sub_riemann hN_pos ((hxTilde N hN_pos).strictMono le_rfl)
      hψ_lip).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hspan_t N hN_pos) K_lip.coe_nonneg) (Nat.cast_nonneg N))
  have hriem_x : |(∫ ξ, ψ ξ * eulerianDensity N (x N) 0 ξ) -
      ∑ j : Fin N, ((1 : ℝ) / N) * ψ (x N 0 j.castSucc)| ≤
      (K_lip : ℝ) * D / N := by
    rw [h_eul_eq (x N)]
    exact (abs_integral_mul_eulerian_sub_riemann hN_pos ((hx N hN_pos).strictMono le_rfl)
      hψ_lip).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hspan_x N hN_pos) K_lip.coe_nonneg) (Nat.cast_nonneg N))
  have hriem_diff : |(∑ j : Fin N, ((1 : ℝ) / N) * ψ (xTilde N 0 j.castSucc)) -
      ∑ j : Fin N, ((1 : ℝ) / N) * ψ (x N 0 j.castSucc)| ≤
      (K_lip : ℝ) * ∑ m : Fin N,
        |(x N 0 m.succ - x N 0 m.castSucc) -
          (xTilde N 0 m.succ - xTilde N 0 m.castSucc)| := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj_bd : ∀ j : Fin N,
        |((1 : ℝ) / N) * ψ (xTilde N 0 j.castSucc) -
            ((1 : ℝ) / N) * ψ (x N 0 j.castSucc)| ≤
          ((1 : ℝ) / N) * ((K_lip : ℝ) * ∑ m : Fin N,
            |(x N 0 m.succ - x N 0 m.castSucc) -
              (xTilde N 0 m.succ - xTilde N 0 m.castSucc)|) := fun j ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have hd := hψ_lip.dist_le_mul (xTilde N 0 j.castSucc) (x N 0 j.castSucc)
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (xTilde N 0 j.castSucc)] at hd
      exact mul_le_mul_of_nonneg_left
        (hd.trans (mul_le_mul_of_nonneg_left
          (abs_coord_sub_le_gap_sum (hlast N hN_pos) j) K_lip.coe_nonneg)) (by positivity)
    refine (Finset.sum_le_sum fun j _ ↦ hj_bd j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    field_simp [hN_ne]
  have hd2 := hN₂ N hN2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (mul_nonneg (by positivity) (by dsimp only [D]; positivity))
      (Nat.cast_nonneg N))] at hd2
  have hd3 := hN₃ N hN3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg K_lip.coe_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hd3
  have hd1 := hN₁ N hN1
  rw [Real.dist_eq] at hd1
  have hmid_ψ : |(∫ ξ, ψ ξ * eulerianDensity N (xTilde N) 0 ξ) -
      ∫ ξ, ψ ξ * eulerianDensity N (x N) 0 ξ| < 2 * (ε / 5) := by
    have ht1 := abs_sub_le (∫ ξ, ψ ξ * eulerianDensity N (xTilde N) 0 ξ)
      (∑ j : Fin N, ((1 : ℝ) / N) * ψ (xTilde N 0 j.castSucc))
      (∫ ξ, ψ ξ * eulerianDensity N (x N) 0 ξ)
    have ht2 := abs_sub_le (∑ j : Fin N, ((1 : ℝ) / N) * ψ (xTilde N 0 j.castSucc))
      (∑ j : Fin N, ((1 : ℝ) / N) * ψ (x N 0 j.castSucc))
      (∫ ξ, ψ ξ * eulerianDensity N (x N) 0 ξ)
    rw [abs_sub_comm (∑ j : Fin N, ((1 : ℝ) / N) * ψ (x N 0 j.castSucc))] at ht2
    linarith [show (K_lip : ℝ) * D / N + (K_lip : ℝ) * D / N = 2 * (K_lip : ℝ) * D / N by ring]
  rw [Real.dist_eq]
  have hu1 := abs_sub_le (∫ ξ, φ ξ * eulerianDensity N (xTilde N) 0 ξ)
    (∫ ξ, ψ ξ * eulerianDensity N (xTilde N) 0 ξ) (∫ ξ, φ ξ * barRho ξ)
  have hu2 := abs_sub_le (∫ ξ, ψ ξ * eulerianDensity N (xTilde N) 0 ξ)
    (∫ ξ, ψ ξ * eulerianDensity N (x N) 0 ξ) (∫ ξ, φ ξ * barRho ξ)
  have hu3 := abs_sub_le (∫ ξ, ψ ξ * eulerianDensity N (x N) 0 ξ)
    (∫ ξ, φ ξ * eulerianDensity N (x N) 0 ξ) (∫ ξ, φ ξ * barRho ξ)
  linarith

/-- When two Follow-the-Leader families have uniformly bounded initial support, aligned leading
vehicles, and vanishing initial $\ell^1$ gap difference, both Eulerian densities converge in
$L^1([0, T] \times \mathbb{R})$ to the same global LWR Kružkov entropy solution $\rho$, so
$\|\rho^{E,N} - \tilde{\rho}^{E,N}\|_{L^1([0, T] \times \mathbb{R})} \to 0$. -/
theorem tendsto_eulerianDensity_lwr_pair_of_gap_diff {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L)
    {x xTilde : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {Kx KxTilde : Set ℝ}
    (hKx : HasUniformBoundedInitialSupport x Kx)
    (hKxTilde : HasUniformBoundedInitialSupport xTilde KxTilde)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    (hxTilde : ∀ N, 0 < N → IsFtLSolution v N (xTilde N 0) (xTilde N))
    (hlast : ∀ N, 0 < N → x N 0 (Fin.last N) = xTilde N 0 (Fin.last N))
    (hgap : Tendsto (fun N ↦ ∑ j : Fin N,
      |(x N 0 j.succ - x N 0 j.castSucc) - (xTilde N 0 j.succ - xTilde N 0 j.castSucc)|)
      atTop (𝓝 0))
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    (hws : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho)
    (hHx : (∃ C > 0, ∀ N, 0 < N → discreteTotalVariation N (x N) 0 < C) ∨ IsVelocityV2 v)
    (hHt : (∃ C > 0, ∀ N, 0 < N → discreteTotalVariation N (xTilde N) 0 < C) ∨ IsVelocityV2 v) :
    ∃ ρ : ℝ → ℝ → ℝ,
      IsLWREntropySolution v barRho ρ ∧
      TendstoL1LocSpaceTime (fun N ↦ eulerianDensity N (x N)) ρ ∧
      TendstoL1LocSpaceTime (fun N ↦ eulerianDensity N (xTilde N)) ρ ∧
      ∀ T ≥ 0, Tendsto (fun N ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (x N) p.1 p.2 - eulerianDensity N (xTilde N) p.1 p.2|) atTop (𝓝 0) :=
  by
    have hws_t := tendstoWeakStarLInf_of_init_gap_diff hKx hKxTilde hx hxTilde hlast hgap hws
    obtain ⟨ρ, hρ_ent, _, hρ_meas, hρ_bds, _, hρ_out, hconv_x, hl1_x⟩ :=
      tendsto_eulerianDensity_lwr hv1 hKx hx hbar_lp hbar_mem hws hHx
    obtain ⟨ρT, hρT_ent, _, _, hρT_bds, _, _, hconv_t, hl1_t⟩ :=
      tendsto_eulerianDensity_lwr hv1 hKxTilde hxTilde hbar_lp hbar_mem hws_t hHt
    have huniq := isLWREntropySolution_unique_ae hv1 hbar_lp hbar_mem
      (Eventually.of_forall fun p ↦ hρT_bds p.1 p.2)
      (Eventually.of_forall fun p ↦ hρ_bds p.1 p.2) hρT_ent hρ_ent
    have hae_ioi := (ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).mp huniq
    have hnull0 : volume (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hae_icc : ∀ T : ℝ,
        (fun p : ℝ × ℝ ↦ ρT p.1 p.2) =ᵐ[volume.restrict (Icc 0 T ×ˢ (univ : Set ℝ))]
          fun p ↦ ρ p.1 p.2 := fun T ↦
      (ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)).mpr
        ((hae_ioi.and (compl_mem_ae_iff.mpr hnull0)).mono fun p ⟨h1, h2⟩ hp ↦
          h1 ⟨lt_of_le_of_ne hp.1.1 fun h0 ↦ h2 ⟨h0.symm, trivial⟩, trivial⟩)
    have hconv_t_ρ : ∀ T ≥ 0, Tendsto (fun N ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        |eulerianDensity N (xTilde N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0) := fun T hT ↦
      (hconv_t T hT).congr fun N ↦ integral_congr_ae
        ((hae_icc T).mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
    have hl1_t_ρ : TendstoL1LocSpaceTime (fun N ↦ eulerianDensity N (xTilde N)) ρ := by
      rw [tendstoL1LocSpaceTime_iff]
      intro T hT Kc hKc
      have hev := (tendstoL1LocSpaceTime_iff _ _).mp hl1_t T hT Kc hKc
      refine hev.congr fun N ↦ eLpNorm_congr_ae ?_
      have hsub : Icc 0 T ×ˢ Kc ⊆ Icc 0 T ×ˢ (univ : Set ℝ) := prod_mono le_rfl (subset_univ _)
      have hae_Kc : (fun p : ℝ × ℝ ↦ ρT p.1 p.2) =ᵐ[volume.restrict (Icc 0 T ×ˢ Kc)]
          fun p ↦ ρ p.1 p.2 :=
        ae_mono (Measure.restrict_mono hsub le_rfl) (hae_icc T)
      exact hae_Kc.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    refine ⟨ρ, hρ_ent, hl1_x, hl1_t_ρ, fun T hT ↦ ?_⟩
    obtain ⟨hKx_b, _⟩ := (hasUniformBoundedInitialSupport_iff x Kx).mp hKx
    obtain ⟨hKt_b, _⟩ := (hasUniformBoundedInitialSupport_iff xTilde KxTilde).mp hKxTilde
    let a_min : ℝ := min (sInf (closure Kx)) (sInf (closure KxTilde))
    let b_max : ℝ := max (max (sInf (closure Kx) + 1) (sSup (closure Kx) + T * vmax v))
      (sSup (closure KxTilde) + T * vmax v)
    have hKx_s : Kx ⊆ Icc (sInf (closure Kx)) (sSup (closure Kx)) := fun y hy ↦
      ⟨csInf_le hKx_b.closure.bddBelow (subset_closure hy),
        le_csSup hKx_b.closure.bddAbove (subset_closure hy)⟩
    have hKt_s : KxTilde ⊆ Icc (sInf (closure KxTilde)) (sSup (closure KxTilde)) := fun y hy ↦
      ⟨csInf_le hKt_b.closure.bddBelow (subset_closure hy),
        le_csSup hKt_b.closure.bddAbove (subset_closure hy)⟩
    have hsum_lim : Tendsto (fun N ↦
        (∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|) +
        ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          |eulerianDensity N (xTilde N) p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0) := by
      simpa only [add_zero] using (hconv_x T hT).add (hconv_t_ρ T hT)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hi_xρ : IntegrableOn
        (fun p : ℝ × ℝ ↦ |eulerianDensity N (x N) p.1 p.2 - ρ p.1 p.2|)
        (Icc 0 T ×ˢ (univ : Set ℝ)) volume :=
      (integrableOn_abs_eulerianDensity_sub_mm hx hρ_meas hρ_bds hN T a_min b_max fun p hp1 hnot ↦
        ⟨hKx.eulerianDensity_eq_zero_of_notMem_Icc hv1 hx hKx_s hN hp1
          (fun hm2 ↦ hnot ⟨(min_le_left _ _).trans hm2.1,
            hm2.2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩),
          hρ_out T hT p.1 hp1 p.2
            (fun hm2 ↦ hnot ⟨(min_le_left _ _).trans hm2.1, hm2.2.trans (le_max_left _ _)⟩)⟩).2
    have hi_tρ : IntegrableOn
        (fun p : ℝ × ℝ ↦ |eulerianDensity N (xTilde N) p.1 p.2 - ρ p.1 p.2|)
        (Icc 0 T ×ˢ (univ : Set ℝ)) volume :=
      (integrableOn_abs_eulerianDensity_sub_mm hxTilde hρ_meas hρ_bds hN T a_min b_max
        fun p hp1 hnot ↦
          ⟨hKxTilde.eulerianDensity_eq_zero_of_notMem_Icc hv1 hxTilde hKt_s hN hp1
            (fun hm2 ↦ hnot ⟨(min_le_right _ _).trans hm2.1, hm2.2.trans (le_max_right _ _)⟩),
            hρ_out T hT p.1 hp1 p.2
              (fun hm2 ↦ hnot ⟨(min_le_left _ _).trans hm2.1, hm2.2.trans (le_max_left _ _)⟩)⟩).2
    rw [← integral_add hi_xρ hi_tρ]
    refine setIntegral_mono_of_nonneg (fun _ _ ↦ abs_nonneg _) (fun p _ ↦ ?_) (hi_xρ.add hi_tρ)
    have htri := abs_sub_le (eulerianDensity N (x N) p.1 p.2) (ρ p.1 p.2)
      (eulerianDensity N (xTilde N) p.1 p.2)
    rwa [abs_sub_comm (ρ p.1 p.2)] at htri

/-! ### Section 4: Concrete Greenshields Velocity and End-to-End Non-Vacuity Witnesses -/

/-- The normalized Greenshields linear velocity profile $v(\rho) = 1 - \rho$ satisfies
`IsVelocityV1` with Lipschitz constant $1$. -/
theorem isVelocityV1_greenshields : IsVelocityV1 (fun r : ℝ ↦ 1 - r) 1 := by
  rw [isVelocityV1_iff]
  refine ⟨LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_, sub_self 1,
    -1, by norm_num, Eventually.of_forall fun r ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
      show (1 - a) - (1 - b) = -(a - b) by ring, abs_neg]
  · have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) r :=
      (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)
    rw [hd.deriv]; norm_num

/-- The normalized Greenshields linear velocity profile $v(\rho) = 1 - \rho$ satisfies
`IsVelocityV2`. -/
theorem isVelocityV2_greenshields : IsVelocityV2 (fun r : ℝ ↦ 1 - r) := by
  rw [isVelocityV2_iff]
  refine ⟨fun r ↦ -r, fun a _ b _ hab ↦ neg_le_neg hab, Eventually.of_forall fun r ↦ ?_⟩
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (0 - 1) r :=
    (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)
  rw [hd.deriv]; ring

private lemma tendstoWeakStarLInf_of_tendsto_l1 {u : ℕ → ℝ → ℝ} {barRho : ℝ → ℝ}
    (hu_m : ∀ N, 0 < N → Measurable (u N))
    (hu_b : ∀ N, 0 < N → ∀ ξ, u N ξ ∈ Icc (0 : ℝ) 1)
    (hbar_m : Measurable barRho) (hbar_b : ∀ ξ, barRho ξ ∈ Icc (0 : ℝ) 1)
    (hbar_int : Integrable barRho volume) (hu_int : ∀ N, 0 < N → Integrable (u N) volume)
    (hl1 : Tendsto (fun N ↦ ∫ ξ, |u N ξ - barRho ξ|) atTop (𝓝 0)) :
    TendstoWeakStarLInf u barRho := by
  rw [tendstoWeakStarLInf_iff]
  refine ⟨eventually_atTop.mpr ⟨1, fun N hN ↦ memLp_top_of_bounds (hu_m N hN) (hu_b N hN)⟩,
    memLp_top_of_bounds hbar_m hbar_b, fun φ hφ ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ψ, K_lip, hψ_lip, hψ_cs, hφ_ψ⟩ :=
    exists_lipschitz_compact_integral_sub_le hφ (by positivity : 0 < ε / 3)
  obtain ⟨M₀, hM₀⟩ := hψ_cs.exists_bound_of_continuous hψ_lip.continuous
  let Mψ : ℝ := max M₀ 0 + 1
  have hMψ_pos : 0 < Mψ := by dsimp only [Mψ]; positivity
  have hψ_bdd : ∀ ξ, |ψ ξ| ≤ Mψ := fun ξ ↦
    (Real.norm_eq_abs (ψ ξ) ▸ hM₀ ξ).trans ((le_max_left M₀ 0).trans (by dsimp [Mψ]; linarith))
  have hψ_int : Integrable ψ volume := hψ_lip.continuous.integrable_of_hasCompactSupport hψ_cs
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hl1 ((ε / 3) / Mψ) (div_pos (by positivity) hMψ_pos)
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := (le_max_left 1 N₀).trans hN
  have hint_mul : ∀ {f g : ℝ → ℝ}, Integrable f volume → Measurable g →
      (∀ ξ, g ξ ∈ Icc (0 : ℝ) 1) → Integrable (fun ξ ↦ f ξ * g ξ) volume :=
    fun {f g} hf hg hgb ↦ hf.mono (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hgb ξ).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hgb ξ).2)
  have hi_φ_u := hint_mul hφ (hu_m N hN_pos) (hu_b N hN_pos)
  have hi_ψ_u := hint_mul hψ_int (hu_m N hN_pos) (hu_b N hN_pos)
  have hi_φ_b := hint_mul hφ hbar_m hbar_b
  have hi_ψ_b := hint_mul hψ_int hbar_m hbar_b
  have herr1 : |(∫ ξ, φ ξ * u N ξ) - ∫ ξ, ψ ξ * u N ξ| ≤ ε / 3 := by
    rw [← integral_sub hi_φ_u hi_ψ_u]
    refine (abs_integral_le_integral_abs.trans ?_).trans hφ_ψ
    refine integral_mono (hi_φ_u.sub hi_ψ_u).abs (hφ.sub hψ_int).abs fun ξ ↦ ?_
    dsimp only [Pi.sub_apply]; rw [← sub_mul, abs_mul, abs_of_nonneg (hu_b N hN_pos ξ).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu_b N hN_pos ξ).2
  have herr3 : |(∫ ξ, ψ ξ * barRho ξ) - ∫ ξ, φ ξ * barRho ξ| ≤ ε / 3 := by
    rw [← integral_sub hi_ψ_b hi_φ_b]
    refine (abs_integral_le_integral_abs.trans ?_).trans hφ_ψ
    refine integral_mono (hi_ψ_b.sub hi_φ_b).abs (hφ.sub hψ_int).abs fun ξ ↦ ?_
    dsimp only [Pi.sub_apply]; rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (hbar_b ξ).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hbar_b ξ).2
  have herr2 : |(∫ ξ, ψ ξ * u N ξ) - ∫ ξ, ψ ξ * barRho ξ| < ε / 3 := by
    rw [← integral_sub hi_ψ_u hi_ψ_b]
    have hle : |∫ ξ, (ψ ξ * u N ξ - ψ ξ * barRho ξ)| ≤ Mψ * ∫ ξ, |u N ξ - barRho ξ| := by
      refine abs_integral_le_integral_abs.trans ((integral_mono (hi_ψ_u.sub hi_ψ_b).abs
        (((hu_int N hN_pos).sub hbar_int).abs.const_mul Mψ) fun ξ ↦ ?_).trans_eq
        (integral_const_mul _ _))
      dsimp only [Pi.sub_apply]; rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_right (hψ_bdd ξ) (abs_nonneg _)
    have hd := hN₀ N ((le_max_right 1 N₀).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hd
    exact hle.trans_lt ((mul_lt_mul_of_pos_left hd hMψ_pos).trans_eq
      (mul_div_cancel₀ (ε / 3) hMψ_pos.ne'))
  rw [Real.dist_eq]
  have ht1 := abs_sub_le (∫ ξ, φ ξ * u N ξ) (∫ ξ, ψ ξ * u N ξ) (∫ ξ, φ ξ * barRho ξ)
  have ht2 := abs_sub_le (∫ ξ, ψ ξ * u N ξ) (∫ ξ, ψ ξ * barRho ξ) (∫ ξ, φ ξ * barRho ξ)
  linarith

/-- End-to-end non-vacuity witness for the `(H1)` continuum limit under standard Lean axioms:
there exist a velocity law $v$, a compactly supported $BV$ initial probability density $\bar{\rho}$,
a bounded set $K$, a uniform total-variation bound $C > 0$, a global Follow-the-Leader trajectory
family $x$ discretizing $\bar{\rho}$ via the Di Francesco--Rosini scheme, and a global LWR Kružkov
entropy solution $\rho$ to which $\rho^{E,N}$ converges in $L^1_{\mathrm{loc}}$. -/
theorem micromacro_nonvacuity_witness_h1 :
    ∃ (v : ℝ → ℝ) (barRho : ℝ → ℝ) (x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ)
      (K : Set ℝ) (C : ℝ) (ρ : ℝ → ℝ → ℝ),
      IsVelocityV1 v 1 ∧
      Measurable barRho ∧
      HasCompactSupport barRho ∧
      (∫ ξ, barRho ξ = 1) ∧
      BoundedVariationOn barRho univ ∧
      HasUniformBoundedInitialSupport x K ∧
      (∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) ∧
      TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho ∧
      0 < C ∧
      (∀ N, 0 < N → discreteTotalVariation N (x N) 0 < C) ∧
      IsLWREntropySolution v barRho ρ ∧
      TendstoL1LocSpaceTime (fun N ↦ eulerianDensity N (x N)) ρ := by
  let v : ℝ → ℝ := fun r ↦ 1 - r
  have hv1 : IsVelocityV1 v 1 := isVelocityV1_greenshields
  obtain ⟨barRho, hmeas, hmem_half, hsupp, hmass, hbv⟩ := dfr_modifiedDfr_joint_witness
  have hmem1 : ∀ ξ, barRho ξ ∈ Icc (0 : ℝ) 1 :=
    fun ξ ↦ ⟨(hmem_half ξ).1, (hmem_half ξ).2.trans (by norm_num)⟩
  obtain ⟨_, _, _, hdfr⟩ := dfrInitialPos_props hmeas hmem1 hsupp hmass
  have hex_x : ∀ N : ℕ, ∃ xN : ℝ → Fin (N + 1) → ℝ,
      0 < N → IsFtLSolution v N (dfrInitialPos barRho N) xN := fun N ↦ by
    by_cases hN : 0 < N
    · obtain ⟨xN, hxN⟩ := exists_isFtLSolution hv1 hN (hdfr N hN).2.2.2.1
      exact ⟨xN, fun _ ↦ hxN⟩
    · exact ⟨fun _ _ ↦ 0, fun hp ↦ absurd hp hN⟩
  choose x hx_raw using hex_x
  have hx_init : ∀ N, 0 < N → x N 0 = dfrInitialPos barRho N :=
    fun N hN ↦ funext fun i ↦ (hx_raw N hN).init i
  have hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N) := fun N hN ↦ by
    rw [hx_init N hN]; exact hx_raw N hN
  let S := Measure.support (densityMeasure barRho)
  have hK : HasUniformBoundedInitialSupport x (Icc (sInf S) (sSup S)) := by
    have hub := (hdfr 1 zero_lt_one).2.2.2.2.1
    rw [hasUniformBoundedInitialSupport_iff] at hub ⊢
    refine ⟨hub.1, fun N hN i ↦ ?_⟩
    rw [hx_init N hN]; exact hub.2 N hN i
  have heul0 : ∀ N, 0 < N →
      eulerianDensity N (x N) 0 = eulerianDensity N (fun _ ↦ dfrInitialPos barRho N) 0 :=
    fun N hN ↦ by ext ξ; simp only [eulerianDensity_apply, discreteDensity_apply, hx_init N hN]
  have hl1_dfr := (dfr_eulerianDensity_props hmeas hmem1 hsupp hmass).1
  have hl1_x : Tendsto (fun N ↦ ∫ ξ, |eulerianDensity N (x N) 0 ξ - barRho ξ|) atTop (𝓝 0) :=
    hl1_dfr.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ by simp_rw [heul0 N hN]⟩)
  have hws0 : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho :=
    tendstoWeakStarLInf_of_tendsto_l1 (fun N _ ↦ measurable_eulerianDensity_slice N (x N) 0)
      (fun N hN ↦ eulerianDensity_mem_Icc hN
        ((isInitialVehicleConfig_iff _ _).mpr ((hx N hN).gap_ge le_rfl)))
      hmeas hmem1 (integrable_of_compact_bounds hmeas hmem1 hsupp)
      (fun N _ ↦ integrable_eulerianDensity N (x N) 0) hl1_x
  let C : ℝ := (eVariationOn barRho univ).toReal + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hC_tv : ∀ N, 0 < N → discreteTotalVariation N (x N) 0 < C := fun N hN ↦ by
    have htv_eq : discreteTotalVariation N (x N) 0 =
        discreteTotalVariation N (fun _ ↦ dfrInitialPos barRho N) 0 := by
      simp only [discreteTotalVariation_of_pos hN, discreteDensity_apply, hx_init N hN]
    rw [htv_eq]
    exact (discreteTotalVariation_dfr_le hmeas hmem1 hsupp hmass hbv hN).trans_lt
      (by dsimp only [C]; linarith)
  obtain ⟨ρ, hρ_ent, _, _, _, _, _, _, hρ_l1loc⟩ :=
    tendsto_eulerianDensity_lwr_of_init_tv_bdd hv1 hK hx (memLp_top_of_bounds hmeas hmem1)
      (Eventually.of_forall hmem1) hws0 hC_pos hC_tv
  exact ⟨v, barRho, x, Icc (sInf S) (sSup S), C, ρ, hv1, hmeas, hsupp, hmass, hbv, hK, hx, hws0,
    hC_pos, hC_tv, hρ_ent, hρ_l1loc⟩

/-- End-to-end non-vacuity witness for the `(H2)` continuum limit beyond `(H1)`: evolving the
oscillating modified atomization scheme under the Greenshields velocity $v(\rho) = 1 - \rho$ yields
full-sequence $L^1_{\mathrm{loc}}$ convergence $\tilde{\rho}^{E,N} \to \rho$ to the global LWR
Kružkov entropy solution even though $\mathrm{TV}(\tilde{\rho}^{E,N}(0); \mathbb{R})$ is unbounded
and $\tilde{\rho}^{E,N}(0)$ has no $L^1(\mathbb{R})$-convergent subsequence. -/
theorem micromacro_nonvacuity_witness_h2 :
    ∃ (v : ℝ → ℝ) (barRho : ℝ → ℝ) (x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ)
      (K : Set ℝ) (ρ : ℝ → ℝ → ℝ),
      IsVelocityV1 v 1 ∧
      IsVelocityV2 v ∧
      Measurable barRho ∧
      HasCompactSupport barRho ∧
      (∫ ξ, barRho ξ = 1) ∧
      HasUniformBoundedInitialSupport x K ∧
      (∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N)) ∧
      TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho ∧
      ¬ BddAbove (range fun N ↦ discreteTotalVariation N (x N) 0) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ Tendsto (fun k ↦ ∫ ξ, |eulerianDensity (φ k) (x (φ k)) 0 ξ - barRho ξ|) atTop (𝓝 0)) ∧
      IsLWREntropySolution v barRho ρ ∧
      TendstoL1LocSpaceTime (fun N ↦ eulerianDensity N (x N)) ρ := by
  let v : ℝ → ℝ := fun r ↦ 1 - r
  have hv1 : IsVelocityV1 v 1 := isVelocityV1_greenshields
  have hv2 : IsVelocityV2 v := isVelocityV2_greenshields
  obtain ⟨barRho, hmeas, hmem_half, hsupp, hmass, _⟩ := dfr_modifiedDfr_joint_witness
  have hmem1 : ∀ ξ, barRho ξ ∈ Icc (0 : ℝ) 1 :=
    fun ξ ↦ ⟨(hmem_half ξ).1, (hmem_half ξ).2.trans (by norm_num)⟩
  obtain ⟨hmod_cfg, hmod_ub⟩ := modifiedDfrInitialPos_isInitialVehicleConfig hmeas hmem_half
    hsupp hmass
  obtain ⟨hws_mod, hno_l1_mod, hnot_bdd_mod⟩ := modifiedDfr_props hmeas hmem_half hsupp hmass
  have hex_x : ∀ N : ℕ, ∃ xN : ℝ → Fin (N + 1) → ℝ,
      0 < N → IsFtLSolution v N (modifiedDfrInitialPos barRho N) xN := fun N ↦ by
    by_cases hN : 0 < N
    · obtain ⟨xN, hxN⟩ := exists_isFtLSolution hv1 hN (hmod_cfg N hN).2.2.2
      exact ⟨xN, fun _ ↦ hxN⟩
    · exact ⟨fun _ _ ↦ 0, fun hp ↦ absurd hp hN⟩
  choose x hx_raw using hex_x
  have hx_init : ∀ N, 0 < N → x N 0 = modifiedDfrInitialPos barRho N :=
    fun N hN ↦ funext fun i ↦ (hx_raw N hN).init i
  have hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N) := fun N hN ↦ by
    rw [hx_init N hN]; exact hx_raw N hN
  let S := Measure.support (densityMeasure barRho)
  have hK : HasUniformBoundedInitialSupport x (Icc (sInf S) (sSup S)) := by
    rw [hasUniformBoundedInitialSupport_iff] at hmod_ub ⊢
    refine ⟨hmod_ub.1, fun N hN i ↦ ?_⟩
    rw [hx_init N hN]; exact hmod_ub.2 N hN i
  have heul0 : ∀ N, 0 < N →
      eulerianDensity N (x N) 0 = eulerianDensity N (fun _ ↦ modifiedDfrInitialPos barRho N) 0 :=
    fun N hN ↦ by ext ξ; simp only [eulerianDensity_apply, discreteDensity_apply, hx_init N hN]
  have hws0 : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho := by
    obtain ⟨_, hbar_lp, hws_int⟩ := (tendstoWeakStarLInf_iff _ _).mp hws_mod
    rw [tendstoWeakStarLInf_iff]
    refine ⟨eventually_atTop.mpr ⟨1, fun N hN ↦ memLp_top_of_bounds
      (measurable_eulerianDensity_slice N (x N) 0)
      (eulerianDensity_mem_Icc hN ((isInitialVehicleConfig_iff _ _).mpr
        ((hx N hN).gap_ge le_rfl)))⟩, hbar_lp, fun φ hφ ↦ ?_⟩
    exact (hws_int φ hφ).congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ by simp_rw [heul0 N hN]⟩)
  have hnot_bdd : ¬ BddAbove (range fun N ↦ discreteTotalVariation N (x N) 0) := by
    intro ⟨B, hB⟩
    refine hnot_bdd_mod ⟨max B 0, ?_⟩
    rintro _ ⟨N, rfl⟩
    dsimp only
    by_cases hN : 0 < N
    · have htv_eq : discreteTotalVariation N (fun _ ↦ modifiedDfrInitialPos barRho N) 0 =
          discreteTotalVariation N (x N) 0 := by
        simp only [discreteTotalVariation_of_pos hN, discreteDensity_apply, hx_init N hN]
      rw [htv_eq]; exact (hB ⟨N, rfl⟩).trans (le_max_left B 0)
    · have hN0 : N = 0 := by omega
      subst hN0
      rw [discreteTotalVariation_zero]; exact le_max_right B 0
  have hno_l1 : ∀ φ : ℕ → ℕ, StrictMono φ →
      ¬ Tendsto (fun k ↦ ∫ ξ, |eulerianDensity (φ k) (x (φ k)) 0 ξ - barRho ξ|) atTop (𝓝 0) :=
    fun φ hφ hconv ↦ hno_l1_mod φ hφ <| hconv.congr' <|
      eventually_atTop.mpr ⟨1, fun k hk ↦ by
        have hpos : 0 < φ k := (Nat.zero_le _).trans_lt (hφ (Nat.zero_lt_of_ne_zero (by omega)))
        simp_rw [heul0 (φ k) hpos]⟩
  obtain ⟨ρ, hρ_ent, _, _, _, _, _, _, hρ_l1loc⟩ :=
    tendsto_eulerianDensity_lwr_of_isVelocityV2 hv1 hv2 hK hx (memLp_top_of_bounds hmeas hmem1)
      (Eventually.of_forall hmem1) hws0
  exact ⟨v, barRho, x, Icc (sInf S) (sSup S), ρ, hv1, hv2, hmeas, hsupp, hmass, hK, hx, hws0,
    hnot_bdd, hno_l1, hρ_ent, hρ_l1loc⟩

end Papers.arxiv_2403_11526
