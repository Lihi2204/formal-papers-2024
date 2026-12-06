module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2405_11680.LowerBranch

/-!
# Measure Basins, Physicality, and Uniqueness of $\mu^\pm_{\beta,\sigma}$ (`arXiv:2405.11680v1`)

This module formalizes asymptotic trajectory synchronization onto the invariant graphs
$a^\pm_{\beta,\sigma}$ (`lemma:App_contr`), full-measure fiber lifting from the topological basins
of $\mathcal{A}^\pm_{\beta,\sigma}$ into the measure basins of $\mu^\pm_{\beta,\sigma}$
(`prop:App_phys`), physicality of $\mu^\pm_{\beta,\sigma}$, and uniqueness of invariant probability
measures with $\theta$-marginal $\mathbb{P}$ in $S^\pm$ from Section 3.1 and Appendix A.15
(`sec:App_basinmu`) of Ashwin, Newman, and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `tendsto_fiberIter_sub_upperGraph`, `tendsto_fiberIter_sub_lowerGraph`:
  **Lemma 6 (`lemma:App_contr`)** on asymptotic fiber contraction onto $a^\pm_{\beta,\sigma}$
  for initial conditions in the basin of $\mathcal{A}^\pm_{\beta,\sigma}$.
* `exists_fullMeasure_subset_measureBasin_upperMeasure`,
  `exists_fullMeasure_subset_measureBasin_lowerMeasure`:
  **Proposition 7 (`prop:App_phys`)** producing a $\mathbb{P}$-full-measure set
  $R \subseteq \mathbb{S}^1$ along which every basin trajectory of $\mathcal{A}^\pm_{\beta,\sigma}$
  lies in `measureBasin (skewMap α β σ) (upperMeasure/lowerMeasure α β σ)`.
* `ae_mem_measureBasin_upperMeasure_of_mem_basinOfAttraction`,
  `ae_mem_measureBasin_lowerMeasure_of_mem_basinOfAttraction`,
  `isPhysicalMeasure_upperMeasure`, `isPhysicalMeasure_lowerMeasure`:
  Lebesgue-almost-everywhere basin inclusion and physicality of $\mu^\pm_{\beta,\sigma}$ on $S^\pm$.
* `eq_of_invariant_of_ae_prod_subset_measureBasin`,
  `eq_upperMeasure_of_invariant_supported_Ici`, `eq_upperMeasure_of_invariant_support_subset_Icc`,
  `eq_lowerMeasure_of_invariant_supported_Iic`, `eq_lowerMeasure_of_invariant_support_subset_Icc`:
  uniqueness of invariant probability measures with $\theta$-marginal $\mathbb{P}$.

## Source correspondence

* Section 3.1 (pp. 9–10, bullets 1 and 3 under *"Attractors and physical measures in $S^\pm$"*)
  and Appendix A.15 (`sec:App_basinmu`, pp. 23–24).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Section 1: Fiber synchronization onto $a^\pm_{\beta,\sigma}$ (`lemma:App_contr`) -/

private lemma thetaShift_iterate_val (n : ℕ) (θ : Theta) (k : ℤ) :
    ((thetaShift)^[n] θ).1 k = θ.1 (k + n) := by
  rw [thetaShift_def, bilateralShift_iterate_val]

private lemma upperGraph_thetaShift_iterate {α : ℝ} (hα : 0 < α) (β σ : ℝ)
    (θ : Theta) (n : ℕ) :
    upperGraph α β σ ((thetaShift)^[n] θ) =
      fiberIter α β σ (θ.1 0) n (upperGraph α β σ θ) := by
  have h := congrArg Prod.fst ((semiconj_upperMap hα β σ).iterate_right n θ)
  rwa [upperMap_fst, upperMap_def, skewMap_iterate] at h

private lemma abs_fiberIter_sub_le_auxPhi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) (θ₀ : Circle2Pi) {x y : ℝ}
    (hx : critPt α ≤ x) (hy : critPt α ≤ y) (k : ℕ) :
    |fiberIter α β σ θ₀ (k + 1) x - fiberIter α β σ θ₀ (k + 1) y| ≤
      (auxPhi α)^[k] (auxPhiTop α) := by
  have hbd (z : ℝ) (hz : critPt α ≤ z) :
      extFiberIterPos α β σ θ₀ k (critPt α : EReal) ≤ fiberIter α β σ θ₀ (k + 1) z ∧
        fiberIter α β σ θ₀ (k + 1) z ≤ extFiberIterPos α β σ θ₀ k ⊤ :=
    ⟨by rw [← extFiberIterPos_coe]
        exact extFiberIterPos_monotone (by linarith) β σ θ₀ k (EReal.coe_le_coe_iff.mpr hz),
      fiberIter_le_extFiberIterPos_top (by linarith) β σ θ₀ k z⟩
  have hx' := hbd x hx
  have hy' := hbd y hy
  have htop := extFiberIterPos_top_sub_critPt_le hα hp θ₀ k
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_thetaShift_of_tendsto_nat {θ : Theta} {φ₀ : Circle2Pi}
    (hfix : triplingMap φ₀ = φ₀)
    (hlim : Tendsto (fun n : ℕ ↦ θ.1 n) atTop (𝓝 φ₀)) :
    Tendsto (fun n : ℕ ↦ (thetaShift)^[n] θ) atTop
      (𝓝 (⟨fun _ ↦ φ₀, fun _ ↦ hfix⟩ : Theta)) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro k
  simp only [thetaShift_iterate_val]
  cases k with
  | ofNat m =>
    have h1 : Tendsto (fun n : ℕ ↦ θ.1 ((n + m : ℕ) : ℤ)) atTop (𝓝 φ₀) :=
      (tendsto_add_atTop_iff_nat m).mpr hlim
    exact h1.congr fun n ↦ congrArg θ.1 (by rw [Int.ofNat_eq_natCast]; push_cast; ring)
  | negSucc m =>
    rw [← tendsto_add_atTop_iff_nat (m + 1)]
    exact hlim.congr fun n ↦ congrArg θ.1 (by omega)

private lemma tendsto_compact_of_unique_mapClusterPt {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {u : ℕ → X} {x₀ : X}
    (huniq : ∀ y : X, MapClusterPt y atTop u → y = x₀) :
    Tendsto u atTop (𝓝 x₀) := by
  by_contra hnot
  rw [Filter.tendsto_iff_forall_eventually_mem] at hnot
  push Not at hnot
  obtain ⟨U, hU, hfreq⟩ := hnot
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU
  have hfreqV : ∃ᶠ n in atTop, u n ∈ Vᶜ :=
    hfreq.mono fun n hn hmem ↦ hn (hVU hmem)
  have hne : Filter.NeBot (Filter.map u atTop ⊓ 𝓟 Vᶜ) :=
    Filter.frequently_iff_neBot.mp hfreqV
  obtain ⟨y, hyVc, hy_cl⟩ := hVo.isClosed_compl.isCompact.exists_clusterPt
    (inf_le_right : Filter.map u atTop ⊓ 𝓟 Vᶜ ≤ 𝓟 Vᶜ)
  have hy_map : MapClusterPt y atTop u := hy_cl.mono inf_le_left
  exact hyVc (huniq y hy_map ▸ hxV)

/-- **Lemma 6 (`lemma:App_contr`)**, upper branch: for $(\beta, \sigma) \in S^+$ and
$(x, \boldsymbol{\theta}) \in \mathbb{R} \times \Theta$, if $(x, \theta_0)$ lies in the basin of
attraction of $\mathcal{A}^+_{\beta,\sigma}$, then
$|f_{\beta,\sigma,\theta_0,n}(x) - a^+_{\beta,\sigma}(\tilde{g}^n(\boldsymbol{\theta}))| \to 0$
as $n \to \infty$. -/
theorem tendsto_fiberIter_sub_upperGraph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) {x : ℝ} {θ : Theta}
    (hbas : (x, θ.1 0) ∈ basinOfAttraction (skewMap α β σ) (upperAttr α β σ)) :
    Tendsto (fun n : ℕ ↦
        |fiberIter α β σ (θ.1 0) n x - upperGraph α β σ ((thetaShift)^[n] θ)|)
      atTop (𝓝 0) := by
  by_cases hcase : ∃ N : ℕ, critPt α ≤ fiberIter α β σ (θ.1 0) N x
  · obtain ⟨N, hN⟩ := hcase
    rw [← tendsto_add_atTop_iff_nat (N + 1)]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (tendsto_iterate_auxPhiTop_zero hα)
    have h1 : fiberIter α β σ (θ.1 0) (k + (N + 1)) x =
        fiberIter α β σ (triplingMap^[N] (θ.1 0)) (k + 1) (fiberIter α β σ (θ.1 0) N x) := by
      rw [show k + (N + 1) = N + (k + 1) by omega, fiberIter_add]
    have h2 : upperGraph α β σ ((thetaShift)^[k + (N + 1)] θ) =
        fiberIter α β σ (triplingMap^[N] (θ.1 0)) (k + 1)
          (upperGraph α β σ ((thetaShift)^[N] θ)) := by
      rw [show k + (N + 1) = (k + 1) + N by omega, Function.iterate_add_apply,
        upperGraph_thetaShift_iterate (by linarith : 0 < α) β σ ((thetaShift)^[N] θ) (k + 1),
        thetaShift_iterate_val, ← bilateralExtension_iterate_val θ 0 N]
    rw [h1, h2]
    exact abs_fiberIter_sub_le_auxPhi hα hp _ hN (critPt_le_upperGraph hα hp _) k
  · push Not at hcase
    have hinv := isInvariantSet_upperAttr hα hp
    have hbas_lim := mem_basinOfAttraction_iff.mp hbas
    have hsub_le_inf (n : ℕ) :
        unforcedAttrPlus α (β - σ) - fiberIter α β σ (θ.1 0) n x ≤
          Metric.infDist ((skewMap α β σ)^[n] (x, θ.1 0)) (upperAttr α β σ) := by
      rw [skewMap_iterate]
      refine (Metric.le_infDist hinv.1).mpr fun q hq ↦ ?_
      have hq_ge := (upperAttr_subset_Icc_prod_univ hα hp hq).1.1
      have hle : unforcedAttrPlus α (β - σ) - fiberIter α β σ (θ.1 0) n x ≤
          |fiberIter α β σ (θ.1 0) n x - q.1| :=
        (by linarith : unforcedAttrPlus α (β - σ) - fiberIter α β σ (θ.1 0) n x ≤
          q.1 - fiberIter α β σ (θ.1 0) n x).trans
          ((le_abs_self _).trans_eq (abs_sub_comm _ _))
      exact hle.trans (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _)
    have hcrit_le : critPt α ≤ unforcedAttrPlus α (β - σ) :=
      critPt_le_unforcedAttrPlus hα (β - σ)
    have hdiff_lim : Tendsto (fun n : ℕ ↦
        unforcedAttrPlus α (β - σ) - fiberIter α β σ (θ.1 0) n x) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ by linarith [hcase n]) hsub_le_inf hbas_lim
    have ha_eq : unforcedAttrPlus α (β - σ) = critPt α := by
      refine le_antisymm ?_ hcrit_le
      have hle0 : unforcedAttrPlus α (β - σ) - critPt α ≤ 0 :=
        ge_of_tendsto hdiff_lim (Eventually.of_forall fun n ↦ by linarith [hcase n])
      linarith
    have hx_lim : Tendsto (fun n : ℕ ↦ fiberIter α β σ (θ.1 0) n x) atTop (𝓝 (critPt α)) := by
      rw [ha_eq] at hdiff_lim
      simpa using (tendsto_const_nhds (x := critPt α)).sub hdiff_lim
    have hσ_nn : 0 ≤ σ := (mem_regionSPlus_iff.mp hp).1
    rcases eq_or_lt_of_le hσ_nn with rfl | hσ_pos
    · have hgraph_eq (n : ℕ) : upperGraph α β 0 ((thetaShift)^[n] θ) = critPt α := by
        have hm := upperGraph_mem_Icc hα hp ((thetaShift)^[n] θ)
        rw [sub_zero] at ha_eq
        rw [sub_zero, add_zero, ha_eq] at hm
        exact le_antisymm hm.2 hm.1
      simp_rw [hgraph_eq]
      simpa using (hx_lim.sub (tendsto_const_nhds (x := critPt α))).abs
    · have hinf_crit_lim : Tendsto (fun n : ℕ ↦
          Metric.infDist (critPt α, θ.1 n) (upperAttr α β σ)) atTop (𝓝 0) := by
        have hrhs : Tendsto (fun n : ℕ ↦
            Metric.infDist ((skewMap α β σ)^[n] (x, θ.1 0)) (upperAttr α β σ) +
              |critPt α - fiberIter α β σ (θ.1 0) n x|) atTop (𝓝 0) := by
          simpa using hbas_lim.add ((tendsto_const_nhds (x := critPt α)).sub hx_lim).abs
        refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun n ↦ ?_) hrhs
        have hit : (skewMap α β σ)^[n] (x, θ.1 0) =
            (fiberIter α β σ (θ.1 0) n x, θ.1 n) := by
          rw [skewMap_iterate, bilateralExtension_iterate_val θ 0 n, zero_add]
        rw [hit]
        refine (Metric.infDist_le_infDist_add_dist
          (y := (fiberIter α β σ (θ.1 0) n x, θ.1 n))).trans_eq ?_
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      have hθ_lim : Tendsto (fun n : ℕ ↦ θ.1 n) atTop (𝓝 circlePi) := by
        refine tendsto_compact_of_unique_mapClusterPt fun ψ hψ ↦ ?_
        have hcont : Continuous (fun φ : Circle2Pi ↦
            Metric.infDist (critPt α, φ) (upperAttr α β σ)) :=
          (Metric.continuous_infDist_pt _).comp (continuous_const.prodMk continuous_id)
        have hinf0 : Metric.infDist (critPt α, ψ) (upperAttr α β σ) = 0 := by
          by_contra hne
          obtain ⟨U, V, hUo, hVo, hU_mem, hV_mem, hdisj⟩ := t2_separation hne
          have hpre := hcont.continuousAt.preimage_mem_nhds (hUo.mem_nhds hU_mem)
          have hfreq := mapClusterPt_iff_frequently.mp hψ _ hpre
          have hev := hinf_crit_lim (hVo.mem_nhds hV_mem)
          obtain ⟨n, hnU, hnV⟩ := (hfreq.and_eventually hev).exists
          exact Set.disjoint_left.mp hdisj hnU hnV
        have hmem_attr : (critPt α, ψ) ∈ upperAttr α β σ :=
          (hinv.2.1.isClosed.mem_iff_infDist_zero hinv.1).mpr hinf0
        have hmem_inter : (critPt α, ψ) ∈
            upperAttr α β σ ∩ ({unforcedAttrPlus α (β - σ)} ×ˢ Set.univ) :=
          ⟨hmem_attr, ha_eq.symm, mem_univ ψ⟩
        rw [upperAttr_inter_unforcedAttrPlus_sub hα hp hσ_pos, mem_singleton_iff] at hmem_inter
        exact congrArg Prod.snd hmem_inter
      have hshift_lim : Tendsto (fun n : ℕ ↦ (thetaShift)^[n] θ) atTop (𝓝 constCirclePiTheta) := by
        have hc : (⟨fun _ ↦ circlePi, fun _ ↦ triplingMap_circlePi⟩ : Theta) =
            constCirclePiTheta := by ext k; exact (constCirclePiTheta_apply k).symm
        rw [← hc]
        exact tendsto_thetaShift_of_tendsto_nat triplingMap_circlePi hθ_lim
      have hug_lim : Tendsto (fun n : ℕ ↦ upperGraph α β σ ((thetaShift)^[n] θ)) atTop
          (𝓝 (critPt α)) := by
        rw [← ha_eq, ← upperGraph_constCirclePiTheta hα hp]
        exact (continuous_upperGraph hα hp).continuousAt.tendsto.comp hshift_lim
      simpa using (hx_lim.sub hug_lim).abs

/-- **Lemma 6 (`lemma:App_contr`)**, lower branch: for $(\beta, \sigma) \in S^-$ and
$(x, \boldsymbol{\theta}) \in \mathbb{R} \times \Theta$, if $(x, \theta_0)$ lies in the basin of
attraction of $\mathcal{A}^-_{\beta,\sigma}$, then
$|f_{\beta,\sigma,\theta_0,n}(x) - a^-_{\beta,\sigma}(\tilde{g}^n(\boldsymbol{\theta}))| \to 0$
as $n \to \infty$. -/
theorem tendsto_fiberIter_sub_lowerGraph {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) {x : ℝ} {θ : Theta}
    (hbas : (x, θ.1 0) ∈ basinOfAttraction (skewMap α β σ) (lowerAttr α β σ)) :
    Tendsto (fun n : ℕ ↦
        |fiberIter α β σ (θ.1 0) n x - lowerGraph α β σ ((thetaShift)^[n] θ)|)
      atTop (𝓝 0) := by
  have hp' : (-β, σ) ∈ regionSPlus α := paramReflect_mem_regionSPlus_iff.mpr hp
  rw [lowerAttr_def, basinOfAttraction_conjInvolution] at hbas
  obtain ⟨q, hq_bas, hq_eq⟩ := hbas
  have hq : q = (-x, (thetaAddPi θ).1 0) := by
    have h1 := congrArg conjInvolution hq_eq
    simpa [conjInvolution_apply, thetaAddPi_apply_val] using h1
  rw [hq] at hq_bas
  refine (tendsto_fiberIter_sub_upperGraph hα hp' hq_bas).congr fun n ↦ ?_
  have hit := congrArg Prod.fst (conjInvolution_skewMap_iterate α β σ n x (θ.1 0))
  simp only [skewMap_iterate, conjInvolution_apply] at hit
  have hgr : lowerGraph α β σ ((thetaShift)^[n] θ) =
      -upperGraph α (-β) σ ((thetaShift)^[n] (thetaAddPi θ)) := by
    rw [lowerGraph_def, thetaAddPi_semiconj_thetaShift.iterate_right n θ]
  rw [hit, hgr, thetaAddPi_apply_val, neg_sub_neg, abs_sub_comm]

/-! ### Section 2: Measure basins and physicality of $\mu^\pm_{\beta,\sigma}$ (`prop:App_phys`) -/

private lemma ae_upperMap_mem_measureBasin {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    ∀ᵐ θ : Theta ∂thetaProbMeasure,
      upperMap α β σ θ ∈ measureBasin (skewMap α β σ) (upperMeasure α β σ) := by
  have hK : IsCompact (upperAttr α β σ) := (isInvariantSet_upperAttr hα hp).2.1
  have hmemK : ∀ᵐ θ : Theta ∂thetaProbMeasure, upperMap α β σ θ ∈ upperAttr α β σ :=
    Eventually.of_forall fun θ ↦ mem_upperAttr_iff.mpr ⟨θ, rfl⟩
  have hae := ae_tendsto_occupationMeasure_map_of_ergodic ergodic_thetaShift hK
    (measurable_upperMap α β σ) hmemK
  have hprob_eq : (thetaProbMeasure.map (upperMap α β σ)).toProbabilityMeasure =
      upperMeasure α β σ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure, coe_upperMeasure]
  filter_upwards [hae] with θ hθ
  rw [mem_measureBasin_iff, ← hprob_eq]
  exact hθ.1.congr fun T ↦ congrArg (fun y ↦ occupationProbMeasure y T)
    (funext fun t ↦ (semiconj_upperMap (by linarith) β σ).iterate_right t θ)

/-- **Proposition 7 (`prop:App_phys`)**, upper branch: for $(\beta, \sigma) \in S^+$, there
exists a Borel set $R \subseteq \mathbb{S}^1$ with $\mathbb{P}(R^c) = 0$ such that every initial
condition $(x, \theta_0)$ in the basin of attraction of $\mathcal{A}^+_{\beta,\sigma}$ with
$\theta_0 \in R$ belongs to the measure basin of $\mu^+_{\beta,\sigma}$. -/
theorem exists_fullMeasure_subset_measureBasin_upperMeasure {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    ∃ R : Set Circle2Pi, MeasurableSet R ∧ circleProbMeasure Rᶜ = 0 ∧
      ∀ x : ℝ, ∀ θ₀ ∈ R,
        (x, θ₀) ∈ basinOfAttraction (skewMap α β σ) (upperAttr α β σ) →
        (x, θ₀) ∈ measureBasin (skewMap α β σ) (upperMeasure α β σ) := by
  obtain ⟨R, hR_meas, hR_compl, hR_lift⟩ :=
    exists_fullMeasure_proj_of_ae_theta (ae_upperMap_mem_measureBasin hα hp)
  refine ⟨R, hR_meas, hR_compl, fun x θ₀ hθ₀ hbas ↦ ?_⟩
  obtain ⟨θ, hθ0, hθ_mbas⟩ := hR_lift θ₀ hθ₀
  rw [← hθ0] at hbas ⊢
  have hdist : Tendsto (fun t : ℕ ↦
      dist ((skewMap α β σ)^[t] (upperMap α β σ θ)) ((skewMap α β σ)^[t] (x, θ.1 0)))
      atTop (𝓝 0) := by
    refine (tendsto_fiberIter_sub_upperGraph hα hp hbas).congr fun t ↦ ?_
    have h1 : (skewMap α β σ)^[t] (upperMap α β σ θ) =
        (upperGraph α β σ ((thetaShift)^[t] θ), triplingMap^[t] (θ.1 0)) := by
      rw [← (semiconj_upperMap (by linarith) β σ).iterate_right t θ, upperMap_def,
        thetaShift_iterate_val, bilateralExtension_iterate_val θ 0 t]
    rw [h1, skewMap_iterate, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
      abs_sub_comm]
  rw [mem_measureBasin_iff] at hθ_mbas ⊢
  exact tendsto_occupationProbMeasure_of_tendsto_dist_zero (isCompact_closedRangeBox α β σ)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ skewMap_iterate_mem_closedRangeBox (by linarith) _ _ _ ht⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ skewMap_iterate_mem_closedRangeBox (by linarith) _ _ _ ht⟩)
    hdist hθ_mbas

/-- Conjugacy transport of `measureBasin` under $\iota(x, \theta) = (-x, \theta + \pi)$. -/
theorem measureBasin_conjInvolution (α β σ : ℝ) (μ : ProbabilityMeasure (ℝ × Circle2Pi)) :
    measureBasin (skewMap α β σ) (μ.map conjInvolution) =
      conjInvolution '' measureBasin (skewMap α (-β) σ) μ := by
  have haux : ∀ (β' : ℝ) (ν : ProbabilityMeasure (ℝ × Circle2Pi)) (p : ℝ × Circle2Pi),
      p ∈ measureBasin (skewMap α (-β') σ) ν →
      conjInvolution p ∈ measureBasin (skewMap α β' σ) (ν.map conjInvolution) := by
    intro β' ν p hp
    rw [mem_measureBasin_iff_forall_integral] at hp ⊢
    intro g
    let g' : (ℝ × Circle2Pi) →ᵇ ℝ := g.compContinuous ⟨conjInvolution, conjInvolution.continuous⟩
    have hint : ∫ z, g z ∂((ν.map conjInvolution) : Measure (ℝ × Circle2Pi)) =
        ∫ z, g' z ∂(ν : Measure (ℝ × Circle2Pi)) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map conjInvolution.continuous.measurable.aemeasurable
          g.continuous.aestronglyMeasurable]
      rfl
    rw [hint]
    refine (hp g').congr fun N ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← (conjInvolution_semiconj_skewMap α β' σ).iterate_right n p]
    rfl
  ext q
  simp only [mem_image]
  refine ⟨fun hq ↦ ⟨conjInvolution q, ?_, conjInvolution_conjInvolution q⟩, ?_⟩
  · have hq' : q ∈ measureBasin (skewMap α (- -β) σ) (μ.map conjInvolution) := by
      rwa [neg_neg]
    have h1 := haux (-β) (μ.map conjInvolution) q hq'
    have hmap : (μ.map conjInvolution).map conjInvolution = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map conjInvolution.continuous.measurable conjInvolution.continuous.measurable]
      have hid : (conjInvolution : ℝ × Circle2Pi → ℝ × Circle2Pi) ∘ conjInvolution = id := by
        ext z <;> simp
      rw [hid, Measure.map_id]
    rwa [hmap] at h1
  · rintro ⟨p, hp, rfl⟩
    exact haux β μ p hp

/-- **Proposition 7 (`prop:App_phys`)**, lower branch: for $(\beta, \sigma) \in S^-$, there
exists a Borel set $R \subseteq \mathbb{S}^1$ with $\mathbb{P}(R^c) = 0$ such that every initial
condition $(x, \theta_0)$ in the basin of attraction of $\mathcal{A}^-_{\beta,\sigma}$ with
$\theta_0 \in R$ belongs to the measure basin of $\mu^-_{\beta,\sigma}$. -/
theorem exists_fullMeasure_subset_measureBasin_lowerMeasure {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) :
    ∃ R : Set Circle2Pi, MeasurableSet R ∧ circleProbMeasure Rᶜ = 0 ∧
      ∀ x : ℝ, ∀ θ₀ ∈ R,
        (x, θ₀) ∈ basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) →
        (x, θ₀) ∈ measureBasin (skewMap α β σ) (lowerMeasure α β σ) := by
  obtain ⟨R₀, hR₀_meas, hR₀_compl, hR₀_sub⟩ :=
    exists_fullMeasure_subset_measureBasin_upperMeasure hα (paramReflect_mem_regionSPlus_iff.mpr hp)
  let R : Set Circle2Pi := (fun θ ↦ θ + circlePi) ⁻¹' R₀
  have hR_meas : MeasurableSet R := hR₀_meas.preimage (measurable_add_const circlePi)
  have hR_compl : circleProbMeasure Rᶜ = 0 := by
    change circleProbMeasure ((fun θ ↦ θ + circlePi) ⁻¹' R₀ᶜ) = 0
    rw [measurePreserving_add_circlePi.measure_preimage hR₀_meas.compl.nullMeasurableSet]
    exact hR₀_compl
  refine ⟨R, hR_meas, hR_compl, fun x θ₀ hθ₀ hbas ↦ ?_⟩
  rw [lowerAttr_def, basinOfAttraction_conjInvolution] at hbas
  obtain ⟨q, hq_bas, hq_eq⟩ := hbas
  have hq : q = (-x, θ₀ + circlePi) := by
    simpa [conjInvolution_apply] using congrArg conjInvolution hq_eq
  rw [hq] at hq_bas
  have hmem := hR₀_sub (-x) (θ₀ + circlePi) hθ₀ hq_bas
  rw [lowerMeasure_def, measureBasin_conjInvolution]
  exact ⟨(-x, θ₀ + circlePi), hmem,
    by rw [conjInvolution_apply]; exact Prod.ext (neg_neg x) (by simp [add_assoc])⟩

private lemma prod_sdiff_eq_zero_of_proj_compl_zero {B M : Set (ℝ × Circle2Pi)}
    {R : Set Circle2Pi} (hR_compl : circleProbMeasure Rᶜ = 0)
    (hsub : ∀ x : ℝ, ∀ θ₀ ∈ R, (x, θ₀) ∈ B → (x, θ₀) ∈ M) :
    ((volume : Measure ℝ).prod circleProbMeasure) (B \ M) = 0 ∧
      ((volume : Measure ℝ).prod (volume : Measure Circle2Pi)) (B \ M) = 0 := by
  have hinc : B \ M ⊆ (Set.univ : Set ℝ) ×ˢ Rᶜ := by
    rintro ⟨x, θ₀⟩ ⟨hB, hnotM⟩
    exact ⟨mem_univ x, fun hθR ↦ hnotM (hsub x θ₀ hθR hB)⟩
  have h1 : ((volume : Measure ℝ).prod circleProbMeasure) (B \ M) = 0 :=
    measure_mono_null hinc (by rw [Measure.prod_prod, hR_compl, mul_zero])
  have hR_vol : (volume : Measure Circle2Pi) Rᶜ = 0 := by
    rw [circleProbMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero] at hR_compl
    exact hR_compl.resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
  have h2 : ((volume : Measure ℝ).prod (volume : Measure Circle2Pi)) (B \ M) = 0 :=
    measure_mono_null hinc (by rw [Measure.prod_prod, hR_vol, mul_zero])
  exact ⟨h1, h2⟩

/-- For $(\beta, \sigma) \in S^+$, Lebesgue-almost every point in the basin of attraction of
$\mathcal{A}^+_{\beta,\sigma}$ belongs to the measure basin of $\mu^+_{\beta,\sigma}$
(Section 3.1 bullet 3 / Proposition 7). -/
theorem ae_mem_measureBasin_upperMeasure_of_mem_basinOfAttraction {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    ((volume : Measure ℝ).prod circleProbMeasure)
        (basinOfAttraction (skewMap α β σ) (upperAttr α β σ) \
          measureBasin (skewMap α β σ) (upperMeasure α β σ)) = 0 ∧
      ((volume : Measure ℝ).prod (volume : Measure Circle2Pi))
        (basinOfAttraction (skewMap α β σ) (upperAttr α β σ) \
          measureBasin (skewMap α β σ) (upperMeasure α β σ)) = 0 := by
  obtain ⟨R, _, hR_compl, hsub⟩ := exists_fullMeasure_subset_measureBasin_upperMeasure hα hp
  exact prod_sdiff_eq_zero_of_proj_compl_zero hR_compl hsub

/-- For $(\beta, \sigma) \in S^-$, Lebesgue-almost every point in the basin of attraction of
$\mathcal{A}^-_{\beta,\sigma}$ belongs to the measure basin of $\mu^-_{\beta,\sigma}$
(Section 3.1 bullet 3 / Proposition 7). -/
theorem ae_mem_measureBasin_lowerMeasure_of_mem_basinOfAttraction {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) :
    ((volume : Measure ℝ).prod circleProbMeasure)
        (basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) \
          measureBasin (skewMap α β σ) (lowerMeasure α β σ)) = 0 ∧
      ((volume : Measure ℝ).prod (volume : Measure Circle2Pi))
        (basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) \
          measureBasin (skewMap α β σ) (lowerMeasure α β σ)) = 0 := by
  obtain ⟨R, _, hR_compl, hsub⟩ := exists_fullMeasure_subset_measureBasin_lowerMeasure hα hp
  exact prod_sdiff_eq_zero_of_proj_compl_zero hR_compl hsub

/-- For $(\beta, \sigma) \in S^+$, $\mu^+_{\beta,\sigma}$ is a physical measure for
$G_{\beta,\sigma}$ (Section 3.1 bullet 3 & Appendix A.15). -/
theorem isPhysicalMeasure_upperMeasure {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) :
    IsPhysicalMeasure (skewMap α β σ) (upperMeasure α β σ) := by
  refine ⟨(ergodic_upperMeasure (by linarith) β σ).toMeasurePreserving, ?_⟩
  obtain ⟨R, hR_meas, hR_compl, hsub⟩ := exists_fullMeasure_subset_measureBasin_upperMeasure hα hp
  have hR_one : circleProbMeasure R = 1 := by
    rw [← compl_compl R, measure_compl hR_meas.compl (measure_ne_top _ _), hR_compl, measure_univ,
      tsub_zero]
  have hinc : Set.Icc (critPt α) (critPt α + 1) ×ˢ R ⊆
      measureBasin (skewMap α β σ) (upperMeasure α β σ) := by
    rintro ⟨x, θ₀⟩ ⟨hx, hθ₀⟩
    exact hsub x θ₀ hθ₀
      (Ici_critPt_prod_univ_subset_basinOfAttraction_upperAttr hα hp ⟨hx.1, mem_univ _⟩)
  have hpos : 0 < ((volume : Measure ℝ).prod circleProbMeasure)
      (Set.Icc (critPt α) (critPt α + 1) ×ˢ R) := by
    rw [Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, hR_one,
      mul_one]
    exact zero_lt_one
  exact hpos.trans_le (measure_mono hinc)

/-- For $(\beta, \sigma) \in S^-$, $\mu^-_{\beta,\sigma}$ is a physical measure for
$G_{\beta,\sigma}$ (Section 3.1 bullet 3 & Appendix A.15). -/
theorem isPhysicalMeasure_lowerMeasure {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) :
    IsPhysicalMeasure (skewMap α β σ) (lowerMeasure α β σ) := by
  refine ⟨(ergodic_lowerMeasure (by linarith) β σ).toMeasurePreserving, ?_⟩
  obtain ⟨R, hR_meas, hR_compl, hsub⟩ := exists_fullMeasure_subset_measureBasin_lowerMeasure hα hp
  have hR_one : circleProbMeasure R = 1 := by
    rw [← compl_compl R, measure_compl hR_meas.compl (measure_ne_top _ _), hR_compl, measure_univ,
      tsub_zero]
  have hinc : Set.Icc (-critPt α - 1) (-critPt α) ×ˢ R ⊆
      measureBasin (skewMap α β σ) (lowerMeasure α β σ) := by
    rintro ⟨x, θ₀⟩ ⟨hx, hθ₀⟩
    exact hsub x θ₀ hθ₀
      (Iic_neg_critPt_prod_univ_subset_basinOfAttraction_lowerAttr hα hp ⟨hx.2, mem_univ _⟩)
  have hpos : 0 < ((volume : Measure ℝ).prod circleProbMeasure)
      (Set.Icc (-critPt α - 1) (-critPt α) ×ˢ R) := by
    rw [Measure.prod_prod, Real.volume_Icc, show -critPt α - (-critPt α - 1) = 1 by ring,
      ENNReal.ofReal_one, hR_one, mul_one]
    exact zero_lt_one
  exact hpos.trans_le (measure_mono hinc)

/-! ### Section 3: Uniqueness of invariant measures with $\theta$-marginal $\mathbb{P}$ -/

private lemma ae_mem_measureBasin_of_ergodic {α β σ : ℝ} (hα : 0 < α)
    {ν : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hErg : Ergodic (skewMap α β σ) (ν : Measure (ℝ × Circle2Pi))) :
    ∀ᵐ p : ℝ × Circle2Pi ∂(ν : Measure (ℝ × Circle2Pi)),
      p ∈ measureBasin (skewMap α β σ) ν := by
  have hmemK : ∀ᵐ p : ℝ × Circle2Pi ∂(ν : Measure (ℝ × Circle2Pi)),
      p ∈ closedRangeBox α β σ :=
    ae_iff.mpr (skewMap_invariant_compl_closedRangeBox_eq_zero hα hErg.toMeasurePreserving)
  have hae := ae_tendsto_occupationMeasure_map_of_ergodic hErg (isCompact_closedRangeBox α β σ)
    measurable_id hmemK
  have hprob_eq : ((ν : Measure (ℝ × Circle2Pi)).map id).toProbabilityMeasure = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure, Measure.map_id]
  filter_upwards [hae] with p hp
  rw [mem_measureBasin_iff, ← hprob_eq]
  exact hp.1

private lemma eq_of_invariant_on_set_of_ae_prod_subset_measureBasin {α β σ : ℝ} (hα : 0 < α)
    {A : Set (ℝ × Circle2Pi)} (hA : MeasurableSet A)
    {μ₀ μ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp₀ : MeasurePreserving (skewMap α β σ) (μ₀ : Measure (ℝ × Circle2Pi))
      (μ₀ : Measure (ℝ × Circle2Pi)))
    (hmarg₀ : (μ₀ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure)
    (hfull₀ : (μ₀ : Measure (ℝ × Circle2Pi)) A = 1)
    {R : Set Circle2Pi} (hR_meas : MeasurableSet R) (hR_compl : circleProbMeasure Rᶜ = 0)
    (hsub : A ∩ ((Set.univ : Set ℝ) ×ˢ R) ⊆ measureBasin (skewMap α β σ) μ₀)
    (hmp : MeasurePreserving (skewMap α β σ) (μ : Measure (ℝ × Circle2Pi))
      (μ : Measure (ℝ × Circle2Pi)))
    (hmarg : (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure)
    (hfull : (μ : Measure (ℝ × Circle2Pi)) A = 1) :
    μ = μ₀ := by
  by_contra hne
  have hne_meas : (μ : Measure (ℝ × Circle2Pi)) ≠ (μ₀ : Measure (ℝ × Circle2Pi)) :=
    ProbabilityMeasure.toMeasure_injective.ne hne
  obtain ⟨ν₁, ν₂, hν12, hE₁, hE₂, hm₁, hm₂, hA₁, hA₂⟩ :=
    exists_pair_ergodic_invariant_of_ne hA hmp hmp₀ hmarg hmarg₀ hfull hfull₀ hne_meas
  obtain ⟨ν, hν_ne, hErg, hν_marg, hν_A⟩ :
      ∃ ν : ProbabilityMeasure (ℝ × Circle2Pi),
        ν ≠ μ₀ ∧ Ergodic (skewMap α β σ) (ν : Measure (ℝ × Circle2Pi)) ∧
          (ν : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure ∧
          (ν : Measure (ℝ × Circle2Pi)) A = 1 := by
    by_cases h1 : ν₁ = μ₀
    · exact ⟨ν₂, fun h2 ↦ hν12 (h1.trans h2.symm), hE₂, hm₂, hA₂⟩
    · exact ⟨ν₁, h1, hE₁, hm₁, hA₁⟩
  have hae_A : ∀ᵐ p : ℝ × Circle2Pi ∂(ν : Measure (ℝ × Circle2Pi)), p ∈ A := by
    rw [ae_iff]
    change (ν : Measure (ℝ × Circle2Pi)) Aᶜ = 0
    rw [measure_compl hA (measure_ne_top _ _), hν_A, measure_univ, tsub_self]
  have hae_R : ∀ᵐ p : ℝ × Circle2Pi ∂(ν : Measure (ℝ × Circle2Pi)),
      p ∈ (Set.univ : Set ℝ) ×ˢ R := by
    rw [ae_iff]
    change (ν : Measure (ℝ × Circle2Pi)) ((Set.univ : Set ℝ) ×ˢ R)ᶜ = 0
    have hpre : ((Set.univ : Set ℝ) ×ˢ R)ᶜ = Prod.snd ⁻¹' Rᶜ := by
      ext ⟨_, _⟩; simp
    rw [hpre, ← Measure.map_apply measurable_snd hR_meas.compl, hν_marg, hR_compl]
  obtain ⟨p, ⟨hp_ν, hp_A⟩, hp_R⟩ :=
    (((ae_mem_measureBasin_of_ergodic hα hErg).and hae_A).and hae_R).exists
  have hp_μ₀ := hsub ⟨hp_A, hp_R⟩
  exact hν_ne (tendsto_nhds_unique (mem_measureBasin_iff.mp hp_ν) (mem_measureBasin_iff.mp hp_μ₀))

/-- General full-projection measure uniqueness: if $\mu_0$ is $G_{\beta,\sigma}$-invariant with
$\theta$-marginal $\mathbb{P}$ and $\mathbb{R} \times R \subseteq \mathcal{B}(\mu_0)$ for some
Borel $R \subseteq \mathbb{S}^1$ with $\mathbb{P}(R^c) = 0$, then every $G_{\beta,\sigma}$-invariant
probability measure $\mu$ with $\theta$-marginal $\mathbb{P}$ equals $\mu_0$. -/
theorem eq_of_invariant_of_ae_prod_subset_measureBasin {α β σ : ℝ} (hα : 0 < α)
    {μ₀ μ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp₀ : MeasurePreserving (skewMap α β σ) (μ₀ : Measure (ℝ × Circle2Pi))
      (μ₀ : Measure (ℝ × Circle2Pi)))
    (hmarg₀ : (μ₀ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure)
    {R : Set Circle2Pi} (hR_meas : MeasurableSet R) (hR_compl : circleProbMeasure Rᶜ = 0)
    (hsub : (Set.univ : Set ℝ) ×ˢ R ⊆ measureBasin (skewMap α β σ) μ₀)
    (hmp : MeasurePreserving (skewMap α β σ) (μ : Measure (ℝ × Circle2Pi))
      (μ : Measure (ℝ × Circle2Pi)))
    (hmarg : (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure) :
    μ = μ₀ :=
  eq_of_invariant_on_set_of_ae_prod_subset_measureBasin hα MeasurableSet.univ hmp₀ hmarg₀
    measure_univ hR_meas hR_compl (fun _ hp ↦ hsub hp.2) hmp hmarg measure_univ

/-- For $(\beta, \sigma) \in S^+$, $\mu^+_{\beta,\sigma}$ is the unique $G_{\beta,\sigma}$-invariant
probability measure with $\theta$-marginal $\mathbb{P}$ assigning full measure $1$ to
$[x^*, \infty) \times \mathbb{S}^1$ (Appendix A.15, lines 1037–1040). -/
theorem eq_upperMeasure_of_invariant_supported_Ici {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) {μ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp : MeasurePreserving (skewMap α β σ) (μ : Measure (ℝ × Circle2Pi))
      (μ : Measure (ℝ × Circle2Pi)))
    (hmarg : (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure)
    (hfull : (μ : Measure (ℝ × Circle2Pi)) (Set.Ici (critPt α) ×ˢ Set.univ) = 1) :
    μ = upperMeasure α β σ := by
  obtain ⟨R, hR_meas, hR_compl, hsub⟩ := exists_fullMeasure_subset_measureBasin_upperMeasure hα hp
  have hfull₀ : (upperMeasure α β σ : Measure (ℝ × Circle2Pi))
      (Set.Ici (critPt α) ×ˢ Set.univ) = 1 := by
    rw [coe_upperMeasure, Measure.map_apply (measurable_upperMap α β σ)
      (measurableSet_Ici.prod MeasurableSet.univ),
      show upperMap α β σ ⁻¹' (Set.Ici (critPt α) ×ˢ Set.univ) = Set.univ from
        Set.ext fun θ ↦ by simp [upperMap_def, critPt_le_upperGraph hα hp θ],
      measure_univ]
  exact eq_of_invariant_on_set_of_ae_prod_subset_measureBasin (by linarith)
    (measurableSet_Ici.prod MeasurableSet.univ)
    (ergodic_upperMeasure (by linarith) β σ).toMeasurePreserving (upperMeasure_map_snd α β σ)
    hfull₀ hR_meas hR_compl (fun ⟨x, θ₀⟩ ⟨hx, _, hθ₀⟩ ↦ hsub x θ₀ hθ₀
      (Ici_critPt_prod_univ_subset_basinOfAttraction_upperAttr hα hp hx)) hmp hmarg hfull

/-- For $(\beta, \sigma) \in S^+$, $\mu^+_{\beta,\sigma}$ is the unique $G_{\beta,\sigma}$-invariant
probability measure with $\theta$-marginal $\mathbb{P}$ whose support is contained in
$[a^+_{\beta-\sigma}, a^+_{\beta+\sigma}] \times \mathbb{S}^1$ (Section 3.1, bullet 1). -/
theorem eq_upperMeasure_of_invariant_support_subset_Icc {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSPlus α) {μ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp : MeasurePreserving (skewMap α β σ) (μ : Measure (ℝ × Circle2Pi))
      (μ : Measure (ℝ × Circle2Pi)))
    (hmarg : (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure)
    (hsupp : (μ : Measure (ℝ × Circle2Pi)).support ⊆
      Set.Icc (unforcedAttrPlus α (β - σ)) (unforcedAttrPlus α (β + σ)) ×ˢ Set.univ) :
    μ = upperMeasure α β σ := by
  refine eq_upperMeasure_of_invariant_supported_Ici hα hp hmp hmarg ?_
  have hsub : (μ : Measure (ℝ × Circle2Pi)).support ⊆ Set.Ici (critPt α) ×ˢ Set.univ :=
    hsupp.trans fun p hp' ↦ ⟨(critPt_le_unforcedAttrPlus hα (β - σ)).trans hp'.1.1, mem_univ _⟩
  have hcompl : (μ : Measure (ℝ × Circle2Pi)) (Set.Ici (critPt α) ×ˢ Set.univ)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support
  rw [← compl_compl (Set.Ici (critPt α) ×ˢ Set.univ),
    measure_compl (measurableSet_Ici.prod MeasurableSet.univ).compl (measure_ne_top _ _),
    hcompl, measure_univ, tsub_zero]

/-- For $(\beta, \sigma) \in S^-$, $\mu^-_{\beta,\sigma}$ is the unique $G_{\beta,\sigma}$-invariant
probability measure with $\theta$-marginal $\mathbb{P}$ assigning full measure $1$ to
$(-\infty, -x^*] \times \mathbb{S}^1$ (Appendix A.15, line 1041). -/
theorem eq_lowerMeasure_of_invariant_supported_Iic {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) {μ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp : MeasurePreserving (skewMap α β σ) (μ : Measure (ℝ × Circle2Pi))
      (μ : Measure (ℝ × Circle2Pi)))
    (hmarg : (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure)
    (hfull : (μ : Measure (ℝ × Circle2Pi)) (Set.Iic (-critPt α) ×ˢ Set.univ) = 1) :
    μ = lowerMeasure α β σ := by
  obtain ⟨R, hR_meas, hR_compl, hsub⟩ := exists_fullMeasure_subset_measureBasin_lowerMeasure hα hp
  have hfull₀ : (lowerMeasure α β σ : Measure (ℝ × Circle2Pi))
      (Set.Iic (-critPt α) ×ˢ Set.univ) = 1 := by
    rw [lowerMeasure_eq_map_lowerMap, ProbabilityMeasure.toMeasure_map, coe_thetaProb,
      Measure.map_apply (measurable_lowerMap α β σ) (measurableSet_Iic.prod MeasurableSet.univ),
      show lowerMap α β σ ⁻¹' (Set.Iic (-critPt α) ×ˢ Set.univ) = Set.univ from
        Set.ext fun θ ↦ by simp [lowerMap_def, lowerGraph_le_neg_critPt hα hp θ],
      measure_univ]
  exact eq_of_invariant_on_set_of_ae_prod_subset_measureBasin (by linarith)
    (measurableSet_Iic.prod MeasurableSet.univ)
    (ergodic_lowerMeasure (by linarith) β σ).toMeasurePreserving (lowerMeasure_map_snd α β σ)
    hfull₀ hR_meas hR_compl (fun ⟨x, θ₀⟩ ⟨hx, _, hθ₀⟩ ↦ hsub x θ₀ hθ₀
      (Iic_neg_critPt_prod_univ_subset_basinOfAttraction_lowerAttr hα hp hx)) hmp hmarg hfull

/-- For $(\beta, \sigma) \in S^-$, $\mu^-_{\beta,\sigma}$ is the unique $G_{\beta,\sigma}$-invariant
probability measure with $\theta$-marginal $\mathbb{P}$ whose support is contained in
$[a^-_{\beta-\sigma}, a^-_{\beta+\sigma}] \times \mathbb{S}^1$ (Section 3.1, bullet 1). -/
theorem eq_lowerMeasure_of_invariant_support_subset_Icc {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) {μ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp : MeasurePreserving (skewMap α β σ) (μ : Measure (ℝ × Circle2Pi))
      (μ : Measure (ℝ × Circle2Pi)))
    (hmarg : (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure)
    (hsupp : (μ : Measure (ℝ × Circle2Pi)).support ⊆
      Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrMinus α (β + σ)) ×ˢ Set.univ) :
    μ = lowerMeasure α β σ := by
  refine eq_lowerMeasure_of_invariant_supported_Iic hα hp hmp hmarg ?_
  have hsub : (μ : Measure (ℝ × Circle2Pi)).support ⊆ Set.Iic (-critPt α) ×ˢ Set.univ :=
    hsupp.trans fun p hp' ↦ ⟨hp'.1.2.trans (unforcedAttrMinus_le_neg_critPt hα (β + σ)),
      mem_univ _⟩
  have hcompl : (μ : Measure (ℝ × Circle2Pi)) (Set.Iic (-critPt α) ×ˢ Set.univ)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support
  rw [← compl_compl (Set.Iic (-critPt α) ×ˢ Set.univ),
    measure_compl (measurableSet_Iic.prod MeasurableSet.univ).compl (measure_ne_top _ _),
    hcompl, measure_univ, tsub_zero]

end Papers.arxiv_2405_11680
