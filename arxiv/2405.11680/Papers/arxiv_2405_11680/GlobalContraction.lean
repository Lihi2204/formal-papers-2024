module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2405_11680/README.md. -/

public import Papers.arxiv_2405_11680.LowerBranch

import Mathlib.MeasureTheory.Measure.Regular

/-!
# Global Fiberwise Contraction Regime $\tilde{\mathrm{D}}$ and Uniqueness (`arXiv:2405.11680v1`)

This module formalizes the pullback endpoint graphs $\dot{a}^\pm_{\beta,\sigma}$, the singleton
pullback locus $\Theta_{\beta,\sigma}$, the global contraction parameter set $\tilde{\mathrm{D}}$
and negative-exponent subset $\tilde{\mathrm{D}}_{\lambda < 0}$, the global invariant measure
$\mu_{\beta,\sigma}$ and compact support $\mathcal{A}_{\beta,\sigma}$, **Proposition A.11
(`prop:App_tildeD`)**, and the Section 3.1 finite-width interval criterion from Ashwin, Newman, and
Römer (`arXiv:2405.11680v1`).

## Main declarations

* `dotLowerSeq`, `dotLowerGraph`, `thetaSingletonSet`, `globalGraph`, `globalMap`, `globalMeasure`,
  `globalAttr`, `regionTildeD`, `regionTildeDNeg`: global-contraction pullback objects and parameter
  loci.
* `iInter_Icc_dotLowerSeq_upperSeq`, `subsingleton_iInter_Icc_iff_mem_thetaSingletonSet`,
  `iInter_Icc_eq_singleton_globalGraph_iff`: nested-interval intersection characterizations.
* `mem_regionTildeD_iff_tendstoInMeasure_fiberWidth`,
  `eq_of_invariant_of_tendstoInMeasure_fiberWidth`, `mem_regionTildeD_of_subsingleton_invariant`,
  `mem_regionTildeD_iff_existsUnique_invariant`, `eq_globalMeasure_of_mem_regionTildeD`,
  `mem_regionTildeD_tfae`: **Proposition A.11 (`prop:App_tildeD`)**.
* `mem_regionTildeD_iff_tendstoInMeasure_intervalWidth`: finite-width interval characterization of
  $\tilde{\mathrm{D}}$ (Section 3.1, lines 384–389).

## Source correspondence

* Section 3.1 (pp. 10–11, lines 356–389) and Appendix A.14 (`sec:App_GC`, Proposition A.11
  `prop:App_tildeD`, pp. 25–26, lines 1114–1162).

## Formalization Notes

None (note minor label typo `(i) => (ii)` for `(ii) => (iii)` on line 1148 of `rethinkingnoise.tex`
inside the proof of Proposition A.11).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Section 1: Pullback endpoints $\dot{a}^\pm$, $\Theta_{\beta,\sigma}$, $\tilde{\mathrm{D}}$,
and $\mu_{\beta,\sigma}$ (`sec:App_GC`, lines 1114–1162) -/

/-- Pullback $(k+1)$-step lower sequence
$f_{\beta,\sigma,\theta_{-(k+1)}, k+1}(-\infty)$ on $\Theta$. -/
noncomputable def dotLowerSeq (α β σ : ℝ) (θ : Theta) (k : ℕ) : ℝ :=
  extFiberIterPos α β σ (θ.1 (-((k + 1 : ℕ) : ℤ))) k ⊥

lemma dotLowerSeq_def (α β σ : ℝ) (θ : Theta) (k : ℕ) :
    dotLowerSeq α β σ θ k = extFiberIterPos α β σ (θ.1 (-((k + 1 : ℕ) : ℤ))) k ⊥ := by rfl

private lemma extFiberIterPos_bot_eq_neg_top (α β σ : ℝ) (ψ : Circle2Pi) (k : ℕ) :
    extFiberIterPos α β σ ψ k ⊥ = -extFiberIterPos α (-β) σ (ψ + circlePi) k ⊤ := by
  induction k with
  | zero =>
    rw [extFiberIterPos_zero, extFiberIterPos_zero, extFiberMapθ_bot, extFiberMapθ_top,
      circleCos_add_circlePi]
    ring
  | succ m ih =>
    have htri : triplingMap^[m + 1] (ψ + circlePi) = triplingMap^[m + 1] ψ + circlePi := by
      clear ih
      induction m with
      | zero => simpa using triplingMap_add_circlePi ψ
      | succ j ihj =>
        rw [iterate_succ_apply', ihj, triplingMap_add_circlePi,
          ← iterate_succ_apply' triplingMap (j + 1) ψ]
    have hflip : triplingMap^[m + 1] ψ = (triplingMap^[m + 1] ψ + circlePi) + circlePi := by
      rw [add_assoc, circlePi_add_circlePi, add_zero]
    rw [extFiberIterPos_succ, extFiberIterPos_succ, ih, htri]
    conv_lhs => rw [hflip]
    rw [fiberMap_add_circlePi_neg]

lemma dotLowerSeq_eq_neg_upperSeq (α β σ : ℝ) (θ : Theta) (k : ℕ) :
    dotLowerSeq α β σ θ k = -upperSeq α (-β) σ (thetaAddPi θ) k := by
  rw [dotLowerSeq_def, upperSeq_def, thetaAddPi_apply_val]
  exact extFiberIterPos_bot_eq_neg_top α β σ _ k

lemma monotone_dotLowerSeq {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    Monotone (dotLowerSeq α β σ θ) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [dotLowerSeq_def, dotLowerSeq_def]
  refine extFiberIterPos_bot_le_step hα β σ ?_ k
  rw [θ.2, show (-((k + 2 : ℕ) : ℤ)) + 1 = -((k + 1 : ℕ) : ℤ) by omega]

lemma bddAbove_dotLowerSeq (α β σ : ℝ) (θ : Theta) : BddAbove (Set.range (dotLowerSeq α β σ θ)) :=
  ⟨|α| * (Real.pi / 2) + |β| + |σ|, by
    rintro _ ⟨k, rfl⟩
    rw [dotLowerSeq_def]
    exact (abs_le.mp (abs_extFiberIterPos_le α β σ _ k ⊥)).2⟩

lemma dotLowerSeq_le_upperSeq {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) (k : ℕ) :
    dotLowerSeq α β σ θ k ≤ upperSeq α β σ θ k := by
  rw [dotLowerSeq_def, upperSeq_def]
  exact extFiberIterPos_monotone hα β σ _ k bot_le

/-- Pullback lower endpoint
$\dot{a}^-_{\beta,\sigma}(\boldsymbol{\theta}) =
\sup_{k \ge 0} f_{\beta,\sigma,\theta_{-(k+1)}, k+1}(-\infty)$ on $\Theta$ (Appendix A.14). -/
noncomputable def dotLowerGraph (α β σ : ℝ) (θ : Theta) : ℝ :=
  ⨆ k : ℕ, dotLowerSeq α β σ θ k

lemma dotLowerGraph_def (α β σ : ℝ) (θ : Theta) :
    dotLowerGraph α β σ θ = ⨆ k : ℕ, dotLowerSeq α β σ θ k := by rfl

lemma dotLowerSeq_le_dotLowerGraph (α β σ : ℝ) (θ : Theta) (k : ℕ) :
    dotLowerSeq α β σ θ k ≤ dotLowerGraph α β σ θ := by
  rw [dotLowerGraph_def]
  exact le_ciSup (bddAbove_dotLowerSeq α β σ θ) k

/-- Monotone convergence $f_{\beta,\sigma,\theta_{-(k+1)},k+1}(-\infty) \to
\dot{a}^-_{\beta,\sigma}(\boldsymbol{\theta})$ for $\alpha > 0$. -/
theorem tendsto_dotLowerSeq_dotLowerGraph {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    Tendsto (dotLowerSeq α β σ θ) atTop (𝓝 (dotLowerGraph α β σ θ)) := by
  rw [dotLowerGraph_def]
  exact tendsto_atTop_ciSup (monotone_dotLowerSeq hα β σ θ) (bddAbove_dotLowerSeq α β σ θ)

/-- Ordering $\dot{a}^-_{\beta,\sigma}(\boldsymbol{\theta}) \le
\dot{a}^+_{\beta,\sigma}(\boldsymbol{\theta})$ across all $\Theta$ for $\alpha > 0$. -/
theorem dotLowerGraph_le_upperGraph {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    dotLowerGraph α β σ θ ≤ upperGraph α β σ θ :=
  le_of_tendsto_of_tendsto (tendsto_dotLowerSeq_dotLowerGraph hα β σ θ)
    (tendsto_upperSeq_upperGraph hα β σ θ)
    (Eventually.of_forall (dotLowerSeq_le_upperSeq hα β σ θ))

/-- For $\alpha > 0$, $\dot{a}^-_{\beta,\sigma}$ agrees everywhere on $\Theta$ with the reflected
branch `lowerGraph α β σ`. -/
theorem dotLowerGraph_eq_lowerGraph {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    dotLowerGraph α β σ θ = lowerGraph α β σ θ := by
  rw [lowerGraph_def]
  exact tendsto_nhds_unique (tendsto_dotLowerSeq_dotLowerGraph hα β σ θ)
    (((tendsto_upperSeq_upperGraph hα (-β) σ (thetaAddPi θ)).neg).congr fun k ↦
      (dotLowerSeq_eq_neg_upperSeq α β σ θ k).symm)

@[fun_prop]
lemma measurable_dotLowerGraph (α β σ : ℝ) : Measurable (dotLowerGraph α β σ) := by
  refine measurable_of_Ioi fun r ↦ ?_
  rw [show dotLowerGraph α β σ ⁻¹' Set.Ioi r = ⋃ k : ℕ, {θ : Theta | r < dotLowerSeq α β σ θ k}
    from by
    ext θ; simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq, dotLowerGraph_def]
    exact ⟨fun h ↦ by by_contra hnot; push Not at hnot; exact absurd (ciSup_le hnot) h.not_ge,
      fun ⟨k, hk⟩ ↦ hk.trans_le (le_ciSup (bddAbove_dotLowerSeq α β σ θ) k)⟩]
  refine MeasurableSet.iUnion fun k ↦ ?_
  have heq : {θ : Theta | r < dotLowerSeq α β σ θ k} =
      (fun θ : Theta ↦ extFiberIterPos α β σ (θ.1 (-((k + 1 : ℕ) : ℤ))) k ⊥) ⁻¹' Set.Ioi r := by
    ext θ; simp [dotLowerSeq_def]
  rw [heq]
  exact (isOpen_Ioi.preimage ((continuous_extFiberIterPos_theta_const α ⊥ k).comp
    ((continuous_const (y := (β, σ))).prodMk continuous_id))).measurableSet

/-- **Invariant-graph identity for $\dot{a}^-_{\beta,\sigma}$** (Appendix A.14, line 1146):
$\dot{a}^-_{\beta,\sigma}(\tilde{g}(\boldsymbol{\theta})) =
f_{\beta,\sigma,\theta_0}(\dot{a}^-_{\beta,\sigma}(\boldsymbol{\theta}))$ for all $\alpha > 0$. -/
theorem dotLowerGraph_thetaShift {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    dotLowerGraph α β σ (thetaShift θ) = fiberMap α β σ (θ.1 0) (dotLowerGraph α β σ θ) := by
  rw [dotLowerGraph_eq_lowerGraph hα, dotLowerGraph_eq_lowerGraph hα]
  exact lowerGraph_thetaShift hα β σ θ

/-- Nested-interval intersection identity (Appendix A.14, line 1141):
$\bigcap_{k=0}^\infty [f_{\beta,\sigma,\theta_{-(k+1)},k+1}(-\infty),
f_{\beta,\sigma,\theta_{-(k+1)},k+1}(\infty)] =
[\dot{a}^-_{\beta,\sigma}(\boldsymbol{\theta}), \dot{a}^+_{\beta,\sigma}(\boldsymbol{\theta})]$. -/
theorem iInter_Icc_dotLowerSeq_upperSeq (α β σ : ℝ) (θ : Theta) :
    (⋂ k : ℕ, Set.Icc (dotLowerSeq α β σ θ k) (upperSeq α β σ θ k)) =
      Set.Icc (dotLowerGraph α β σ θ) (upperGraph α β σ θ) := by
  ext x
  simp only [mem_iInter, mem_Icc, forall_and, dotLowerGraph_def, upperGraph_def]
  rw [ciSup_le_iff (bddAbove_dotLowerSeq α β σ θ), le_ciInf_iff (bddBelow_upperSeq α β σ θ)]

/-- The singleton pullback locus
$\Theta_{\beta,\sigma} = \{\boldsymbol{\theta} \in \Theta :
\dot{a}^-_{\beta,\sigma}(\boldsymbol{\theta}) = \dot{a}^+_{\beta,\sigma}(\boldsymbol{\theta})\}$
(Appendix A.14, lines 1117 & 1221). -/
def thetaSingletonSet (α β σ : ℝ) : Set Theta :=
  {θ | dotLowerGraph α β σ θ = upperGraph α β σ θ}

lemma thetaSingletonSet_def (α β σ : ℝ) :
    thetaSingletonSet α β σ = {θ : Theta | dotLowerGraph α β σ θ = upperGraph α β σ θ} := by rfl

@[simp, grind =] lemma mem_thetaSingletonSet_iff {α β σ : ℝ} {θ : Theta} :
    θ ∈ thetaSingletonSet α β σ ↔ dotLowerGraph α β σ θ = upperGraph α β σ θ := by rfl

theorem measurableSet_thetaSingletonSet (α β σ : ℝ) :
    MeasurableSet (thetaSingletonSet α β σ) := by
  rw [thetaSingletonSet_def]
  exact measurableSet_eq_fun (measurable_dotLowerGraph α β σ) (measurable_upperGraph α β σ)

/-- For $\alpha > 0$, the nested pullback intersection is a subsingleton (and hence a singleton,
since it is nonempty) if and only if $\boldsymbol{\theta} \in \Theta_{\beta,\sigma}$. -/
theorem subsingleton_iInter_Icc_iff_mem_thetaSingletonSet {α : ℝ} (hα : 0 < α) (β σ : ℝ)
    (θ : Theta) :
    (⋂ k : ℕ, Set.Icc (dotLowerSeq α β σ θ k) (upperSeq α β σ θ k)).Subsingleton ↔
      θ ∈ thetaSingletonSet α β σ := by
  rw [iInter_Icc_dotLowerSeq_upperSeq, mem_thetaSingletonSet_iff]
  have hle := dotLowerGraph_le_upperGraph hα β σ θ
  refine ⟨fun hsub ↦ hsub ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩, fun heq ↦ ?_⟩
  rw [heq, Set.Icc_self]; exact Set.subsingleton_singleton

/-- The global pullback graph $a_{\beta,\sigma}(\boldsymbol{\theta})$ (defined globally via
`upperGraph` and coinciding with `dotLowerGraph` on $\Theta_{\beta,\sigma}$, line 1118). -/
noncomputable def globalGraph (α β σ : ℝ) (θ : Theta) : ℝ := upperGraph α β σ θ

lemma globalGraph_def (α β σ : ℝ) (θ : Theta) :
    globalGraph α β σ θ = upperGraph α β σ θ := by rfl

lemma globalGraph_eq_of_mem_thetaSingletonSet {α β σ : ℝ} {θ : Theta}
    (hθ : θ ∈ thetaSingletonSet α β σ) :
    globalGraph α β σ θ = dotLowerGraph α β σ θ := by
  rw [globalGraph_def]; exact (mem_thetaSingletonSet_iff.mp hθ).symm

@[fun_prop] lemma measurable_globalGraph (α β σ : ℝ) : Measurable (globalGraph α β σ) := by
  rw [funext (globalGraph_def α β σ)]; exact measurable_upperGraph α β σ

/-- Exact singleton-intersection characterization of $a_{\beta,\sigma}(\boldsymbol{\theta})$
(Appendix A.14, line 1119). -/
theorem iInter_Icc_eq_singleton_globalGraph_iff {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    (⋂ k : ℕ, Set.Icc (dotLowerSeq α β σ θ k) (upperSeq α β σ θ k)) =
        {globalGraph α β σ θ} ↔ θ ∈ thetaSingletonSet α β σ := by
  rw [iInter_Icc_dotLowerSeq_upperSeq, mem_thetaSingletonSet_iff, globalGraph_def]
  have hle := dotLowerGraph_le_upperGraph hα β σ θ
  refine ⟨fun heq ↦ mem_singleton_iff.mp (heq ▸ ⟨le_rfl, hle⟩), fun heq ↦ by rw [heq, Set.Icc_self]⟩

/-- Global contraction parameter set
$\tilde{\mathrm{D}} = \{(\beta, \sigma) \in \mathbb{R} \times [0, \infty) :
\tilde{\mathbb{P}}(\Theta_{\beta,\sigma}) = 1\}$ (Section 3.1 / Appendix A.14, line 1120). -/
noncomputable def regionTildeD (α : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ paramSpace | thetaProbMeasure (thetaSingletonSet α p.1 p.2) = 1}

lemma regionTildeD_def (α : ℝ) : regionTildeD α =
    {p ∈ paramSpace | thetaProbMeasure (thetaSingletonSet α p.1 p.2) = 1} := by rfl

@[simp, grind =] lemma mem_regionTildeD_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionTildeD α ↔ 0 ≤ p.2 ∧ thetaProbMeasure (thetaSingletonSet α p.1 p.2) = 1 := by
  rw [regionTildeD_def, mem_sep_iff, mem_paramSpace_iff]

lemma regionTildeD_subset_paramSpace (α : ℝ) : regionTildeD α ⊆ paramSpace :=
  fun _ hp ↦ mem_paramSpace_iff.mpr (mem_regionTildeD_iff.mp hp).1

lemma compl_thetaSingletonSet_measure_zero {α β σ : ℝ} (hp : (β, σ) ∈ regionTildeD α) :
    thetaProbMeasure (thetaSingletonSet α β σ)ᶜ = 0 := by
  rw [measure_compl (measurableSet_thetaSingletonSet α β σ) (measure_ne_top _ _),
    (mem_regionTildeD_iff.mp hp).2, measure_univ, tsub_self]

/-- The global factor map $\Pi_{\beta,\sigma}(\boldsymbol{\theta}) =
(a_{\beta,\sigma}(\boldsymbol{\theta}), \theta_0)$ (Appendix A.14, line 1120). -/
noncomputable def globalMap (α β σ : ℝ) : Theta → ℝ × Circle2Pi := upperMap α β σ

lemma globalMap_def (α β σ : ℝ) : globalMap α β σ = upperMap α β σ := by rfl

lemma globalMap_apply (α β σ : ℝ) (θ : Theta) :
    globalMap α β σ θ = (globalGraph α β σ θ, θ.1 0) := by
  rw [globalMap_def, upperMap_def, globalGraph_def]

@[simp, grind =] lemma globalMap_fst (α β σ : ℝ) (θ : Theta) :
    (globalMap α β σ θ).1 = globalGraph α β σ θ := by rw [globalMap_apply]

@[simp, grind =] lemma globalMap_snd (α β σ : ℝ) (θ : Theta) :
    (globalMap α β σ θ).2 = θ.1 0 := by rw [globalMap_apply]

@[fun_prop] lemma measurable_globalMap (α β σ : ℝ) : Measurable (globalMap α β σ) := by
  rw [globalMap_def]; exact measurable_upperMap α β σ

lemma semiconj_globalMap {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    Semiconj (globalMap α β σ) thetaShift (skewMap α β σ) := by
  rw [globalMap_def]; exact semiconj_upperMap hα β σ

/-- The global invariant probability measure
$\mu_{\beta,\sigma} = (\Pi_{\beta,\sigma})_* \tilde{\mathbb{P}}$ (Section 3.1 / line 1120). -/
noncomputable def globalMeasure (α β σ : ℝ) : ProbabilityMeasure (ℝ × Circle2Pi) :=
  thetaProb.map (globalMap α β σ)

lemma globalMeasure_def (α β σ : ℝ) :
    globalMeasure α β σ = thetaProb.map (globalMap α β σ) := by rfl

lemma globalMeasure_eq_upperMeasure (α β σ : ℝ) :
    globalMeasure α β σ = upperMeasure α β σ := by
  rw [globalMeasure_def, globalMap_def, upperMeasure_def]

@[simp, grind =] lemma coe_globalMeasure (α β σ : ℝ) :
    (globalMeasure α β σ : Measure (ℝ × Circle2Pi)) = thetaProbMeasure.map (globalMap α β σ) := by
  rw [globalMeasure_eq_upperMeasure, coe_upperMeasure, globalMap_def]

/-- The $\theta$-marginal of $\mu_{\beta,\sigma}$ is normalized Lebesgue measure $\mathbb{P}$. -/
theorem globalMeasure_map_snd (α β σ : ℝ) :
    (globalMeasure α β σ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure := by
  rw [globalMeasure_eq_upperMeasure]; exact upperMeasure_map_snd α β σ

/-- Ergodicity of $\mu_{\beta,\sigma}$ under $G_{\beta,\sigma}$ for $\alpha > 0$. -/
theorem ergodic_globalMeasure {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    Ergodic (skewMap α β σ) (globalMeasure α β σ : Measure (ℝ × Circle2Pi)) := by
  rw [globalMeasure_eq_upperMeasure]; exact ergodic_upperMeasure hα β σ

/-- Invariance of $\mu_{\beta,\sigma}$ under $G_{\beta,\sigma}$ for $\alpha > 0$. -/
theorem measurePreserving_globalMeasure {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    MeasurePreserving (skewMap α β σ)
      (globalMeasure α β σ : Measure (ℝ × Circle2Pi))
      (globalMeasure α β σ : Measure (ℝ × Circle2Pi)) :=
  (ergodic_globalMeasure hα β σ).toMeasurePreserving

/-- For $(\beta, \sigma) \in \tilde{\mathrm{D}}$ ($\alpha > 0$), `globalMeasure` also agrees with
`lowerMeasure`. -/
theorem globalMeasure_eq_lowerMeasure_of_mem_regionTildeD {α β σ : ℝ} (hα : 0 < α)
    (hp : (β, σ) ∈ regionTildeD α) :
    globalMeasure α β σ = lowerMeasure α β σ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_globalMeasure, lowerMeasure_eq_map_lowerMap, ProbabilityMeasure.toMeasure_map,
    coe_thetaProb]
  refine Measure.map_congr ?_
  filter_upwards [ae_iff.mpr (compl_thetaSingletonSet_measure_zero hp)] with θ hθ
  rw [globalMap_apply, lowerMap_def, globalGraph_eq_of_mem_thetaSingletonSet hθ,
    dotLowerGraph_eq_lowerGraph hα]

/-- Topological support $\mathcal{A}_{\beta,\sigma} = \mathrm{supp}(\mu_{\beta,\sigma})$
(Section 3.1, line 363). -/
noncomputable def globalAttr (α β σ : ℝ) : Set (ℝ × Circle2Pi) :=
  (globalMeasure α β σ : Measure (ℝ × Circle2Pi)).support

lemma globalAttr_def (α β σ : ℝ) :
    globalAttr α β σ = (globalMeasure α β σ : Measure (ℝ × Circle2Pi)).support := by rfl

lemma isCompact_globalAttr {α : ℝ} (hα : 0 < α) (β σ : ℝ) : IsCompact (globalAttr α β σ) := by
  rw [globalAttr_def]
  exact isCompact_support_of_measurePreserving hα (measurePreserving_globalMeasure hα β σ)

/-- On $S^+$, $\mathcal{A}_{\beta,\sigma} = \mathcal{A}^+_{\beta,\sigma}$. -/
theorem globalAttr_eq_upperAttr {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSPlus α) :
    globalAttr α β σ = upperAttr α β σ := by
  rw [globalAttr_def, globalMeasure_eq_upperMeasure]; exact support_upperMeasure_eq_upperAttr hα hp

/-- On $S^- \cap \tilde{\mathrm{D}}$, $\mathcal{A}_{\beta,\sigma} =
\mathcal{A}^-_{\beta,\sigma}$. -/
theorem globalAttr_eq_lowerAttr {α β σ : ℝ} (hα : 1 < α) (hpS : (β, σ) ∈ regionSMinus α)
    (hpD : (β, σ) ∈ regionTildeD α) :
    globalAttr α β σ = lowerAttr α β σ := by
  rw [globalAttr_def, globalMeasure_eq_lowerMeasure_of_mem_regionTildeD (by linarith) hpD]
  exact support_lowerMeasure_eq_lowerAttr hα hpS

/-- Negative-exponent global contraction subset
$\tilde{\mathrm{D}}_{\lambda < 0} = \{(\beta, \sigma) \in \tilde{\mathrm{D}} :
\lambda_{\beta,\sigma}(\mu_{\beta,\sigma}) < 0\}$ (Section 3.1, line 363 / Appendix A.14,
line 1161). -/
noncomputable def regionTildeDNeg (α : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ regionTildeD α | fiberLE α (globalMeasure α p.1 p.2) < 0}

lemma regionTildeDNeg_def (α : ℝ) : regionTildeDNeg α =
    {p ∈ regionTildeD α | fiberLE α (globalMeasure α p.1 p.2) < 0} := by rfl

@[simp, grind =] lemma mem_regionTildeDNeg_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ regionTildeDNeg α ↔
      p ∈ regionTildeD α ∧ fiberLE α (globalMeasure α p.1 p.2) < 0 := by
  rw [regionTildeDNeg_def, mem_sep_iff]

lemma regionTildeDNeg_subset_regionTildeD (α : ℝ) : regionTildeDNeg α ⊆ regionTildeD α :=
  fun _ hp ↦ (mem_regionTildeDNeg_iff.mp hp).1

/-! ### Section 2: Proposition A.11 (`prop:App_tildeD`) and finite-width interval criterion -/

lemma abs_dotLowerGraph_le {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    |dotLowerGraph α β σ θ| ≤ |α| * (Real.pi / 2) + |β| + |σ| :=
  abs_le.mpr <| isClosed_Icc.mem_of_tendsto (tendsto_dotLowerSeq_dotLowerGraph hα β σ θ)
    (Eventually.of_forall fun k ↦ by
      rw [dotLowerSeq_def]; exact abs_le.mp (abs_extFiberIterPos_le α β σ _ k ⊥))

lemma abs_upperGraph_le {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    |upperGraph α β σ θ| ≤ |α| * (Real.pi / 2) + |β| + |σ| :=
  abs_le.mpr <| isClosed_Icc.mem_of_tendsto (tendsto_upperSeq_upperGraph hα β σ θ)
    (Eventually.of_forall fun k ↦ by
      rw [upperSeq_def]; exact abs_le.mp (abs_extFiberIterPos_le α β σ _ k ⊤))

/-- Inner-regularity Borel full-measure $\theta$-projection for any `skewMap`-invariant probability
measure with $\theta$-marginal $\mathbb{P}$. -/
lemma exists_fullMeasure_snd_of_ae_invariant {α : ℝ} (hα : 0 < α) {β σ : ℝ}
    {ν : Measure (ℝ × Circle2Pi)} [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving (skewMap α β σ) ν ν)
    (hmarg : ν.map Prod.snd = circleProbMeasure)
    {P : ℝ × Circle2Pi → Prop} (hP : ∀ᵐ p : ℝ × Circle2Pi ∂ν, P p) :
    ∃ E : Set Circle2Pi, MeasurableSet E ∧ circleProbMeasure Eᶜ = 0 ∧
      ∀ θ ∈ E, ∃ x : ℝ, P (x, θ) := by
  obtain ⟨N, hNP, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let K : Set (ℝ × Circle2Pi) := closedRangeBox α β σ
  have hK_cpt : IsCompact K := isCompact_closedRangeBox α β σ
  have hK_compl : ν Kᶜ = 0 := skewMap_invariant_compl_closedRangeBox_eq_zero hα hmp
  let S : Set (ℝ × Circle2Pi) := Nᶜ ∩ K
  have hS_meas : MeasurableSet S := hN_meas.compl.inter hK_cpt.isClosed.measurableSet
  have hS_compl : ν Sᶜ = 0 := by
    rw [Set.compl_inter, compl_compl]; exact measure_union_null hN_zero hK_compl
  have hS_one : ν S = 1 := by
    rw [← compl_compl S, measure_compl hS_meas.compl (measure_ne_top _ _), hS_compl,
      measure_univ, tsub_zero]
  have hreg := Measure.WeaklyRegular.innerRegular_measurable (μ := ν)
  have hex (k : ℕ) : ∃ F : Set (ℝ × Circle2Pi), F ⊆ S ∧ IsClosed F ∧
      (1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 2)⁻¹ < ν F := by
    refine hreg ⟨hS_meas, measure_ne_top _ _⟩ ((1 : ℝ≥0∞) - ((k : ℝ≥0∞) + 2)⁻¹) ?_
    rw [hS_one]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, by norm_num⟩))
  choose F hFS hF_cl hF_gt using hex
  let E : Set Circle2Pi := ⋃ k : ℕ, Prod.snd '' F k
  have hE_meas : MeasurableSet E := MeasurableSet.iUnion fun k ↦
    ((hK_cpt.of_isClosed_subset (hF_cl k) ((hFS k).trans inter_subset_right)).image
      continuous_snd).isClosed.measurableSet
  have hE_one : circleProbMeasure E = 1 := by
    refine le_antisymm prob_le_one (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.mpr hε).ne'
    have hle1 : ν (F k) ≤ circleProbMeasure E := by
      rw [← hmarg, Measure.map_apply measurable_snd hE_meas]
      exact measure_mono fun p hp ↦ mem_iUnion.mpr ⟨k, p, hp, rfl⟩
    have hinv_le : ((k : ℝ≥0∞) + 2)⁻¹ ≤ (ε : ℝ≥0∞) :=
      (ENNReal.inv_le_inv.mpr (le_add_of_le_of_nonneg le_rfl zero_le_two)).trans hk.le
    calc (1 : ℝ≥0∞) ≤ ν (F k) + ((k : ℝ≥0∞) + 2)⁻¹ := tsub_le_iff_right.mp (hF_gt k).le
      _ ≤ circleProbMeasure E + (ε : ℝ≥0∞) := add_le_add hle1 hinv_le
  refine ⟨E, hE_meas, ?_, fun θ hθ ↦ ?_⟩
  · rw [measure_compl hE_meas (measure_ne_top _ _), hE_one, measure_univ, tsub_self]
  · obtain ⟨k, ⟨x, φ⟩, hpF, rfl⟩ := mem_iUnion.mp hθ
    exact ⟨x, not_not.mp fun hnP ↦ (hFS k hpF).1 (hNP hnP)⟩

private lemma ae_mem_measureBasin_of_ergodic {α : ℝ} (hα : 0 < α) {β σ : ℝ}
    {ν : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hErg : Ergodic (skewMap α β σ) (ν : Measure (ℝ × Circle2Pi))) :
    ∀ᵐ p : ℝ × Circle2Pi ∂(ν : Measure (ℝ × Circle2Pi)),
      p ∈ measureBasin (skewMap α β σ) ν := by
  have hK : ∀ᵐ p : ℝ × Circle2Pi ∂(ν : Measure (ℝ × Circle2Pi)), p ∈ closedRangeBox α β σ :=
    ae_iff.mpr (skewMap_invariant_compl_closedRangeBox_eq_zero hα hErg.toMeasurePreserving)
  have hid : ((ν : Measure (ℝ × Circle2Pi)).map id).toProbabilityMeasure = ν :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  filter_upwards [ae_tendsto_occupationMeasure_map_of_ergodic hErg
    (isCompact_closedRangeBox α β σ) measurable_id hK] with p hp
  rw [mem_measureBasin_iff, ← hid]; exact hp.1

lemma frequently_lt_of_liminf_eq_zero {u : ℕ → ℝ} {M : ℝ}
    (hu_bd : ∀ N : ℕ, u N ≤ M) (hlim : Filter.liminf u atTop = 0) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ N : ℕ in atTop, u N < η := by
  by_contra hnot; rw [Filter.not_frequently] at hnot
  have hnot' : ∀ᶠ N : ℕ in atTop, η ≤ u N := hnot.mono fun _ h ↦ not_lt.mp h
  linarith [le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le atTop hu_bd) hnot']

/-- **Proposition A.11 (`prop:App_tildeD`), `(i) ↔ (ii)`**: $(\beta, \sigma) \in \tilde{\mathrm{D}}$
if and only if $X_{\beta,\sigma,n}$ converges in probability to $0$ over
$(\mathbb{S}^1, \mathbb{P})$. -/
theorem mem_regionTildeD_iff_tendstoInMeasure_fiberWidth {α β σ : ℝ} (hα : 0 < α)
    (hp : (β, σ) ∈ paramSpace) :
    (β, σ) ∈ regionTildeD α ↔
      TendstoInMeasure circleProbMeasure (fiberWidth α β σ) atTop 0 := by
  let tildeW (k : ℕ) (θ : Theta) : ℝ := upperSeq α β σ θ k - dotLowerSeq α β σ θ k
  let tildeLim (θ : Theta) : ℝ := upperGraph α β σ θ - dotLowerGraph α β σ θ
  have htildeW_eq (k : ℕ) (θ : Theta) :
      tildeW k θ = fiberWidth α β σ k (bilateralProj triplingMap (-((k + 1 : ℕ) : ℤ)) θ) := by
    dsimp only [tildeW]; rw [fiberWidth_def, upperSeq_def, dotLowerSeq_def]; rfl
  have htildeW_meas (k : ℕ) : Measurable (tildeW k) := by
    rw [show tildeW k = fiberWidth α β σ k ∘ bilateralProj triplingMap (-((k + 1 : ℕ) : ℤ)) from
      funext (htildeW_eq k)]
    exact (continuous_fiberWidth α β σ k).measurable.comp (continuous_thetaProj _).measurable
  have hiff_inMeas : TendstoInMeasure circleProbMeasure (fiberWidth α β σ) atTop 0 ↔
      TendstoInMeasure thetaProbMeasure tildeW atTop 0 := by
    rw [tendstoInMeasure_iff_norm, tendstoInMeasure_iff_norm]
    refine forall₂_congr fun ε _ ↦ Filter.tendsto_congr fun k ↦ ?_
    have hms : MeasurableSet
        {θ₀ : Circle2Pi | ε ≤ ‖fiberWidth α β σ k θ₀ - (0 : Circle2Pi → ℝ) θ₀‖} :=
      measurableSet_le measurable_const
        ((continuous_fiberWidth α β σ k).measurable.sub measurable_const).norm
    rw [show {θ : Theta | ε ≤ ‖tildeW k θ - (0 : Theta → ℝ) θ‖} =
        bilateralProj triplingMap (-((k + 1 : ℕ) : ℤ)) ⁻¹'
          {θ₀ : Circle2Pi | ε ≤ ‖fiberWidth α β σ k θ₀ - (0 : Circle2Pi → ℝ) θ₀‖} from
        Set.ext fun _ ↦ by simp [htildeW_eq],
      (measurePreserving_thetaProj (-((k + 1 : ℕ) : ℤ))).measure_preimage hms.nullMeasurableSet]
  have htend_lim : TendstoInMeasure thetaProbMeasure tildeW atTop tildeLim :=
    tendstoInMeasure_of_tendsto_ae (fun k ↦ (htildeW_meas k).aestronglyMeasurable)
      (Eventually.of_forall fun θ ↦ (tendsto_upperSeq_upperGraph hα β σ θ).sub
        (tendsto_dotLowerSeq_dotLowerGraph hα β σ θ))
  rw [hiff_inMeas, mem_regionTildeD_iff]
  refine ⟨fun ⟨_, h1⟩ ↦ ?_, fun h0 ↦ ⟨mem_paramSpace_iff.mp hp, ?_⟩⟩
  · have hcompl : thetaProbMeasure (thetaSingletonSet α β σ)ᶜ = 0 := by
      rw [measure_compl (measurableSet_thetaSingletonSet α β σ) (measure_ne_top _ _), h1,
        measure_univ, tsub_self]
    refine tendstoInMeasure_of_tendsto_ae (fun k ↦ (htildeW_meas k).aestronglyMeasurable) ?_
    filter_upwards [mem_ae_iff.mpr hcompl] with θ hθ
    rw [mem_thetaSingletonSet_iff] at hθ
    simpa [tildeLim, sub_eq_zero, hθ.symm] using
      (tendsto_upperSeq_upperGraph hα β σ θ).sub (tendsto_dotLowerSeq_dotLowerGraph hα β σ θ)
  · have hae : tildeLim =ᵐ[thetaProbMeasure] 0 := tendstoInMeasure_ae_unique htend_lim h0
    have hcompl : thetaProbMeasure (thetaSingletonSet α β σ)ᶜ = 0 := by
      refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hae)
      exact fun h0 ↦ hθ (mem_thetaSingletonSet_iff.mpr (sub_eq_zero.mp h0).symm)
    rw [← compl_compl (thetaSingletonSet α β σ),
      measure_compl (measurableSet_thetaSingletonSet α β σ).compl (measure_ne_top _ _), hcompl,
      measure_univ, tsub_zero]

/-- **Proposition A.11 (`prop:App_tildeD`), `(ii) ⇒ (iii)`**: if $X_{\beta,\sigma,n} \to 0$ in
probability over $(\mathbb{S}^1, \mathbb{P})$, then any two $G_{\beta,\sigma}$-invariant probability
measures with $\theta$-marginal $\mathbb{P}$ coincide. -/
theorem eq_of_invariant_of_tendstoInMeasure_fiberWidth {α β σ : ℝ} (hα : 0 < α)
    (hconv : TendstoInMeasure circleProbMeasure (fiberWidth α β σ) atTop 0)
    {μ₁ μ₂ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp₁ : MeasurePreserving (skewMap α β σ)
      (μ₁ : Measure (ℝ × Circle2Pi)) (μ₁ : Measure (ℝ × Circle2Pi)))
    (hmp₂ : MeasurePreserving (skewMap α β σ)
      (μ₂ : Measure (ℝ × Circle2Pi)) (μ₂ : Measure (ℝ × Circle2Pi)))
    (hmarg₁ : (μ₁ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure)
    (hmarg₂ : (μ₂ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure) :
    μ₁ = μ₂ := by
  by_contra hne
  obtain ⟨ν₁, ν₂, hν_ne, hErg₁, hErg₂, hνm₁, hνm₂, _, _⟩ :=
    exists_pair_ergodic_invariant_of_ne MeasurableSet.univ hmp₁ hmp₂ hmarg₁ hmarg₂
      measure_univ measure_univ (fun h ↦ hne (ProbabilityMeasure.toMeasure_injective h))
  have hex_f : ∃ f : (ℝ × Circle2Pi) →ᵇ ℝ,
      ∫ z, f z ∂(ν₁ : Measure (ℝ × Circle2Pi)) ≠ ∫ z, f z ∂(ν₂ : Measure (ℝ × Circle2Pi)) := by
    by_contra hall; push Not at hall; exact hν_ne (ProbabilityMeasure.eq_of_forall_integral_eq hall)
  obtain ⟨f, hf_ne⟩ := hex_f
  let Δ : ℝ := |∫ z, f z ∂(ν₁ : Measure (ℝ × Circle2Pi)) -
    ∫ z, f z ∂(ν₂ : Measure (ℝ × Circle2Pi))|
  have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hf_ne)
  let K : Set (ℝ × Circle2Pi) := closedRangeBox α β σ
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedRangeBox α β σ).uniformContinuousOn_of_continuous f.continuous.continuousOn)
    (Δ / 4) (by positivity)
  let L : ℝ := (2 * ‖f‖ + 1) / δ
  have hL : 0 < L := div_pos (by positivity) hδ
  have hlipK : ∀ p ∈ K, ∀ q ∈ K, |f p - f q| ≤ Δ / 4 + L * dist p q := fun p hp q hq ↦ by
    rcases lt_or_ge (dist p q) δ with hlt | hge
    · linarith [show |f p - f q| < Δ / 4 by simpa [Real.dist_eq] using hucδ p hp q hq hlt,
        mul_nonneg hL.le (dist_nonneg (x := p) (y := q))]
    · have hp_bd := f.norm_coe_le_norm p; have hq_bd := f.norm_coe_le_norm q
      rw [Real.norm_eq_abs] at hp_bd hq_bd
      have h2 : 2 * ‖f‖ + 1 ≤ L * dist p q := by
        dsimp [L]; rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hge (by positivity)
      linarith [abs_sub (f p) (f q)]
  obtain ⟨E₁, _, hE₁_0, hE₁⟩ := exists_fullMeasure_snd_of_ae_invariant hα
    hErg₁.toMeasurePreserving hνm₁ (ae_mem_measureBasin_of_ergodic hα hErg₁)
  obtain ⟨E₂, _, hE₂_0, hE₂⟩ := exists_fullMeasure_snd_of_ae_invariant hα
    hErg₂.toMeasurePreserving hνm₂ (ae_mem_measureBasin_of_ergodic hα hErg₂)
  have hae_liminf := ae_liminf_cesaro_eq_zero_of_tendstoInMeasure
    (fun n ↦ (continuous_fiberWidth α β σ n).measurable) (fiberWidth_nonneg hα β σ)
    (fiberWidth_le_alpha_pi hα β σ) hconv
  have hae_all : ∀ᵐ θ : Circle2Pi ∂circleProbMeasure,
      θ ∈ E₁ ∧ θ ∈ E₂ ∧ Filter.liminf (fun N : ℕ ↦
        (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), fiberWidth α β σ k θ) atTop = 0 := by
    filter_upwards [mem_ae_iff.mpr hE₁_0, mem_ae_iff.mpr hE₂_0, hae_liminf] with θ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨θ, hθ₁, hθ₂, hθ_liminf⟩ := hae_all.exists
  obtain ⟨x₁, hx₁⟩ := hE₁ θ hθ₁; obtain ⟨x₂, hx₂⟩ := hE₂ θ hθ₂
  let avg (x : ℝ) (N : ℕ) : ℝ :=
    (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), f ((skewMap α β σ)^[k + 1] (x, θ))
  let wAvg (N : ℕ) : ℝ := (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), fiberWidth α β σ k θ
  have ht₁ := (mem_measureBasin_iff_forall_integral.mp (mem_measureBasin_iff_map.mp hx₁)) f
  have ht₂ := (mem_measureBasin_iff_forall_integral.mp (mem_measureBasin_iff_map.mp hx₂)) f
  have ht_diff : Tendsto (fun N : ℕ ↦ |avg x₁ N - avg x₂ N|) atTop (𝓝 Δ) :=
    (ht₁.sub ht₂).abs.congr fun N ↦ by dsimp [avg]
  have hev_gt : ∀ᶠ N : ℕ in atTop, 3 * Δ / 4 < |avg x₁ N - avg x₂ N| :=
    (tendsto_order.mp ht_diff).1 (3 * Δ / 4) (by linarith)
  have hw_bd (N : ℕ) : wAvg N ≤ α * Real.pi := by
    have hpos : (0 : ℝ) < N + 1 := by positivity
    calc wAvg N ≤ (N + 1 : ℝ)⁻¹ * ∑ _k ∈ Finset.range (N + 1), (α * Real.pi) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ fiberWidth_le_alpha_pi hα β σ k θ)
            (inv_nonneg.mpr hpos.le)
      _ = α * Real.pi := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  obtain ⟨N, hwN, havgN⟩ := ((frequently_lt_of_liminf_eq_zero hw_bd hθ_liminf
    (by positivity : 0 < Δ / (4 * L))).and_eventually hev_gt).exists
  have hstep_le (k : ℕ) : |f ((skewMap α β σ)^[k + 1] (x₁, θ)) -
      f ((skewMap α β σ)^[k + 1] (x₂, θ))| ≤ Δ / 4 + L * fiberWidth α β σ k θ := by
    have hK₁ := skewMap_iterate_mem_closedRangeBox hα β σ (x₁, θ) (Nat.le_add_left 1 k)
    have hK₂ := skewMap_iterate_mem_closedRangeBox hα β σ (x₂, θ) (Nat.le_add_left 1 k)
    refine (hlipK _ hK₁ _ hK₂).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hL.le) _)
    rw [skewMap_iterate, skewMap_iterate, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
      Real.dist_eq, fiberWidth_def, abs_sub_le_iff]
    exact ⟨by linarith [fiberIter_le_extFiberIterPos_top hα β σ θ k x₁,
        extFiberIterPos_bot_le_fiberIter hα β σ θ k x₂],
      by linarith [fiberIter_le_extFiberIterPos_top hα β σ θ k x₂,
        extFiberIterPos_bot_le_fiberIter hα β σ θ k x₁]⟩
  have havg_le : |avg x₁ N - avg x₂ N| ≤ Δ / 4 + L * wAvg N := by
    have hpos : (0 : ℝ) < N + 1 := by positivity
    dsimp [avg, wAvg]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc (N + 1 : ℝ)⁻¹ * |∑ k ∈ Finset.range (N + 1),
            (f ((skewMap α β σ)^[k + 1] (x₁, θ)) - f ((skewMap α β σ)^[k + 1] (x₂, θ)))|
        ≤ (N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), (Δ / 4 + L * fiberWidth α β σ k θ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ hstep_le k)) (inv_nonneg.mpr hpos.le)
      _ = Δ / 4 + L * ((N + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), fiberWidth α β σ k θ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]; push_cast; field_simp [hpos.ne']
  have hLmul : L * wAvg N < Δ / 4 :=
    (mul_lt_mul_of_pos_left hwN hL).trans_eq (by field_simp [hL.ne'])
  linarith

/-- **Proposition A.11 (`prop:App_tildeD`), `(iii) ⇒ (i)`**: if there is at most one
$G_{\beta,\sigma}$-invariant probability measure with $\theta$-marginal $\mathbb{P}$, then
$(\beta, \sigma) \in \tilde{\mathrm{D}}$. -/
theorem mem_regionTildeD_of_subsingleton_invariant {α β σ : ℝ} (hα : 0 < α)
    (hp : (β, σ) ∈ paramSpace)
    (huniq : ∀ μ₁ μ₂ : ProbabilityMeasure (ℝ × Circle2Pi),
      MeasurePreserving (skewMap α β σ)
        (μ₁ : Measure (ℝ × Circle2Pi)) (μ₁ : Measure (ℝ × Circle2Pi)) →
      MeasurePreserving (skewMap α β σ)
        (μ₂ : Measure (ℝ × Circle2Pi)) (μ₂ : Measure (ℝ × Circle2Pi)) →
      (μ₁ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure →
      (μ₂ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure → μ₁ = μ₂) :
    (β, σ) ∈ regionTildeD α := by
  have heq : lowerMeasure α β σ = upperMeasure α β σ :=
    huniq (lowerMeasure α β σ) (upperMeasure α β σ)
      (ergodic_lowerMeasure hα β σ).toMeasurePreserving
      (ergodic_upperMeasure hα β σ).toMeasurePreserving
      (lowerMeasure_map_snd α β σ) (upperMeasure_map_snd α β σ)
  let R : ℝ := |α| * (Real.pi / 2) + |β| + |σ|
  have hR : 0 ≤ R := by positivity
  have hbd (x : ℝ) : -R ≤ max (-R) (min R x) ∧ max (-R) (min R x) ≤ R :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let clampR : (ℝ × Circle2Pi) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ max (-R) (min R p.1), continuous_const.max (continuous_const.min continuous_fst)⟩
    (2 * R) fun p q ↦ by
      simp only [Real.dist_eq, ContinuousMap.coe_mk, abs_sub_le_iff]
      exact ⟨by linarith [(hbd p.1).2, (hbd q.1).1], by linarith [(hbd p.1).1, (hbd q.1).2]⟩
  have hint_eq : ∫ z, clampR z ∂(lowerMeasure α β σ : Measure (ℝ × Circle2Pi)) =
      ∫ z, clampR z ∂(upperMeasure α β σ : Measure (ℝ × Circle2Pi)) := by rw [heq]
  rw [lowerMeasure_eq_map_lowerMap, ProbabilityMeasure.toMeasure_map, coe_thetaProb,
    coe_upperMeasure,
    integral_map (measurable_lowerMap α β σ).aemeasurable clampR.continuous.aestronglyMeasurable,
    integral_map (measurable_upperMap α β σ).aemeasurable clampR.continuous.aestronglyMeasurable]
    at hint_eq
  have hclamp_low (θ : Theta) : clampR (lowerMap α β σ θ) = dotLowerGraph α β σ θ := by
    have hb := abs_le.mp (abs_dotLowerGraph_le hα β σ θ)
    rw [lowerMap_def, ← dotLowerGraph_eq_lowerGraph hα]
    exact (congrArg (max (-R)) (min_eq_right hb.2)).trans (max_eq_right hb.1)
  have hclamp_up (θ : Theta) : clampR (upperMap α β σ θ) = upperGraph α β σ θ := by
    have hb := abs_le.mp (abs_upperGraph_le hα β σ θ)
    rw [upperMap_def]; exact (congrArg (max (-R)) (min_eq_right hb.2)).trans (max_eq_right hb.1)
  simp_rw [hclamp_low, hclamp_up] at hint_eq
  have hint_low : Integrable (dotLowerGraph α β σ) thetaProbMeasure :=
    Integrable.of_bound (measurable_dotLowerGraph α β σ).aestronglyMeasurable R
      (Eventually.of_forall fun θ ↦ (Real.norm_eq_abs _).trans_le (abs_dotLowerGraph_le hα β σ θ))
  have hint_up : Integrable (upperGraph α β σ) thetaProbMeasure :=
    Integrable.of_bound (measurable_upperGraph α β σ).aestronglyMeasurable R
      (Eventually.of_forall fun θ ↦ (Real.norm_eq_abs _).trans_le (abs_upperGraph_le hα β σ θ))
  have hint_sub : ∫ θ, (upperGraph α β σ θ - dotLowerGraph α β σ θ) ∂thetaProbMeasure = 0 := by
    rw [integral_sub hint_up hint_low, hint_eq, sub_self]
  have hae_zero : (fun θ ↦ upperGraph α β σ θ - dotLowerGraph α β σ θ) =ᵐ[thetaProbMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun θ ↦ sub_nonneg.mpr (dotLowerGraph_le_upperGraph hα β σ θ))
      (hint_up.sub hint_low)).mp hint_sub
  have hcompl : thetaProbMeasure (thetaSingletonSet α β σ)ᶜ = 0 := by
    refine measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hae_zero)
    exact fun h0 ↦ hθ (mem_thetaSingletonSet_iff.mpr (sub_eq_zero.mp h0).symm)
  refine mem_regionTildeD_iff.mpr ⟨mem_paramSpace_iff.mp hp, ?_⟩
  rw [← compl_compl (thetaSingletonSet α β σ),
    measure_compl (measurableSet_thetaSingletonSet α β σ).compl (measure_ne_top _ _), hcompl,
    measure_univ, tsub_zero]

/-- **Proposition A.11 (`prop:App_tildeD`)**: $(\beta, \sigma) \in \tilde{\mathrm{D}}$ iff there
exists a unique $G_{\beta,\sigma}$-invariant probability measure with $\theta$-marginal
$\mathbb{P}$. -/
theorem mem_regionTildeD_iff_existsUnique_invariant {α β σ : ℝ} (hα : 0 < α)
    (hp : (β, σ) ∈ paramSpace) :
    (β, σ) ∈ regionTildeD α ↔
      ∃! μ : ProbabilityMeasure (ℝ × Circle2Pi),
        MeasurePreserving (skewMap α β σ)
          (μ : Measure (ℝ × Circle2Pi)) (μ : Measure (ℝ × Circle2Pi)) ∧
          (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure := by
  refine ⟨fun hD ↦ ⟨globalMeasure α β σ, ⟨measurePreserving_globalMeasure hα β σ,
      globalMeasure_map_snd α β σ⟩, fun μ ⟨hmp, hmarg⟩ ↦
      eq_of_invariant_of_tendstoInMeasure_fiberWidth hα
        ((mem_regionTildeD_iff_tendstoInMeasure_fiberWidth hα hp).mp hD)
        hmp (measurePreserving_globalMeasure hα β σ) hmarg (globalMeasure_map_snd α β σ)⟩,
    fun ⟨_, _, huniq⟩ ↦ mem_regionTildeD_of_subsingleton_invariant hα hp
      fun μ₁ μ₂ hmp₁ hmp₂ hm₁ hm₂ ↦ (huniq μ₁ ⟨hmp₁, hm₁⟩).trans (huniq μ₂ ⟨hmp₂, hm₂⟩).symm⟩

/-- **Proposition A.11 (`prop:App_tildeD`), uniqueness conclusion**: when
$(\beta, \sigma) \in \tilde{\mathrm{D}}$, `globalMeasure α β σ` is the unique
$G_{\beta,\sigma}$-invariant probability measure with $\theta$-marginal $\mathbb{P}$. -/
theorem eq_globalMeasure_of_mem_regionTildeD {α β σ : ℝ} (hα : 0 < α)
    (hp : (β, σ) ∈ regionTildeD α) {μ : ProbabilityMeasure (ℝ × Circle2Pi)}
    (hmp : MeasurePreserving (skewMap α β σ)
      (μ : Measure (ℝ × Circle2Pi)) (μ : Measure (ℝ × Circle2Pi)))
    (hmarg : (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure) :
    μ = globalMeasure α β σ :=
  eq_of_invariant_of_tendstoInMeasure_fiberWidth hα
    ((mem_regionTildeD_iff_tendstoInMeasure_fiberWidth hα
      (regionTildeD_subset_paramSpace α hp)).mp hp)
    hmp (measurePreserving_globalMeasure hα β σ) hmarg (globalMeasure_map_snd α β σ)

/-- **Proposition A.11 (`prop:App_tildeD`), full 3-way equivalence (`List.TFAE`)**. -/
theorem mem_regionTildeD_tfae {α β σ : ℝ} (hα : 0 < α) (hp : (β, σ) ∈ paramSpace) :
    List.TFAE [
      (β, σ) ∈ regionTildeD α,
      TendstoInMeasure circleProbMeasure (fiberWidth α β σ) atTop 0,
      ∃! μ : ProbabilityMeasure (ℝ × Circle2Pi),
        MeasurePreserving (skewMap α β σ)
          (μ : Measure (ℝ × Circle2Pi)) (μ : Measure (ℝ × Circle2Pi)) ∧
          (μ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure] := by
  tfae_have 1 ↔ 2 := mem_regionTildeD_iff_tendstoInMeasure_fiberWidth hα hp
  tfae_have 1 ↔ 3 := mem_regionTildeD_iff_existsUnique_invariant hα hp
  tfae_finish

private lemma fiberIter_triplingMap_le_extFiberIterPos_bot {α β σ : ℝ} (hα : 0 < α)
    {θ : Circle2Pi} {x₀Minus : ℝ} (hbot : x₀Minus ≤ extFiberMapθ α β σ θ ⊥) :
    ∀ n : ℕ, fiberIter α β σ (triplingMap θ) n x₀Minus ≤ extFiberIterPos α β σ θ n ⊥
  | 0 => by simpa using hbot
  | k + 1 => by
    rw [fiberIter_succ, extFiberIterPos_succ, iterate_succ_apply]
    exact monotone_fiberMap hα β σ _ (fiberIter_triplingMap_le_extFiberIterPos_bot hα hbot k)

private lemma extFiberIterPos_top_le_fiberIter_triplingMap {α β σ : ℝ} (hα : 0 < α)
    {θ : Circle2Pi} {x₀Plus : ℝ} (htop : extFiberMapθ α β σ θ ⊤ ≤ x₀Plus) :
    ∀ n : ℕ, extFiberIterPos α β σ θ n ⊤ ≤ fiberIter α β σ (triplingMap θ) n x₀Plus
  | 0 => by simpa using htop
  | k + 1 => by
    rw [extFiberIterPos_succ, fiberIter_succ, iterate_succ_apply]
    exact monotone_fiberMap hα β σ _ (extFiberIterPos_top_le_fiberIter_triplingMap hα htop k)

/-- **Finite-width interval characterization of $\tilde{\mathrm{D}}$** (Section 3.1,
`rethinkingnoise.tex:384–389`): for any finite interval $[x_0^-, x_0^+] \supseteq
\mathrm{I}_{\beta,\sigma}$, $(\beta, \sigma) \in \tilde{\mathrm{D}}$ if and only if the width
$f_{\beta,\sigma,\theta,n}(x_0^+) - f_{\beta,\sigma,\theta,n}(x_0^-)$ of the $n$-th image of
$[x_0^-, x_0^+] \times \{\theta\}$ converges in probability to $0$ as $n \to \infty$. -/
theorem mem_regionTildeD_iff_tendstoInMeasure_intervalWidth {α β σ : ℝ} (hα : 0 < α)
    (hp : (β, σ) ∈ paramSpace) {x₀Minus x₀Plus : ℝ}
    (hI : fiberRange α β σ ⊆ Set.Icc x₀Minus x₀Plus) :
    (β, σ) ∈ regionTildeD α ↔
      TendstoInMeasure circleProbMeasure
        (fun n θ ↦ fiberIter α β σ θ n x₀Plus - fiberIter α β σ θ n x₀Minus) atTop 0 := by
  rw [mem_regionTildeD_iff_tendstoInMeasure_fiberWidth hα hp]
  have hσ : 0 ≤ σ := mem_paramSpace_iff.mp hp
  have hlen : 0 < α * (Real.pi / 2) + σ := add_pos_of_pos_of_nonneg (by positivity) hσ
  have hcl : Set.Icc (β - α * (Real.pi / 2) - σ) (β + α * (Real.pi / 2) + σ) ⊆
      Set.Icc x₀Minus x₀Plus := by
    have hne : (β - α * (Real.pi / 2) - σ) < (β + α * (Real.pi / 2) + σ) := by linarith
    rw [← closure_Ioo hne.ne, ← fiberRange_def]; exact isClosed_Icc.closure_subset_iff.mpr hI
  have hx_le : x₀Minus ≤ x₀Plus :=
    (hcl ⟨le_rfl, by linarith⟩).1.trans (hcl ⟨le_rfl, by linarith⟩).2
  let iw (n : ℕ) (θ : Circle2Pi) : ℝ := fiberIter α β σ θ n x₀Plus - fiberIter α β σ θ n x₀Minus
  have hiw_nn (n : ℕ) (θ : Circle2Pi) : 0 ≤ iw n θ :=
    sub_nonneg.mpr (monotone_fiberIter hα β σ θ n hx_le)
  have hiw_succ_le (n : ℕ) (θ : Circle2Pi) : iw (n + 1) θ ≤ fiberWidth α β σ n θ := by
    rw [fiberWidth_def]; linarith [fiberIter_le_extFiberIterPos_top hα β σ θ n x₀Plus,
      extFiberIterPos_bot_le_fiberIter hα β σ θ n x₀Minus]
  have hfw_le_iw (n : ℕ) (θ : Circle2Pi) : fiberWidth α β σ n θ ≤ iw n (triplingMap θ) := by
    have hbot : x₀Minus ≤ extFiberMapθ α β σ θ ⊥ :=
      (hcl ⟨le_rfl, by linarith⟩).1.trans (by
        rw [extFiberMapθ_bot]; linarith [mul_le_mul_of_nonneg_left (circleCos_ge_neg_one θ) hσ])
    have htop : extFiberMapθ α β σ θ ⊤ ≤ x₀Plus :=
      le_trans (by
        rw [extFiberMapθ_top]; linarith [mul_le_mul_of_nonneg_left (circleCos_le_one θ) hσ])
        (hcl ⟨by linarith, le_rfl⟩).2
    rw [fiberWidth_def]; linarith [fiberIter_triplingMap_le_extFiberIterPos_bot hα hbot n,
      extFiberIterPos_top_le_fiberIter_triplingMap hα htop n]
  change TendstoInMeasure circleProbMeasure (fiberWidth α β σ) atTop 0 ↔
    TendstoInMeasure circleProbMeasure iw atTop 0
  rw [tendstoInMeasure_iff_norm, tendstoInMeasure_iff_norm]
  constructor
  · intro hfw ε hε; rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfw ε hε)
      (fun _ ↦ zero_le) fun n ↦ measure_mono fun θ hθ ↦ ?_
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hθ ⊢
    rw [abs_of_nonneg (hiw_nn (n + 1) θ)] at hθ
    rw [abs_of_nonneg (fiberWidth_nonneg hα β σ n θ)]; exact hθ.trans (hiw_succ_le n θ)
  · intro hiw ε hε
    have hiw_meas (n : ℕ) : MeasurableSet
        {θ : Circle2Pi | ε ≤ ‖iw n θ - (0 : Circle2Pi → ℝ) θ‖} := by
      have hc : Continuous (iw n) :=
        ((continuous_fiberIter α β σ n).comp (continuous_const.prodMk continuous_id)).sub
          ((continuous_fiberIter α β σ n).comp (continuous_const.prodMk continuous_id))
      exact measurableSet_le measurable_const (hc.measurable.sub measurable_const).norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hiw ε hε)
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← measurePreserving_triplingMap.measure_preimage (hiw_meas n).nullMeasurableSet]
    refine measure_mono fun θ hθ ↦ ?_
    simp only [mem_preimage, mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hθ ⊢
    rw [abs_of_nonneg (fiberWidth_nonneg hα β σ n θ)] at hθ
    rw [abs_of_nonneg (hiw_nn n (triplingMap θ))]; exact hθ.trans (hfw_le_iw n θ)

end Papers.arxiv_2405_11680
