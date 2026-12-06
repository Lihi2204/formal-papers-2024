module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2405_11680.UpperBranchDynamics

/-!
# Lower Attracting Invariant Graph and Reflection Transfer (`arXiv:2405.11680v1`)

This module formalizes the lower attracting invariant graph $a^-_{\beta,\sigma}$, factor map
$\Pi^-_{\beta,\sigma}$, ergodic probability measure $\mu^-_{\beta,\sigma}$, and compact invariant
set $\mathcal{A}^-_{\beta,\sigma}$ on $S^-$ via the reflection conjugacy
$\iota(x, \theta) = (-x, \theta + \pi)$ from Section 3.1 and Appendix A.9 (`sec:App_mu-`) of
Ashwin, Newman, and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `thetaAddPi`, `measurePreserving_thetaAddPi`: half-period shift on $\Theta$.
* `lowerGraph`, `lowerMap`, `lowerMeasure`, `lowerAttr`: lower-branch objects on $S^-$.
* `continuousOn_lowerGraph`, `continuousOn_lowerMap`, `continuousOn_lowerMeasure`,
  `lowerAttrCompacts`, `continuous_lowerAttrCompacts`: joint, weak, and Hausdorff continuity.
* `ergodic_lowerMeasure`, `isInvariantSet_lowerAttr`, `support_lowerMeasure_eq_lowerAttr`:
  ergodicity, invariance, and topological support.
* `lowerGraph_mem_Icc`, `lowerAttr_inter_unforcedAttrMinus_sub`,
  `lowerAttr_inter_unforcedAttrMinus_add`, `fiberLE_lowerMeasure_neg`, `isLocalAttractor_lowerAttr`:
  bounds, endpoint intersections, fiber Lyapunov exponent, and local attractivity on $S^-$.
* `not_isUniformlyAttracted_Ici_critPt_upperAttr_two_zero`: concrete $\alpha = 2, \beta = 0,
  \sigma = 0$ witness refuting finite real-sequence uniform attraction at $n = 0$ on
  $[x^*, \infty) \times \mathbb{S}^1$.

## Source correspondence

* Section 3.1 (p. 9) and Appendix A.9 (`sec:App_mu-`, p. 21).

## Formalization Notes

* In Section 3.1 (`rethinkingnoise.tex:288`), the bullet point writes
  $S^+ \setminus \{(\mp\beta^*, 0)\}$ rather than $S^\pm \setminus \{(\mp\beta^*, 0)\}$; the
  lower-branch statement holds throughout $S^- \setminus \{(\beta^*, 0)\}$
  (`fiberLE_lowerMeasure_neg`), as established in Appendix A.9.
* See `not_isUniformlyAttracted_Ici_critPt_upperAttr_two_zero` and
  `README.md#formalization-notes` for Lemma 2 at $n = 0$.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Topology
open scoped Papers.arxiv_2405_11680

namespace Papers.arxiv_2405_11680

/-! ### Lower branch transfer via `conjInvolution` (`sec:App_mu-`) -/

/-- Phase shift $\boldsymbol{\theta} \mapsto (\theta_k + \pi)_{k \in \mathbb{Z}}$ on $\Theta$. -/
noncomputable def thetaAddPi (θ : Theta) : Theta :=
  ⟨fun k ↦ θ.1 k + circlePi, fun k ↦ by rw [triplingMap_add_circlePi, θ.2 k]⟩

lemma thetaAddPi_def (θ : Theta) : thetaAddPi θ =
    ⟨fun k ↦ θ.1 k + circlePi, fun k ↦ by rw [triplingMap_add_circlePi, θ.2 k]⟩ := by rfl

@[simp, grind =] lemma thetaAddPi_apply_val (θ : Theta) (k : ℤ) :
    (thetaAddPi θ).1 k = θ.1 k + circlePi := by rfl

@[simp] lemma thetaAddPi_thetaAddPi (θ : Theta) : thetaAddPi (thetaAddPi θ) = θ := by
  ext k; simp [add_assoc]

@[fun_prop] lemma continuous_thetaAddPi : Continuous thetaAddPi :=
  Continuous.subtype_mk (continuous_pi fun k ↦ (continuous_thetaProj k).add continuous_const) _

@[fun_prop] lemma measurable_thetaAddPi : Measurable thetaAddPi := continuous_thetaAddPi.measurable

lemma thetaAddPi_semiconj_thetaShift : Semiconj thetaAddPi thetaShift thetaShift := fun θ ↦ by
  ext k; simp [thetaAddPi_apply_val, thetaShift_apply_val]

/-- `thetaAddPi` preserves the natural extension measure $\tilde{\mathbb{P}}$. -/
theorem measurePreserving_thetaAddPi :
    MeasurePreserving thetaAddPi thetaProbMeasure thetaProbMeasure := by
  refine ⟨measurable_thetaAddPi,
    bilateralExtensionMeasure_unique measurePreserving_triplingMap fun k _ ↦ ?_⟩
  rw [Measure.map_map (measurable_bilateralProj triplingMap k) measurable_thetaAddPi,
    show bilateralProj triplingMap k ∘ thetaAddPi = (· + circlePi) ∘ bilateralProj triplingMap k
      from rfl, ← Measure.map_map (measurable_add_const circlePi)
      (measurable_bilateralProj triplingMap k), (measurePreserving_thetaProj k).map_eq,
    measurePreserving_add_circlePi.map_eq]

/-- Lower invariant graph
$a^-_{\beta,\sigma}(\boldsymbol{\theta}) = -a^+_{-\beta,\sigma}(\boldsymbol{\theta} + \pi)$
on $S^-$ (Appendix A.9). -/
noncomputable def lowerGraph (α β σ : ℝ) (θ : Theta) : ℝ := -upperGraph α (-β) σ (thetaAddPi θ)

lemma lowerGraph_def (α β σ : ℝ) (θ : Theta) :
    lowerGraph α β σ θ = -upperGraph α (-β) σ (thetaAddPi θ) := by rfl

@[fun_prop] lemma measurable_lowerGraph (α β σ : ℝ) : Measurable (lowerGraph α β σ) :=
  ((measurable_upperGraph α (-β) σ).comp measurable_thetaAddPi).neg

/-- Lower graph map $\Pi^-_{\beta,\sigma}(\boldsymbol{\theta}) =
(a^-_{\beta,\sigma}(\boldsymbol{\theta}), \theta_0)$. -/
@[expose]
noncomputable def lowerMap (α β σ : ℝ) (θ : Theta) : ℝ × Circle2Pi := (lowerGraph α β σ θ, θ.1 0)

lemma lowerMap_def (α β σ : ℝ) (θ : Theta) : lowerMap α β σ θ = (lowerGraph α β σ θ, θ.1 0) :=
  by rfl

@[simp, grind =] lemma lowerMap_fst (α β σ : ℝ) (θ : Theta) :
    (lowerMap α β σ θ).1 = lowerGraph α β σ θ := by rfl

@[simp, grind =] lemma lowerMap_snd (α β σ : ℝ) (θ : Theta) : (lowerMap α β σ θ).2 = θ.1 0 := by rfl

@[fun_prop] lemma measurable_lowerMap (α β σ : ℝ) : Measurable (lowerMap α β σ) :=
  (measurable_lowerGraph α β σ).prodMk (continuous_thetaProj 0).measurable

/-- The invariant probability measure $\mu^-_{\beta,\sigma} = \iota_* \mu^+_{-\beta,\sigma}$
on $\mathbb{R} \times \mathbb{S}^1$ (Appendix A.9). -/
noncomputable def lowerMeasure (α β σ : ℝ) : ProbabilityMeasure (ℝ × Circle2Pi) :=
  (upperMeasure α (-β) σ).map conjInvolution

lemma lowerMeasure_def (α β σ : ℝ) :
    lowerMeasure α β σ = (upperMeasure α (-β) σ).map conjInvolution := by rfl

@[simp, grind =] lemma coe_lowerMeasure (α β σ : ℝ) :
    (lowerMeasure α β σ : Measure (ℝ × Circle2Pi)) =
      (upperMeasure α (-β) σ : Measure (ℝ × Circle2Pi)).map conjInvolution := by
  rw [lowerMeasure_def, ProbabilityMeasure.toMeasure_map]

/-- The compact invariant lower-branch attractor
$\mathcal{A}^-_{\beta,\sigma} = \iota(\mathcal{A}^+_{-\beta,\sigma}) \subseteq
\mathbb{R} \times \mathbb{S}^1$. -/
@[expose]
noncomputable def lowerAttr (α β σ : ℝ) : Set (ℝ × Circle2Pi) :=
  conjInvolution '' upperAttr α (-β) σ

lemma lowerAttr_def (α β σ : ℝ) : lowerAttr α β σ = conjInvolution '' upperAttr α (-β) σ := by rfl

@[simp, grind =] lemma mem_lowerAttr_iff {α β σ : ℝ} {p : ℝ × Circle2Pi} :
    p ∈ lowerAttr α β σ ↔ conjInvolution p ∈ upperAttr α (-β) σ := by
  rw [lowerAttr_def]
  exact ⟨by rintro ⟨q, hq, rfl⟩; simpa using hq, fun hq ↦ ⟨conjInvolution p, hq, by simp⟩⟩

lemma conjInvolution_upperMap_thetaAddPi (α β σ : ℝ) (θ : Theta) :
    conjInvolution (upperMap α (-β) σ (thetaAddPi θ)) = lowerMap α β σ θ := by
  rw [upperMap_def, conjInvolution_apply, lowerMap_def, lowerGraph_def]
  simp [add_assoc]

lemma lowerAttr_eq_range_lowerMap (α β σ : ℝ) :
    lowerAttr α β σ = lowerMap α β σ '' Set.univ := by
  ext p; refine ⟨fun ⟨q, ⟨θ, _, hq⟩, hc⟩ ↦ ⟨thetaAddPi θ, mem_univ _, ?_⟩,
    fun ⟨θ, _, hθ⟩ ↦ ⟨upperMap α (-β) σ (thetaAddPi θ), ⟨thetaAddPi θ, mem_univ _, rfl⟩,
      (conjInvolution_upperMap_thetaAddPi α β σ θ).trans hθ⟩⟩
  rw [← conjInvolution_upperMap_thetaAddPi, thetaAddPi_thetaAddPi, hq, hc]

/-- Pushforward equivalence $\mu^-_{\beta,\sigma} = (\Pi^-_{\beta,\sigma})_* \tilde{\mathbb{P}}$. -/
theorem lowerMeasure_eq_map_lowerMap (α β σ : ℝ) :
    lowerMeasure α β σ = thetaProb.map (lowerMap α β σ) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_lowerMeasure, coe_upperMeasure, ProbabilityMeasure.toMeasure_map, coe_thetaProb,
    Measure.map_map conjInvolution.continuous.measurable (measurable_upperMap α (-β) σ)]
  conv_rhs => rw [← measurePreserving_thetaAddPi.map_eq,
    Measure.map_map (measurable_lowerMap α β σ) measurable_thetaAddPi]
  congr 1; ext θ <;> simp [lowerMap_def, lowerGraph_def, upperMap_def, conjInvolution_apply]

/-- The $\theta$-marginal of $\mu^-_{\beta,\sigma}$ is normalized Lebesgue measure $\mathbb{P}$. -/
theorem lowerMeasure_map_snd (α β σ : ℝ) :
    (lowerMeasure α β σ : Measure (ℝ × Circle2Pi)).map Prod.snd = circleProbMeasure := by
  rw [lowerMeasure_eq_map_lowerMap, ProbabilityMeasure.toMeasure_map, coe_thetaProb,
    Measure.map_map measurable_snd (measurable_lowerMap α β σ)]
  exact (measurePreserving_thetaProj 0).map_eq

/-- Joint continuity of
$((\beta,\sigma), \boldsymbol{\theta}) \mapsto a^-_{\beta,\sigma}(\boldsymbol{\theta})$
on $S^- \times \Theta$. -/
theorem continuousOn_lowerGraph {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : (ℝ × ℝ) × Theta ↦ lowerGraph α p.1.1 p.1.2 p.2)
      (regionSMinus α ×ˢ Set.univ) := by
  refine ((continuousOn_upperGraph hα).comp (((continuous_fst.comp continuous_fst).neg.prodMk
    (continuous_snd.comp continuous_fst)).prodMk
    (continuous_thetaAddPi.comp continuous_snd)).continuousOn ?_).neg
  exact fun _ hp ↦ ⟨paramReflect_mem_regionSPlus_iff.mpr hp.1, mem_univ _⟩

/-- Joint continuity of $\Pi^-_{\beta,\sigma}$ on $S^- \times \Theta$. -/
theorem continuousOn_lowerMap {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : (ℝ × ℝ) × Theta ↦ lowerMap α p.1.1 p.1.2 p.2)
      (regionSMinus α ×ˢ Set.univ) :=
  (continuousOn_lowerGraph hα).prodMk ((continuous_thetaProj 0).comp continuous_snd).continuousOn

@[fun_prop] theorem continuous_lowerGraph {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSMinus α) :
    Continuous (lowerGraph α β σ) :=
  (continuousOn_lowerGraph hα).comp_continuous (continuous_const.prodMk continuous_id)
    fun θ ↦ ⟨hp, mem_univ θ⟩

@[fun_prop] theorem continuous_lowerMap {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSMinus α) :
    Continuous (lowerMap α β σ) :=
  (continuous_lowerGraph hα hp).prodMk (continuous_thetaProj 0)

/-- Invariant-graph identity for $a^-_{\beta,\sigma}$. -/
theorem lowerGraph_thetaShift {α : ℝ} (hα : 0 < α) (β σ : ℝ) (θ : Theta) :
    lowerGraph α β σ (thetaShift θ) = fiberMap α β σ (θ.1 0) (lowerGraph α β σ θ) := by
  rw [lowerGraph_def, thetaAddPi_semiconj_thetaShift.eq, upperGraph_thetaShift hα (-β) σ,
    thetaAddPi_apply_val, ← neg_neg (upperGraph α (-β) σ (thetaAddPi θ)),
    fiberMap_add_circlePi_neg, neg_neg, neg_neg, lowerGraph_def]

/-- Factor semiconjugacy $\Pi^-_{\beta,\sigma} \circ \tilde{g} =
G_{\beta,\sigma} \circ \Pi^-_{\beta,\sigma}$. -/
theorem semiconj_lowerMap {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    Semiconj (lowerMap α β σ) thetaShift (skewMap α β σ) := fun θ ↦ by
  rw [lowerMap_def, lowerMap_def, skewMap_def]
  exact Prod.ext (lowerGraph_thetaShift hα β σ θ)
    (by simpa [thetaShift_apply_val] using (θ.2 0).symm)

/-- Ergodicity of $\mu^-_{\beta,\sigma}$ under $G_{\beta,\sigma}$. -/
theorem ergodic_lowerMeasure {α : ℝ} (hα : 0 < α) (β σ : ℝ) :
    Ergodic (skewMap α β σ) (lowerMeasure α β σ : Measure (ℝ × Circle2Pi)) :=
  (⟨measurable_lowerMap α β σ, by rw [lowerMeasure_eq_map_lowerMap,
      ProbabilityMeasure.toMeasure_map, coe_thetaProb]⟩ :
      MeasurePreserving (lowerMap α β σ) thetaProbMeasure _).ergodic_of_ergodic_semiconj
    ergodic_thetaShift (measurable_skewMap α β σ) (semiconj_lowerMap hα β σ)

/-- For $(\beta, \sigma) \in S^-$, $\mathcal{A}^-_{\beta,\sigma}$ is a compact
$G_{\beta,\sigma}$-invariant set. -/
theorem isInvariantSet_lowerAttr {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSMinus α) :
    IsInvariantSet (skewMap α β σ) (lowerAttr α β σ) :=
  (isInvariantSet_conjInvolution_iff α β σ (upperAttr α (-β) σ)).mp
    (isInvariantSet_upperAttr hα (paramReflect_mem_regionSPlus_iff.mpr hp))

/-- For $(\beta, \sigma) \in S^-$, the topological support of $\mu^-_{\beta,\sigma}$ is
$\mathcal{A}^-_{\beta,\sigma}$. -/
theorem support_lowerMeasure_eq_lowerAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) :
    (lowerMeasure α β σ : Measure (ℝ × Circle2Pi)).support = lowerAttr α β σ := by
  rw [lowerMeasure_eq_map_lowerMap, ProbabilityMeasure.toMeasure_map, coe_thetaProb,
    lowerAttr_eq_range_lowerMap]
  exact support_map_eq_range_of_continuous (continuous_lowerMap hα hp)

/-- Weak continuity of $(\beta, \sigma) \mapsto \mu^-_{\beta,\sigma}$ on $S^-$. -/
theorem continuousOn_lowerMeasure {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ lowerMeasure α p.1 p.2) (regionSMinus α) :=
  (ProbabilityMeasure.continuous_map conjInvolution.continuous).continuousOn.comp
    ((continuousOn_upperMeasure hα).comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
      fun _ hp ↦ paramReflect_mem_regionSPlus_iff.mpr hp) (mapsTo_univ _ _)

/-- Compact attractor family $\mathcal{A}^-_{\beta,\sigma}$ on $S^-$ valued in
`TopologicalSpace.NonemptyCompacts (ℝ × Circle2Pi)`. -/
noncomputable def lowerAttrCompacts {α : ℝ} (hα : 1 < α) (p : regionSMinus α) :
    TopologicalSpace.NonemptyCompacts (ℝ × Circle2Pi) :=
  ⟨⟨lowerAttr α p.1.1 p.1.2, (isInvariantSet_lowerAttr hα p.2).2.1⟩,
    (isInvariantSet_lowerAttr hα p.2).1⟩

lemma lowerAttrCompacts_def {α : ℝ} (hα : 1 < α) (p : regionSMinus α) :
    lowerAttrCompacts hα p = ⟨⟨lowerAttr α p.1.1 p.1.2, (isInvariantSet_lowerAttr hα p.2).2.1⟩,
      (isInvariantSet_lowerAttr hα p.2).1⟩ := by rfl

@[simp, grind =] lemma coe_lowerAttrCompacts {α : ℝ} (hα : 1 < α) (p : regionSMinus α) :
    (lowerAttrCompacts hα p : Set (ℝ × Circle2Pi)) = lowerAttr α p.1.1 p.1.2 := by rfl

/-- Hausdorff-metric continuity of $(\beta, \sigma) \mapsto \mathcal{A}^-_{\beta,\sigma}$ on
$S^-$. -/
theorem continuous_lowerAttrCompacts {α : ℝ} (hα : 1 < α) :
    Continuous (lowerAttrCompacts hα) :=
  (Dynamics.continuous_image_nonemptyCompacts (f := fun (_ : regionSMinus α) q ↦
    conjInvolution q) (conjInvolution.continuous.comp continuous_snd)
    ((continuous_upperAttrCompacts hα).comp (((continuous_fst.comp
      continuous_subtype_val).neg.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk
      fun p ↦ paramReflect_mem_regionSPlus_iff.mpr p.2))).congr fun p ↦ by
        ext q; simp [lowerAttr_def]

/-- Vertical range containment $a^-_{\beta,\sigma}(\boldsymbol{\theta}) \in
[a^-_{\beta-\sigma}, a^-_{\beta+\sigma}]$ on $S^-$. -/
theorem lowerGraph_mem_Icc {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSMinus α)
    (θ : Theta) :
    lowerGraph α β σ θ ∈ Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrMinus α (β + σ)) := by
  have hmem := upperGraph_mem_Icc hα (paramReflect_mem_regionSPlus_iff.mpr hp) (thetaAddPi θ)
  rw [lowerGraph_def, unforcedAttrMinus_def, unforcedAttrMinus_def,
    show -(β - σ) = -β + σ by ring, show -(β + σ) = -β - σ by ring]
  exact ⟨neg_le_neg hmem.2, neg_le_neg hmem.1⟩

lemma lowerGraph_le_neg_critPt {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSMinus α)
    (θ : Theta) : lowerGraph α β σ θ ≤ -critPt α :=
  (lowerGraph_mem_Icc hα hp θ).2.trans (unforcedAttrMinus_le_neg_critPt hα (β + σ))

/-- Support containment $\mathcal{A}^-_{\beta,\sigma} \subseteq
[a^-_{\beta-\sigma}, a^-_{\beta+\sigma}] \times \mathbb{S}^1$ on $S^-$. -/
theorem lowerAttr_subset_Icc_prod_univ {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSMinus α) :
    lowerAttr α β σ ⊆
      Set.Icc (unforcedAttrMinus α (β - σ)) (unforcedAttrMinus α (β + σ)) ×ˢ Set.univ := by
  rw [lowerAttr_eq_range_lowerMap]
  rintro _ ⟨θ, _, rfl⟩; exact ⟨lowerGraph_mem_Icc hα hp θ, mem_univ _⟩

@[simp] theorem lowerGraph_constZeroTheta {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSMinus α) :
    lowerGraph α β σ constZeroTheta = unforcedAttrMinus α (β + σ) := by
  rw [lowerGraph_def, show thetaAddPi constZeroTheta = constCirclePiTheta from by ext; simp,
    upperGraph_constCirclePiTheta hα (paramReflect_mem_regionSPlus_iff.mpr hp),
    unforcedAttrMinus_def, show -β - σ = -(β + σ) by ring]

@[simp] theorem lowerGraph_constCirclePiTheta {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) :
    lowerGraph α β σ constCirclePiTheta = unforcedAttrMinus α (β - σ) := by
  rw [lowerGraph_def, show thetaAddPi constCirclePiTheta = constZeroTheta from by ext; simp,
    upperGraph_constZeroTheta hα (paramReflect_mem_regionSPlus_iff.mpr hp),
    unforcedAttrMinus_def, show -β + σ = -(β - σ) by ring]

theorem unforcedAttrMinus_sub_lt_lowerGraph_of_ne_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) (hσ : 0 < σ) {θ : Theta} (hθ : θ.1 0 ≠ circlePi) :
    unforcedAttrMinus α (β - σ) < lowerGraph α β σ θ := by
  rw [lowerGraph_def, unforcedAttrMinus_def, show -(β - σ) = -β + σ by ring]
  exact neg_lt_neg (upperGraph_lt_unforcedAttrPlus_add_of_ne_zero hα
    (paramReflect_mem_regionSPlus_iff.mpr hp) hσ fun h1 ↦ hθ <| by
      simpa [thetaAddPi_apply_val, add_assoc] using congrArg (· + circlePi) h1)

theorem lowerGraph_lt_unforcedAttrMinus_add_of_ne_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) (hσ : 0 < σ) {θ : Theta} (hθ : θ.1 0 ≠ 0) :
    lowerGraph α β σ θ < unforcedAttrMinus α (β + σ) := by
  rw [lowerGraph_def, unforcedAttrMinus_def, show -(β + σ) = -β - σ by ring]
  exact neg_lt_neg (unforcedAttrPlus_sub_lt_upperGraph_of_ne_circlePi hα
    (paramReflect_mem_regionSPlus_iff.mpr hp) hσ fun h1 ↦ hθ <| by
      simpa [thetaAddPi_apply_val, add_assoc] using congrArg (· + circlePi) h1)

/-- For $(\beta, \sigma) \in S^-$ with $\sigma > 0$, $\mathcal{A}^-_{\beta,\sigma} \cap
\mathcal{A}^-_{\beta-\sigma} = \{(a^-_{\beta-\sigma}, \pi)\}$. -/
theorem lowerAttr_inter_unforcedAttrMinus_sub {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) (hσ : 0 < σ) :
    lowerAttr α β σ ∩ ({unforcedAttrMinus α (β - σ)} ×ˢ Set.univ) =
      {(unforcedAttrMinus α (β - σ), circlePi)} := by
  rw [lowerAttr_eq_range_lowerMap]
  exact inter_endpoint_eq_singleton (lowerGraph_constCirclePiTheta hα hp)
    (constCirclePiTheta_apply 0) fun _ h ↦
    (unforcedAttrMinus_sub_lt_lowerGraph_of_ne_circlePi hα hp hσ h).ne'

/-- For $(\beta, \sigma) \in S^-$ with $\sigma > 0$, $\mathcal{A}^-_{\beta,\sigma} \cap
\mathcal{A}^-_{\beta+\sigma} = \{(a^-_{\beta+\sigma}, 0)\}$. -/
theorem lowerAttr_inter_unforcedAttrMinus_add {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) (hσ : 0 < σ) :
    lowerAttr α β σ ∩ ({unforcedAttrMinus α (β + σ)} ×ˢ Set.univ) =
      {(unforcedAttrMinus α (β + σ), 0)} := by
  rw [lowerAttr_eq_range_lowerMap]
  exact inter_endpoint_eq_singleton (lowerGraph_constZeroTheta hα hp)
    (constZeroTheta_apply 0) fun _ h ↦
    (lowerGraph_lt_unforcedAttrMinus_add_of_ne_zero hα hp hσ h).ne

theorem isPosInvariantSet_lowerAttr_inter_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) :
    IsPosInvariantSet (skewMap α β σ) (lowerAttr α β σ ∩ (Set.univ ×ˢ {(0 : Circle2Pi)})) :=
  isPosInvariantSet_attr_inter_fixed_angle (isInvariantSet_lowerAttr hα hp) triplingMap_zero

theorem isPosInvariantSet_lowerAttr_inter_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) :
    IsPosInvariantSet (skewMap α β σ) (lowerAttr α β σ ∩ (Set.univ ×ˢ {circlePi})) :=
  isPosInvariantSet_attr_inter_fixed_angle (isInvariantSet_lowerAttr hα hp) triplingMap_circlePi

lemma conjInvolution_skewMap_iterate (α β σ : ℝ) (n : ℕ) (x : ℝ) (θ : Circle2Pi) :
    (skewMap α β σ)^[n] (x, θ) =
      conjInvolution ((skewMap α (-β) σ)^[n] (-x, θ + circlePi)) := by
  have hc : conjInvolution (-x, θ + circlePi) = (x, θ) := by
    rw [conjInvolution_apply]
    exact Prod.ext (neg_neg x) (by simp [add_assoc])
  conv_lhs => rw [← hc, ← (conjInvolution_semiconj_skewMap α β σ).iterate_right n _]

private lemma conjInvolution_image_inter_angle (α β σ : ℝ) (θ₀ : Circle2Pi) :
    lowerAttr α β σ ∩ (Set.univ ×ˢ {θ₀ + circlePi}) =
      conjInvolution '' (upperAttr α (-β) σ ∩ (Set.univ ×ˢ {θ₀})) := by
  ext ⟨x, φ⟩; simp only [mem_inter_iff, mem_lowerAttr_iff, mem_prod, mem_univ,
    mem_singleton_iff, true_and, mem_image]
  refine ⟨fun ⟨hm, hφ⟩ ↦ ⟨conjInvolution (x, φ), ⟨hm, by simp [conjInvolution_apply, hφ,
      add_assoc]⟩, by simp [conjInvolution_apply, add_assoc]⟩, fun ⟨⟨y, ψ⟩, ⟨hm, hq⟩, hc⟩ ↦
    ⟨by rw [← hc, conjInvolution_conjInvolution]; exact hm,
      by rw [← hq]; simpa [conjInvolution_apply] using (congrArg Prod.snd hc).symm⟩⟩

private lemma tendsto_iterate_lowerAttr_inter_angle {α β σ : ℝ} {φ₀ φ₁ : Circle2Pi} {y : ℝ}
    (hφ : φ₀ + circlePi = φ₁)
    (hup : ∀ p ∈ upperAttr α (-β) σ ∩ (Set.univ ×ˢ {φ₁}),
      Tendsto (fun n : ℕ ↦ (skewMap α (-β) σ)^[n] p) atTop (𝓝 (-y, φ₁)))
    {p : ℝ × Circle2Pi} (hp_mem : p ∈ lowerAttr α β σ ∩ (Set.univ ×ˢ {φ₀})) :
    Tendsto (fun n : ℕ ↦ (skewMap α β σ)^[n] p) atTop (𝓝 (y, φ₀)) := by
  rcases p with ⟨x, φ⟩; obtain rfl : φ = φ₀ := hp_mem.2.2
  have hmem' : (-x, φ₁) ∈ upperAttr α (-β) σ ∩ (Set.univ ×ˢ {φ₁}) :=
    ⟨by rw [← hφ]; simpa [conjInvolution_apply] using mem_lowerAttr_iff.mp hp_mem.1,
      mem_univ _, rfl⟩
  simpa [conjInvolution_apply, ← hφ, add_assoc] using
    ((conjInvolution.continuous.continuousAt.tendsto.comp (hup _ hmem')).congr fun n ↦ by
      simp only [Function.comp_apply, ← hφ, ← conjInvolution_skewMap_iterate])

theorem tendsto_iterate_lowerAttr_inter_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) {p : ℝ × Circle2Pi}
    (hp_mem : p ∈ lowerAttr α β σ ∩ (Set.univ ×ˢ {(0 : Circle2Pi)})) :
    Tendsto (fun n : ℕ ↦ (skewMap α β σ)^[n] p) atTop
      (𝓝 (unforcedAttrMinus α (β + σ), (0 : Circle2Pi))) :=
  tendsto_iterate_lowerAttr_inter_angle (zero_add circlePi) (fun _ h ↦ by
    simpa [unforcedAttrMinus_def, show -(β + σ) = -β - σ by ring] using
      tendsto_iterate_upperAttr_inter_circlePi hα (paramReflect_mem_regionSPlus_iff.mpr hp) h)
    hp_mem

theorem tendsto_iterate_lowerAttr_inter_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) {p : ℝ × Circle2Pi}
    (hp_mem : p ∈ lowerAttr α β σ ∩ (Set.univ ×ˢ {circlePi})) :
    Tendsto (fun n : ℕ ↦ (skewMap α β σ)^[n] p) atTop
      (𝓝 (unforcedAttrMinus α (β - σ), circlePi)) :=
  tendsto_iterate_lowerAttr_inter_angle circlePi_add_circlePi (fun _ h ↦ by
    simpa [unforcedAttrMinus_def, show -(β - σ) = -β + σ by ring] using
      tendsto_iterate_upperAttr_inter_zero hα (paramReflect_mem_regionSPlus_iff.mpr hp) h) hp_mem

theorem not_isInvariantSet_lowerAttr_inter_zero {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) (hσ : 0 < σ) :
    ¬ IsInvariantSet (skewMap α β σ) (lowerAttr α β σ ∩ (Set.univ ×ˢ {(0 : Circle2Pi)})) := by
  rw [show (0 : Circle2Pi) = circlePi + circlePi from circlePi_add_circlePi.symm,
    conjInvolution_image_inter_angle, ← isInvariantSet_conjInvolution_iff]
  exact not_isInvariantSet_upperAttr_inter_circlePi hα (paramReflect_mem_regionSPlus_iff.mpr hp) hσ

theorem not_isInvariantSet_lowerAttr_inter_circlePi {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) (hσ : 0 < σ) :
    ¬ IsInvariantSet (skewMap α β σ) (lowerAttr α β σ ∩ (Set.univ ×ˢ {circlePi})) := by
  rw [show circlePi = 0 + circlePi from (zero_add _).symm, conjInvolution_image_inter_angle,
    ← isInvariantSet_conjInvolution_iff]
  exact not_isInvariantSet_upperAttr_inter_zero hα (paramReflect_mem_regionSPlus_iff.mpr hp) hσ

theorem fiberLE_lowerMeasure_eq_upperMeasure (α β σ : ℝ) :
    fiberLE α (lowerMeasure α β σ) = fiberLE α (upperMeasure α (-β) σ) := by
  rw [coe_lowerMeasure, fiberLE_conjInvolution_eq]

theorem fiberLE_lowerMeasure_eq (α β σ : ℝ) :
    fiberLE α (lowerMeasure α β σ) =
      ∫ θ : Theta, Real.log (fiberDeriv α (lowerGraph α β σ θ)) ∂thetaProbMeasure := by
  have hm : Measurable (fun p : ℝ × Circle2Pi ↦ Real.log (fiberDeriv α p.1)) :=
    Real.measurable_log.comp ((continuous_fiberDeriv α).comp continuous_fst).measurable
  rw [fiberLE_def, lowerMeasure_eq_map_lowerMap, ProbabilityMeasure.toMeasure_map, coe_thetaProb,
    integral_map (measurable_lowerMap α β σ).aemeasurable hm.aestronglyMeasurable]; rfl

/-- For $(\beta, \sigma) \in S^- \setminus \{(\beta^*, 0)\}$, the fiber Lyapunov exponent
$\lambda_{\beta,\sigma}(\mu^-_{\beta,\sigma})$ is strictly negative (Section 3.1 / Appendix A.9). -/
theorem fiberLE_lowerMeasure_neg {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSMinus α)
    (hne : (β, σ) ≠ (critParam α, 0)) : fiberLE α (lowerMeasure α β σ) < 0 := by
  rw [fiberLE_lowerMeasure_eq_upperMeasure]
  exact fiberLE_upperMeasure_neg hα (paramReflect_mem_regionSPlus_iff.mpr hp) fun heq ↦ hne
    (Prod.ext (by linarith [congrArg Prod.fst heq]) (congrArg Prod.snd heq : σ = 0))

theorem fiberLE_lowerMeasure_critPt {α : ℝ} (hα : 1 < α) :
    fiberLE α (lowerMeasure α (critParam α) 0) = 0 := by
  rw [fiberLE_lowerMeasure_eq_upperMeasure]; exact fiberLE_upperMeasure_critPt hα

/-- Continuity of $(\beta, \sigma) \mapsto \lambda_{\beta,\sigma}(\mu^-_{\beta,\sigma})$
on $S^-$. -/
theorem continuousOn_fiberLE_lowerMeasure {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fiberLE α (lowerMeasure α p.1 p.2)) (regionSMinus α) :=
  ((continuousOn_fiberLE_upperMeasure hα).comp (continuous_fst.neg.prodMk
    continuous_snd).continuousOn fun _ hp ↦ paramReflect_mem_regionSPlus_iff.mpr hp).congr
    fun p _ ↦ fiberLE_lowerMeasure_eq_upperMeasure α p.1 p.2

theorem tendsto_dist_lowerAttr_of_le_neg_critPt {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) {x : ℝ} (hx : x ≤ -critPt α) (θ : Circle2Pi) :
    ∃ xTilde : ℝ, (xTilde, θ) ∈ lowerAttr α β σ ∧ ∀ n : ℕ, 1 ≤ n →
      dist ((skewMap α β σ)^[n] (x, θ)) ((skewMap α β σ)^[n] (xTilde, θ)) ≤
        (auxPhi α)^[n - 1] (auxPhiTop α) := by
  obtain ⟨yTilde, hy_mem, hy_bound⟩ := tendsto_dist_upperAttr_of_ge_critPt hα
    (paramReflect_mem_regionSPlus_iff.mpr hp) (by linarith : critPt α ≤ -x) (θ + circlePi)
  refine ⟨-yTilde, by rw [mem_lowerAttr_iff]; simpa using hy_mem, fun n hn ↦ ?_⟩
  rw [conjInvolution_skewMap_iterate α β σ n x θ,
    conjInvolution_skewMap_iterate α β σ n (-yTilde) θ, neg_neg, isometry_conjInvolution.dist_eq]
  exact hy_bound n hn

theorem infDist_iterate_lowerAttr_le {α β σ : ℝ} (hα : 1 < α) (hp : (β, σ) ∈ regionSMinus α)
    {x : ℝ} (hx : x ≤ -critPt α) (θ : Circle2Pi) {n : ℕ} (hn : 1 ≤ n) :
    Metric.infDist ((skewMap α β σ)^[n] (x, θ)) (lowerAttr α β σ) ≤
      (auxPhi α)^[n - 1] (auxPhiTop α) := by
  obtain ⟨xTilde, hmem, hbound⟩ := tendsto_dist_lowerAttr_of_le_neg_critPt hα hp hx θ
  exact (Metric.infDist_le_dist_of_mem
    (iterate_mem_of_isInvariantSet (isInvariantSet_lowerAttr hα hp) hmem n)).trans (hbound n hn)

theorem isUniformlyAttracted_Icc_neg_critPt_lowerAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) (m : ℝ) :
    IsUniformlyAttracted (skewMap α β σ) (Set.Icc m (-critPt α) ×ˢ Set.univ)
      (lowerAttr α β σ) := by
  obtain ⟨_, φ, hφ0, hφ_lim, hbound⟩ := isUniformlyAttracted_Icc_critPt_upperAttr hα
    (paramReflect_mem_regionSPlus_iff.mpr hp) (-m)
  refine ⟨isInvariantSet_lowerAttr hα hp, φ, hφ0, hφ_lim, fun ⟨x, θ⟩ ⟨⟨hx1, hx2⟩, _⟩ n ↦ ?_⟩
  rw [conjInvolution_skewMap_iterate α β σ n x θ, lowerAttr_def,
    Metric.infDist_image isometry_conjInvolution]
  exact hbound (-x, θ + circlePi) ⟨⟨by linarith, by linarith⟩, mem_univ _⟩ n

theorem not_isUniformlyAttracted_Iic_neg_critPt_lowerAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) :
    ¬ IsUniformlyAttracted (skewMap α β σ) (Set.Iic (-critPt α) ×ˢ Set.univ)
      (lowerAttr α β σ) := by
  rintro ⟨_, φ, hφ0, hφ_lim, hbound⟩
  refine not_isUniformlyAttracted_Ici_critPt_upperAttr hα
    (paramReflect_mem_regionSPlus_iff.mpr hp)
    ⟨isInvariantSet_upperAttr hα (paramReflect_mem_regionSPlus_iff.mpr hp), φ, hφ0, hφ_lim, ?_⟩
  rintro ⟨x, θ⟩ ⟨hx, _⟩ n
  have h1 := hbound (-x, θ + circlePi) ⟨by change -x ≤ -critPt α; linarith [mem_Iic.mp hx],
    mem_univ _⟩ n
  rw [conjInvolution_skewMap_iterate α β σ n (-x) (θ + circlePi), neg_neg,
    show θ + circlePi + circlePi = θ by simp [add_assoc], lowerAttr_def,
    Metric.infDist_image isometry_conjInvolution] at h1
  exact h1

/-- Concrete parameter witness ($\alpha = 2, \beta = 0, \sigma = 0 \in S^+$) refuting finite
real-sequence uniform attraction at $n = 0$ on $[x^*, \infty) \times \mathbb{S}^1$ in Lemma 2. -/
theorem not_isUniformlyAttracted_Ici_critPt_upperAttr_two_zero :
    ¬ IsUniformlyAttracted (skewMap 2 0 0) (Set.Ici (critPt 2) ×ˢ Set.univ)
      (upperAttr 2 0 0) :=
  not_isUniformlyAttracted_Ici_critPt_upperAttr one_lt_two
    (mem_regionSPlus_iff.mpr ⟨le_rfl, by linarith [critParam_pos one_lt_two]⟩)

theorem Iic_neg_critPt_prod_univ_subset_basinOfAttraction_lowerAttr {α β σ : ℝ} (hα : 1 < α)
    (hp : (β, σ) ∈ regionSMinus α) :
    Set.Iic (-critPt α) ×ˢ Set.univ ⊆ basinOfAttraction (skewMap α β σ) (lowerAttr α β σ) := by
  rw [lowerAttr_def, basinOfAttraction_conjInvolution]
  rintro ⟨x, θ⟩ ⟨hx, _⟩
  have hx' : critPt α ≤ -x := by change x ≤ -critPt α at hx; linarith
  exact ⟨(-x, θ + circlePi), Ici_critPt_prod_univ_subset_basinOfAttraction_upperAttr hα
    (paramReflect_mem_regionSPlus_iff.mpr hp) ⟨hx', mem_univ _⟩,
    by rw [conjInvolution_apply]; exact Prod.ext (neg_neg x) (by simp [add_assoc])⟩

/-- **Corollary 3 (`cor:App_localattr`)**, lower branch: if $(\beta, \sigma)$ lies in the
relative interior of $S^-$ ($\sigma \ge 0$ and $\beta + \sigma < \beta^*$), then
$\mathcal{A}^-_{\beta,\sigma}$ is a local attractor for $G_{\beta,\sigma}$. -/
theorem isLocalAttractor_lowerAttr {α β σ : ℝ} (hα : 1 < α) (hσ : 0 ≤ σ)
    (hrel : β + σ < critParam α) : IsLocalAttractor (skewMap α β σ) (lowerAttr α β σ) := by
  rw [lowerAttr_def, ← isLocalAttractor_conjInvolution_iff]
  exact isLocalAttractor_upperAttr hα hσ (by linarith)

/-- Relative-interior formulation of **Corollary 3** on `paramSpace` for the lower branch. -/
theorem isLocalAttractor_lowerAttr_of_mem_interior {α : ℝ} (hα : 1 < α) {p : paramSpace}
    (hp : p ∈ interior (Subtype.val ⁻¹' regionSMinus α : Set paramSpace)) :
    IsLocalAttractor (skewMap α p.1.1 p.1.2) (lowerAttr α p.1.1 p.1.2) := by
  rw [interior_subtype_regionSMinus_eq] at hp
  exact isLocalAttractor_lowerAttr hα p.2 hp

end Papers.arxiv_2405_11680
