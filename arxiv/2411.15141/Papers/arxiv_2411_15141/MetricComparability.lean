module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruba Prakash Biswas, Priti Sharma, Sandip
   Jana, Jens Schwaiger, "Comparability of Metrics and Norms in terms of Basis of Exponential
   Vector Space", arXiv:2411.15141, https://arxiv.org/abs/2411.15141. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15141.Defs
public import Papers.arxiv_2411_15141.MetricNormCarriers
public import Papers.arxiv_2411_15141.MetricNormEVS
public import Papers.arxiv_2411_15141.OrderlyBasis
public import Papers.arxiv_2411_15141.ComparingFunction

/-!
# Comparability of Metrics in Terms of Bases of Exponential Vector Spaces

Formalizes the metric comparability results of Section 4 of `arXiv:2411.15141` under standard Lean
axioms:
- the bounded transform $\rho_b(x, y) = \rho(x, y) / (1 + \rho(x, y))$ and the truncated metric
  $\rho_{\min}(x, y) = \min\{1, \rho(x, y)\}$, together with their testing-set equivalence to a
  bounded nonzero metric $\rho$ (`t:min`);
- orderly independence of the discrete metric $\rho_d$ and the usual metric $\rho_u$ on $\mathbb{R}$
  (`r:usudis`), and more generally of any unbounded zero-spread metric and any bounded
  positive-spread metric;
- exclusion of unbounded metrics from the feasible set $Q(\mathcal{D}(\mathbf{X}))$ and from every
  basis of $\mathcal{D}(\mathbf{X}) \smallsetminus \{O\}$ (`l:unbdnotfeas`);
- basis and dimension $\dim(\mathcal{D}(\mathbf{X}) \smallsetminus \{O\}) = 1$ via $\{\rho_d\}$ when
  no shrinking metric exists, and construction of a shrinking metric on every infinite set;
- exclusion of $\rho_d$ and of bounded positive-spread metrics from $Q(\mathcal{D}(\mathbf{X}))$
  and from every basis when a shrinking metric exists (`l:bdmetinfpos`), and generation of
  $\mathcal{D}(\mathbf{X}) \smallsetminus \{O\}$ by bounded zero-spread metrics $D$
  (`t:generator`);
- the counterexample metric $\kappa \in D \smallsetminus Q(\mathcal{D}([-1, 1]))$ showing that $D$
  is orderly dependent and not a basis on $[-1, 1]$;
- existence of a basis of $\mathcal{D}(\mathbf{X}) \smallsetminus \{O\}$ when
  $Q(\mathcal{D}(\mathbf{X}))$ meets every testing-set equivalence class of $D$ (`t:basis`), and
  topological and completeness equivalence of metrics with equal testing sets.

## Main declarations

- `MetricOrZero.boundTransform`, `boundTransform_mem_testingSet_of_isBounded`,
  `orderlyDependent_boundTransform`, `truncateOne_mem_testingSet_of_isBounded`: bounded transform
  and truncation (`t:min`).
- `orderlyIndependent_discrete_usual_real`,
  `orderlyIndependent_of_unbounded_pairSpread_zero_and_bounded_pairSpread_pos`: orderly independence
  criteria (`r:usudis`).
- `not_mem_feasibleSet_of_not_isBounded`, `not_isBounded_not_mem_isEVSBasis`: unbounded metrics
  (`l:unbdnotfeas`).
- `isEVSBasis_singleton_discrete_of_no_shrinking`,
  `evsNonPrimitiveDim_metricOrZero_eq_one_of_no_shrinking`, `not_exists_shrinking_metric_of_finite`,
  `exists_shrinking_metric_of_infinite`: dichotomy between no-shrinking and infinite-set shrinking
  metrics.
- `discrete_not_mem_isEVSBasis_of_shrinking`, `not_mem_feasibleSet_of_isBounded_pairSpread_pos`,
  `disjoint_isEVSBasis_boundedPosSpread_of_shrinking`, `isGenerator_boundedZeroSpread`,
  `feasibleSet_subset_boundedZeroSpread`: shrinking-metric consequences and generator `D`
  (`l:bdmetinfpos`, `t:generator`).
- `kappaIntervalMetric`, `kappaIntervalMetric_mem_boundedZeroSpread_not_feasible`,
  `boundedZeroSpread_not_isEVSBasis_Icc`: counterexample on `[-1, 1]`.
- `exists_isEVSBasis_metricOrZero_of_feasible_meets_classes`,
  `metricOrZero_testingSet_eq_equiv_and_complete`: basis existence theorem (`t:basis`) and
  topological/completeness equivalence.

## Source correspondence

- `main.tex`: Section 4 (lines 534–734), including Theorems
  `t:min`, `t:generator`, `t:basis`; Lemmas `l:unbdnotfeas`, `l:bdmetinfpos`; Results `r:usudis` and
  lines 538, 699; Examples at lines 612, 669; Remarks at lines 548, 574, 712, 731; Note at line
  663.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15141

open Cardinal Filter Topology

attribute [local simp] ExponentialVectorSpace.one_smul ExponentialVectorSpace.smul_eq_zero_iff
attribute [local instance] TopologicalEVS.continuousAdd TopologicalEVS.continuousSMul
private theorem metricOrZero_isZeroPrimitive_local {𝕜 X : Type*} [RCLike 𝕜] :
    IsZeroPrimitive 𝕜 (MetricOrZero X) :=
  isZeroPrimitive_iff.mpr metricOrZero_primitiveSet

private theorem metricOrZero_isHomogeneousEVS_local {𝕜 X : Type*} [RCLike 𝕜] :
    IsHomogeneousEVS 𝕜 (MetricOrZero X) :=
  isHomogeneousEVS_iff.mpr fun ρ => isHomogeneousElem_iff.mpr (metricOrZero_homogeneous ρ)

private theorem metricOrZero_mem_nonPrimitiveSet_of_ne_zero {X : Type*} {ρ : MetricOrZero X}
    (hρ : ρ ≠ 0) : ρ ∈ nonPrimitiveSet (MetricOrZero X) := by
  rw [mem_nonPrimitiveSet, metricOrZero_primitiveSpace, Set.mem_singleton_iff]
  exact hρ

section BoundedTransformAndTruncation

/-- The bounded transform `ρ_b(x, y) := ρ(x, y) / (1 + ρ(x, y))` in `𝒟(X)` (Section 4). -/
@[expose]
noncomputable def MetricOrZero.boundTransform {X : Type*} (ρ : MetricOrZero X) :
    MetricOrZero X where
  toFun x y := ρ x y / (1 + ρ x y)
  nonneg' x y := div_nonneg (ρ.nonneg x y) (by linarith [ρ.nonneg x y])
  self' x := by simp
  symm' x y := by rw [ρ.symm x y]
  triangle' x y z := by
    have hxz0 : 0 ≤ ρ x z := ρ.nonneg x z
    have hxy0 : 0 ≤ ρ x y := ρ.nonneg x y
    have hyz0 : 0 ≤ ρ y z := ρ.nonneg y z
    have htri : ρ x z ≤ ρ x y + ρ y z := ρ.triangle x y z
    have hmono : ρ x z / (1 + ρ x z) ≤ (ρ x y + ρ y z) / (1 + (ρ x y + ρ y z)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h1 : ρ x y / (1 + (ρ x y + ρ y z)) ≤ ρ x y / (1 + ρ x y) :=
      div_le_div_of_nonneg_left hxy0 (by linarith) (by linarith)
    have h2 : ρ y z / (1 + (ρ x y + ρ y z)) ≤ ρ y z / (1 + ρ y z) :=
      div_le_div_of_nonneg_left hyz0 (by linarith) (by linarith)
    calc
      ρ x z / (1 + ρ x z) ≤ (ρ x y + ρ y z) / (1 + (ρ x y + ρ y z)) := hmono
      _ = ρ x y / (1 + (ρ x y + ρ y z)) + ρ y z / (1 + (ρ x y + ρ y z)) := add_div _ _ _
      _ ≤ ρ x y / (1 + ρ x y) + ρ y z / (1 + ρ y z) := add_le_add h1 h2
  zero_or_eq_of_zero' := by
    by_cases hρ : ρ = 0
    · left; intro x y; simp [hρ]
    · right
      intro x y hdiv
      have hpos : 1 + ρ x y ≠ 0 := by linarith [ρ.nonneg x y]
      have h0 : ρ x y = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hpos
      exact ρ.eq_of_apply_eq_zero hρ h0

@[simp]
theorem MetricOrZero.boundTransform_apply {X : Type*} (ρ : MetricOrZero X) (x y : X) :
    ρ.boundTransform x y = ρ x y / (1 + ρ x y) :=
  rfl

theorem MetricOrZero.boundTransform_le {X : Type*} (ρ : MetricOrZero X) :
    ρ.boundTransform ≤ ρ := fun x y =>
  div_le_self (ρ.nonneg x y) (by linarith [ρ.nonneg x y])

theorem MetricOrZero.boundTransform_ne_zero {X : Type*} {ρ : MetricOrZero X} (hρ : ρ ≠ 0) :
    ρ.boundTransform ≠ 0 := by
  intro h0
  apply hρ
  ext x y
  have hdiv : ρ x y / (1 + ρ x y) = 0 := congrArg (fun η : MetricOrZero X => η x y) h0
  have hpos : 1 + ρ x y ≠ 0 := by linarith [ρ.nonneg x y]
  exact (div_eq_zero_iff.mp hdiv).resolve_right hpos

theorem MetricOrZero.boundTransform_isBounded {X : Type*} (ρ : MetricOrZero X) :
    ρ.boundTransform.IsBounded := by
  rw [MetricOrZero.isBounded_iff]
  refine ⟨1, zero_le_one, fun x y => ?_⟩
  rw [MetricOrZero.boundTransform_apply, div_le_one (by linarith [ρ.nonneg x y])]
  linarith

/-- For any bounded nonzero metric `ρ`, `ρ ∈ L(ρ_b)` and `ρ_b ∈ L(ρ)` (Section 4 Result). -/
theorem boundTransform_mem_testingSet_of_isBounded {𝕜 X : Type*} [RCLike 𝕜]
    {ρ : MetricOrZero X} (hρ : ρ ≠ 0) (hbd : ρ.IsBounded) :
    ρ ∈ testingSet 𝕜 ρ.boundTransform ∧ ρ.boundTransform ∈ testingSet 𝕜 ρ := by
  have : Nontrivial X := ρ.nontrivial_of_ne_zero hρ
  have hρb : ρ.boundTransform ≠ 0 := ρ.boundTransform_ne_zero hρ
  rcases (MetricOrZero.isBounded_iff ρ).mp hbd with ⟨M, _, hM⟩
  have hc1_ge : 1 ≤ comparingFun 𝕜 ρ.boundTransform ρ := by
    rw [metricOrZero_comparingFun_eq_sInf hρb]
    rcases exists_pair_ne X with ⟨x₀, y₀, h₀⟩
    refine le_csInf ⟨ρ x₀ y₀ / ρ.boundTransform x₀ y₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro r ⟨x, y, hxy, rfl⟩
    exact (one_le_div (ρ.boundTransform.pos_of_ne hρb hxy)).mpr (ρ.boundTransform_le x y)
  have hM1_pos : 0 < 1 + M := by linarith
  have hc2_ge : (1 + M)⁻¹ ≤ comparingFun 𝕜 ρ ρ.boundTransform := by
    rw [metricOrZero_comparingFun_eq_sInf hρ]
    rcases exists_pair_ne X with ⟨x₀, y₀, h₀⟩
    refine le_csInf ⟨ρ.boundTransform x₀ y₀ / ρ x₀ y₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro r ⟨x, y, hxy, rfl⟩
    refine (le_div_iff₀ (ρ.pos_of_ne hρ hxy)).mpr ?_
    rw [MetricOrZero.boundTransform_apply, div_eq_mul_inv, mul_comm (ρ x y)]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (by linarith [ρ.nonneg x y]) (by linarith [hM x y])) (ρ.nonneg x y)
  have hmul : 0 < comparingFun 𝕜 ρ.boundTransform ρ * comparingFun 𝕜 ρ ρ.boundTransform :=
    mul_pos (lt_of_lt_of_le zero_lt_one hc1_ge) (lt_of_lt_of_le (inv_pos.mpr hM1_pos) hc2_ge)
  have hiff := metricOrZero_testingSet_eq_iff_comparingFun_mul_pos (𝕜 := 𝕜) hρb hρ
  have hL : testingSet 𝕜 ρ.boundTransform = testingSet 𝕜 ρ := hiff.1.mpr hmul
  exact ⟨hL ▸ self_mem_testingSet ρ, hL.symm ▸ self_mem_testingSet ρ.boundTransform⟩

/-- For any nonzero metric `ρ`, `ρ` and `ρ_b` are orderly dependent (Section 4 Remark). -/
theorem orderlyDependent_boundTransform {𝕜 X : Type*} [RCLike 𝕜]
    {ρ : MetricOrZero X} (hρ : ρ ≠ 0) :
    OrderlyDependent 𝕜 ρ ρ.boundTransform := by
  have : Nontrivial X := ρ.nontrivial_of_ne_zero hρ
  have hρb : ρ.boundTransform ≠ 0 := ρ.boundTransform_ne_zero hρ
  refine (orderlyDependent_iff_comparingFun_pos (𝕜 := 𝕜) metricOrZero_isZeroPrimitive_local
    metricOrZero_isHomogeneousEVS_local hρ hρb).mpr (Or.inr ?_)
  have hc1_ge : 1 ≤ comparingFun 𝕜 ρ.boundTransform ρ := by
    rw [metricOrZero_comparingFun_eq_sInf hρb]
    rcases exists_pair_ne X with ⟨x₀, y₀, h₀⟩
    refine le_csInf ⟨ρ x₀ y₀ / ρ.boundTransform x₀ y₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro r ⟨x, y, hxy, rfl⟩
    exact (one_le_div (ρ.boundTransform.pos_of_ne hρb hxy)).mpr (ρ.boundTransform_le x y)
  exact lt_of_lt_of_le zero_lt_one hc1_ge

/-- For any bounded nonzero metric `ρ`, `ρ_min ∈ L(ρ)` and `ρ ∈ L(ρ_min)` (`t:min`). -/
theorem truncateOne_mem_testingSet_of_isBounded {𝕜 X : Type*} [RCLike 𝕜]
    {ρ : MetricOrZero X} (hρ : ρ ≠ 0) (hbd : ρ.IsBounded) :
    ρ.truncateOne ∈ testingSet 𝕜 ρ ∧ ρ ∈ testingSet 𝕜 ρ.truncateOne := by
  have : Nontrivial X := ρ.nontrivial_of_ne_zero hρ
  have hρm : ρ.truncateOne ≠ 0 := ρ.truncateOne_ne_zero hρ
  have hmul : 0 < comparingFun 𝕜 ρ.truncateOne ρ * comparingFun 𝕜 ρ ρ.truncateOne :=
    comparingFun_truncateOne_mul_pos (𝕜 := 𝕜) hρ ((MetricOrZero.isBounded_iff ρ).mp hbd)
  have hiff := metricOrZero_testingSet_eq_iff_comparingFun_mul_pos (𝕜 := 𝕜) hρm hρ
  have hL : testingSet 𝕜 ρ.truncateOne = testingSet 𝕜 ρ := hiff.1.mpr hmul
  exact ⟨hL.symm ▸ self_mem_testingSet ρ.truncateOne, hL ▸ self_mem_testingSet ρ⟩

end BoundedTransformAndTruncation

section OrderlyIndependenceOfMetrics

/-- The discrete metric and the usual metric on `ℝ` are orderly independent (`r:usudis`). -/
theorem orderlyIndependent_discrete_usual_real (𝕜 : Type*) [RCLike 𝕜] :
    OrderlyIndependent 𝕜 (MetricOrZero.discrete ℝ) (MetricOrZero.ofMetricSpace (X := ℝ)) :=
  orderlyIndependent_discrete_ofMetricSpace_real 𝕜

/-- Any unbounded metric `d` with `inf_{x ≠ y} d(x, y) = 0` and any bounded metric `ρ` with
`inf_{x ≠ y} ρ(x, y) > 0` are orderly independent (Section 4 Remark). -/
theorem orderlyIndependent_of_unbounded_pairSpread_zero_and_bounded_pairSpread_pos
    {𝕜 X : Type*} [RCLike 𝕜] {d ρ : MetricOrZero X}
    (hd_unbd : ¬ d.IsBounded) (hd_spread : d.pairSpread = 0)
    (hρ_bd : ρ.IsBounded) (hρ_spread : 0 < ρ.pairSpread) :
    OrderlyIndependent 𝕜 d ρ := by
  have : Nontrivial X := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hd_unbd
    rw [MetricOrZero.isBounded_iff]
    refine ⟨0, le_rfl, fun x y => ?_⟩
    rw [Subsingleton.elim x y, d.self]
  rw [orderlyIndependent_iff]
  refine ⟨?_, ?_⟩
  · intro hd_mem
    rcases mem_testingSet.mp hd_mem with ⟨α, hα, p, hp0, hle⟩
    rw [metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hp0
    subst hp0
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    have hle_sp : ‖α‖ * ρ.pairSpread ≤ d.pairSpread := by
      rw [MetricOrZero.le_pairSpread_iff]
      intro x y hxy
      have hxy_le : ‖α‖ * ρ x y + 0 ≤ d x y := hle x y
      rw [add_zero] at hxy_le
      exact (mul_le_mul_of_nonneg_left (ρ.pairSpread_le_of_ne hxy) hα_pos.le).trans hxy_le
    rw [hd_spread] at hle_sp
    linarith [mul_pos hα_pos hρ_spread]
  · intro hρ_mem
    rcases mem_testingSet.mp hρ_mem with ⟨β, hβ, q, hq0, hle⟩
    rw [metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hq0
    subst hq0
    rcases (MetricOrZero.isBounded_iff ρ).mp hρ_bd with ⟨M, hM0, hM⟩
    have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
    apply hd_unbd
    rw [MetricOrZero.isBounded_iff]
    refine ⟨M / ‖β‖, div_nonneg hM0 hβ_pos.le, fun x y => ?_⟩
    rw [le_div_iff₀' hβ_pos]
    have hxy_le : ‖β‖ * d x y + 0 ≤ ρ x y := hle x y
    rw [add_zero] at hxy_le
    exact hxy_le.trans (hM x y)

end OrderlyIndependenceOfMetrics

section UnboundedAndNoShrinking

/-- No unbounded metric belongs to the feasible set `Q(𝒟(X))` (`l:unbdnotfeas`). -/
theorem not_mem_feasibleSet_of_not_isBounded {𝕜 X : Type*} [RCLike 𝕜]
    {ρ : MetricOrZero X} (hunbd : ¬ ρ.IsBounded) :
    ρ ∉ feasibleSet 𝕜 (MetricOrZero X) := by
  intro hfeas
  rcases mem_feasibleSet.mp hfeas with ⟨hρ_np, hdown⟩
  have hρ : ρ ≠ 0 := by
    rw [mem_nonPrimitiveSet, metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hρ_np
    exact hρ_np
  have hρb_mem : ρ.boundTransform ∈ testingSet 𝕜 ρ :=
    hdown _ (metricOrZero_mem_nonPrimitiveSet_of_ne_zero (ρ.boundTransform_ne_zero hρ))
      (ρ.boundTransform_le)
  rcases mem_testingSet.mp hρb_mem with ⟨α, hα, p, hp0, hle⟩
  rw [metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hp0
  subst hp0
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rcases (MetricOrZero.isBounded_iff ρ.boundTransform).mp ρ.boundTransform_isBounded with
    ⟨M, hM0, hM⟩
  apply hunbd
  rw [MetricOrZero.isBounded_iff]
  refine ⟨M / ‖α‖, div_nonneg hM0 hα_pos.le, fun x y => ?_⟩
  rw [le_div_iff₀' hα_pos]
  have hxy_le : ‖α‖ * ρ x y + 0 ≤ ρ.boundTransform x y := hle x y
  rw [add_zero] at hxy_le
  exact hxy_le.trans (hM x y)

/-- No basis of `𝒟(X) \ {O}` can contain an unbounded metric (Section 4 Theorem). -/
theorem not_isBounded_not_mem_isEVSBasis {𝕜 X : Type*} [RCLike 𝕜]
    {B : Set (MetricOrZero X)} (hB : IsEVSBasis 𝕜 B) {ρ : MetricOrZero X} (hρB : ρ ∈ B) :
    ρ.IsBounded := by
  by_contra hunbd
  exact not_mem_feasibleSet_of_not_isBounded (𝕜 := 𝕜) hunbd (hB.subset_feasibleSet hρB)

/-- When no shrinking metric exists on a nontrivial set `X`, `{ρ_d}` is a basis of
`𝒟(X) \ {O}` (Section 4 Theorem). -/
theorem isEVSBasis_singleton_discrete_of_no_shrinking {𝕜 X : Type*} [RCLike 𝕜] [Nontrivial X]
    (hno_shrink : ¬ ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0) :
    IsEVSBasis 𝕜 ({MetricOrZero.discrete X} : Set (MetricOrZero X)) := by
  have hd_np : MetricOrZero.discrete X ∈ nonPrimitiveSet (MetricOrZero X) :=
    metricOrZero_mem_nonPrimitiveSet_of_ne_zero MetricOrZero.discrete_ne_zero
  have hsub : ({MetricOrZero.discrete X} : Set (MetricOrZero X)) ⊆
      nonPrimitiveSet (MetricOrZero X) :=
    Set.singleton_subset_iff.mpr hd_np
  refine isEVSBasis_iff.mpr
    ⟨setOrderlyIndependent_iff.mpr ⟨hsub, Set.pairwise_singleton _ _⟩,
      IsGenerator.of_forall_exists_testingSet hsub fun ρ hρ_np => ?_⟩
  have hρ : ρ ≠ 0 := by
    rw [mem_nonPrimitiveSet, metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hρ_np
    exact hρ_np
  have hsp_ne : ρ.pairSpread ≠ 0 := fun hsp => hno_shrink ⟨ρ, hρ, hsp⟩
  have hsp_pos : 0 < ρ.pairSpread := lt_of_le_of_ne ρ.pairSpread_nonneg (Ne.symm hsp_ne)
  refine ⟨MetricOrZero.discrete X, Set.mem_singleton _, mem_testingSet.mpr ?_⟩
  refine ⟨(ρ.pairSpread : 𝕜), RCLike.ofReal_ne_zero.mpr hsp_pos.ne', 0,
    zero_mem_primitiveSpace (K := 𝕜), fun x y => ?_⟩
  rw [MetricOrZero.add_apply, MetricOrZero.zero_apply, add_zero, MetricOrZero.smul_apply,
    RCLike.norm_ofReal, abs_of_nonneg hsp_pos.le]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [MetricOrZero.discrete_apply_of_ne hxy, mul_one]
    exact ρ.pairSpread_le_of_ne hxy

/-- When no shrinking metric exists on a nontrivial set `X`, `dim (𝒟(X) \ {O}) = 1`
(Section 4 Theorem). -/
theorem evsNonPrimitiveDim_metricOrZero_eq_one_of_no_shrinking {𝕜 X : Type*} [RCLike 𝕜]
    [Nontrivial X] (hno_shrink : ¬ ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0) :
    evsNonPrimitiveDim 𝕜 (MetricOrZero X) = 1 := by
  rw [evsNonPrimitiveDim_eq_card_of_isEVSBasis
    (isEVSBasis_singleton_discrete_of_no_shrinking (𝕜 := 𝕜) hno_shrink),
    Cardinal.mk_singleton]

/-- If no shrinking metric exists on `X`, then `𝒟(X) \ {O}` has a basis (`B = {ρ_d}` when
`Nontrivial X`, and `B = ∅` when `Subsingleton X`) (Section 4 Theorem). -/
theorem exists_isEVSBasis_metricOrZero_of_no_shrinking {𝕜 X : Type*} [RCLike 𝕜]
    (hno_shrink : ¬ ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0) :
    ∃ B : Set (MetricOrZero X), IsEVSBasis 𝕜 B := by
  by_cases hnt : Nontrivial X
  · exact ⟨{MetricOrZero.discrete X},
      isEVSBasis_singleton_discrete_of_no_shrinking (𝕜 := 𝕜) hno_shrink⟩
  · refine ⟨∅, isEVSBasis_iff.mpr ⟨setOrderlyIndependent_iff.mpr
      ⟨Set.empty_subset _, Set.pairwise_empty _⟩,
      IsGenerator.of_forall_exists_testingSet (Set.empty_subset _) fun ρ hρ => ?_⟩⟩
    rw [mem_nonPrimitiveSet, metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hρ
    exact absurd (ρ.nontrivial_of_ne_zero hρ) hnt

/-- There is no shrinking metric on any finite set `X` (Section 4 Remark). -/
theorem not_exists_shrinking_metric_of_finite {X : Type*} [Finite X] :
    ¬ ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0 := by
  classical
  rintro ⟨d, hd0, hd_sp⟩
  have : Nontrivial X := d.nontrivial_of_ne_zero hd0
  let _ := Fintype.ofFinite X
  let P : Finset (X × X) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hP_ne : P.Nonempty := by
    rcases exists_pair_ne X with ⟨x₀, y₀, h₀⟩
    exact ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  let m : ℝ := (P.image fun p => d p.1 p.2).min' (Finset.image_nonempty.mpr hP_ne)
  have hm_pos : 0 < m := by
    rw [Finset.lt_min'_iff]
    rintro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hpP, rfl⟩
    exact d.pos_of_ne hd0 (Finset.mem_filter.mp hpP).2
  have hm_le : m ≤ d.pairSpread := by
    rw [MetricOrZero.le_pairSpread_iff]
    intro x y hxy
    have hpP : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hpP)
  linarith

/-- On every infinite set `X`, there exists a nonzero shrinking metric `d` with
`inf_{x ≠ y} d(x, y) = 0` (Section 4 Example). -/
theorem exists_shrinking_metric_of_infinite {X : Type*} [Infinite X] :
    ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0 := by
  classical
  let x : ℕ ↪ X := Infinite.natEmbedding X
  let f : X → ℝ := fun a =>
    if h : a ∈ Set.range x then 1 / ((h.choose : ℝ) + 1) else 0
  have hf_apply : ∀ n : ℕ, f (x n) = 1 / ((n : ℝ) + 1) := by
    intro n
    have hmem : x n ∈ Set.range x := ⟨n, rfl⟩
    have hch : hmem.choose = n := x.injective hmem.choose_spec
    simp only [f, hmem, ↓reduceDIte, hch]
  have hf_bounds : ∀ a ∈ Set.range x, 0 < f a ∧ f a ≤ 1 := by
    rintro _ ⟨n, rfl⟩
    rw [hf_apply]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let d : MetricOrZero X :=
    { toFun := fun a b =>
        if a = b then 0
        else if a ∈ Set.range x ∧ b ∈ Set.range x then |f a - f b|
        else 1
      nonneg' := fun a b => by
        split_ifs
        · exact le_rfl
        · exact abs_nonneg _
        · exact zero_le_one
      self' := fun a => ite_eq_left_iff.mpr fun h => absurd rfl h
      symm' := fun a b => by
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Ne.symm hab, and_comm, abs_sub_comm]
      triangle' := fun a b c => by
        by_cases hac : a = c
        · subst hac
          simp only [↓reduceIte]
          split_ifs <;> linarith [abs_nonneg (f a - f b), abs_nonneg (f b - f a)]
        · by_cases hab : a = b
          · subst hab; simp
          · by_cases hbc : b = c
            · subst hbc; simp
            · simp only [hac, hab, hbc, ↓reduceIte]
              by_cases hrange_ac : a ∈ Set.range x ∧ c ∈ Set.range x
              · simp only [hrange_ac, and_self, ↓reduceIte]
                by_cases hb : b ∈ Set.range x
                · simp only [hb, and_self, ↓reduceIte]
                  exact abs_sub_le (f a) (f b) (f c)
                · simp only [hb, and_false, false_and, ↓reduceIte]
                  rcases hf_bounds a hrange_ac.1 with ⟨ha0, ha1⟩
                  rcases hf_bounds c hrange_ac.2 with ⟨hc0, hc1⟩
                  have habs1 : |f a - f c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
                  linarith
              · simp only [hrange_ac, ↓reduceIte]
                by_cases ha : a ∈ Set.range x
                · have hc : c ∉ Set.range x := fun hc => hrange_ac ⟨ha, hc⟩
                  simp only [hc, and_false, ↓reduceIte]
                  split_ifs <;> linarith [abs_nonneg (f a - f b)]
                · simp only [ha, false_and, ↓reduceIte]
                  split_ifs <;> linarith [abs_nonneg (f b - f c)]
      zero_or_eq_of_zero' := by
        right
        intro a b h0
        by_contra hab
        simp only [hab, ↓reduceIte] at h0
        split_ifs at h0 with hr
        · rcases hr with ⟨⟨n, rfl⟩, ⟨m, rfl⟩⟩
          rw [hf_apply, hf_apply, abs_eq_zero, sub_eq_zero, one_div, one_div, inv_inj] at h0
          have hnm : (n : ℝ) = (m : ℝ) := by linarith
          exact hab (congrArg x (Nat.cast_injective hnm))
        · norm_num at h0 }
  have hd_apply : ∀ n m : ℕ, d (x n) (x m) = |1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1)| := by
    intro n m
    by_cases hnm : n = m
    · subst hnm; simp [d]
    · have hxnm : x n ≠ x m := fun h => hnm (x.injective h)
      simp [d, hxnm, hf_apply]
  refine ⟨d, ?_, ?_⟩
  · intro h0
    have hne : x 0 ≠ x 1 := fun h => by simp [x] at h
    have hpos := d.pos_of_ne (fun hd0 => by
      have hval := hd_apply 0 1
      rw [hd0, MetricOrZero.zero_apply] at hval
      norm_num at hval) hne
    rw [h0, MetricOrZero.zero_apply] at hpos
    exact lt_irrefl 0 hpos
  · apply le_antisymm _ d.pairSpread_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
    have hne : x n ≠ x (n + 1) := fun h => by
      have := x.injective h
      omega
    calc
      d.pairSpread ≤ d (x n) (x (n + 1)) := d.pairSpread_le_of_ne hne
      _ = |1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)| := hd_apply n (n + 1)
      _ ≤ 1 / ((n : ℝ) + 1) := by
        rw [abs_le]
        have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have h2 : 0 < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
        have hlt : 1 / (((n + 1 : ℕ) : ℝ) + 1) < 1 / ((n : ℝ) + 1) := by
          rw [one_div_lt_one_div (by positivity) (by positivity)]
          push_cast
          linarith
        constructor <;> linarith
      _ ≤ ε := hn.le

end UnboundedAndNoShrinking

section ShrinkingMetricConsequences

private theorem discrete_not_mem_feasibleSet_of_shrinking {𝕜 X : Type*} [RCLike 𝕜]
    (hshrink : ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0) :
    MetricOrZero.discrete X ∉ feasibleSet 𝕜 (MetricOrZero X) := by
  intro hfeas
  rcases hshrink with ⟨d, hd0, hd_sp⟩
  have : Nontrivial X := d.nontrivial_of_ne_zero hd0
  have hdb_le : d.boundTransform ≤ MetricOrZero.discrete X := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [MetricOrZero.discrete_apply_of_ne hxy, MetricOrZero.boundTransform_apply,
        div_le_one (by linarith [d.nonneg x y])]
      linarith
  have hdb_mem : d.boundTransform ∈ testingSet 𝕜 (MetricOrZero.discrete X) :=
    (mem_feasibleSet.mp hfeas).2 _
      (metricOrZero_mem_nonPrimitiveSet_of_ne_zero (d.boundTransform_ne_zero hd0)) hdb_le
  rcases mem_testingSet.mp hdb_mem with ⟨β, hβ, p, hp0, hle⟩
  rw [metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hp0
  subst hp0
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hle_sp : ‖β‖ ≤ d.pairSpread := by
    rw [MetricOrZero.le_pairSpread_iff]
    intro x y hxy
    have hxy_le : ‖β‖ * MetricOrZero.discrete X x y + 0 ≤ d.boundTransform x y := hle x y
    rw [MetricOrZero.discrete_apply_of_ne hxy, mul_one, add_zero] at hxy_le
    exact hxy_le.trans (d.boundTransform_le x y)
  rw [hd_sp] at hle_sp
  linarith

/-- If a shrinking metric exists on `X`, the discrete metric cannot belong to any basis of
`𝒟(X) \ {O}` (Section 4 Theorem). -/
theorem discrete_not_mem_isEVSBasis_of_shrinking {𝕜 X : Type*} [RCLike 𝕜]
    (hshrink : ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0)
    {B : Set (MetricOrZero X)} (hB : IsEVSBasis 𝕜 B) :
    MetricOrZero.discrete X ∉ B := fun hdB =>
  discrete_not_mem_feasibleSet_of_shrinking hshrink (hB.subset_feasibleSet hdB)

/-- If a shrinking metric exists on `X`, no bounded metric with strictly positive off-diagonal
infimum belongs to `Q(𝒟(X))` (`l:bdmetinfpos`). -/
theorem not_mem_feasibleSet_of_isBounded_pairSpread_pos {𝕜 X : Type*} [RCLike 𝕜]
    (hshrink : ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0)
    {ρ : MetricOrZero X} (hρ_bd : ρ.IsBounded) (hρ_sp : 0 < ρ.pairSpread) :
    ρ ∉ feasibleSet 𝕜 (MetricOrZero X) := by
  intro hfeas
  rcases hshrink with ⟨d, hd0, hd_sp⟩
  have : Nontrivial X := d.nontrivial_of_ne_zero hd0
  rcases exists_pair_ne X with ⟨x₀, y₀, h₀⟩
  rcases (MetricOrZero.isBounded_iff ρ).mp hρ_bd with ⟨M, _, hM⟩
  have hM_pos : 0 < M := lt_of_lt_of_le hρ_sp ((ρ.pairSpread_le_of_ne h₀).trans (hM x₀ y₀))
  set c : ℝ := ρ.pairSpread
  have hck : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hρ_sp.ne'
  have hρ_le_M : ρ ≤ (M : 𝕜) • MetricOrZero.discrete X := fun x y => by
    rw [MetricOrZero.smul_apply, RCLike.norm_ofReal, abs_of_nonneg hM_pos.le]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [MetricOrZero.discrete_apply_of_ne hxy, mul_one]
      exact hM x y
  have hc_le_ρ : (c : 𝕜) • MetricOrZero.discrete X ≤ ρ := fun x y => by
    rw [MetricOrZero.smul_apply, RCLike.norm_ofReal, abs_of_nonneg hρ_sp.le]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [MetricOrZero.discrete_apply_of_ne hxy, mul_one]
      exact ρ.pairSpread_le_of_ne hxy
  have hd_mem_Lρ : MetricOrZero.discrete X ∈ testingSet 𝕜 ρ :=
    mem_testingSet.mpr ⟨(M : 𝕜)⁻¹, inv_ne_zero (RCLike.ofReal_ne_zero.mpr hM_pos.ne'), 0,
      zero_mem_primitiveSpace (K := 𝕜), fun x y => by
        rw [MetricOrZero.add_apply, MetricOrZero.zero_apply, add_zero, MetricOrZero.smul_apply,
          norm_inv, RCLike.norm_ofReal, abs_of_nonneg hM_pos.le]
        have hxy := hρ_le_M x y
        rw [MetricOrZero.smul_apply, RCLike.norm_ofReal, abs_of_nonneg hM_pos.le] at hxy
        exact (inv_mul_le_iff₀ hM_pos).mpr hxy⟩
  have hL_eq : testingSet 𝕜 ρ = testingSet 𝕜 (MetricOrZero.discrete X) :=
    Set.Subset.antisymm
      (testingSet_subset_of_mem (mem_testingSet.mpr
        ⟨(c : 𝕜), hck, 0, zero_mem_primitiveSpace (K := 𝕜), by simpa using hc_le_ρ⟩))
      (testingSet_subset_of_mem hd_mem_Lρ)
  have hd_feas : MetricOrZero.discrete X ∈ feasibleSet 𝕜 (MetricOrZero X) := by
    refine mem_feasibleSet.mpr ⟨metricOrZero_mem_nonPrimitiveSet_of_ne_zero
      MetricOrZero.discrete_ne_zero, fun y hy hyd => ?_⟩
    have hcy_np : (c : 𝕜) • y ∈ nonPrimitiveSet (MetricOrZero X) := by
      simpa using smul_add_mem_nonPrimitiveSet hck (zero_mem_primitiveSpace (K := 𝕜)) hy
    have hcy_le : (c : 𝕜) • y ≤ ρ :=
      (ExponentialVectorSpace.smul_le_smul hyd (c : 𝕜)).trans hc_le_ρ
    have hcy_mem : (c : 𝕜) • y ∈ testingSet 𝕜 ρ := (mem_feasibleSet.mp hfeas).2 _ hcy_np hcy_le
    rw [hL_eq] at hcy_mem
    rcases mem_testingSet.mp hcy_mem with ⟨α, hα, p, hp0, hle⟩
    refine mem_testingSet.mpr ⟨(c : 𝕜)⁻¹ * α, mul_ne_zero (inv_ne_zero hck) hα,
      (c : 𝕜)⁻¹ • p, smul_mem_primitiveSpace (c : 𝕜)⁻¹ hp0, ?_⟩
    calc
      ((c : 𝕜)⁻¹ * α) • MetricOrZero.discrete X + (c : 𝕜)⁻¹ • p
        = (c : 𝕜)⁻¹ • (α • MetricOrZero.discrete X + p) := by
            rw [ExponentialVectorSpace.smul_add, ExponentialVectorSpace.mul_smul]
      _ ≤ (c : 𝕜)⁻¹ • ((c : 𝕜) • y) :=
            ExponentialVectorSpace.smul_le_smul hle (c : 𝕜)⁻¹
      _ = y := by
            rw [← ExponentialVectorSpace.mul_smul, inv_mul_cancel₀ hck,
              ExponentialVectorSpace.one_smul]
  exact discrete_not_mem_feasibleSet_of_shrinking ⟨d, hd0, hd_sp⟩ hd_feas

/-- If a shrinking metric exists on `X`, every basis of `𝒟(X) \ {O}` is disjoint from the set
of bounded metrics with strictly positive off-diagonal infimum (Section 4 Theorem). -/
theorem disjoint_isEVSBasis_boundedPosSpread_of_shrinking {𝕜 X : Type*} [RCLike 𝕜]
    (hshrink : ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0)
    {B : Set (MetricOrZero X)} (hB : IsEVSBasis 𝕜 B) :
    Disjoint B {ρ : MetricOrZero X | ρ.IsBounded ∧ 0 < ρ.pairSpread} :=
  Set.disjoint_left.mpr fun _ hρB ⟨hbd, hsp⟩ =>
    not_mem_feasibleSet_of_isBounded_pairSpread_pos hshrink hbd hsp (hB.subset_feasibleSet hρB)

private theorem boundTransform_pairSpread_eq_zero {X : Type*} {d : MetricOrZero X}
    (hd0 : d ≠ 0) (hd_sp : d.pairSpread = 0) :
    d.boundTransform.pairSpread = 0 := by
  have : Nontrivial X := d.nontrivial_of_ne_zero hd0
  apply le_antisymm _ d.boundTransform.pairSpread_nonneg
  rw [← hd_sp, MetricOrZero.le_pairSpread_iff]
  intro x y hxy
  exact (d.boundTransform.pairSpread_le_of_ne hxy).trans (d.boundTransform_le x y)

/-- If a shrinking metric exists on `X`, the set `D` of bounded nonzero metrics with zero
off-diagonal infimum is nonempty and generates `𝒟(X) \ {O}` (`t:generator`). -/
theorem isGenerator_boundedZeroSpread {𝕜 X : Type*} [RCLike 𝕜]
    (hshrink : ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0) :
    {ρ : MetricOrZero X | ρ ≠ 0 ∧ ρ.IsBounded ∧ ρ.pairSpread = 0}.Nonempty ∧
      IsGenerator 𝕜 {ρ : MetricOrZero X | ρ ≠ 0 ∧ ρ.IsBounded ∧ ρ.pairSpread = 0} := by
  rcases hshrink with ⟨d, hd0, hd_sp⟩
  have : Nontrivial X := d.nontrivial_of_ne_zero hd0
  let D : Set (MetricOrZero X) := {ρ : MetricOrZero X | ρ ≠ 0 ∧ ρ.IsBounded ∧ ρ.pairSpread = 0}
  have hd_mem : d.boundTransform ∈ D :=
    ⟨d.boundTransform_ne_zero hd0, d.boundTransform_isBounded,
      boundTransform_pairSpread_eq_zero hd0 hd_sp⟩
  refine ⟨⟨d.boundTransform, hd_mem⟩, IsGenerator.of_forall_exists_testingSet
    (fun _ hρD => metricOrZero_mem_nonPrimitiveSet_of_ne_zero hρD.1) fun ρ hρ_np => ?_⟩
  have hρ0 : ρ ≠ 0 := by
    rw [mem_nonPrimitiveSet, metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hρ_np
    exact hρ_np
  by_cases hρ_sp : ρ.pairSpread = 0
  · refine ⟨ρ.boundTransform, ⟨ρ.boundTransform_ne_zero hρ0, ρ.boundTransform_isBounded,
      boundTransform_pairSpread_eq_zero hρ0 hρ_sp⟩, ?_⟩
    exact mem_testingSet.mpr ⟨1, one_ne_zero, 0, zero_mem_primitiveSpace (K := 𝕜), fun x y => by
      simpa using ρ.boundTransform_le x y⟩
  · have hsp_pos : 0 < ρ.pairSpread := lt_of_le_of_ne ρ.pairSpread_nonneg (Ne.symm hρ_sp)
    refine ⟨d.boundTransform, hd_mem, mem_testingSet.mpr ?_⟩
    refine ⟨(ρ.pairSpread : 𝕜), RCLike.ofReal_ne_zero.mpr hsp_pos.ne', 0,
      zero_mem_primitiveSpace (K := 𝕜), fun x y => ?_⟩
    rw [MetricOrZero.add_apply, MetricOrZero.zero_apply, add_zero, MetricOrZero.smul_apply,
      RCLike.norm_ofReal, abs_of_nonneg hsp_pos.le]
    by_cases hxy : x = y
    · subst hxy; simp
    · calc
        ρ.pairSpread * d.boundTransform x y ≤ ρ.pairSpread * 1 :=
          mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith [d.nonneg x y])).mpr (by linarith)) hsp_pos.le
        _ = ρ.pairSpread := mul_one _
        _ ≤ ρ x y := ρ.pairSpread_le_of_ne hxy

/-- When a shrinking metric exists on `X`, `Q(𝒟(X)) ⊆ D` (Section 4 Note). -/
theorem feasibleSet_subset_boundedZeroSpread {𝕜 X : Type*} [RCLike 𝕜]
    (hshrink : ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0) :
    feasibleSet 𝕜 (MetricOrZero X) ⊆
      {ρ : MetricOrZero X | ρ ≠ 0 ∧ ρ.IsBounded ∧ ρ.pairSpread = 0} := by
  intro ρ hfeas
  have hρ0 : ρ ≠ 0 := by
    have hnp := (mem_feasibleSet.mp hfeas).1
    rw [mem_nonPrimitiveSet, metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hnp
    exact hnp
  have hbd : ρ.IsBounded := by
    by_contra hunbd
    exact not_mem_feasibleSet_of_not_isBounded (𝕜 := 𝕜) hunbd hfeas
  have hsp : ρ.pairSpread = 0 := by
    by_contra hsp_ne
    have hsp_pos : 0 < ρ.pairSpread := lt_of_le_of_ne ρ.pairSpread_nonneg (Ne.symm hsp_ne)
    exact not_mem_feasibleSet_of_isBounded_pairSpread_pos hshrink hbd hsp_pos hfeas
  exact ⟨hρ0, hbd, hsp⟩

end ShrinkingMetricConsequences

section CounterexampleAndBasisExistence

/-- The metric `κ` on `[-1, 1]` equal to `|x - y|` on `[-1/2, 1/2]` and `2` whenever `x ≠ y`
with `|x| > 1/2` or `|y| > 1/2` (Section 4 Example). -/
noncomputable def kappaIntervalMetric : MetricOrZero (Set.Icc (-1 : ℝ) 1) where
  toFun x y := by
    classical
    exact if |(x : ℝ)| ≤ 1 / 2 ∧ |(y : ℝ)| ≤ 1 / 2 then |(x : ℝ) - (y : ℝ)|
      else if x ≠ y then 2 else 0
  nonneg' x y := by
    classical
    split_ifs
    · exact abs_nonneg _
    · norm_num
    · exact le_rfl
  self' x := by
    classical
    simp
  symm' x y := by
    classical
    by_cases h : |(x : ℝ)| ≤ 1 / 2 ∧ |(y : ℝ)| ≤ 1 / 2
    · have h' : |(y : ℝ)| ≤ 1 / 2 ∧ |(x : ℝ)| ≤ 1 / 2 := ⟨h.2, h.1⟩
      rw [ite_eq_left_iff.mpr fun hc => absurd h hc,
        ite_eq_left_iff.mpr fun hc => absurd h' hc]
      exact abs_sub_comm _ _
    · have h' : ¬ (|(y : ℝ)| ≤ 1 / 2 ∧ |(x : ℝ)| ≤ 1 / 2) := fun hc => h ⟨hc.2, hc.1⟩
      rw [ite_eq_right_iff.mpr fun hc => absurd hc h,
        ite_eq_right_iff.mpr fun hc => absurd hc h']
      simp [ne_comm]
  triangle' x y z := by
    classical
    have hsmall : ∀ u v : Set.Icc (-1 : ℝ) 1,
        |(u : ℝ)| ≤ 1 / 2 → |(v : ℝ)| ≤ 1 / 2 → |(u : ℝ) - (v : ℝ)| ≤ 1 := fun u v hu hv => by
      calc
        |(u : ℝ) - (v : ℝ)| ≤ |(u : ℝ)| + |(v : ℝ)| := abs_sub _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hu hv
        _ = 1 := by norm_num
    by_cases hxz : x = z
    · subst hxz
      have hzero : (if |(x : ℝ)| ≤ 1 / 2 ∧ |(x : ℝ)| ≤ 1 / 2 then |(x : ℝ) - (x : ℝ)|
          else if x ≠ x then 2 else 0) = 0 := by simp
      rw [hzero]
      have hnonneg : ∀ u v : Set.Icc (-1 : ℝ) 1,
          0 ≤ if |(u : ℝ)| ≤ 1 / 2 ∧ |(v : ℝ)| ≤ 1 / 2 then |(u : ℝ) - (v : ℝ)|
              else if u ≠ v then 2 else 0 := fun u v => by
        split_ifs <;> positivity
      exact add_nonneg (hnonneg x y) (hnonneg y x)
    · by_cases hxy : x = y
      · subst hxy; simp
      · by_cases hyz : y = z
        · subst hyz; simp
        · simp only [hxz, hxy, hyz, ne_eq, not_false_eq_true, ↓reduceIte]
          by_cases h_ac : |(x : ℝ)| ≤ 1 / 2 ∧ |(z : ℝ)| ≤ 1 / 2
          · simp only [h_ac, and_self, ↓reduceIte]
            by_cases hy : |(y : ℝ)| ≤ 1 / 2
            · simp only [hy, and_self, ↓reduceIte]
              exact abs_sub_le (x : ℝ) (y : ℝ) (z : ℝ)
            · simp only [hy, and_false, false_and, ↓reduceIte]
              linarith [hsmall x z h_ac.1 h_ac.2]
          · simp only [h_ac, ↓reduceIte]
            by_cases hx : |(x : ℝ)| ≤ 1 / 2
            · have hz : ¬ (|(z : ℝ)| ≤ 1 / 2) := fun hz => h_ac ⟨hx, hz⟩
              simp only [hz, and_false, ↓reduceIte]
              split_ifs <;> linarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
            · simp only [hx, false_and, ↓reduceIte]
              split_ifs <;> linarith [abs_nonneg ((y : ℝ) - (z : ℝ))]
  zero_or_eq_of_zero' := by
    classical
    right
    intro x y h0
    by_contra hxy
    simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte] at h0
    split_ifs at h0 with h
    · exact hxy (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h0)))
    · norm_num at h0

@[simp]
theorem kappaIntervalMetric_apply (x y : Set.Icc (-1 : ℝ) 1) :
    kappaIntervalMetric x y =
      if |(x : ℝ)| ≤ 1 / 2 ∧ |(y : ℝ)| ≤ 1 / 2 then |(x : ℝ) - (y : ℝ)|
      else if x ≠ y then 2 else 0 := by
  classical
  rfl

/-- `κ` belongs to `D \ Q(𝒟([-1, 1]))` (Section 4 Result). -/
theorem kappaIntervalMetric_mem_boundedZeroSpread_not_feasible (𝕜 : Type*) [RCLike 𝕜] :
    kappaIntervalMetric ≠ 0 ∧
    kappaIntervalMetric.IsBounded ∧
    kappaIntervalMetric.pairSpread = 0 ∧
    kappaIntervalMetric ∉ feasibleSet 𝕜 (MetricOrZero (Set.Icc (-1 : ℝ) 1)) := by
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let x₁ : Set.Icc (-1 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hne01 : x₀ ≠ x₁ := by
    intro h
    have hval := congrArg Subtype.val h
    norm_num [x₀, x₁] at hval
  have hk_ne : kappaIntervalMetric ≠ 0 := by
    intro h0
    have hval := congrArg (fun ρ : MetricOrZero (Set.Icc (-1 : ℝ) 1) => ρ x₀ x₁) h0
    simp [kappaIntervalMetric_apply, x₀, x₁] at hval
  have hk_bd : kappaIntervalMetric.IsBounded := by
    rw [MetricOrZero.isBounded_iff]
    refine ⟨2, by norm_num, fun x y => ?_⟩
    rw [kappaIntervalMetric_apply]
    split_ifs with h
    · calc
        |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := abs_sub _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add h.1 h.2
        _ ≤ 2 := by norm_num
    · exact le_rfl
    · norm_num
  have hk_sp : kappaIntervalMetric.pairSpread = 0 := by
    apply le_antisymm _ kappaIntervalMetric.pairSpread_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
    let d : ℝ := 2 * ((n : ℝ) + 1)
    have hd_pos : 0 < d := by positivity
    have hd_ge2 : 2 ≤ d := by
      dsimp [d]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1d_pos : 0 < 1 / d := by positivity
    let y : Set.Icc (-1 : ℝ) 1 := ⟨1 / d, ⟨by linarith, by
      rw [div_le_one hd_pos]; linarith⟩⟩
    have hy_ne : x₀ ≠ y := by
      intro h
      have hval := congrArg Subtype.val h
      dsimp [x₀, y] at hval
      linarith
    have hx₀_abs : |(x₀ : ℝ)| ≤ 1 / 2 := by simp [x₀]
    have hy_abs : |(y : ℝ)| ≤ 1 / 2 := by
      dsimp [y]
      rw [abs_of_pos h1d_pos]
      exact one_div_le_one_div_of_le zero_lt_two hd_ge2
    calc
      kappaIntervalMetric.pairSpread ≤ kappaIntervalMetric x₀ y :=
        kappaIntervalMetric.pairSpread_le_of_ne hy_ne
      _ = 1 / d := by
        rw [kappaIntervalMetric_apply, ite_eq_left_iff.mpr fun hc => absurd ⟨hx₀_abs, hy_abs⟩ hc]
        dsimp [x₀, y]
        rw [zero_sub, abs_neg, abs_of_pos h1d_pos]
      _ ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity)
          (by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) n])
      _ ≤ ε := hn.le
  refine ⟨hk_ne, hk_bd, hk_sp, fun hfeas => ?_⟩
  let ρu : MetricOrZero (Set.Icc (-1 : ℝ) 1) := MetricOrZero.ofMetricSpace
  have : Nontrivial (Set.Icc (-1 : ℝ) 1) := ⟨⟨x₀, x₁, hne01⟩⟩
  have hρu_le : ρu ≤ kappaIntervalMetric := fun x y => by
    rw [MetricOrZero.ofMetricSpace_apply, Subtype.dist_eq, Real.dist_eq, kappaIntervalMetric_apply]
    split_ifs with h hne
    · exact le_rfl
    · calc
        |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (abs_le.mpr x.2) (abs_le.mpr y.2)
        _ = 2 := by norm_num
    · push Not at hne
      subst hne
      simp
  have hρu_mem : ρu ∈ testingSet 𝕜 kappaIntervalMetric :=
    (mem_feasibleSet.mp hfeas).2 _
      (metricOrZero_mem_nonPrimitiveSet_of_ne_zero MetricOrZero.ofMetricSpace_ne_zero) hρu_le
  rcases mem_testingSet.mp hρu_mem with ⟨α, hα, p, hp0, hle⟩
  rw [metricOrZero_primitiveSpace, Set.mem_singleton_iff] at hp0
  subst hp0
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rcases exists_nat_one_div_lt (mul_pos zero_lt_two hα_pos) with ⟨n, hn⟩
  let a : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let b : Set.Icc (-1 : ℝ) 1 := ⟨1 - 1 / ((n : ℝ) + 3), ⟨by
    have hlt : 1 / ((n : ℝ) + 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith, by
    have hpos : 0 < 1 / ((n : ℝ) + 3) := by positivity
    linarith⟩⟩
  have hab : a ≠ b := by
    intro h
    have hval := congrArg Subtype.val h
    dsimp [a, b] at hval
    have hpos : 0 < 1 / ((n : ℝ) + 3) := by positivity
    linarith
  have ha_abs : ¬ (|(a : ℝ)| ≤ 1 / 2) := by
    dsimp [a]
    rw [abs_of_pos zero_lt_one]
    norm_num
  have hle_ab : ‖α‖ * kappaIntervalMetric a b + 0 ≤ ρu a b := hle a b
  have hk_ab : kappaIntervalMetric a b = 2 := by
    rw [kappaIntervalMetric_apply, ite_eq_right_iff.mpr fun hc => absurd hc.1 ha_abs,
      ite_eq_left_iff.mpr fun hc => absurd hab hc]
  have hρu_ab : ρu a b = 1 / ((n : ℝ) + 3) := by
    rw [MetricOrZero.ofMetricSpace_apply, Subtype.dist_eq, Real.dist_eq]
    dsimp [a, b]
    have hsub : (1 : ℝ) - (1 - 1 / ((n : ℝ) + 3)) = 1 / ((n : ℝ) + 3) := by ring
    rw [hsub, abs_of_pos (by positivity)]
  rw [hk_ab, hρu_ab, add_zero] at hle_ab
  have hlt_step : 1 / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 1) := by
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith
  linarith

/-- On `[-1, 1]`, the generator `D` of bounded zero-spread metrics is not orderly independent
(Section 4 Remark). -/
theorem boundedZeroSpread_not_setOrderlyIndependent_Icc (𝕜 : Type*) [RCLike 𝕜] :
    ¬ SetOrderlyIndependent 𝕜
      {ρ : MetricOrZero (Set.Icc (-1 : ℝ) 1) | ρ ≠ 0 ∧ ρ.IsBounded ∧ ρ.pairSpread = 0} := by
  intro hind
  rcases kappaIntervalMetric_mem_boundedZeroSpread_not_feasible 𝕜 with
    ⟨hk_ne, hk_bd, hk_sp, _⟩
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let x₁ : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have hne01 : x₀ ≠ x₁ := fun h => by
    have hval := congrArg Subtype.val h
    norm_num [x₀, x₁] at hval
  have : Nontrivial (Set.Icc (-1 : ℝ) 1) := ⟨⟨x₀, x₁, hne01⟩⟩
  let ρu : MetricOrZero (Set.Icc (-1 : ℝ) 1) := MetricOrZero.ofMetricSpace
  have hρu_ne : ρu ≠ 0 := MetricOrZero.ofMetricSpace_ne_zero
  have hρu_bd : ρu.IsBounded := by
    rw [MetricOrZero.isBounded_iff]
    refine ⟨2, by norm_num, fun x y => ?_⟩
    rw [MetricOrZero.ofMetricSpace_apply, Subtype.dist_eq, Real.dist_eq]
    calc
      |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_le.mpr x.2) (abs_le.mpr y.2)
      _ = 2 := by norm_num
  have hρu_sp : ρu.pairSpread = 0 := by
    apply le_antisymm _ ρu.pairSpread_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
    let y : Set.Icc (-1 : ℝ) 1 := ⟨1 / ((n : ℝ) + 1),
      ⟨by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity], by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩⟩
    have hy_ne : x₀ ≠ y := fun h => by
      have hval := congrArg Subtype.val h
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [x₀, y] at hval
      linarith
    calc
      ρu.pairSpread ≤ ρu x₀ y := ρu.pairSpread_le_of_ne hy_ne
      _ = 1 / ((n : ℝ) + 1) := by
        rw [MetricOrZero.ofMetricSpace_apply, Subtype.dist_eq, Real.dist_eq]
        dsimp [x₀, y]
        rw [zero_sub, abs_neg, abs_of_pos (by positivity)]
      _ ≤ ε := hn.le
  have hρu_le : ρu ≤ kappaIntervalMetric := fun x y => by
    rw [MetricOrZero.ofMetricSpace_apply, Subtype.dist_eq, Real.dist_eq, kappaIntervalMetric_apply]
    split_ifs with h hne
    · exact le_rfl
    · calc
        |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (abs_le.mpr x.2) (abs_le.mpr y.2)
        _ = 2 := by norm_num
    · push Not at hne
      subst hne
      simp
  have hne_rk : ρu ≠ kappaIntervalMetric := by
    intro heq
    have hval := congrArg (fun η : MetricOrZero (Set.Icc (-1 : ℝ) 1) => η x₀ x₁) heq
    rw [MetricOrZero.ofMetricSpace_apply, Subtype.dist_eq, Real.dist_eq, kappaIntervalMetric_apply]
      at hval
    have hx₁_abs : ¬ (|(x₁ : ℝ)| ≤ 1 / 2) := by
      dsimp [x₁]
      rw [abs_of_pos zero_lt_one]
      norm_num
    rw [ite_eq_right_iff.mpr fun hc => absurd hc.2 hx₁_abs,
      ite_eq_left_iff.mpr fun hc => absurd hne01 hc] at hval
    norm_num [x₀, x₁] at hval
  have hind_rk : OrderlyIndependent 𝕜 ρu kappaIntervalMetric :=
    (setOrderlyIndependent_iff.mp hind).2 ⟨hρu_ne, hρu_bd, hρu_sp⟩ ⟨hk_ne, hk_bd, hk_sp⟩ hne_rk
  exact hind_rk.not_le.1 hρu_le

/-- On `[-1, 1]`, the generator `D` of bounded zero-spread metrics is not a basis of
`𝒟([-1, 1]) \ {O}` (Section 4 Remark). -/
theorem boundedZeroSpread_not_isEVSBasis_Icc (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsEVSBasis 𝕜
      {ρ : MetricOrZero (Set.Icc (-1 : ℝ) 1) | ρ ≠ 0 ∧ ρ.IsBounded ∧ ρ.pairSpread = 0} := by
  intro hB
  rcases kappaIntervalMetric_mem_boundedZeroSpread_not_feasible 𝕜 with
    ⟨hk_ne, hk_bd, hk_sp, hk_not_feas⟩
  exact hk_not_feas (hB.subset_feasibleSet ⟨hk_ne, hk_bd, hk_sp⟩)

/-- If a shrinking metric exists on `X` and `Q(𝒟(X))` meets every testing-set equivalence class
in `D`, then `𝒟(X) \ {O}` has a basis `B` with `dim (𝒟(X) \ {O}) = #B` (`t:basis`). -/
theorem exists_isEVSBasis_metricOrZero_of_feasible_meets_classes
    {𝕜 X : Type*} [RCLike 𝕜]
    (hshrink : ∃ d : MetricOrZero X, d ≠ 0 ∧ d.pairSpread = 0)
    (hmeet : ∀ ρ ∈ {ρ : MetricOrZero X | ρ ≠ 0 ∧ ρ.IsBounded ∧ ρ.pairSpread = 0},
      ∃ q ∈ feasibleSet 𝕜 (MetricOrZero X),
        q ∈ {ρ : MetricOrZero X | ρ ≠ 0 ∧ ρ.IsBounded ∧ ρ.pairSpread = 0} ∧
        testingSet 𝕜 q = testingSet 𝕜 ρ) :
    ∃ B : Set (MetricOrZero X),
      IsEVSBasis 𝕜 B ∧ evsNonPrimitiveDim 𝕜 (MetricOrZero X) = #B := by
  have hgen_D := (isGenerator_boundedZeroSpread (𝕜 := 𝕜) hshrink).2
  have hgen_Q : IsGenerator 𝕜 (feasibleSet 𝕜 (MetricOrZero X)) := by
    refine IsGenerator.of_forall_exists_testingSet
      (fun _ hq => (mem_feasibleSet.mp hq).1) fun η hη_np => ?_
    rcases hgen_D.mem_exists_testingSet hη_np with ⟨ρ, hρD, hηρ⟩
    rcases hmeet ρ hρD with ⟨q, hqQ, _, hLq⟩
    exact ⟨q, hqQ, hLq ▸ hηρ⟩
  rcases exists_isEVSBasis_iff_isGenerator_feasibleSet.mpr hgen_Q with ⟨B, hB⟩
  exact ⟨B, hB, evsNonPrimitiveDim_eq_card_of_isEVSBasis hB⟩

/-- Two nonzero metrics `ρ, d` with `L(ρ) = L(d)` induce the same topology on `X` and agree on
metric completeness (Section 4 Remark). -/
theorem metricOrZero_testingSet_eq_equiv_and_complete
    {𝕜 X : Type*} [RCLike 𝕜] {ρ d : MetricOrZero X} (hρ : ρ ≠ 0) (hd : d ≠ 0)
    (hL : testingSet 𝕜 ρ = testingSet 𝕜 d) :
    (ρ.toMetricSpace hρ).toUniformSpace.toTopologicalSpace =
      (d.toMetricSpace hd).toUniformSpace.toTopologicalSpace ∧
    (@CompleteSpace X (ρ.toMetricSpace hρ).toUniformSpace ↔
      @CompleteSpace X (d.toMetricSpace hd).toUniformSpace) := by
  have h := metricOrZero_testingSet_eq_iff_comparingFun_mul_pos (𝕜 := 𝕜) hρ hd
  exact (h.2 (h.1.mp hL)).2.2 (ρ.toMetricSpace hρ) (d.toMetricSpace hd)
    (MetricOrZero.toMetricSpace_dist hρ) (MetricOrZero.toMetricSpace_dist hd)

end CounterexampleAndBasisExistence

end Papers.arxiv_2411_15141
end
