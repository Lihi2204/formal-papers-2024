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
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Comparing Function and Metric Comparability

Formalizes Section 5 of `arXiv:2411.15141`:
- nonemptiness and boundedness of the comparing spectrum $\sigma_x(y)$ in a topological
  exponential vector space (`p:specbdd`), and nonnegativity of the comparing function $C_x(y)$;
- the fundamental inequality $C_x(y) x \leq y$ for nonzero homogeneous elements in a zero-primitive
  topological exponential vector space (`p:leq`);
- characterization of testing-set membership $y \in L(x) \iff C_x(y) > 0$ and the five-part
  characterization of orderly dependence, orderly independence, testing-set inclusions,
  equality, and incomparability via $C_x(y)$ and $C_y(x)$ (`t:Cxy`);
- the explicit infimum formula $C_d(\rho) = \inf_{x \neq y} \rho(x, y) / d(x, y)$ on
  $\mathcal{D}(\mathbf{X})$, topological and completeness equivalence when $L(\rho) = L(d)$,
  and applications to the discrete metric, the usual metric on $\mathbb{R}$, and the truncated
  metric $\rho_{\min}(x, y) = \min\{1, \rho(x, y)\}$.

## Main declarations

- `zero_mem_comparingSpectrum`, `comparingFun_nonneg`, `comparingSpectrum_bddAbove`: basic
  spectrum properties and boundedness (`p:specbdd`).
- `comparingFun_smul_le`: $C_x(y) x \leq y$ for nonzero homogeneous `x` (`p:leq`).
- `mem_testingSet_iff_comparingFun_pos`, `orderlyDependent_iff_comparingFun_pos`,
  `orderlyIndependent_iff_comparingFun_eq_zero`, `comparingFun_pos_iff_testingSet_subset`,
  `testingSet_eq_iff_comparingFun_mul_pos`, `comparingFun_eq_zero_iff_testingSet_incomparable`:
  characterizations of testing sets and orderly dependence (`t:Cxy`).
- `metricOrZero_comparingFun_eq_sInf`, `metricOrZero_testingSet_eq_iff_comparingFun_mul_pos`:
  comparing function formula and bi-Lipschitz topological/completeness equivalence on
  `MetricOrZero X`.
- `MetricOrZero.truncateOne`, `comparingFun_discrete_ofMetricSpace_real`,
  `comparingFun_ofMetricSpace_discrete_real`, `orderlyIndependent_discrete_ofMetricSpace_real`,
  `comparingFun_truncateOne_mul_pos`, `orderlyDependent_truncateOne`: truncated metric and
  applications to standard metrics.

## Source correspondence

- `main.tex`: Section 5 (`p:specbdd`, `p:leq`, `t:Cxy`, and the
  subsequent results on $\mathcal{D}(\mathbf{X})$).
-/

public section

namespace Papers.arxiv_2411_15141

open Filter Topology

attribute [local simp] ExponentialVectorSpace.one_smul ExponentialVectorSpace.smul_eq_zero_iff
attribute [local instance] TopologicalEVS.continuousAdd TopologicalEVS.continuousSMul
  TopologicalEVS.orderClosedTopology
section AbstractComparingFunction

/-- In a zero-primitive exponential vector space, `0` belongs to `comparingSpectrum 𝕜 x y`. -/
theorem zero_mem_comparingSpectrum {𝕜 X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    (hzp : IsZeroPrimitive 𝕜 X) (x y : X) :
    (0 : 𝕜) ∈ comparingSpectrum 𝕜 x y := by
  rw [mem_comparingSpectrum, zero_smul_evs]
  exact hzp.zero_le y

/-- In a zero-primitive exponential vector space, `comparingSpectrum 𝕜 x y` is nonempty. -/
theorem comparingSpectrum_nonempty {𝕜 X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    (hzp : IsZeroPrimitive 𝕜 X) (x y : X) :
    (comparingSpectrum 𝕜 x y).Nonempty :=
  ⟨0, zero_mem_comparingSpectrum hzp x y⟩

/-- The comparing function `comparingFun 𝕜 x y` is always nonnegative. -/
theorem comparingFun_nonneg {𝕜 X : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 X]
    (x y : X) : 0 ≤ comparingFun 𝕜 x y := by
  rw [comparingFun_def]
  apply Real.sSup_nonneg
  rintro r ⟨α, _, rfl⟩
  exact norm_nonneg α

/-- In a topological exponential vector space, the comparing spectrum `σ_x(y)` is bounded in
norm whenever `x ≠ 0` (`p:specbdd`). -/
theorem comparingSpectrum_bddAbove {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X] {x : X} (hx : x ≠ 0) (y : X) :
    BddAbove (norm '' comparingSpectrum 𝕜 x y) := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike ℝ 𝕜
  by_contra hunbdd
  have hex : ∀ n : ℕ, ∃ α ∈ comparingSpectrum 𝕜 x y, (n : ℝ) < ‖α‖ := by
    intro n
    rw [bddAbove_def] at hunbdd
    push Not at hunbdd
    rcases hunbdd (n : ℝ) with ⟨r, ⟨α, hα, rfl⟩, hr⟩
    exact ⟨α, hα, hr⟩
  choose α hα_mem hα_gt using hex
  have hr_pos : ∀ n : ℕ, 0 < ‖α n‖ := fun n =>
    lt_of_le_of_lt (Nat.cast_nonneg n) (hα_gt n)
  let u : ℕ → 𝕜 := fun n => ((‖α n‖ : 𝕜))⁻¹ * α n
  have hu_mem : ∀ n : ℕ, u n ∈ Metric.sphere (0 : 𝕜) 1 := by
    intro n
    rw [mem_sphere_zero_iff_norm]
    simp only [u, norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_mul_cancel₀ (hr_pos n).ne'
  rcases (isCompact_sphere (0 : 𝕜) 1).isSeqCompact hu_mem with ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_lim⟩
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hu₀_mem
    exact zero_ne_one hu₀_mem
  have hle_seq : ∀ n : ℕ, u (φ n) • x ≤ ((‖α (φ n)‖ : 𝕜))⁻¹ • y := by
    intro n
    have h1 := ExponentialVectorSpace.smul_le_smul
      (mem_comparingSpectrum.mp (hα_mem (φ n))) ((‖α (φ n)‖ : 𝕜))⁻¹
    rwa [← ExponentialVectorSpace.mul_smul] at h1
  have hlhs : Tendsto (fun n => u (φ n) • x) atTop (𝓝 (u₀ • x)) :=
    hφ_lim.smul_const x
  have hnorm_tendsto : Tendsto (fun n => ‖α (φ n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hα_gt (φ n)).le)
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
  have hinv_real : Tendsto (fun n => (‖α (φ n)‖)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hnorm_tendsto
  have hinv_field : Tendsto (fun n => ((‖α (φ n)‖ : 𝕜))⁻¹) atTop (𝓝 (0 : 𝕜)) := by
    have hcast : Tendsto (fun n => (((‖α (φ n)‖)⁻¹ : ℝ) : 𝕜)) atTop (𝓝 (((0 : ℝ) : 𝕜))) :=
      (RCLike.continuous_ofReal.tendsto 0).comp hinv_real
    simpa only [RCLike.ofReal_inv, RCLike.ofReal_zero] using hcast
  have hrhs : Tendsto (fun n => ((‖α (φ n)‖ : 𝕜))⁻¹ • y) atTop (𝓝 (0 : X)) := by
    simpa only [zero_smul_evs] using hinv_field.smul_const y
  have hu₀_le : u₀ • x ≤ 0 := le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle_seq)
  have hu₀_eq : u₀ • x = 0 :=
    mem_primitiveSpace.mp (zero_mem_primitiveSpace (K := 𝕜)) (u₀ • x) hu₀_le
  rcases (ExponentialVectorSpace.smul_eq_zero_iff u₀ x).mp hu₀_eq with h0 | hx0
  · exact hu₀_ne h0
  · exact hx hx0

/-- In a zero-primitive topological exponential vector space, `C_x(y) • x ≤ y` for any nonzero
homogeneous element `x` and any `y` (`p:leq`). -/
theorem comparingFun_smul_le {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X]
    (hzp : IsZeroPrimitive 𝕜 X) {x : X} (hx : x ≠ 0)
    (hhom : IsHomogeneousElem 𝕜 x) (y : X) :
    (comparingFun 𝕜 x y : 𝕜) • x ≤ y := by
  let S : Set ℝ := norm '' comparingSpectrum 𝕜 x y
  have hS_ne : S.Nonempty := (comparingSpectrum_nonempty hzp x y).image norm
  have hS_bdd : BddAbove S := comparingSpectrum_bddAbove hx y
  have hc_mem : comparingFun 𝕜 x y ∈ closure S := by
    rw [comparingFun_def]
    exact csSup_mem_closure hS_ne hS_bdd
  rcases mem_closure_iff_seq_limit.mp hc_mem with ⟨r, hr_mem, hr_lim⟩
  choose α hα_mem hα_norm using hr_mem
  have hle_seq : ∀ n : ℕ, (r n : 𝕜) • x ≤ y := by
    intro n
    rw [← hα_norm n, ← isHomogeneousElem_iff.mp hhom (α n)]
    exact mem_comparingSpectrum.mp (hα_mem n)
  have hcast_lim : Tendsto (fun n => (r n : 𝕜)) atTop (𝓝 ((comparingFun 𝕜 x y : 𝕜))) :=
    (RCLike.continuous_ofReal.tendsto (comparingFun 𝕜 x y)).comp hr_lim
  have hlhs_lim : Tendsto (fun n => (r n : 𝕜) • x) atTop (𝓝 ((comparingFun 𝕜 x y : 𝕜) • x)) :=
    hcast_lim.smul_const x
  exact le_of_tendsto hlhs_lim (Eventually.of_forall hle_seq)

/-- In a zero-primitive homogeneous topological exponential vector space, `y ∈ L(x)` iff
`C_x(y) > 0` for any `x ≠ 0` (Section 5 Result). -/
theorem mem_testingSet_iff_comparingFun_pos {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X]
    (hzp : IsZeroPrimitive 𝕜 X) (hhom : IsHomogeneousEVS 𝕜 X) {x : X} (hx : x ≠ 0) (y : X) :
    y ∈ testingSet 𝕜 x ↔ 0 < comparingFun 𝕜 x y := by
  constructor
  · intro hy
    rcases mem_testingSet.mp hy with ⟨α, hα, p, hp, hle⟩
    have hp0 : p = 0 := by
      rw [hzp.primitiveSpace_eq_singleton] at hp
      exact hp
    subst hp0
    rw [add_zero] at hle
    have hmem : ‖α‖ ∈ norm '' comparingSpectrum 𝕜 x y :=
      ⟨α, mem_comparingSpectrum.mpr hle, rfl⟩
    have hle_sup : ‖α‖ ≤ comparingFun 𝕜 x y := by
      rw [comparingFun_def]
      exact le_csSup (comparingSpectrum_bddAbove hx y) hmem
    exact lt_of_lt_of_le (norm_pos_iff.mpr hα) hle_sup
  · intro hc
    rw [mem_testingSet]
    refine ⟨(comparingFun 𝕜 x y : 𝕜), RCLike.ofReal_ne_zero.mpr hc.ne', 0,
      zero_mem_primitiveSpace (K := 𝕜), ?_⟩
    rw [add_zero]
    exact comparingFun_smul_le hzp hx (isHomogeneousEVS_iff.mp hhom x) y

private theorem mem_testingSet_self {K X : Type*} [Field K] [ExponentialVectorSpace K X]
    (x : X) : x ∈ testingSet K x := by
  rw [mem_testingSet]
  refine ⟨1, one_ne_zero, 0, zero_mem_primitiveSpace (K := K), ?_⟩
  rw [ExponentialVectorSpace.one_smul, add_zero]

private theorem testingSet_subset_of_mem {K X : Type*} [Field K] [ExponentialVectorSpace K X]
    {x y : X} (hy : y ∈ testingSet K x) : testingSet K y ⊆ testingSet K x := by
  rcases mem_testingSet.mp hy with ⟨α, hα, p, hp, hxy⟩
  intro z hz
  rcases mem_testingSet.mp hz with ⟨β, hβ, q, hq, hyz⟩
  rw [mem_testingSet]
  refine ⟨β * α, mul_ne_zero hβ hα, β • p + q,
    add_mem_primitiveSpace (smul_mem_primitiveSpace β hp) hq, ?_⟩
  calc
    (β * α) • x + (β • p + q)
      = (β • (α • x) + β • p) + q := by
          rw [ExponentialVectorSpace.mul_smul, add_assoc]
    _ = β • (α • x + p) + q := by
          rw [← ExponentialVectorSpace.smul_add]
    _ ≤ β • y + q :=
          ExponentialVectorSpace.add_le_add_right (ExponentialVectorSpace.smul_le_smul hxy β) q
    _ ≤ z := hyz

private theorem mem_testingSet_iff_testingSet_subset {K X : Type*} [Field K]
    [ExponentialVectorSpace K X] (x y : X) :
    y ∈ testingSet K x ↔ testingSet K y ⊆ testingSet K x :=
  ⟨testingSet_subset_of_mem, fun hsub => hsub (mem_testingSet_self y)⟩

/-- In a zero-primitive homogeneous topological exponential vector space, two nonzero elements
`x, y` are orderly dependent iff `C_x(y) > 0` or `C_y(x) > 0` (`t:Cxy(i)`). -/
theorem orderlyDependent_iff_comparingFun_pos {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X]
    (hzp : IsZeroPrimitive 𝕜 X) (hhom : IsHomogeneousEVS 𝕜 X)
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    OrderlyDependent 𝕜 x y ↔ 0 < comparingFun 𝕜 x y ∨ 0 < comparingFun 𝕜 y x := by
  rw [orderlyDependent_iff, mem_testingSet_iff_comparingFun_pos hzp hhom hy x,
    mem_testingSet_iff_comparingFun_pos hzp hhom hx y, or_comm]

/-- In a zero-primitive homogeneous topological exponential vector space, two nonzero elements
`x, y` are orderly independent iff `C_x(y) = 0` and `C_y(x) = 0` (`t:Cxy(ii)`). -/
theorem orderlyIndependent_iff_comparingFun_eq_zero {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X]
    (hzp : IsZeroPrimitive 𝕜 X) (hhom : IsHomogeneousEVS 𝕜 X)
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    OrderlyIndependent 𝕜 x y ↔ comparingFun 𝕜 x y = 0 ∧ comparingFun 𝕜 y x = 0 := by
  rw [orderlyIndependent_iff, mem_testingSet_iff_comparingFun_pos hzp hhom hy x,
    mem_testingSet_iff_comparingFun_pos hzp hhom hx y, and_comm]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨le_antisymm (not_lt.mp h1) (comparingFun_nonneg x y),
      le_antisymm (not_lt.mp h2) (comparingFun_nonneg y x)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

/-- In a zero-primitive homogeneous topological exponential vector space, for nonzero `x` and any
`y`, `C_x(y) > 0 ↔ y ∈ L(x) ↔ L(y) ⊆ L(x)` (`t:Cxy(iii)`). -/
theorem comparingFun_pos_iff_testingSet_subset {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X]
    (hzp : IsZeroPrimitive 𝕜 X) (hhom : IsHomogeneousEVS 𝕜 X)
    {x : X} (hx : x ≠ 0) (y : X) :
    (0 < comparingFun 𝕜 x y ↔ y ∈ testingSet 𝕜 x) ∧
      (y ∈ testingSet 𝕜 x ↔ testingSet 𝕜 y ⊆ testingSet 𝕜 x) :=
  ⟨(mem_testingSet_iff_comparingFun_pos hzp hhom hx y).symm,
    mem_testingSet_iff_testingSet_subset x y⟩

/-- In a zero-primitive homogeneous topological exponential vector space, for nonzero `x, y`,
`L(x) = L(y)` iff `C_x(y) * C_y(x) > 0` (`t:Cxy(iv)`). -/
theorem testingSet_eq_iff_comparingFun_mul_pos {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X]
    (hzp : IsZeroPrimitive 𝕜 X) (hhom : IsHomogeneousEVS 𝕜 X)
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    testingSet 𝕜 x = testingSet 𝕜 y ↔ 0 < comparingFun 𝕜 x y * comparingFun 𝕜 y x := by
  have hxy := comparingFun_pos_iff_testingSet_subset hzp hhom hx y
  have hyx := comparingFun_pos_iff_testingSet_subset hzp hhom hy x
  rw [Set.Subset.antisymm_iff, and_comm, ← hxy.2, ← hxy.1, ← hyx.2, ← hyx.1]
  constructor
  · rintro ⟨h1, h2⟩
    exact mul_pos h1 h2
  · intro hmul
    have h1 : comparingFun 𝕜 x y ≠ 0 := left_ne_zero_of_mul hmul.ne'
    have h2 : comparingFun 𝕜 y x ≠ 0 := right_ne_zero_of_mul hmul.ne'
    exact ⟨lt_of_le_of_ne (comparingFun_nonneg x y) h1.symm,
      lt_of_le_of_ne (comparingFun_nonneg y x) h2.symm⟩

/-- In a zero-primitive homogeneous topological exponential vector space, for nonzero `x, y`,
`C_x(y) = 0` and `C_y(x) = 0` iff `L(x)` and `L(y)` are incomparable (`t:Cxy(v)`). -/
theorem comparingFun_eq_zero_iff_testingSet_incomparable {𝕜 X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X]
    (hzp : IsZeroPrimitive 𝕜 X) (hhom : IsHomogeneousEVS 𝕜 X)
    {x y : X} (hx : x ≠ 0) (hy : y ≠ 0) :
    (comparingFun 𝕜 x y = 0 ∧ comparingFun 𝕜 y x = 0) ↔
      (¬(testingSet 𝕜 x ⊆ testingSet 𝕜 y) ∧ ¬(testingSet 𝕜 y ⊆ testingSet 𝕜 x)) := by
  rw [← orderlyIndependent_iff_comparingFun_eq_zero hzp hhom hx hy, orderlyIndependent_iff,
    mem_testingSet_iff_testingSet_subset y x, mem_testingSet_iff_testingSet_subset x y]

end AbstractComparingFunction

section MetricComparingFunction

private theorem metricOrZero_isZeroPrimitive {𝕜 X : Type*} [RCLike 𝕜] :
    IsZeroPrimitive 𝕜 (MetricOrZero X) :=
  isZeroPrimitive_iff.mpr metricOrZero_primitiveSet

private theorem metricOrZero_isHomogeneousEVS {𝕜 X : Type*} [RCLike 𝕜] :
    IsHomogeneousEVS 𝕜 (MetricOrZero X) :=
  isHomogeneousEVS_iff.mpr fun ρ => isHomogeneousElem_iff.mpr (metricOrZero_homogeneous ρ)

/-- On `MetricOrZero X`, for any nonzero metric `d` and any `ρ`, the comparing function `C_d(ρ)`
equals `inf_{x ≠ y} ρ(x, y) / d(x, y)` (Section 5 Theorem). -/
theorem metricOrZero_comparingFun_eq_sInf {𝕜 X : Type*} [RCLike 𝕜]
    {d : MetricOrZero X} (hd : d ≠ 0) (ρ : MetricOrZero X) :
    comparingFun 𝕜 d ρ = sInf {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ρ x y / d x y} := by
  have : Nontrivial X := d.nontrivial_of_ne_zero hd
  let S : Set ℝ := {r : ℝ | ∃ x y : X, x ≠ y ∧ r = ρ x y / d x y}
  have hS_ne : S.Nonempty := by
    rcases exists_pair_ne X with ⟨x₀, y₀, h₀⟩
    exact ⟨ρ x₀ y₀ / d x₀ y₀, x₀, y₀, h₀, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, y, _, rfl⟩
    exact div_nonneg (ρ.nonneg x y) (d.nonneg x y)
  apply le_antisymm
  · rw [comparingFun_def]
    refine csSup_le ((comparingSpectrum_nonempty metricOrZero_isZeroPrimitive d ρ).image norm) ?_
    rintro r ⟨α, hα, rfl⟩
    refine le_csInf hS_ne ?_
    rintro q ⟨x, y, hxy, rfl⟩
    have hle : ‖α‖ * d x y ≤ ρ x y := mem_comparingSpectrum.mp hα x y
    exact (le_div_iff₀ (d.pos_of_ne hd hxy)).mpr hle
  · set s : ℝ := sInf S
    have hs_nonneg : 0 ≤ s := by
      apply Real.sInf_nonneg
      rintro r ⟨x, y, _, rfl⟩
      exact div_nonneg (ρ.nonneg x y) (d.nonneg x y)
    have hs_spec : (s : 𝕜) ∈ comparingSpectrum 𝕜 d ρ := by
      rw [mem_comparingSpectrum]
      intro x y
      by_cases hxy : x = y
      · subst hxy
        simp
      · have hs_le : s ≤ ρ x y / d x y := csInf_le hS_bdd ⟨x, y, hxy, rfl⟩
        have hmul : s * d x y ≤ ρ x y := (le_div_iff₀ (d.pos_of_ne hd hxy)).mp hs_le
        simpa [RCLike.norm_ofReal, abs_of_nonneg hs_nonneg] using hmul
    have hs_norm : ‖(s : 𝕜)‖ = s := by
      rw [RCLike.norm_ofReal, abs_of_nonneg hs_nonneg]
    calc
      s = ‖(s : 𝕜)‖ := hs_norm.symm
      _ ≤ comparingFun 𝕜 d ρ := by
        rw [comparingFun_def]
        exact le_csSup (comparingSpectrum_bddAbove hd ρ) ⟨(s : 𝕜), hs_spec, rfl⟩

private theorem metricSpace_toUniformSpace_eq_of_bilipschitz {X : Type*}
    {ρ d : MetricOrZero X} (mρ : MetricSpace X) (md : MetricSpace X)
    (hmρ : ∀ x y : X, @dist X mρ.toDist x y = ρ x y)
    (hmd : ∀ x y : X, @dist X md.toDist x y = d x y)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h1 : ∀ x y : X, c₁ * ρ x y ≤ d x y) (h2 : ∀ x y : X, d x y ≤ c₂ * ρ x y) :
    mρ.toUniformSpace = md.toUniformSpace := by
  refine UniformSpace.ext (Filter.ext fun S => ?_)
  rw [@Metric.mem_uniformity_dist X mρ.toPseudoMetricSpace,
    @Metric.mem_uniformity_dist X md.toPseudoMetricSpace]
  constructor
  · rintro ⟨ε, hε, hS⟩
    refine ⟨c₁ * ε, mul_pos hc₁ hε, fun {a b} hab => hS ?_⟩
    rw [hmd] at hab
    rw [hmρ]
    have hlt : c₁ * ρ a b < c₁ * ε := lt_of_le_of_lt (h1 a b) hab
    exact lt_of_mul_lt_mul_left hlt hc₁.le
  · rintro ⟨ε, hε, hS⟩
    refine ⟨ε / c₂, div_pos hε hc₂, fun {a b} hab => hS ?_⟩
    rw [hmρ] at hab
    rw [hmd]
    have hlt : c₂ * ρ a b < ε := by
      have hmul := (lt_div_iff₀ hc₂).mp hab
      linarith
    exact lt_of_le_of_lt (h2 a b) hlt

/-- For nonzero metrics `ρ, d` on a nontrivial set `X`, `L(ρ) = L(d)` iff
`C_ρ(d) * C_d(ρ) > 0`; moreover, when this holds, `C_ρ(d) • ρ ≤ d` and
`d ≤ C_d(ρ)⁻¹ • ρ`, so any metric spaces realizing `ρ` and `d` induce the same topology
and agree on completeness (Section 5 Remark). -/
theorem metricOrZero_testingSet_eq_iff_comparingFun_mul_pos {𝕜 X : Type*} [RCLike 𝕜]
    {ρ d : MetricOrZero X} (hρ : ρ ≠ 0) (hd : d ≠ 0) :
    (testingSet 𝕜 ρ = testingSet 𝕜 d ↔ 0 < comparingFun 𝕜 ρ d * comparingFun 𝕜 d ρ) ∧
      (0 < comparingFun 𝕜 ρ d * comparingFun 𝕜 d ρ →
        (comparingFun 𝕜 ρ d : 𝕜) • ρ ≤ d ∧
          d ≤ ((comparingFun 𝕜 d ρ : 𝕜))⁻¹ • ρ ∧
          ∀ (mρ md : MetricSpace X),
            (∀ x y : X, @dist X mρ.toDist x y = ρ x y) →
            (∀ x y : X, @dist X md.toDist x y = d x y) →
            mρ.toUniformSpace.toTopologicalSpace = md.toUniformSpace.toTopologicalSpace ∧
              (@CompleteSpace X mρ.toUniformSpace ↔ @CompleteSpace X md.toUniformSpace)) := by
  refine ⟨testingSet_eq_iff_comparingFun_mul_pos metricOrZero_isZeroPrimitive
    metricOrZero_isHomogeneousEVS hρ hd, fun hmul => ?_⟩
  have h1_ne : comparingFun 𝕜 ρ d ≠ 0 := left_ne_zero_of_mul hmul.ne'
  have h2_ne : comparingFun 𝕜 d ρ ≠ 0 := right_ne_zero_of_mul hmul.ne'
  have hc₁ : 0 < comparingFun 𝕜 ρ d :=
    lt_of_le_of_ne (comparingFun_nonneg ρ d) h1_ne.symm
  have hc₂ : 0 < comparingFun 𝕜 d ρ :=
    lt_of_le_of_ne (comparingFun_nonneg d ρ) h2_ne.symm
  have hle₁ : (comparingFun 𝕜 ρ d : 𝕜) • ρ ≤ d :=
    comparingFun_smul_le metricOrZero_isZeroPrimitive hρ
      (isHomogeneousEVS_iff.mp metricOrZero_isHomogeneousEVS ρ) d
  have hle₂_raw : (comparingFun 𝕜 d ρ : 𝕜) • d ≤ ρ :=
    comparingFun_smul_le metricOrZero_isZeroPrimitive hd
      (isHomogeneousEVS_iff.mp metricOrZero_isHomogeneousEVS d) ρ
  have hle₂ : d ≤ ((comparingFun 𝕜 d ρ : 𝕜))⁻¹ • ρ := by
    have step := ExponentialVectorSpace.smul_le_smul hle₂_raw ((comparingFun 𝕜 d ρ : 𝕜))⁻¹
    rw [← ExponentialVectorSpace.mul_smul,
      inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr h2_ne), ExponentialVectorSpace.one_smul] at step
    exact step
  refine ⟨hle₁, hle₂, fun mρ md hmρ hmd => ?_⟩
  have h_unif : mρ.toUniformSpace = md.toUniformSpace := by
    refine metricSpace_toUniformSpace_eq_of_bilipschitz mρ md hmρ hmd hc₁ (inv_pos.mpr hc₂) ?_ ?_
    · intro x y
      have hxy := hle₁ x y
      rw [MetricOrZero.smul_apply, RCLike.norm_ofReal, abs_of_nonneg hc₁.le] at hxy
      exact hxy
    · intro x y
      have hxy := hle₂ x y
      rw [MetricOrZero.smul_apply, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hc₂.le] at hxy
      exact hxy
  exact ⟨congrArg (fun u : UniformSpace X => u.toTopologicalSpace) h_unif, by rw [h_unif]⟩

/-- The truncated metric `ρ_min(x, y) := min 1 (ρ x y)` in `𝒟(X)` (`t:min`, Section 5). -/
@[expose]
def MetricOrZero.truncateOne {X : Type*} (ρ : MetricOrZero X) : MetricOrZero X where
  toFun x y := min 1 (ρ x y)
  nonneg' x y := le_min zero_le_one (ρ.nonneg x y)
  self' x := by simp
  symm' x y := by rw [ρ.symm x y]
  triangle' x y z := by
    rcases le_total 1 (ρ x y) with hxy | hxy
    · calc
        min 1 (ρ x z) ≤ 1 := min_le_left 1 _
        _ = min 1 (ρ x y) := (min_eq_left hxy).symm
        _ ≤ min 1 (ρ x y) + min 1 (ρ y z) :=
          le_add_of_nonneg_right (le_min zero_le_one (ρ.nonneg y z))
    · rcases le_total 1 (ρ y z) with hyz | hyz
      · calc
          min 1 (ρ x z) ≤ 1 := min_le_left 1 _
          _ = min 1 (ρ y z) := (min_eq_left hyz).symm
          _ ≤ min 1 (ρ x y) + min 1 (ρ y z) :=
            le_add_of_nonneg_left (le_min zero_le_one (ρ.nonneg x y))
      · calc
          min 1 (ρ x z) ≤ ρ x z := min_le_right 1 _
          _ ≤ ρ x y + ρ y z := ρ.triangle x y z
          _ = min 1 (ρ x y) + min 1 (ρ y z) := by
            rw [min_eq_right hxy, min_eq_right hyz]
  zero_or_eq_of_zero' := by
    by_cases hρ : ρ = 0
    · left; intro x y; simp [hρ]
    · right
      intro x y hmin
      have h0 : ρ x y = 0 :=
        (min_eq_iff.mp hmin).elim (fun h => absurd h.1 one_ne_zero) (fun h => h.1)
      exact ρ.eq_of_apply_eq_zero hρ h0

@[simp]
theorem MetricOrZero.truncateOne_apply {X : Type*} (ρ : MetricOrZero X) (x y : X) :
    ρ.truncateOne x y = min 1 (ρ x y) :=
  rfl

theorem MetricOrZero.truncateOne_ne_zero {X : Type*} {ρ : MetricOrZero X} (hρ : ρ ≠ 0) :
    ρ.truncateOne ≠ 0 := by
  intro h0
  apply hρ
  ext x y
  have hmin : min 1 (ρ x y) = 0 := congrArg (fun η : MetricOrZero X => η x y) h0
  exact (min_eq_iff.mp hmin).elim (fun h => absurd h.1 one_ne_zero) (fun h => h.1)

theorem MetricOrZero.truncateOne_isBounded {X : Type*} (ρ : MetricOrZero X) :
    ρ.truncateOne.IsBounded := by
  refine MetricOrZero.isBounded_discrete.mono fun x y => ?_
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [MetricOrZero.truncateOne_apply, MetricOrZero.discrete_apply_of_ne hxy]
    exact min_le_left 1 _

theorem MetricOrZero.truncateOne_le {X : Type*} (ρ : MetricOrZero X) :
    ρ.truncateOne ≤ ρ :=
  fun _ _ => min_le_right 1 _

/-- On `ℝ`, `C_{ρ_d}(ρ_u) = 0` (Section 5 Result (i)). -/
theorem comparingFun_discrete_ofMetricSpace_real (𝕜 : Type*) [RCLike 𝕜] :
    comparingFun 𝕜 (MetricOrZero.discrete ℝ) (MetricOrZero.ofMetricSpace (X := ℝ)) = 0 := by
  rw [metricOrZero_comparingFun_eq_sInf MetricOrZero.discrete_ne_zero]
  set S : Set ℝ := {r : ℝ | ∃ x y : ℝ, x ≠ y ∧
    r = (MetricOrZero.ofMetricSpace (X := ℝ)) x y / MetricOrZero.discrete ℝ x y}
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, y, _, rfl⟩
    exact div_nonneg ((MetricOrZero.ofMetricSpace (X := ℝ)).nonneg x y)
      ((MetricOrZero.discrete ℝ).nonneg x y)
  have h_nonneg : 0 ≤ sInf S := by
    apply Real.sInf_nonneg
    rintro r ⟨x, y, _, rfl⟩
    exact div_nonneg ((MetricOrZero.ofMetricSpace (X := ℝ)).nonneg x y)
      ((MetricOrZero.discrete ℝ).nonneg x y)
  by_contra hne
  have hpos : 0 < sInf S := lt_of_le_of_ne h_nonneg (Ne.symm hne)
  have hxy : (0 : ℝ) ≠ sInf S / 2 := (half_pos hpos).ne
  have hmem : (sInf S / 2) ∈ S := by
    refine ⟨0, sInf S / 2, hxy, ?_⟩
    rw [MetricOrZero.ofMetricSpace_apply, MetricOrZero.discrete_apply_of_ne hxy, div_one,
      Real.dist_eq, zero_sub, abs_neg, abs_of_pos (half_pos hpos)]
  have hle : sInf S ≤ sInf S / 2 := csInf_le hS_bdd hmem
  linarith

/-- On `ℝ`, `C_{ρ_u}(ρ_d) = 0` (Section 5 Result (i)). -/
theorem comparingFun_ofMetricSpace_discrete_real (𝕜 : Type*) [RCLike 𝕜] :
    comparingFun 𝕜 (MetricOrZero.ofMetricSpace (X := ℝ)) (MetricOrZero.discrete ℝ) = 0 := by
  rw [metricOrZero_comparingFun_eq_sInf MetricOrZero.ofMetricSpace_ne_zero]
  set S : Set ℝ := {r : ℝ | ∃ x y : ℝ, x ≠ y ∧
    r = MetricOrZero.discrete ℝ x y / (MetricOrZero.ofMetricSpace (X := ℝ)) x y}
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, y, _, rfl⟩
    exact div_nonneg ((MetricOrZero.discrete ℝ).nonneg x y)
      ((MetricOrZero.ofMetricSpace (X := ℝ)).nonneg x y)
  have h_nonneg : 0 ≤ sInf S := by
    apply Real.sInf_nonneg
    rintro r ⟨x, y, _, rfl⟩
    exact div_nonneg ((MetricOrZero.discrete ℝ).nonneg x y)
      ((MetricOrZero.ofMetricSpace (X := ℝ)).nonneg x y)
  by_contra hne
  have hpos : 0 < sInf S := lt_of_le_of_ne h_nonneg (Ne.symm hne)
  have hy_pos : 0 < 2 / sInf S := div_pos zero_lt_two hpos
  have hxy : (0 : ℝ) ≠ 2 / sInf S := hy_pos.ne
  have hmem : (sInf S / 2) ∈ S := by
    refine ⟨0, 2 / sInf S, hxy, ?_⟩
    rw [MetricOrZero.discrete_apply_of_ne hxy, MetricOrZero.ofMetricSpace_apply,
      Real.dist_eq, zero_sub, abs_neg, abs_of_pos hy_pos, one_div_div]
  have hle : sInf S ≤ sInf S / 2 := csInf_le hS_bdd hmem
  linarith

/-- The discrete metric and the usual metric on `ℝ` are orderly independent via comparing
functions (Section 5 Result (i)). -/
theorem orderlyIndependent_discrete_ofMetricSpace_real (𝕜 : Type*) [RCLike 𝕜] :
    OrderlyIndependent 𝕜 (MetricOrZero.discrete ℝ) (MetricOrZero.ofMetricSpace (X := ℝ)) :=
  (orderlyIndependent_iff_comparingFun_eq_zero metricOrZero_isZeroPrimitive
    metricOrZero_isHomogeneousEVS MetricOrZero.discrete_ne_zero
    MetricOrZero.ofMetricSpace_ne_zero).mpr
    ⟨comparingFun_discrete_ofMetricSpace_real 𝕜, comparingFun_ofMetricSpace_discrete_real 𝕜⟩

/-- For any bounded nonzero metric `ρ`, `C_{ρ_min}(ρ) * C_ρ(ρ_min) > 0` (Section 5 Result (ii)). -/
theorem comparingFun_truncateOne_mul_pos {𝕜 X : Type*} [RCLike 𝕜]
    {ρ : MetricOrZero X} (hρ : ρ ≠ 0) (hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : X, ρ x y ≤ M) :
    0 < comparingFun 𝕜 ρ.truncateOne ρ * comparingFun 𝕜 ρ ρ.truncateOne := by
  have : Nontrivial X := ρ.nontrivial_of_ne_zero hρ
  have hc1_ge : 1 ≤ comparingFun 𝕜 ρ.truncateOne ρ := by
    rw [metricOrZero_comparingFun_eq_sInf (MetricOrZero.truncateOne_ne_zero hρ)]
    rcases exists_pair_ne X with ⟨x₀, y₀, h₀⟩
    refine le_csInf ⟨ρ x₀ y₀ / ρ.truncateOne x₀ y₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro r ⟨x, y, hxy, rfl⟩
    have hpos_min : 0 < ρ.truncateOne x y :=
      lt_min zero_lt_one (ρ.pos_of_ne hρ hxy)
    exact (one_le_div hpos_min).mpr (ρ.truncateOne_le x y)
  rcases hbd with ⟨M, _, hM⟩
  let M' : ℝ := max 1 M
  have hM'_one : 1 ≤ M' := le_max_left 1 M
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one hM'_one
  have hc2_ge : M'⁻¹ ≤ comparingFun 𝕜 ρ ρ.truncateOne := by
    rw [metricOrZero_comparingFun_eq_sInf hρ]
    rcases exists_pair_ne X with ⟨x₀, y₀, h₀⟩
    refine le_csInf ⟨ρ.truncateOne x₀ y₀ / ρ x₀ y₀, x₀, y₀, h₀, rfl⟩ ?_
    rintro r ⟨x, y, hxy, rfl⟩
    refine (le_div_iff₀ (ρ.pos_of_ne hρ hxy)).mpr ?_
    refine le_min ?_ ?_
    · calc
        M'⁻¹ * ρ x y ≤ M'⁻¹ * M' :=
          mul_le_mul_of_nonneg_left ((hM x y).trans (le_max_right 1 M))
            (inv_nonneg.mpr hM'_pos.le)
        _ = 1 := inv_mul_cancel₀ hM'_pos.ne'
    · calc
        M'⁻¹ * ρ x y ≤ 1 * ρ x y :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM'_one) (ρ.nonneg x y)
        _ = ρ x y := one_mul _
  exact mul_pos (lt_of_lt_of_le zero_lt_one hc1_ge) (lt_of_lt_of_le (inv_pos.mpr hM'_pos) hc2_ge)

/-- For any bounded nonzero metric `ρ`, `ρ_min` and `ρ` are orderly dependent via comparing
functions (Section 5 Result (ii) / `t:min`). -/
theorem orderlyDependent_truncateOne {𝕜 X : Type*} [RCLike 𝕜]
    {ρ : MetricOrZero X} (hρ : ρ ≠ 0) (hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : X, ρ x y ≤ M) :
    OrderlyDependent 𝕜 ρ.truncateOne ρ :=
  (orderlyDependent_iff_comparingFun_pos metricOrZero_isZeroPrimitive
    metricOrZero_isHomogeneousEVS (MetricOrZero.truncateOne_ne_zero hρ) hρ).mpr
    (Or.inl (pos_of_mul_pos_left (comparingFun_truncateOne_mul_pos (𝕜 := 𝕜) hρ hbd)
      (comparingFun_nonneg ρ ρ.truncateOne)))

end MetricComparingFunction

end Papers.arxiv_2411_15141
end
