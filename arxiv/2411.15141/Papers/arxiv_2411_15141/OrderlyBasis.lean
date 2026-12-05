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
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Orderly Independence, Bases, and Feasible Sets in Exponential Vector Spaces

Formalizes the basis and dimension theory of exponential vector spaces cited in Section 4 of
`arXiv:2411.15141` under standard Lean axioms: properties of testing sets, generators, orderly
independence, uncountability of bases in topological exponential vector spaces with non-empty
non-primitive set, minimal-generator characterization, maximal orderly independent sets and the
converse counterexample, equicardinality of bases, non-primitive dimension, and feasible sets.

## Main declarations

- `self_mem_testingSet`, `upperClosureSet_testingSet_eq`, `testingSet_anti`,
  `smul_add_mem_nonPrimitiveSet`, `testingSet_eq_of_eq_smul_add`,
  `disjoint_testingSet_primitiveSpace`, `testingSet_subset_of_mem`, `testingSet_inter_nonempty`:
  basic properties of testing sets `L(x)` (`p:L(x)`).
- `isGenerator_nonPrimitiveSet`, `IsGenerator.mono`, `OrderlyIndependent.not_le`: generator and
  incomparability properties.
- `topologicalEVS_no_basis_or_uncountable_bases`: uncountably many bases in any topological evs
  having a basis and `X \ X₀ ≠ ∅`.
- `isEVSBasis_iff_minimal_isGenerator`: equivalence of bases and minimal generating subsets.
- `IsEVSBasis.maximal_setOrderlyIndependent`,
  `exists_maximal_setOrderlyIndependent_not_isEVSBasis`: every basis is maximal orderly
  independent, while the converse fails in general.
- `IsEVSBasis.card_eq`, `evsNonPrimitiveDim`, `evsNonPrimitiveDim_eq_card_of_isEVSBasis`:
  equicardinality of bases and non-primitive dimension `dim (X \ X₀)`.
- `IsEVSBasis.subset_feasibleSet`, `feasibleSet_eq_empty_not_isEVSBasis`,
  `testingSet_eq_of_mem_feasibleSet`, `maximal_setOrderlyIndependent_in_feasibleSet_isEVSBasis`,
  `exists_isEVSBasis_iff_isGenerator_feasibleSet`: feasible set `Q(X)` and basis existence
  (`r:basefeas`, `rm:basefeas`, `l:Q(X)`, `t:Q(X)generator`, `t:maxbasis`).

## Source correspondence

- `main.tex` (lines 444–533): Proposition `p:L(x)`, Note after
  `d:gen`, Definition of orderly independence, uncountability of bases, minimal-generator
  characterization, maximal orderly independent sets and counterexample, equicardinality of bases,
  definition of `dim (X \ X₀)`, Result `r:basefeas`, Remark `rm:basefeas`, Lemma `l:Q(X)`,
  Theorem `t:Q(X)generator`, Theorem `t:maxbasis`.

## Formalization Notes

- The uncountability theorem for bases of a topological evs (`main.tex`, Section 4) states that
  `X \ X₀` either has no basis or has uncountably many bases. When `X = X₀`, `X \ X₀ = ∅` has
  the unique basis `∅` (cardinality `1`). We state `topologicalEVS_no_basis_or_uncountable_bases`
  (and `feasibleSet_eq_empty_not_isEVSBasis`) with the hypothesis `(nonPrimitiveSet X).Nonempty`.
-/

public section

namespace Papers.arxiv_2411_15141

open Cardinal Filter Topology

attribute [local simp] ExponentialVectorSpace.one_smul ExponentialVectorSpace.smul_eq_zero_iff
attribute [local instance] TopologicalEVS.continuousAdd TopologicalEVS.continuousSMul
section BasicTestingAPI

variable {K : Type*} {X : Type*} [Field K] [ExponentialVectorSpace K X]

theorem orderlyIndependent_comm {x y : X} :
    OrderlyIndependent K x y ↔ OrderlyIndependent K y x := by
  rw [orderlyIndependent_iff, orderlyIndependent_iff, and_comm]

theorem orderlyDependent_iff_not_orderlyIndependent {x y : X} :
    OrderlyDependent K x y ↔ ¬ OrderlyIndependent K x y := by
  rw [orderlyDependent_iff, orderlyIndependent_iff, not_and_or, not_not, not_not]

theorem IsGenerator.mem_exists_testingSet {B : Set X} (hB : IsGenerator K B) {x : X}
    (hx : x ∈ nonPrimitiveSet X) : ∃ b ∈ B, x ∈ testingSet K b := by
  have hx' : x ∈ ⋃ b ∈ B, testingSet K b := (isGenerator_iff.mp hB).2 ▸ hx
  rcases Set.mem_iUnion₂.mp hx' with ⟨b, hbB, hxb⟩
  exact ⟨b, hbB, hxb⟩

theorem IsGenerator.of_forall_exists_testingSet {B : Set X} (hsub : B ⊆ nonPrimitiveSet X)
    (hex : ∀ x ∈ nonPrimitiveSet X, ∃ b ∈ B, x ∈ testingSet K b) : IsGenerator K B := by
  refine isGenerator_iff.mpr ⟨hsub, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rcases hex x hx with ⟨b, hbB, hxb⟩
    exact Set.mem_biUnion hbB hxb
  · intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨b, hbB, hxb⟩
    rcases mem_testingSet.mp hxb with ⟨α, hα, p, hp0, hle⟩
    rw [mem_nonPrimitiveSet]
    intro hx0
    have heq : α • b + p = x := mem_primitiveSpace.mp hx0 _ hle
    have hnegp : (-1 : K) • p ∈ primitiveSpace X := smul_mem_primitiveSpace (-1 : K) hp0
    have hαb0 : α • b ∈ primitiveSpace X := by
      have hsum : (α • b + p) + (-1 : K) • p ∈ primitiveSpace X := by
        rw [heq]
        exact add_mem_primitiveSpace (K := K) hx0 hnegp
      have hp_cancel : p + (-1 : K) • p = 0 :=
        (ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff p).mpr hp0
      rwa [add_assoc, hp_cancel, add_zero] at hsum
    have hb0 : b ∈ primitiveSpace X := by
      have hinv := smul_mem_primitiveSpace α⁻¹ hαb0
      rwa [← ExponentialVectorSpace.mul_smul, inv_mul_cancel₀ hα,
        ExponentialVectorSpace.one_smul] at hinv
    exact mem_nonPrimitiveSet.mp (hsub hbB) hb0

end BasicTestingAPI

section TestingSetProperties

variable {K : Type*} {X : Type*} [Field K] [ExponentialVectorSpace K X]

/-- Every element lies in its own testing set (`p:L(x)(i)`). -/
theorem self_mem_testingSet (x : X) : x ∈ testingSet K x :=
  mem_testingSet.mpr ⟨1, one_ne_zero, 0, zero_mem_primitiveSpace (K := K), by simp⟩

/-- Every testing set is upward closed (`p:L(x)(i)`). -/
theorem upperClosureSet_testingSet_eq (x : X) :
    upperClosureSet (testingSet K x) = testingSet K x := by
  refine Set.Subset.antisymm ?_ (subset_upperClosureSet _)
  intro z hz
  rcases mem_upperClosureSet.mp hz with ⟨y, hy, hyz⟩
  rcases mem_testingSet.mp hy with ⟨α, hα, p, hp, hle⟩
  exact mem_testingSet.mpr ⟨α, hα, p, hp, hle.trans hyz⟩

/-- Testing sets are antitone with respect to the partial order (`p:L(x)(ii)`). -/
theorem testingSet_anti {x y : X} (hxy : x ≤ y) : testingSet K y ⊆ testingSet K x := by
  intro z hz
  rcases mem_testingSet.mp hz with ⟨α, hα, p, hp, hle⟩
  refine mem_testingSet.mpr ⟨α, hα, p, hp, ?_⟩
  exact (ExponentialVectorSpace.add_le_add_right
    (ExponentialVectorSpace.smul_le_smul hxy α) p).trans hle

/-- Transitivity of membership in testing sets (`p:L(x)(v)`). -/
theorem testingSet_subset_of_mem {a b : X} (hab : a ∈ testingSet K b) :
    testingSet K a ⊆ testingSet K b := by
  rcases mem_testingSet.mp hab with ⟨α, hα, p, hp, hle_ab⟩
  intro z hz
  rcases mem_testingSet.mp hz with ⟨β, hβ, q, hq, hle_za⟩
  refine mem_testingSet.mpr ⟨β * α, mul_ne_zero hβ hα, β • p + q,
    add_mem_primitiveSpace (K := K) (smul_mem_primitiveSpace β hp) hq, ?_⟩
  calc
    (β * α) • b + (β • p + q)
      = (β • (α • b) + β • p) + q := by
          rw [ExponentialVectorSpace.mul_smul, add_assoc]
    _ = β • (α • b + p) + q := by
          rw [← ExponentialVectorSpace.smul_add]
    _ ≤ β • a + q :=
          ExponentialVectorSpace.add_le_add_right
            (ExponentialVectorSpace.smul_le_smul hle_ab β) q
    _ ≤ z := hle_za

/-- Scaling a non-primitive element by a nonzero scalar and adding a primitive element yields a
non-primitive element. -/
theorem smul_add_mem_nonPrimitiveSet {α : K} (hα : α ≠ 0) {p : X} (hp : p ∈ primitiveSpace X)
    {y : X} (hy : y ∈ nonPrimitiveSet X) : α • y + p ∈ nonPrimitiveSet X := by
  rw [mem_nonPrimitiveSet] at hy ⊢
  intro hmem
  have hnegp : (-1 : K) • p ∈ primitiveSpace X := smul_mem_primitiveSpace (-1 : K) hp
  have hαy0 : α • y ∈ primitiveSpace X := by
    have hsum : (α • y + p) + (-1 : K) • p ∈ primitiveSpace X :=
      add_mem_primitiveSpace (K := K) hmem hnegp
    have hp_cancel : p + (-1 : K) • p = 0 :=
      (ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff p).mpr hp
    rwa [add_assoc, hp_cancel, add_zero] at hsum
  have hy0 : y ∈ primitiveSpace X := by
    have hinv := smul_mem_primitiveSpace α⁻¹ hαy0
    rwa [← ExponentialVectorSpace.mul_smul, inv_mul_cancel₀ hα,
      ExponentialVectorSpace.one_smul] at hinv
  exact hy hy0

/-- Invariance of testing sets under affine-primitive scaling (`p:L(x)(iii)`). -/
theorem testingSet_eq_of_eq_smul_add {x y : X} {α : K} (hα : α ≠ 0) {p : X}
    (hp : p ∈ primitiveSpace X) (hx : x = α • y + p) :
    testingSet K x = testingSet K y := by
  have hxy : x ∈ testingSet K y := mem_testingSet.mpr ⟨α, hα, p, hp, hx.ge⟩
  have hyx : y ∈ testingSet K x := by
    refine mem_testingSet.mpr ⟨α⁻¹, inv_ne_zero hα, α⁻¹ • ((-1 : K) • p),
      smul_mem_primitiveSpace α⁻¹ (smul_mem_primitiveSpace (-1 : K) hp), ?_⟩
    have hp_cancel : p + (-1 : K) • p = 0 :=
      (ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff p).mpr hp
    have heq : α⁻¹ • x + α⁻¹ • ((-1 : K) • p) = y := by
      calc
        α⁻¹ • x + α⁻¹ • ((-1 : K) • p)
          = α⁻¹ • (α • y + p) + α⁻¹ • ((-1 : K) • p) := by rw [hx]
        _ = (α⁻¹ • (α • y) + α⁻¹ • p) + α⁻¹ • ((-1 : K) • p) := by
              rw [ExponentialVectorSpace.smul_add]
        _ = (α⁻¹ * α) • y + (α⁻¹ • p + α⁻¹ • ((-1 : K) • p)) := by
              rw [ExponentialVectorSpace.mul_smul, add_assoc]
        _ = (1 : K) • y + α⁻¹ • (p + (-1 : K) • p) := by
              rw [inv_mul_cancel₀ hα, ← ExponentialVectorSpace.smul_add]
        _ = y + α⁻¹ • (0 : X) := by
              rw [ExponentialVectorSpace.one_smul, hp_cancel]
        _ = y := by rw [smul_zero_evs, add_zero]
    exact heq.le
  exact Set.Subset.antisymm (testingSet_subset_of_mem hxy) (testingSet_subset_of_mem hyx)

/-- The testing set of a non-primitive element is disjoint from the primitive space
(`p:L(x)(iv)`). -/
theorem disjoint_testingSet_primitiveSpace {x : X} (hx : x ∈ nonPrimitiveSet X) :
    Disjoint (testingSet K x) (primitiveSpace X) := by
  refine Set.disjoint_left.mpr fun z hzx hz0 => ?_
  rcases mem_testingSet.mp hzx with ⟨α, hα, p, hp, hle⟩
  have heq : α • x + p = z := mem_primitiveSpace.mp hz0 _ hle
  have hmem : α • x + p ∈ nonPrimitiveSet X := smul_add_mem_nonPrimitiveSet hα hp hx
  rw [heq, mem_nonPrimitiveSet] at hmem
  exact hmem hz0

theorem testingSet_subset_nonPrimitiveSet {x : X} (hx : x ∈ nonPrimitiveSet X) :
    testingSet K x ⊆ nonPrimitiveSet X := fun _ hzx =>
  mem_nonPrimitiveSet.mpr
    (Set.disjoint_left.mp (disjoint_testingSet_primitiveSpace (K := K) hx) hzx)

/-- Any two testing sets have non-empty intersection (`p:L(x)(vi)`). -/
theorem testingSet_inter_nonempty (x y : X) :
    (testingSet K x ∩ testingSet K y).Nonempty := by
  rcases primitiveSet_nonempty (K := K) x with ⟨px, hpx_mem⟩
  rcases mem_primitiveSet.mp hpx_mem with ⟨hpx0, hpx⟩
  rcases primitiveSet_nonempty (K := K) y with ⟨py, hpy_mem⟩
  rcases mem_primitiveSet.mp hpy_mem with ⟨hpy0, hpy⟩
  refine ⟨x + y, ?_, ?_⟩
  · refine mem_testingSet.mpr ⟨1, one_ne_zero, py, hpy0, ?_⟩
    rw [ExponentialVectorSpace.one_smul]
    exact add_le_add_evs (K := K) le_rfl hpy
  · refine mem_testingSet.mpr ⟨1, one_ne_zero, px, hpx0, ?_⟩
    rw [ExponentialVectorSpace.one_smul, add_comm x y]
    exact add_le_add_evs (K := K) le_rfl hpx

/-- The full non-primitive set `X \ X₀` always generates itself. -/
theorem isGenerator_nonPrimitiveSet : IsGenerator K (nonPrimitiveSet X) :=
  IsGenerator.of_forall_exists_testingSet Set.Subset.rfl fun x hx =>
    ⟨x, hx, self_mem_testingSet x⟩

/-- Any superset inside `X \ X₀` of a generator is again a generator. -/
theorem IsGenerator.mono {B C : Set X} (hBC : B ⊆ C) (hC : C ⊆ nonPrimitiveSet X)
    (hB : IsGenerator K B) : IsGenerator K C :=
  IsGenerator.of_forall_exists_testingSet hC fun _ hx =>
    let ⟨b, hbB, hxb⟩ := hB.mem_exists_testingSet hx
    ⟨b, hBC hbB, hxb⟩

/-- Orderly independent elements are incomparable in the partial order. -/
theorem OrderlyIndependent.not_le {x y : X} (h : OrderlyIndependent K x y) :
    ¬ (x ≤ y) ∧ ¬ (y ≤ x) := by
  rw [orderlyIndependent_iff] at h
  refine ⟨fun hxy => h.2 ?_, fun hyx => h.1 ?_⟩
  · refine mem_testingSet.mpr ⟨1, one_ne_zero, 0, zero_mem_primitiveSpace (K := K), ?_⟩
    simpa using hxy
  · refine mem_testingSet.mpr ⟨1, one_ne_zero, 0, zero_mem_primitiveSpace (K := K), ?_⟩
    simpa using hyx

end TestingSetProperties

section TopologicalBasisCardinality

private lemma scale_basis_isEVSBasis {𝕜 : Type*} {X : Type*} [RCLike 𝕜]
    [ExponentialVectorSpace 𝕜 X] {B : Set X} (hB : IsEVSBasis 𝕜 B) {b₀ : X} (hb₀ : b₀ ∈ B)
    {r : ℝ} (hr : 0 < r) :
    IsEVSBasis 𝕜 (insert ((r : 𝕜) • b₀) (B \ {b₀})) := by
  rcases isEVSBasis_iff.mp hB with ⟨hB_ind, hB_gen⟩
  rcases setOrderlyIndependent_iff.mp hB_ind with ⟨hB_sub, hB_pair⟩
  have hrk : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
  set br : X := (r : 𝕜) • b₀
  have hbr_eq : br = (r : 𝕜) • b₀ + 0 := (add_zero _).symm
  have hbr_np : br ∈ nonPrimitiveSet X := by
    rw [hbr_eq]
    exact smul_add_mem_nonPrimitiveSet hrk (zero_mem_primitiveSpace (K := 𝕜)) (hB_sub hb₀)
  have hL_eq : testingSet 𝕜 br = testingSet 𝕜 b₀ :=
    testingSet_eq_of_eq_smul_add hrk (zero_mem_primitiveSpace (K := 𝕜)) hbr_eq
  have hsub_np : insert br (B \ {b₀}) ⊆ nonPrimitiveSet X := by
    rintro x (rfl | ⟨hxB, _⟩)
    · exact hbr_np
    · exact hB_sub hxB
  have hgen : IsGenerator 𝕜 (insert br (B \ {b₀})) := by
    refine IsGenerator.of_forall_exists_testingSet hsub_np fun x hx => ?_
    rcases hB_gen.mem_exists_testingSet hx with ⟨b, hbB, hxb⟩
    by_cases hbb₀ : b = b₀
    · subst hbb₀
      exact ⟨br, Set.mem_insert _ _, hL_eq ▸ hxb⟩
    · exact ⟨b, Set.mem_insert_of_mem _ ⟨hbB, hbb₀⟩, hxb⟩
  have hind_pair : (insert br (B \ {b₀})).Pairwise (OrderlyIndependent 𝕜) := by
    rintro u (rfl | ⟨huB, hu_ne⟩) v (rfl | ⟨hvB, hv_ne⟩) huv
    · exact absurd rfl huv
    · have hind0 := orderlyIndependent_iff.mp (hB_pair hb₀ hvB (Ne.symm hv_ne))
      refine orderlyIndependent_iff.mpr
        ⟨fun hbr_v => hind0.1 ?_, fun hv_br => hind0.2 (hL_eq ▸ hv_br)⟩
      have hb₀_br : b₀ ∈ testingSet 𝕜 br := by
        rw [hL_eq]
        exact self_mem_testingSet b₀
      exact testingSet_subset_of_mem hbr_v hb₀_br
    · have hind0 := orderlyIndependent_iff.mp (hB_pair huB hb₀ hu_ne)
      refine orderlyIndependent_iff.mpr
        ⟨fun hu_br => hind0.1 (hL_eq ▸ hu_br), fun hbr_u => hind0.2 ?_⟩
      have hb₀_br : b₀ ∈ testingSet 𝕜 br := by
        rw [hL_eq]
        exact self_mem_testingSet b₀
      exact testingSet_subset_of_mem hbr_u hb₀_br
    · exact hB_pair huB hvB huv
  exact isEVSBasis_iff.mpr ⟨setOrderlyIndependent_iff.mpr ⟨hsub_np, hind_pair⟩, hgen⟩

private lemma eq_of_smul_real_eq_in_topologicalEVS {𝕜 : Type*} {X : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X]
    {b₀ : X} (hb₀ : b₀ ∈ nonPrimitiveSet X) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (heq : (r₁ : 𝕜) • b₀ = (r₂ : 𝕜) • b₀) : r₁ = r₂ := by
  by_contra hne
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this hr₂ hr₁ heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  set t : ℝ := r₁ / r₂
  have ht0 : 0 ≤ t := div_nonneg hr₁.le hr₂.le
  have ht1 : t < 1 := (div_lt_one hr₂).mpr hlt
  have hr₂k : (r₂ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr₂.ne'
  have ht_smul : (t : 𝕜) • b₀ = b₀ := by
    calc
      (t : 𝕜) • b₀ = ((r₁ : 𝕜) * (r₂ : 𝕜)⁻¹) • b₀ := by
          simp [t, div_eq_mul_inv]
      _ = ((r₂ : 𝕜)⁻¹ * (r₁ : 𝕜)) • b₀ := by rw [mul_comm]
      _ = (r₂ : 𝕜)⁻¹ • ((r₁ : 𝕜) • b₀) := ExponentialVectorSpace.mul_smul _ _ _
      _ = (r₂ : 𝕜)⁻¹ • ((r₂ : 𝕜) • b₀) := by rw [heq]
      _ = ((r₂ : 𝕜)⁻¹ * (r₂ : 𝕜)) • b₀ := (ExponentialVectorSpace.mul_smul _ _ _).symm
      _ = (1 : 𝕜) • b₀ := by rw [inv_mul_cancel₀ hr₂k]
      _ = b₀ := ExponentialVectorSpace.one_smul b₀
  have hpow_smul : ∀ n : ℕ, ((t ^ n : ℝ) : 𝕜) • b₀ = b₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          ((t ^ (n + 1) : ℝ) : 𝕜) • b₀
            = ((t : 𝕜) * ((t ^ n : ℝ) : 𝕜)) • b₀ := by
                simp [pow_succ', RCLike.ofReal_mul]
          _ = (t : 𝕜) • (((t ^ n : ℝ) : 𝕜) • b₀) :=
                ExponentialVectorSpace.mul_smul _ _ _
          _ = (t : 𝕜) • b₀ := by rw [ih]
          _ = b₀ := ht_smul
  have htend_t : Tendsto (fun n : ℕ => ((t ^ n : ℝ) : 𝕜)) atTop (𝓝 (0 : 𝕜)) := by
    have h0 : ((0 : ℝ) : 𝕜) = (0 : 𝕜) := RCLike.ofReal_zero
    rw [← h0]
    exact RCLike.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1)
  have htend_0 : Tendsto (fun n : ℕ => ((t ^ n : ℝ) : 𝕜) • b₀) atTop (𝓝 (0 : X)) := by
    simpa only [zero_smul_evs] using htend_t.smul (tendsto_const_nhds (x := b₀))
  have htend_b : Tendsto (fun n : ℕ => ((t ^ n : ℝ) : 𝕜) • b₀) atTop (𝓝 b₀) := by
    simp_rw [hpow_smul]
    exact tendsto_const_nhds
  have hT2 : T2Space X := (topologicalEVS_t2_and_primitive_tvs 𝕜 X).1
  have hb0 : b₀ = 0 := tendsto_nhds_unique htend_b htend_0
  exact mem_nonPrimitiveSet.mp hb₀ (hb0 ▸ zero_mem_primitiveSpace (K := 𝕜))

/-- In a topological evs with `X \ X₀ ≠ ∅`, if `X \ X₀` has a basis then it has at least
continuum-many (in particular, uncountably many) bases. -/
theorem topologicalEVS_no_basis_or_uncountable_bases (𝕜 : Type*) (X : Type*) [RCLike 𝕜]
    [TopologicalSpace X] [ExponentialVectorSpace 𝕜 X] [TopologicalEVS 𝕜 X]
    (hne : (nonPrimitiveSet X).Nonempty) (hex : ∃ B : Set X, IsEVSBasis 𝕜 B) :
    Cardinal.continuum ≤ #{B : Set X | IsEVSBasis 𝕜 B} ∧
      ¬ Set.Countable {B : Set X | IsEVSBasis 𝕜 B} := by
  rcases hex with ⟨B, hB⟩
  rcases isEVSBasis_iff.mp hB with ⟨hB_ind, hB_gen⟩
  rcases setOrderlyIndependent_iff.mp hB_ind with ⟨hB_sub, hB_pair⟩
  rcases hne with ⟨x₀, hx₀⟩
  rcases hB_gen.mem_exists_testingSet hx₀ with ⟨b₀, hb₀B, _⟩
  let f : ULift.{_} (Set.Ioi (0 : ℝ)) → {C : Set X | IsEVSBasis 𝕜 C} :=
    fun r => ⟨insert ((r.down.1 : 𝕜) • b₀) (B \ {b₀}), scale_basis_isEVSBasis hB hb₀B r.down.2⟩
  have hfinj : Function.Injective f := by
    intro r₁ r₂ hfeq
    have hset :
        insert ((r₁.down.1 : 𝕜) • b₀) (B \ {b₀}) = insert ((r₂.down.1 : 𝕜) • b₀) (B \ {b₀}) :=
      congrArg Subtype.val hfeq
    have hmem : (r₁.down.1 : 𝕜) • b₀ ∈ insert ((r₂.down.1 : 𝕜) • b₀) (B \ {b₀}) := by
      rw [← hset]
      exact Set.mem_insert _ _
    have hnot_diff : (r₁.down.1 : 𝕜) • b₀ ∉ B \ {b₀} := by
      rintro ⟨hmemB, hneb₀⟩
      have hscale_mem : (r₁.down.1 : 𝕜) • b₀ ∈ testingSet 𝕜 b₀ :=
        mem_testingSet.mpr ⟨(r₁.down.1 : 𝕜), RCLike.ofReal_ne_zero.mpr r₁.down.2.ne', 0,
          zero_mem_primitiveSpace (K := 𝕜), by simp⟩
      exact (orderlyIndependent_iff.mp (hB_pair hmemB hb₀B hneb₀)).1 hscale_mem
    have hsmul_eq : (r₁.down.1 : 𝕜) • b₀ = (r₂.down.1 : 𝕜) • b₀ := by
      rcases Set.mem_insert_iff.mp hmem with h | h
      · exact h
      · exact absurd h hnot_diff
    exact ULift.ext (Subtype.ext
      (eq_of_smul_real_eq_in_topologicalEVS (hB_sub hb₀B) r₁.down.2 r₂.down.2 hsmul_eq))
  have hcard : Cardinal.continuum ≤ #{C : Set X | IsEVSBasis 𝕜 C} := by
    calc
      Cardinal.continuum = Cardinal.lift #(Set.Ioi (0 : ℝ)) := by simp [Cardinal.mk_Ioi_real]
      _ = #(ULift (Set.Ioi (0 : ℝ))) := (Cardinal.mk_uLift _).symm
      _ ≤ #{C : Set X | IsEVSBasis 𝕜 C} := Cardinal.mk_le_of_injective hfinj
  refine ⟨hcard, fun hcnt => ?_⟩
  have : Countable {C : Set X | IsEVSBasis 𝕜 C} := Set.countable_coe_iff.mpr hcnt
  exact not_le_of_gt Cardinal.aleph0_lt_continuum (hcard.trans Cardinal.mk_le_aleph0)

end TopologicalBasisCardinality

section BasisCharacterizations

variable {K : Type*} {X : Type*} [Field K] [ExponentialVectorSpace K X]

/-- A subset of `X \ X₀` is a basis if and only if it is a minimal generating subset. -/
theorem isEVSBasis_iff_minimal_isGenerator {B : Set X} :
    IsEVSBasis K B ↔ IsGenerator K B ∧ ∀ C : Set X, C ⊂ B → ¬ IsGenerator K C := by
  constructor
  · intro hB
    rcases isEVSBasis_iff.mp hB with ⟨hB_ind, hB_gen⟩
    rcases setOrderlyIndependent_iff.mp hB_ind with ⟨hB_sub, hB_pair⟩
    refine ⟨hB_gen, fun C hCB hC => ?_⟩
    rcases Set.ssubset_iff_subset_ne.mp hCB with ⟨hsub, hne⟩
    have hex : ∃ b ∈ B, b ∉ C := by
      by_contra hall
      push Not at hall
      exact hne (Set.Subset.antisymm hsub hall)
    rcases hex with ⟨b, hbB, hbC⟩
    rcases hC.mem_exists_testingSet (hB_sub hbB) with ⟨c, hcC, hbc⟩
    have hbc_ne : b ≠ c := fun h => hbC (h ▸ hcC)
    exact (orderlyIndependent_iff.mp (hB_pair hbB (hsub hcC) hbc_ne)).1 hbc
  · rintro ⟨hgen, hmin⟩
    have hsub_np : B ⊆ nonPrimitiveSet X := (isGenerator_iff.mp hgen).1
    refine isEVSBasis_iff.mpr
      ⟨setOrderlyIndependent_iff.mpr ⟨hsub_np, fun u hu v hv huv => ?_⟩, hgen⟩
    by_contra hind
    rw [← orderlyDependent_iff_not_orderlyIndependent, orderlyDependent_iff] at hind
    suffices hrem : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → a ∈ testingSet K b → False by
      rcases hind with huv' | hvu'
      · exact hrem u hu v hv huv huv'
      · exact hrem v hv u hu huv.symm hvu'
    intro a ha b hb hab hab_mem
    refine hmin (B \ {a}) ⟨Set.sdiff_subset, fun h => (h ha).2 rfl⟩ ?_
    refine IsGenerator.of_forall_exists_testingSet (Set.sdiff_subset.trans hsub_np) fun z hz => ?_
    rcases hgen.mem_exists_testingSet hz with ⟨c, hcB, hzc⟩
    by_cases hca : c = a
    · subst hca
      exact ⟨b, ⟨hb, hab.symm⟩, testingSet_subset_of_mem hab_mem hzc⟩
    · exact ⟨c, ⟨hcB, hca⟩, hzc⟩

/-- Every basis of `X \ X₀` is a maximal orderly independent subset of `X \ X₀`. -/
theorem IsEVSBasis.maximal_setOrderlyIndependent {B : Set X} (hB : IsEVSBasis K B) :
    SetOrderlyIndependent K B ∧ ∀ C : Set X, B ⊂ C → ¬ SetOrderlyIndependent K C := by
  rcases isEVSBasis_iff.mp hB with ⟨hB_ind, hB_gen⟩
  refine ⟨hB_ind, fun C hBC hC => ?_⟩
  rcases setOrderlyIndependent_iff.mp hC with ⟨hC_sub, hC_pair⟩
  rcases Set.ssubset_iff_subset_ne.mp hBC with ⟨hsub, hne⟩
  have hex : ∃ c ∈ C, c ∉ B := by
    by_contra hall
    push Not at hall
    exact hne (Set.Subset.antisymm hsub hall)
  rcases hex with ⟨c, hcC, hcB⟩
  rcases hB_gen.mem_exists_testingSet (hC_sub hcC) with ⟨b, hbB, hcb⟩
  have hcb_ne : c ≠ b := fun h => hcB (h ▸ hbB)
  exact (orderlyIndependent_iff.mp (hC_pair hcC (hsub hbB) hcb_ne)).1 hcb

/-- Two bases of `X \ X₀` have the same cardinality. -/
theorem IsEVSBasis.card_eq {A B : Set X} (hA : IsEVSBasis K A) (hB : IsEVSBasis K B) :
    #A = #B := by
  classical
  rcases isEVSBasis_iff.mp hA with ⟨hA_ind, hA_gen⟩
  rcases setOrderlyIndependent_iff.mp hA_ind with ⟨hA_sub, hA_pair⟩
  rcases isEVSBasis_iff.mp hB with ⟨hB_ind, hB_gen⟩
  rcases setOrderlyIndependent_iff.mp hB_ind with ⟨hB_sub, hB_pair⟩
  have hex_B : ∀ a : A, ∃ b ∈ B, (a : X) ∈ testingSet K b :=
    fun a => hB_gen.mem_exists_testingSet (hA_sub a.2)
  let f : A → B := fun a => ⟨(hex_B a).choose, (hex_B a).choose_spec.1⟩
  have hf_mem : ∀ a : A, (a : X) ∈ testingSet K (f a : X) :=
    fun a => (hex_B a).choose_spec.2
  have hf_surj : Function.Surjective f := by
    intro b
    rcases hA_gen.mem_exists_testingSet (hB_sub b.2) with ⟨a, haA, hba⟩
    refine ⟨⟨a, haA⟩, Subtype.ext ?_⟩
    have hb_fa : (b : X) ∈ testingSet K (f ⟨a, haA⟩ : X) :=
      testingSet_subset_of_mem (hf_mem ⟨a, haA⟩) hba
    by_contra hne
    exact (orderlyIndependent_iff.mp (hB_pair b.2 (f ⟨a, haA⟩).2 (Ne.symm hne))).1 hb_fa
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ hfeq
    rcases hA_gen.mem_exists_testingSet (hB_sub (f a₁).2) with ⟨a', ha'A, hfa'_mem⟩
    have ha₁_a' : (a₁ : X) ∈ testingSet K a' :=
      testingSet_subset_of_mem hfa'_mem (hf_mem a₁)
    have ha'_eq : a' = (a₁ : X) := by
      by_contra hne
      exact (orderlyIndependent_iff.mp (hA_pair a₁.2 ha'A (Ne.symm hne))).1 ha₁_a'
    have hf_a₁ : (f a₁ : X) ∈ testingSet K (a₁ : X) := ha'_eq ▸ hfa'_mem
    have ha₂_fa₁ : (a₂ : X) ∈ testingSet K (f a₁ : X) := by
      have h := hf_mem a₂
      rwa [← hfeq] at h
    have ha₂_a₁ : (a₂ : X) ∈ testingSet K (a₁ : X) :=
      testingSet_subset_of_mem hf_a₁ ha₂_fa₁
    refine Subtype.ext ?_
    by_contra hne
    exact (orderlyIndependent_iff.mp (hA_pair a₂.2 a₁.2 (Ne.symm hne))).1 ha₂_a₁
  exact Cardinal.mk_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

end BasisCharacterizations

section NonPrimitiveDimension

/-- Dimension `dim (X \ X₀)` of the non-primitive part of an exponential vector space, equal to
the common cardinality of any basis when a basis exists (and `0` otherwise). -/
noncomputable def evsNonPrimitiveDim (K : Type*) (X : Type*) [Field K]
    [ExponentialVectorSpace K X] : Cardinal := by
  classical
  exact if h : ∃ B : Set X, IsEVSBasis K B then #h.choose else 0

/-- When `B` is a basis of `X \ X₀`, `evsNonPrimitiveDim K X` equals `#B`. -/
theorem evsNonPrimitiveDim_eq_card_of_isEVSBasis {K : Type*} {X : Type*} [Field K]
    [ExponentialVectorSpace K X] {B : Set X} (hB : IsEVSBasis K B) :
    evsNonPrimitiveDim K X = #B := by
  classical
  have hex : ∃ C : Set X, IsEVSBasis K C := ⟨B, hB⟩
  simp only [evsNonPrimitiveDim, hex, ↓reduceDIte]
  exact hex.choose_spec.card_eq hB

end NonPrimitiveDimension

section CounterexampleMaximalNotBasis

@[ext]
private structure HalfPlaneCone where
  fst : ℝ
  snd : ℝ
  fst_nonneg : 0 ≤ fst
  snd_nonneg : 0 ≤ snd
  zero_or_fst_pos : (fst = 0 ∧ snd = 0) ∨ 0 < fst

private instance : Zero HalfPlaneCone where
  zero := ⟨0, 0, le_rfl, le_rfl, Or.inl ⟨rfl, rfl⟩⟩

private instance : Add HalfPlaneCone where
  add x y :=
    { fst := x.fst + y.fst
      snd := x.snd + y.snd
      fst_nonneg := add_nonneg x.fst_nonneg y.fst_nonneg
      snd_nonneg := add_nonneg x.snd_nonneg y.snd_nonneg
      zero_or_fst_pos := by
        rcases x.zero_or_fst_pos with ⟨hx1, hx2⟩ | hx1
        · rcases y.zero_or_fst_pos with ⟨hy1, hy2⟩ | hy1
          · exact Or.inl ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
          · exact Or.inr (by linarith [x.fst_nonneg])
        · exact Or.inr (by linarith [y.fst_nonneg]) }

private instance : SMul ℝ HalfPlaneCone where
  smul α x :=
    { fst := |α| * x.fst
      snd := |α| * x.snd
      fst_nonneg := mul_nonneg (abs_nonneg α) x.fst_nonneg
      snd_nonneg := mul_nonneg (abs_nonneg α) x.snd_nonneg
      zero_or_fst_pos := by
        by_cases hα : α = 0
        · exact Or.inl ⟨by simp [hα], by simp [hα]⟩
        · rcases x.zero_or_fst_pos with ⟨hx1, hx2⟩ | hx1
          · exact Or.inl ⟨by simp [hx1], by simp [hx2]⟩
          · exact Or.inr (mul_pos (abs_pos.mpr hα) hx1) }

@[simp] private lemma halfPlaneCone_zero_fst : (0 : HalfPlaneCone).fst = 0 := rfl
@[simp] private lemma halfPlaneCone_zero_snd : (0 : HalfPlaneCone).snd = 0 := rfl
@[simp] private lemma halfPlaneCone_add_fst (x y : HalfPlaneCone) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma halfPlaneCone_add_snd (x y : HalfPlaneCone) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp] private lemma halfPlaneCone_smul_fst (α : ℝ) (x : HalfPlaneCone) :
    (α • x).fst = |α| * x.fst := rfl
@[simp] private lemma halfPlaneCone_smul_snd (α : ℝ) (x : HalfPlaneCone) :
    (α • x).snd = |α| * x.snd := rfl

private instance : AddCommMonoid HalfPlaneCone where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm a b := by ext <;> simp [add_comm]

private instance : PartialOrder HalfPlaneCone where
  le x y := x.fst ≤ y.fst ∧ x.snd ≤ y.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := HalfPlaneCone.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)

private instance : ExponentialVectorSpace ℝ HalfPlaneCone where
  add_le_add_right h _ := ⟨add_le_add h.1 le_rfl, add_le_add h.2 le_rfl⟩
  smul_le_smul h α :=
    ⟨mul_le_mul_of_nonneg_left h.1 (abs_nonneg α), mul_le_mul_of_nonneg_left h.2 (abs_nonneg α)⟩
  smul_add α x y := by ext <;> simp [mul_add]
  mul_smul α β x := by ext <;> simp [abs_mul, mul_assoc]
  add_smul_le α β x :=
    ⟨(mul_le_mul_of_nonneg_right (abs_add_le α β) x.fst_nonneg).trans_eq (add_mul _ _ _),
      (mul_le_mul_of_nonneg_right (abs_add_le α β) x.snd_nonneg).trans_eq (add_mul _ _ _)⟩
  one_smul x := by ext <;> simp
  smul_eq_zero_iff α x := by
    constructor
    · intro h
      have h1 : |α| * x.fst = 0 := by simpa using congrArg HalfPlaneCone.fst h
      have h2 : |α| * x.snd = 0 := by simpa using congrArg HalfPlaneCone.snd h
      rcases mul_eq_zero.mp h1 with hα | hx1
      · exact Or.inl (abs_eq_zero.mp hα)
      · rcases mul_eq_zero.mp h2 with hα | hx2
        · exact Or.inl (abs_eq_zero.mp hα)
        · exact Or.inr (HalfPlaneCone.ext hx1 hx2)
    · rintro (rfl | rfl) <;> ext <;> simp
  add_neg_one_smul_eq_zero_iff x := by
    constructor
    · intro h
      have h1 : x.fst + x.fst = 0 := by simpa using congrArg HalfPlaneCone.fst h
      have h2 : x.snd + x.snd = 0 := by simpa using congrArg HalfPlaneCone.snd h
      have hx0 : x = 0 := HalfPlaneCone.ext
        (by simp; linarith [x.fst_nonneg]) (by simp; linarith [x.snd_nonneg])
      rw [hx0, mem_primitiveSpace]
      intro y hyx
      exact HalfPlaneCone.ext (le_antisymm hyx.1 y.fst_nonneg) (le_antisymm hyx.2 y.snd_nonneg)
    · intro hmin
      have hx0 : x = 0 := (mem_primitiveSpace.mp hmin 0 ⟨x.fst_nonneg, x.snd_nonneg⟩).symm
      rw [hx0]
      ext <;> simp
  exists_primitive_le x :=
    ⟨0, mem_primitiveSpace.mpr fun y hyx =>
      HalfPlaneCone.ext (le_antisymm hyx.1 y.fst_nonneg) (le_antisymm hyx.2 y.snd_nonneg),
      ⟨x.fst_nonneg, x.snd_nonneg⟩⟩

private lemma halfPlaneCone_primitiveSpace_eq_zero :
    primitiveSpace HalfPlaneCone = {0} := by
  ext x
  rw [← ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := ℝ) x, Set.mem_singleton_iff]
  constructor
  · intro h
    have h1 : x.fst + x.fst = 0 := by simpa using congrArg HalfPlaneCone.fst h
    have h2 : x.snd + x.snd = 0 := by simpa using congrArg HalfPlaneCone.snd h
    exact HalfPlaneCone.ext (by simp; linarith [x.fst_nonneg]) (by simp; linarith [x.snd_nonneg])
  · rintro rfl; ext <;> simp

/-- A maximal orderly independent subset of `X \ X₀` need not be a basis of `X \ X₀`. -/
theorem exists_maximal_setOrderlyIndependent_not_isEVSBasis :
    ∃ (X : Type) (_ : ExponentialVectorSpace ℝ X) (B : Set X),
      SetOrderlyIndependent ℝ B ∧
      (∀ C : Set X, B ⊂ C → ¬ SetOrderlyIndependent ℝ C) ∧
      ¬ IsEVSBasis ℝ B := by
  let u : HalfPlaneCone := ⟨1, 1, zero_le_one, zero_le_one, Or.inr zero_lt_one⟩
  let v : HalfPlaneCone := ⟨1, 0, zero_le_one, le_rfl, Or.inr zero_lt_one⟩
  have hu_np : u ∈ nonPrimitiveSet HalfPlaneCone := by
    rw [mem_nonPrimitiveSet, halfPlaneCone_primitiveSpace_eq_zero, Set.mem_singleton_iff]
    intro h
    have h1 : (1 : ℝ) = 0 := by simpa [u] using congrArg HalfPlaneCone.fst h
    norm_num at h1
  have hv_np : v ∈ nonPrimitiveSet HalfPlaneCone := by
    rw [mem_nonPrimitiveSet, halfPlaneCone_primitiveSpace_eq_zero, Set.mem_singleton_iff]
    intro h
    have h1 : (1 : ℝ) = 0 := by simpa [v] using congrArg HalfPlaneCone.fst h
    norm_num at h1
  refine ⟨HalfPlaneCone, inferInstance, {u},
    setOrderlyIndependent_iff.mpr
      ⟨Set.singleton_subset_iff.mpr hu_np, Set.pairwise_singleton _ _⟩, ?_, ?_⟩
  · intro C hBC hC
    rcases setOrderlyIndependent_iff.mp hC with ⟨hC_sub, hC_pair⟩
    rcases Set.ssubset_iff_subset_ne.mp hBC with ⟨hsub, hne⟩
    have hex : ∃ z ∈ C, z ≠ u := by
      by_contra hall
      push Not at hall
      exact hne (Set.Subset.antisymm hsub hall)
    rcases hex with ⟨z, hzC, hzu⟩
    have hz_np : z ∈ nonPrimitiveSet HalfPlaneCone := hC_sub hzC
    have hz_ne0 : z ≠ 0 := by
      intro hz0
      rw [mem_nonPrimitiveSet, halfPlaneCone_primitiveSpace_eq_zero, Set.mem_singleton_iff] at hz_np
      exact hz_np hz0
    have hzr_pos : 0 < z.fst := by
      rcases z.zero_or_fst_pos with ⟨hz1, hz2⟩ | hz1
      · exact absurd (HalfPlaneCone.ext hz1 hz2) hz_ne0
      · exact hz1
    have hind := orderlyIndependent_iff.mp (hC_pair hzC (hsub (Set.mem_singleton u)) hzu)
    by_cases hzs : z.snd = 0
    · apply hind.2
      refine mem_testingSet.mpr
        ⟨z.fst⁻¹, inv_ne_zero hzr_pos.ne', 0, zero_mem_primitiveSpace (K := ℝ), ?_⟩
      refine ⟨?_, ?_⟩
      · change |z.fst⁻¹| * z.fst + 0 ≤ u.fst
        rw [abs_of_pos (inv_pos.mpr hzr_pos), inv_mul_cancel₀ hzr_pos.ne', add_zero]
      · change |z.fst⁻¹| * z.snd + 0 ≤ u.snd
        rw [hzs, mul_zero, add_zero]
        exact zero_le_one
    · apply hind.1
      set m : ℝ := min z.fst z.snd
      have hm_pos : 0 < m := lt_min hzr_pos (lt_of_le_of_ne z.snd_nonneg (Ne.symm hzs))
      refine mem_testingSet.mpr ⟨m, hm_pos.ne', 0, zero_mem_primitiveSpace (K := ℝ), ?_⟩
      refine ⟨?_, ?_⟩
      · change |m| * u.fst + 0 ≤ z.fst
        rw [abs_of_pos hm_pos, mul_one, add_zero]
        exact min_le_left z.fst z.snd
      · change |m| * u.snd + 0 ≤ z.snd
        rw [abs_of_pos hm_pos, mul_one, add_zero]
        exact min_le_right z.fst z.snd
  · intro hB
    rcases (isEVSBasis_iff.mp hB).2.mem_exists_testingSet hv_np with ⟨b, hb, hvb⟩
    rw [Set.mem_singleton_iff] at hb
    subst hb
    rcases mem_testingSet.mp hvb with ⟨α, hα, p, hp0, hle⟩
    rw [halfPlaneCone_primitiveSpace_eq_zero, Set.mem_singleton_iff] at hp0
    subst hp0
    have h2 : |α| * 1 + 0 ≤ (0 : ℝ) := hle.2
    linarith [abs_pos.mpr hα]

end CounterexampleMaximalNotBasis

section FeasibleSets

variable {K : Type*} {X : Type*} [Field K] [ExponentialVectorSpace K X]

/-- Every element of a basis belongs to the feasible set `Q(X)` (`r:basefeas`). -/
theorem IsEVSBasis.subset_feasibleSet {B : Set X} (hB : IsEVSBasis K B) :
    B ⊆ feasibleSet K X := by
  rcases isEVSBasis_iff.mp hB with ⟨hB_ind, hB_gen⟩
  rcases setOrderlyIndependent_iff.mp hB_ind with ⟨hB_sub, hB_pair⟩
  intro x hxB
  refine mem_feasibleSet.mpr ⟨hB_sub hxB, fun y hy hyx => ?_⟩
  rcases hB_gen.mem_exists_testingSet hy with ⟨b, hbB, hyb⟩
  have hxy : x ∈ testingSet K y :=
    mem_testingSet.mpr ⟨1, one_ne_zero, 0, zero_mem_primitiveSpace (K := K), by simpa using hyx⟩
  have hxb : x ∈ testingSet K b := testingSet_subset_of_mem hyb hxy
  have hbx_eq : b = x := by
    by_contra hne
    exact (orderlyIndependent_iff.mp (hB_pair hxB hbB (Ne.symm hne))).1 hxb
  exact hbx_eq ▸ hyb

/-- If `X \ X₀ ≠ ∅` and `Q(X) = ∅`, then `X \ X₀` has no basis (`rm:basefeas`). -/
theorem feasibleSet_eq_empty_not_isEVSBasis (hne : (nonPrimitiveSet X).Nonempty)
    (hempty : feasibleSet K X = ∅) (B : Set X) :
    ¬ IsEVSBasis K B := by
  intro hB
  rcases hne with ⟨x, hx⟩
  rcases (isEVSBasis_iff.mp hB).2.mem_exists_testingSet hx with ⟨b, hbB, _⟩
  have hbQ : b ∈ feasibleSet K X := hB.subset_feasibleSet hbB
  rw [hempty] at hbQ
  exact hbQ

/-- If `x ∈ Q(X)` and `y ∈ ↓x \ X₀`, then `L(x) = L(y)` (`l:Q(X)`). -/
theorem testingSet_eq_of_mem_feasibleSet {x y : X} (hx : x ∈ feasibleSet K X)
    (hy : y ∈ nonPrimitiveSet X) (hyx : y ≤ x) :
    testingSet K x = testingSet K y := by
  have hy_mem : y ∈ testingSet K x := (mem_feasibleSet.mp hx).2 y hy hyx
  exact Set.Subset.antisymm (testingSet_anti hyx) (testingSet_subset_of_mem hy_mem)

/-- Provided `Q(X)` generates `X \ X₀`, every maximal orderly independent subset of `Q(X)` is a
basis of `X \ X₀` (`t:maxbasis`). -/
theorem maximal_setOrderlyIndependent_in_feasibleSet_isEVSBasis
    (hgen : IsGenerator K (feasibleSet K X)) {B : Set X} (hBQ : B ⊆ feasibleSet K X)
    (hind : SetOrderlyIndependent K B)
    (hmax : ∀ C : Set X, C ⊆ feasibleSet K X → SetOrderlyIndependent K C → B ⊆ C → C = B) :
    IsEVSBasis K B := by
  rcases setOrderlyIndependent_iff.mp hind with ⟨hB_sub, hB_pair⟩
  have hQ_sub : feasibleSet K X ⊆ nonPrimitiveSet X := (isGenerator_iff.mp hgen).1
  refine isEVSBasis_iff.mpr
    ⟨hind, IsGenerator.of_forall_exists_testingSet hB_sub fun z hz => ?_⟩
  rcases hgen.mem_exists_testingSet hz with ⟨q, hqQ, hzq⟩
  by_cases hqB : q ∈ B
  · exact ⟨q, hqB, hzq⟩
  · have hnot_ind : ¬ SetOrderlyIndependent K (insert q B) := by
      intro hind_ins
      have heq := hmax (insert q B) (Set.insert_subset hqQ hBQ) hind_ins
        (Set.subset_insert q B)
      exact hqB (heq ▸ Set.mem_insert q B)
    have hsub_ins : insert q B ⊆ nonPrimitiveSet X :=
      (Set.insert_subset hqQ hBQ).trans hQ_sub
    have hex_dep : ∃ u ∈ insert q B, ∃ v ∈ insert q B, u ≠ v ∧ ¬ OrderlyIndependent K u v := by
      by_contra hall
      push Not at hall
      exact hnot_ind (setOrderlyIndependent_iff.mpr
        ⟨hsub_ins, fun u hu v hv huv => hall u hu v hv huv⟩)
    rcases hex_dep with ⟨u, hu_ins, v, hv_ins, huv, hdep⟩
    have hex_b : ∃ b ∈ B, ¬ OrderlyIndependent K q b := by
      rcases Set.mem_insert_iff.mp hu_ins with rfl | huB
      · rcases Set.mem_insert_iff.mp hv_ins with rfl | hvB
        · exact absurd rfl huv
        · exact ⟨v, hvB, hdep⟩
      · rcases Set.mem_insert_iff.mp hv_ins with rfl | hvB
        · exact ⟨u, huB, fun h => hdep (orderlyIndependent_comm.mp h)⟩
        · exact absurd (hB_pair huB hvB huv) hdep
    rcases hex_b with ⟨b, hbB, hdep_qb⟩
    rw [← orderlyDependent_iff_not_orderlyIndependent, orderlyDependent_iff] at hdep_qb
    rcases hdep_qb with hqb | hbq
    · exact ⟨b, hbB, testingSet_subset_of_mem hqb hzq⟩
    · rcases mem_testingSet.mp hbq with ⟨α, hα, p, hp0, hle⟩
      have hy_np : α • q + p ∈ nonPrimitiveSet X :=
        smul_add_mem_nonPrimitiveSet hα hp0 (hQ_sub hqQ)
      have hL_yq : testingSet K (α • q + p) = testingSet K q :=
        testingSet_eq_of_eq_smul_add hα hp0 rfl
      have hL_by : testingSet K b = testingSet K (α • q + p) :=
        testingSet_eq_of_mem_feasibleSet (hBQ hbB) hy_np hle
      refine ⟨b, hbB, ?_⟩
      rw [hL_by, hL_yq]
      exact hzq

/-- An exponential vector space `X` admits a basis for `X \ X₀` if and only if its feasible set
`Q(X)` generates `X \ X₀` (`t:Q(X)generator`). -/
theorem exists_isEVSBasis_iff_isGenerator_feasibleSet :
    (∃ B : Set X, IsEVSBasis K B) ↔ IsGenerator K (feasibleSet K X) := by
  constructor
  · rintro ⟨B, hB⟩
    exact (isEVSBasis_iff.mp hB).2.mono hB.subset_feasibleSet
      (fun x hx => (mem_feasibleSet.mp hx).1)
  · intro hgen
    let S : Set (Set X) := {I : Set X | I ⊆ feasibleSet K X ∧ SetOrderlyIndependent K I}
    have h0 : (∅ : Set X) ∈ S :=
      ⟨Set.empty_subset _, setOrderlyIndependent_iff.mpr ⟨Set.empty_subset _, Set.pairwise_empty _⟩⟩
    have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
      intro c hcS hc_chain _
      refine ⟨⋃₀ c, ⟨?_, setOrderlyIndependent_iff.mpr ⟨?_, ?_⟩⟩,
        fun s hs => Set.subset_sUnion_of_mem hs⟩
      · intro x hx
        rcases Set.mem_sUnion.mp hx with ⟨I, hIc, hxI⟩
        exact (hcS hIc).1 hxI
      · intro x hx
        rcases Set.mem_sUnion.mp hx with ⟨I, hIc, hxI⟩
        exact (setOrderlyIndependent_iff.mp (hcS hIc).2).1 hxI
      · intro x hx y hy hxy
        rcases Set.mem_sUnion.mp hx with ⟨I₁, hI₁c, hxI₁⟩
        rcases Set.mem_sUnion.mp hy with ⟨I₂, hI₂c, hyI₂⟩
        rcases hc_chain.total hI₁c hI₂c with h12 | h21
        · exact (setOrderlyIndependent_iff.mp (hcS hI₂c).2).2 (h12 hxI₁) hyI₂ hxy
        · exact (setOrderlyIndependent_iff.mp (hcS hI₁c).2).2 hxI₁ (h21 hyI₂) hxy
    rcases zorn_subset_nonempty S hchain ∅ h0 with ⟨B, _, hmax⟩
    refine ⟨B, maximal_setOrderlyIndependent_in_feasibleSet_isEVSBasis hgen
      hmax.prop.1 hmax.prop.2 fun C hCQ hCind hBC => ?_⟩
    exact Set.Subset.antisymm (hmax.le_of_ge ⟨hCQ, hCind⟩ hBC) hBC

end FeasibleSets

section CounterexampleFeasibleNonemptyNoBasis

@[ext]
private structure FeasibleNoBasisEVS where
  fst : ℝ
  fst_nonneg : 0 ≤ fst
  seq : ℕ → ℝ
  seq_pos_or_zero : (∀ n : ℕ, seq n = 0) ∨ ∀ n : ℕ, 0 < seq n

private lemma FeasibleNoBasisEVS.seq_nonneg (x : FeasibleNoBasisEVS) (n : ℕ) : 0 ≤ x.seq n := by
  rcases x.seq_pos_or_zero with h0 | hpos
  · exact (h0 n).ge
  · exact (hpos n).le

private instance : Zero FeasibleNoBasisEVS where
  zero := ⟨0, le_rfl, fun _ => 0, Or.inl fun _ => rfl⟩

private instance : Add FeasibleNoBasisEVS where
  add x y :=
    { fst := x.fst + y.fst
      fst_nonneg := add_nonneg x.fst_nonneg y.fst_nonneg
      seq := fun n => x.seq n + y.seq n
      seq_pos_or_zero := by
        rcases x.seq_pos_or_zero with hx0 | hxpos
        · rcases y.seq_pos_or_zero with hy0 | hypos
          · exact Or.inl fun n => by simp [hx0 n, hy0 n]
          · exact Or.inr fun n => by linarith [x.seq_nonneg n, hypos n]
        · exact Or.inr fun n => by linarith [hxpos n, y.seq_nonneg n] }

private instance : SMul ℝ FeasibleNoBasisEVS where
  smul α x :=
    { fst := |α| * x.fst
      fst_nonneg := mul_nonneg (abs_nonneg α) x.fst_nonneg
      seq := fun n => |α| * x.seq n
      seq_pos_or_zero := by
        by_cases hα : α = 0
        · exact Or.inl fun n => by simp [hα]
        · rcases x.seq_pos_or_zero with hx0 | hxpos
          · exact Or.inl fun n => by simp [hx0 n]
          · exact Or.inr fun n => mul_pos (abs_pos.mpr hα) (hxpos n) }

@[simp] private lemma feasibleNoBasis_zero_fst : (0 : FeasibleNoBasisEVS).fst = 0 := rfl
@[simp] private lemma feasibleNoBasis_zero_seq (n : ℕ) : (0 : FeasibleNoBasisEVS).seq n = 0 := rfl
@[simp] private lemma feasibleNoBasis_add_fst (x y : FeasibleNoBasisEVS) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma feasibleNoBasis_add_seq (x y : FeasibleNoBasisEVS) (n : ℕ) :
    (x + y).seq n = x.seq n + y.seq n := rfl
@[simp] private lemma feasibleNoBasis_smul_fst (α : ℝ) (x : FeasibleNoBasisEVS) :
    (α • x).fst = |α| * x.fst := rfl
@[simp] private lemma feasibleNoBasis_smul_seq (α : ℝ) (x : FeasibleNoBasisEVS) (n : ℕ) :
    (α • x).seq n = |α| * x.seq n := rfl

private instance : AddCommMonoid FeasibleNoBasisEVS where
  add_assoc a b c := by ext n <;> simp [add_assoc]
  zero_add a := by ext n <;> simp
  add_zero a := by ext n <;> simp
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm a b := by ext n <;> simp [add_comm]

private instance : PartialOrder FeasibleNoBasisEVS where
  le x y := x.fst ≤ y.fst ∧ ∀ n : ℕ, x.seq n ≤ y.seq n
  le_refl _ := ⟨le_rfl, fun _ => le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, fun n => (h1.2 n).trans (h2.2 n)⟩
  le_antisymm _ _ h1 h2 :=
    FeasibleNoBasisEVS.ext (le_antisymm h1.1 h2.1) (funext fun n => le_antisymm (h1.2 n) (h2.2 n))

private instance : ExponentialVectorSpace ℝ FeasibleNoBasisEVS where
  add_le_add_right h z := ⟨add_le_add h.1 le_rfl, fun n => add_le_add (h.2 n) le_rfl⟩
  smul_le_smul h α :=
    ⟨mul_le_mul_of_nonneg_left h.1 (abs_nonneg α),
      fun n => mul_le_mul_of_nonneg_left (h.2 n) (abs_nonneg α)⟩
  smul_add α x y := by ext n <;> simp [mul_add]
  mul_smul α β x := by ext n <;> simp [abs_mul, mul_assoc]
  add_smul_le α β x :=
    ⟨(mul_le_mul_of_nonneg_right (abs_add_le α β) x.fst_nonneg).trans_eq (add_mul _ _ _),
      fun n => (mul_le_mul_of_nonneg_right (abs_add_le α β) (x.seq_nonneg n)).trans_eq
        (add_mul _ _ _)⟩
  one_smul x := by ext n <;> simp
  smul_eq_zero_iff α x := by
    constructor
    · intro h
      by_cases hα : α = 0
      · exact Or.inl hα
      · right
        have hpos : 0 < |α| := abs_pos.mpr hα
        have hfst : x.fst = 0 :=
          (mul_eq_zero.mp (congrArg FeasibleNoBasisEVS.fst h)).resolve_left hpos.ne'
        have hseq : ∀ n : ℕ, x.seq n = 0 := fun n =>
          (mul_eq_zero.mp (congrFun (congrArg FeasibleNoBasisEVS.seq h) n)).resolve_left hpos.ne'
        exact FeasibleNoBasisEVS.ext hfst (funext hseq)
    · rintro (rfl | rfl) <;> ext n <;> simp
  add_neg_one_smul_eq_zero_iff x := by
    constructor
    · intro h
      have hfst : x.fst = 0 := by
        have h1 : x.fst + x.fst = 0 := by simpa using congrArg FeasibleNoBasisEVS.fst h
        linarith [x.fst_nonneg]
      have hseq : ∀ n : ℕ, x.seq n = 0 := fun n => by
        have h2 : x.seq n + x.seq n = 0 := by
          simpa using congrFun (congrArg FeasibleNoBasisEVS.seq h) n
        linarith [x.seq_nonneg n]
      have hx0 : x = 0 := FeasibleNoBasisEVS.ext hfst (funext hseq)
      subst hx0
      rw [mem_primitiveSpace]
      intro y hy
      exact FeasibleNoBasisEVS.ext (le_antisymm hy.1 y.fst_nonneg)
        (funext fun n => le_antisymm (hy.2 n) (y.seq_nonneg n))
    · intro hmin
      have hx0 : x = 0 :=
        (mem_primitiveSpace.mp hmin 0 ⟨x.fst_nonneg, fun n => x.seq_nonneg n⟩).symm
      rw [hx0]
      ext n <;> simp
  exists_primitive_le x :=
    ⟨0, mem_primitiveSpace.mpr fun y hy => FeasibleNoBasisEVS.ext
      (le_antisymm hy.1 y.fst_nonneg) (funext fun n => le_antisymm (hy.2 n) (y.seq_nonneg n)),
      ⟨x.fst_nonneg, fun n => x.seq_nonneg n⟩⟩

private lemma feasibleNoBasis_primitiveSpace_eq_zero :
    primitiveSpace FeasibleNoBasisEVS = {0} := by
  ext x
  rw [← ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := ℝ) x, Set.mem_singleton_iff]
  constructor
  · intro h
    have hfst : x.fst = 0 := by
      have h1 : x.fst + x.fst = 0 := by simpa using congrArg FeasibleNoBasisEVS.fst h
      linarith [x.fst_nonneg]
    have hseq : ∀ n : ℕ, x.seq n = 0 := fun n => by
      have h2 : x.seq n + x.seq n = 0 := by
        simpa using congrFun (congrArg FeasibleNoBasisEVS.seq h) n
      linarith [x.seq_nonneg n]
    exact FeasibleNoBasisEVS.ext hfst (funext hseq)
  · rintro rfl; ext n <;> simp

/-- A nonempty feasible set `Q(X)` need not guarantee that `X \ X₀` has a basis (`rm:basefeas`). -/
theorem exists_feasibleSet_nonempty_not_isEVSBasis :
    ∃ (X : Type) (_ : ExponentialVectorSpace ℝ X),
      (feasibleSet ℝ X).Nonempty ∧ ¬ ∃ B : Set X, IsEVSBasis ℝ B := by
  let e₀ : FeasibleNoBasisEVS := ⟨1, zero_le_one, fun _ => 0, Or.inl fun _ => rfl⟩
  have he₀_np : e₀ ∈ nonPrimitiveSet FeasibleNoBasisEVS := by
    rw [mem_nonPrimitiveSet, feasibleNoBasis_primitiveSpace_eq_zero, Set.mem_singleton_iff]
    intro h
    have h1 : (1 : ℝ) = 0 := by simpa [e₀] using congrArg FeasibleNoBasisEVS.fst h
    norm_num at h1
  have he₀_feas : e₀ ∈ feasibleSet ℝ FeasibleNoBasisEVS := by
    refine mem_feasibleSet.mpr ⟨he₀_np, fun y hy hyx => ?_⟩
    rw [mem_nonPrimitiveSet, feasibleNoBasis_primitiveSpace_eq_zero, Set.mem_singleton_iff] at hy
    have hyseq : ∀ n : ℕ, y.seq n = 0 := fun n =>
      le_antisymm (hyx.2 n) (y.seq_nonneg n)
    have hyfst_pos : 0 < y.fst := by
      refine lt_of_le_of_ne y.fst_nonneg fun h0 => hy ?_
      exact FeasibleNoBasisEVS.ext h0.symm (funext hyseq)
    refine mem_testingSet.mpr ⟨y.fst, hyfst_pos.ne', 0, zero_mem_primitiveSpace (K := ℝ), ?_⟩
    refine ⟨?_, fun n => ?_⟩
    · change |y.fst| * 1 + 0 ≤ y.fst
      rw [abs_of_pos hyfst_pos, mul_one, add_zero]
    · change |y.fst| * 0 + 0 ≤ y.seq n
      rw [mul_zero, add_zero]
      exact y.seq_nonneg n
  refine ⟨FeasibleNoBasisEVS, inferInstance, ⟨e₀, he₀_feas⟩, fun hex => ?_⟩
  have hgen := exists_isEVSBasis_iff_isGenerator_feasibleSet.mp hex
  let z : FeasibleNoBasisEVS := ⟨0, le_rfl, fun _ => 1, Or.inr fun _ => zero_lt_one⟩
  have hz_np : z ∈ nonPrimitiveSet FeasibleNoBasisEVS := by
    rw [mem_nonPrimitiveSet, feasibleNoBasis_primitiveSpace_eq_zero, Set.mem_singleton_iff]
    intro h
    have h1 : (1 : ℝ) = 0 := by simpa [z] using congrFun (congrArg FeasibleNoBasisEVS.seq h) 0
    norm_num at h1
  rcases hgen.mem_exists_testingSet hz_np with ⟨q, hqQ, hzq⟩
  have hq_seq0 : ∀ n : ℕ, q.seq n = 0 := by
    rcases q.seq_pos_or_zero with h0 | hpos
    · exact h0
    · exfalso
      let w : FeasibleNoBasisEVS :=
        ⟨q.fst, q.fst_nonneg, fun n => q.seq n / ((n : ℝ) + 2),
          Or.inr fun n => div_pos (hpos n) (by positivity)⟩
      have hw_np : w ∈ nonPrimitiveSet FeasibleNoBasisEVS := by
        rw [mem_nonPrimitiveSet, feasibleNoBasis_primitiveSpace_eq_zero, Set.mem_singleton_iff]
        intro h
        have h0 : q.seq 0 / (2 : ℝ) = 0 := by
          simpa [w] using congrFun (congrArg FeasibleNoBasisEVS.seq h) 0
        have hpos0 : 0 < q.seq 0 / (2 : ℝ) := div_pos (hpos 0) zero_lt_two
        linarith
      have hw_le : w ≤ q := ⟨le_rfl, fun n => by
        exact div_le_self (hpos n).le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      have hw_mem := (mem_feasibleSet.mp hqQ).2 w hw_np hw_le
      rcases mem_testingSet.mp hw_mem with ⟨α, hα, p, hp0, hle⟩
      rw [feasibleNoBasis_primitiveSpace_eq_zero, Set.mem_singleton_iff] at hp0
      subst hp0
      rcases exists_nat_one_div_lt (abs_pos.mpr hα) with ⟨n, hn⟩
      have hseq_le : |α| * q.seq n + 0 ≤ q.seq n / ((n : ℝ) + 2) := hle.2 n
      have hle_div : |α| ≤ 1 / ((n : ℝ) + 2) := by
        have hmul : |α| * q.seq n ≤ (1 / ((n : ℝ) + 2)) * q.seq n := by
          simpa [div_eq_mul_inv, mul_comm] using hseq_le
        exact le_of_mul_le_mul_right hmul (hpos n)
      have hlt_div : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
  have hq_ne0 : q ≠ 0 := by
    have hq_np := (mem_feasibleSet.mp hqQ).1
    rw [mem_nonPrimitiveSet, feasibleNoBasis_primitiveSpace_eq_zero, Set.mem_singleton_iff] at hq_np
    exact hq_np
  have hq_fst_pos : 0 < q.fst := by
    refine lt_of_le_of_ne q.fst_nonneg fun h0 => hq_ne0 ?_
    exact FeasibleNoBasisEVS.ext h0.symm (funext hq_seq0)
  rcases mem_testingSet.mp hzq with ⟨α, hα, p, hp0, hle⟩
  rw [feasibleNoBasis_primitiveSpace_eq_zero, Set.mem_singleton_iff] at hp0
  subst hp0
  have hfst_le : |α| * q.fst + 0 ≤ (0 : ℝ) := hle.1
  linarith [mul_pos (abs_pos.mpr hα) hq_fst_pos]

end CounterexampleFeasibleNonemptyNoBasis

end Papers.arxiv_2411_15141
end
