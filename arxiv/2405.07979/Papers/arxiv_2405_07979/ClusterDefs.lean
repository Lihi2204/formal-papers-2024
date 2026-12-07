module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v5),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2405_07979.EstimatorDefs

/-!
# Clusterings, Transformation Matrices, Bernoulli GCR, and Completely Randomized GCR Designs

Cluster-level structures and experimental design probability measures from Section 2.3,
Section 3.2, and Appendix A.2 (`2_model.tex`, `3_estimator.tex`, `a2_CRD.tex`):

* Clusterings `C : Finpartition (Finset.univ : Finset V)`, cluster images `clusterImage`,
  cluster neighborhoods `clusterNbhd`, low-order and higher-order cluster subset families
  `clusterSubsets` and `clusterSubsetsGt`, block heights `blockHeight`, and the tall
  cluster-membership transformation matrix `clusterTransformMatrix` (`D_i^β`).
* Cluster-level feature vectors `wTilde`, `wTildeGt`, contrast vector `psiVec`, aggregated
  effect coefficients `xVec`, `xVecGt`, monotonicity assumptions `HasConstantClusterSign` and
  `HasStrictConstantClusterSign`, and cluster-reduced estimators `clusterUnitEst`,
  `clusterTteHat`, and `clusterGammaParam`.
* Bernoulli graph cluster randomized designs `bernoulliClusterMeasure` and `gcrMeasure`
  (`GCR(C, p)`), and completely randomized designs `crdClusterMeasure` (`CRD(k)`) and
  `crdGcrMeasure` (`GCR_Comp(C, k)`).

## Main declarations

* `Papers.arxiv_2405_07979.clusterImage`, `clusterNbhd`, `clusterSubsets`, `clusterSubsetsGt`
* `Papers.arxiv_2405_07979.blockHeight`, `clusterTransformMatrix`, `clusterToUnit`
* `Papers.arxiv_2405_07979.wTilde`, `wTildeGt`, `psiVec`, `xVec`, `xVecGt`,
  `HasConstantClusterSign`, `HasStrictConstantClusterSign`
* `Papers.arxiv_2405_07979.clusterDesignMatrix`, `clusterUnitEst`, `clusterTteHat`,
  `clusterGammaParam`
* `Papers.arxiv_2405_07979.bernoulliBoolMeasure`, `bernoulliClusterMeasure`, `gcrMeasure`,
  `crdClusterMeasure`, `crdGcrMeasure`

## Source correspondence

* `2_model.tex` (`arXiv:2405.07979v5`): `subsec:designs`.
* `3_estimator.tex` (`arXiv:2405.07979v5`): `subsec:pi_gcr`,
  `eq:ztilde_to_wtilde`, `eq:gcr_bern_tte_hat`.
* `a2_CRD.tex` (`arXiv:2405.07979v5`): `sec:crd`,
  `eq:gcrcomp_est`, `ass:strong_mono`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset ENNReal NNReal ProbabilityTheory

section ClusterCombinatorics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cluster image `C(S) = {C(j) : j ∈ S}` of a subset of individuals `S` under a clustering `C`. -/
def clusterImage (C : Finpartition (Finset.univ : Finset V)) (S : Finset V) :
    Finset (Finset V) :=
  S.image C.part

lemma clusterImage_def (C : Finpartition (Finset.univ : Finset V)) (S : Finset V) :
    clusterImage C S = S.image C.part := by rfl

@[simp, grind =]
theorem mem_clusterImage_iff {C : Finpartition (Finset.univ : Finset V)} {S : Finset V}
    {K : Finset V} :
    K ∈ clusterImage C S ↔ ∃ j ∈ S, C.part j = K := by
  simp [clusterImage]

@[simp]
theorem clusterImage_empty (C : Finpartition (Finset.univ : Finset V)) :
    clusterImage C ∅ = ∅ := by simp [clusterImage]

@[simp]
theorem clusterImage_eq_empty_iff {C : Finpartition (Finset.univ : Finset V)} {S : Finset V} :
    clusterImage C S = ∅ ↔ S = ∅ := by
  simp [clusterImage]

theorem card_clusterImage_le (C : Finpartition (Finset.univ : Finset V)) (S : Finset V) :
    #(clusterImage C S) ≤ #S :=
  Finset.card_image_le

/-- Cluster neighborhood `C(N_i) = {C(j) : j ∈ N_i}` of individual `i`. -/
def clusterNbhd (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) : Finset (Finset V) :=
  clusterImage C (inNbhd G i)

lemma clusterNbhd_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) :
    clusterNbhd G C i = clusterImage C (inNbhd G i) := by rfl

@[simp, grind =]
theorem mem_clusterNbhd_iff {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {i : V} {K : Finset V} :
    K ∈ clusterNbhd G C i ↔ ∃ j ∈ inNbhd G i, C.part j = K := by
  simp [clusterNbhd]

theorem subset_parts_of_mem_clusterNbhd {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {i : V} {K : Finset V}
    (hK : K ∈ clusterNbhd G C i) : K ∈ C.parts := by
  obtain ⟨j, _, rfl⟩ := mem_clusterNbhd_iff.mp hK
  exact C.part_mem.mpr (Finset.mem_univ j)

theorem clusterNbhd_subset_parts (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) :
    clusterNbhd G C i ⊆ C.parts :=
  fun _ hK ↦ subset_parts_of_mem_clusterNbhd hK

theorem card_clusterNbhd_le_parts (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) :
    #(clusterNbhd G C i) ≤ #C.parts :=
  Finset.card_le_card (clusterNbhd_subset_parts G C i)

theorem card_clusterNbhd_le_inDegree (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (i : V) :
    #(clusterNbhd G C i) ≤ G.inDegree i := by
  rw [← card_inNbhd]; exact Finset.card_image_le

/-- Low-order cluster-subset family `C_i^β = {U ⊆ C(N_i) : |U| ≤ β}`. -/
def clusterSubsets (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    Finset (Finset (Finset V)) :=
  (clusterNbhd G C i).powersetCardLe β

lemma clusterSubsets_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    clusterSubsets G C β i = (clusterNbhd G C i).powersetCardLe β := by rfl

@[simp, grind =]
theorem mem_clusterSubsets_iff {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {β : ℕ} {i : V} {U : Finset (Finset V)} :
    U ∈ clusterSubsets G C β i ↔ U ⊆ clusterNbhd G C i ∧ #U ≤ β := by
  simp [clusterSubsets]

theorem empty_mem_clusterSubsets (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    ∅ ∈ clusterSubsets G C β i := by
  simp [clusterSubsets]

theorem clusterImage_mem_clusterSubsets {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {β : ℕ} {i : V}
    (S : nbhdSubsets G β i) :
    clusterImage C S.1 ∈ clusterSubsets G C β i := by
  obtain ⟨hSN, hScard⟩ := mem_nbhdSubsets_iff.mp S.2
  exact mem_clusterSubsets_iff.mpr ⟨Finset.image_subset_image hSN,
    (card_clusterImage_le C S.1).trans hScard⟩

/-- Higher-order cluster-subset family `C_i^{>β}` in `C_i^{β*} \ C_i^β`. -/
def clusterSubsetsGt (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β βStar : ℕ) (i : V) :
    Finset (Finset (Finset V)) :=
  clusterSubsets G C βStar i \ clusterSubsets G C β i

lemma clusterSubsetsGt_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β βStar : ℕ) (i : V) :
    clusterSubsetsGt G C β βStar i = clusterSubsets G C βStar i \ clusterSubsets G C β i := by
  rfl

@[simp, grind =]
theorem mem_clusterSubsetsGt_iff {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {β βStar : ℕ} {i : V} {U : Finset (Finset V)} :
    U ∈ clusterSubsetsGt G C β βStar i ↔ U ⊆ clusterNbhd G C i ∧ β < #U ∧ #U ≤ βStar := by
  simp only [clusterSubsetsGt, Finset.mem_sdiff, mem_clusterSubsets_iff, not_and, not_le]
  tauto

/-- Block height `M_i^β(U) = #{S ∈ S_i^β : C(S) = U}` of a cluster subset `U`. -/
def blockHeight (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (U : Finset (Finset V)) : ℕ :=
  #((nbhdSubsets G β i).filter fun S ↦ clusterImage C S = U)

lemma blockHeight_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (U : Finset (Finset V)) :
    blockHeight G C β i U = #((nbhdSubsets G β i).filter fun S ↦ clusterImage C S = U) := by rfl

@[simp]
theorem blockHeight_empty (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    blockHeight G C β i ∅ = 1 := by
  rw [blockHeight_def]
  have hflt : ((nbhdSubsets G β i).filter fun S ↦ clusterImage C S = ∅) = {∅} := by
    ext S
    simp only [Finset.mem_filter, mem_nbhdSubsets_iff, clusterImage_eq_empty_iff,
      Finset.mem_singleton]
    exact ⟨And.right, fun h ↦ by subst h; simp⟩
  rw [hflt]; simp

/-- Every cluster subset `U ∈ C_i^β` has strictly positive block height `1 ≤ M_i^β(U)`. -/
theorem blockHeight_pos {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {β : ℕ} {i : V} {U : Finset (Finset V)}
    (hU : U ∈ clusterSubsets G C β i) :
    0 < blockHeight G C β i U := by
  obtain ⟨hUsub, hUcard⟩ := mem_clusterSubsets_iff.mp hU
  let pick : {K // K ∈ U} → V := fun K ↦ (mem_clusterNbhd_iff.mp (hUsub K.2)).choose
  have hpick_nbhd : ∀ K : {K // K ∈ U}, pick K ∈ inNbhd G i :=
    fun K ↦ (mem_clusterNbhd_iff.mp (hUsub K.2)).choose_spec.1
  have hpick_part : ∀ K : {K // K ∈ U}, C.part (pick K) = K.1 :=
    fun K ↦ (mem_clusterNbhd_iff.mp (hUsub K.2)).choose_spec.2
  let S : Finset V := U.attach.image pick
  have hSN : S ⊆ inNbhd G i := by
    intro x hx
    obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hx
    exact hpick_nbhd K
  have hScard : #S ≤ β :=
    (Finset.card_image_le.trans (by simp)).trans hUcard
  have hCS : clusterImage C S = U := by
    ext K
    simp only [mem_clusterImage_iff, S, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, ⟨K', hK', rfl⟩, rfl⟩
      simpa [hpick_part ⟨K', hK'⟩] using hK'
    · intro hK
      exact ⟨pick ⟨K, hK⟩, ⟨K, hK, rfl⟩, hpick_part ⟨K, hK⟩⟩
  rw [blockHeight_def, Finset.card_pos]
  exact ⟨S, Finset.mem_filter.mpr ⟨mem_nbhdSubsets_iff.mpr ⟨hSN, hScard⟩, hCS⟩⟩

/-- Rectangular cluster-membership transformation matrix `D_i^β` with
`(D_i^β)_{S, U} = I(C(S) = U)`. -/
def clusterTransformMatrix (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    Matrix (nbhdSubsets G β i) (clusterSubsets G C β i) ℝ :=
  Matrix.of fun S U ↦ if clusterImage C S.1 = U.1 then 1 else 0

lemma clusterTransformMatrix_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    clusterTransformMatrix G C β i =
      Matrix.of fun S U ↦ if clusterImage C S.1 = U.1 then 1 else 0 := by rfl

@[simp]
theorem clusterTransformMatrix_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V)
    (S : nbhdSubsets G β i) (U : clusterSubsets G C β i) :
    clusterTransformMatrix G C β i S U = if clusterImage C S.1 = U.1 then 1 else 0 := by rfl

/-- Unit treatment assignment `z_j = w_{C(j)}` inherited from cluster treatment decisions
`w : C.parts → Bool`. -/
def clusterToUnit (C : Finpartition (Finset.univ : Finset V)) (w : C.parts → Bool) :
    V → Bool :=
  fun j ↦ w ⟨C.part j, C.part_mem.mpr (Finset.mem_univ j)⟩

lemma clusterToUnit_def (C : Finpartition (Finset.univ : Finset V)) (w : C.parts → Bool) :
    clusterToUnit C w = fun j ↦ w ⟨C.part j, C.part_mem.mpr (Finset.mem_univ j)⟩ := by rfl

@[simp]
theorem clusterToUnit_apply (C : Finpartition (Finset.univ : Finset V)) (w : C.parts → Bool)
    (j : V) :
    clusterToUnit C w j = w ⟨C.part j, C.part_mem.mpr (Finset.mem_univ j)⟩ := by rfl

@[simp]
theorem clusterToUnit_allFalse (C : Finpartition (Finset.univ : Finset V)) :
    clusterToUnit C (fun _ ↦ false) = allControl := by ext j; simp

@[simp]
theorem clusterToUnit_allTrue (C : Finpartition (Finset.univ : Finset V)) :
    clusterToUnit C (fun _ ↦ true) = allTreat := by ext j; simp

/-- Cluster-level monomial feature vector `w̃_i^β` indexed by `U ∈ C_i^β`. -/
def wTilde (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (w : C.parts → Bool) :
    clusterSubsets G C β i → ℝ :=
  fun U ↦ ∏ K ∈ U.1.attach,
    treatInd (w ⟨K.1, subset_parts_of_mem_clusterNbhd ((mem_clusterSubsets_iff.mp U.2).1 K.2)⟩)

lemma wTilde_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (w : C.parts → Bool) :
    wTilde G C β i w = fun U ↦ ∏ K ∈ U.1.attach,
      treatInd (w ⟨K.1,
        subset_parts_of_mem_clusterNbhd ((mem_clusterSubsets_iff.mp U.2).1 K.2)⟩) := by rfl

@[simp]
theorem wTilde_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (w : C.parts → Bool)
    (U : clusterSubsets G C β i) :
    wTilde G C β i w U = ∏ K ∈ U.1.attach,
      treatInd (w ⟨K.1,
        subset_parts_of_mem_clusterNbhd ((mem_clusterSubsets_iff.mp U.2).1 K.2)⟩) := by rfl

/-- Higher-order cluster monomial feature vector `w̃_i^{>β}` indexed by `U ∈ C_i^{β*} \ C_i^β`. -/
def wTildeGt (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β βStar : ℕ) (i : V) (w : C.parts → Bool) :
    clusterSubsetsGt G C β βStar i → ℝ :=
  fun U ↦ ∏ K ∈ U.1.attach,
    treatInd (w ⟨K.1,
      subset_parts_of_mem_clusterNbhd ((mem_clusterSubsetsGt_iff.mp U.2).1 K.2)⟩)

lemma wTildeGt_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β βStar : ℕ) (i : V) (w : C.parts → Bool) :
    wTildeGt G C β βStar i w = fun U ↦ ∏ K ∈ U.1.attach,
      treatInd (w ⟨K.1,
        subset_parts_of_mem_clusterNbhd ((mem_clusterSubsetsGt_iff.mp U.2).1 K.2)⟩) := by rfl

@[simp]
theorem wTildeGt_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β βStar : ℕ) (i : V) (w : C.parts → Bool)
    (U : clusterSubsetsGt G C β βStar i) :
    wTildeGt G C β βStar i w U = ∏ K ∈ U.1.attach,
      treatInd (w ⟨K.1,
        subset_parts_of_mem_clusterNbhd ((mem_clusterSubsetsGt_iff.mp U.2).1 K.2)⟩) := by rfl

/-- Cluster-estimand contrast vector `ψ_i^β` with `0` at `∅` and `1` at every nonempty
`U ∈ C_i^β`. -/
def psiVec (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    clusterSubsets G C β i → ℝ :=
  fun U ↦ if U.1 = ∅ then 0 else 1

lemma psiVec_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) :
    psiVec G C β i = fun U ↦ if U.1 = ∅ then 0 else 1 := by rfl

@[simp]
theorem psiVec_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (β : ℕ) (i : V) (U : clusterSubsets G C β i) :
    psiVec G C β i U = if U.1 = ∅ then 0 else 1 := by rfl

/-- Cluster-aggregated effect coefficient vector `x_i^β = (D_i^β)ᵀ *ᵥ c_i^β`. -/
def xVec (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) (β : ℕ) (i : V) :
    clusterSubsets G C β i → ℝ :=
  (clusterTransformMatrix G C β i)ᵀ *ᵥ cVec G Y β i

lemma xVec_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) (β : ℕ) (i : V) :
    xVec G C Y β i = (clusterTransformMatrix G C β i)ᵀ *ᵥ cVec G Y β i := by rfl

theorem xVec_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) (β : ℕ) (i : V)
    (U : clusterSubsets G C β i) :
    xVec G C Y β i U =
      ∑ S ∈ (nbhdSubsets G β i).filter (fun S ↦ clusterImage C S = U.1),
        monomialCoeff G Y i S := by
  simp only [xVec_def, mulVec, dotProduct, transpose_apply, clusterTransformMatrix_apply,
    cVec_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.univ_eq_attach, ← Finset.sum_filter (p := fun S : nbhdSubsets G β i ↦
    clusterImage C S.1 = U.1)]
  refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
  · intro ⟨S, hS⟩ hmem
    rw [Finset.mem_filter] at hmem ⊢
    exact ⟨hS, hmem.2⟩
  · intro ⟨S₁, _⟩ _ ⟨S₂, _⟩ _ h; exact Subtype.ext h
  · intro S hmem
    rw [Finset.mem_filter] at hmem
    exact ⟨⟨S, hmem.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmem.2⟩, rfl⟩
  · intro _ _; rfl

/-- Higher-order cluster-aggregated coefficients `x_i^{>β}` indexed by `U ∈ C_i^{β*} \ C_i^β`
(`cor:gcr_bias_bound`). -/
def xVecGt (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) (β βStar : ℕ) (i : V) :
    clusterSubsetsGt G C β βStar i → ℝ :=
  fun U ↦ xVec G C Y βStar i
    ⟨U.1, mem_clusterSubsets_iff.mpr
      ⟨(mem_clusterSubsetsGt_iff.mp U.2).1, (mem_clusterSubsetsGt_iff.mp U.2).2.2⟩⟩

lemma xVecGt_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) (β βStar : ℕ) (i : V) :
    xVecGt G C Y β βStar i =
      fun U ↦ xVec G C Y βStar i
        ⟨U.1, mem_clusterSubsets_iff.mpr
          ⟨(mem_clusterSubsetsGt_iff.mp U.2).1, (mem_clusterSubsetsGt_iff.mp U.2).2.2⟩⟩ := by rfl

@[simp]
theorem xVecGt_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) (β βStar : ℕ) (i : V)
    (U : clusterSubsetsGt G C β βStar i) :
    xVecGt G C Y β βStar i U =
      xVec G C Y βStar i
        ⟨U.1, mem_clusterSubsets_iff.mpr
          ⟨(mem_clusterSubsetsGt_iff.mp U.2).1, (mem_clusterSubsetsGt_iff.mp U.2).2.2⟩⟩ := by rfl

/-- Weak monotonicity / constant-sign condition across cluster-aggregated coefficients
(`ass:strong_mono`): either all `x_{i, U} ≥ 0` or all `x_{i, U} ≤ 0` across `i` and `U ∈ C_i^1`. -/
def HasConstantClusterSign (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) : Prop :=
  (∀ i (U : clusterSubsets G C 1 i), 0 ≤ xVec G C Y 1 i U) ∨
    (∀ i (U : clusterSubsets G C 1 i), xVec G C Y 1 i U ≤ 0)

lemma hasConstantClusterSign_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) :
    HasConstantClusterSign G C Y =
      ((∀ i (U : clusterSubsets G C 1 i), 0 ≤ xVec G C Y 1 i U) ∨
        (∀ i (U : clusterSubsets G C 1 i), xVec G C Y 1 i U ≤ 0)) := by rfl

@[simp]
theorem hasConstantClusterSign_iff {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} :
    HasConstantClusterSign G C Y ↔
      (∀ i (U : clusterSubsets G C 1 i), 0 ≤ xVec G C Y 1 i U) ∨
        (∀ i (U : clusterSubsets G C 1 i), xVec G C Y 1 i U ≤ 0) := by rfl

/-- Strict constant-sign condition across cluster-aggregated coefficients (`ass:strong_mono`):
either all `x_{i, U} > 0` or all `x_{i, U} < 0` across `i` and `U ∈ C_i^1`. -/
def HasStrictConstantClusterSign (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) : Prop :=
  (∀ i (U : clusterSubsets G C 1 i), 0 < xVec G C Y 1 i U) ∨
    (∀ i (U : clusterSubsets G C 1 i), xVec G C Y 1 i U < 0)

lemma hasStrictConstantClusterSign_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) :
    HasStrictConstantClusterSign G C Y =
      ((∀ i (U : clusterSubsets G C 1 i), 0 < xVec G C Y 1 i U) ∨
        (∀ i (U : clusterSubsets G C 1 i), xVec G C Y 1 i U < 0)) := by rfl

@[simp]
theorem hasStrictConstantClusterSign_iff {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ} :
    HasStrictConstantClusterSign G C Y ↔
      (∀ i (U : clusterSubsets G C 1 i), 0 < xVec G C Y 1 i U) ∨
        (∀ i (U : clusterSubsets G C 1 i), xVec G C Y 1 i U < 0) := by rfl

theorem HasStrictConstantClusterSign.hasConstantClusterSign {G : Digraph V} [DecidableRel G.Adj]
    {C : Finpartition (Finset.univ : Finset V)} {Y : V → (V → Bool) → ℝ}
    (h : HasStrictConstantClusterSign G C Y) :
    HasConstantClusterSign G C Y :=
  h.imp (fun hpos i U ↦ le_of_lt (hpos i U)) (fun hneg i U ↦ le_of_lt (hneg i U))

/-- Cluster-level design matrix `E_ν[w̃_i^β (w̃_i^β)ᵀ]` under a cluster law `ν`. -/
noncomputable def clusterDesignMatrix (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    (β : ℕ) (i : V) : Matrix (clusterSubsets G C β i) (clusterSubsets G C β i) ℝ :=
  Matrix.of fun U W ↦ ∫ w, wTilde G C β i w U * wTilde G C β i w W ∂ν

lemma clusterDesignMatrix_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    (β : ℕ) (i : V) :
    clusterDesignMatrix G C ν β i =
      Matrix.of fun U W ↦ ∫ w, wTilde G C β i w U * wTilde G C β i w W ∂ν := by rfl

@[simp]
theorem clusterDesignMatrix_apply (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    (β : ℕ) (i : V) (U W : clusterSubsets G C β i) :
    clusterDesignMatrix G C ν β i U W = ∫ w, wTilde G C β i w U * wTilde G C β i w W ∂ν := by rfl

theorem isHermitian_clusterDesignMatrix (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    (β : ℕ) (i : V) :
    (clusterDesignMatrix G C ν β i).IsHermitian := by
  ext U W; simp [clusterDesignMatrix_apply, mul_comm]

@[simp]
theorem transpose_pinv_clusterDesignMatrix (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    (β : ℕ) (i : V) :
    (clusterDesignMatrix G C ν β i).pinvᵀ = (clusterDesignMatrix G C ν β i).pinv := by
  change (clusterDesignMatrix G C ν β i).pinv.IsHermitian
  rw [IsHermitian, ← Matrix.pinv_conjTranspose, (isHermitian_clusterDesignMatrix G C ν β i).eq]

/-- Cluster-level unit estimator `⟨ψ_i^β, x̂_i^β(w)⟩ = Y_i(clusterToUnit C w) · ⟨W† ψ_i^β, w̃_i^β⟩`
(`eq:gcrcomp_est`, `a2_CRD.tex`). -/
noncomputable def clusterUnitEst (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ)
    (ν : Measure (C.parts → Bool)) (β : ℕ) (i : V) (w : C.parts → Bool) : ℝ :=
  Y i (clusterToUnit C w) *
    (((clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i) ⬝ᵥ wTilde G C β i w)

lemma clusterUnitEst_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ)
    (ν : Measure (C.parts → Bool)) (β : ℕ) (i : V) (w : C.parts → Bool) :
    clusterUnitEst G C Y ν β i w =
      Y i (clusterToUnit C w) *
        (((clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i) ⬝ᵥ wTilde G C β i w) := by rfl

/-- Cluster-reduced pseudoinverse estimator
`TTE_hat_β = (1 / |V|) ∑_i Y_i(w) ⟨E[w̃_i^β (w̃_i^β)ᵀ]† ψ_i^β, w̃_i^β⟩` (`eq:gcr_bern_tte_hat`,
`eq:gcrcomp_est`). -/
noncomputable def clusterTteHat (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ)
    (ν : Measure (C.parts → Bool)) (β : ℕ) (w : C.parts → Bool) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, clusterUnitEst G C Y ν β i w

lemma clusterTteHat_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ)
    (ν : Measure (C.parts → Bool)) (β : ℕ) (w : C.parts → Bool) :
    clusterTteHat G C Y ν β w =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, clusterUnitEst G C Y ν β i w := by rfl

/-- Cluster-level variance proxy `√((ψ_i^β)ᵀ E_ν[w̃_i^β (w̃_i^β)ᵀ]† ψ_i^β)`. -/
noncomputable def clusterGammaParam (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    (β : ℕ) (i : V) : ℝ :=
  Real.sqrt (psiVec G C β i ⬝ᵥ ((clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i))

lemma clusterGammaParam_def (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (ν : Measure (C.parts → Bool))
    (β : ℕ) (i : V) :
    clusterGammaParam G C ν β i =
      Real.sqrt (psiVec G C β i ⬝ᵥ ((clusterDesignMatrix G C ν β i).pinv *ᵥ psiVec G C β i)) := by
  rfl

end ClusterCombinatorics

/-! ### Bernoulli and Completely Randomized Cluster Measures -/

section BernoulliPrimitive

/-- Clamped probability parameter `max 0 (min p 1) ∈ [0, 1]` used to equip Bernoulli measures
with unconditional `IsProbabilityMeasure` instances while theorems carry explicit `0 < p` and
`p < 1` hypotheses. -/
def clampedProb (p : ℝ) : unitInterval :=
  ⟨max 0 (min p 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right p 1)⟩⟩

lemma clampedProb_def (p : ℝ) :
    clampedProb p =
      ⟨max 0 (min p 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right p 1)⟩⟩ := by rfl

@[simp]
theorem coe_clampedProb_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (clampedProb p : ℝ) = p := by
  change max 0 (min p 1) = p
  rw [min_eq_left hp1, max_eq_right hp0]

/-- Single-bit `Bern(p)` probability measure on `Bool`. -/
noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (clampedProb p)

lemma bernoulliBoolMeasure_def (p : ℝ) :
    bernoulliBoolMeasure p = ProbabilityTheory.bernoulliMeasure true false (clampedProb p) := by
  rfl

/-- Every `bernoulliBoolMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliBool (p : ℝ) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  rw [bernoulliBoolMeasure_def]; infer_instance

theorem integral_bernoulliBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    ∫ b, f b ∂bernoulliBoolMeasure p = p * f true + (1 - p) * f false := by
  rw [bernoulliBoolMeasure_def, ProbabilityTheory.integral_bernoulliMeasure,
    coe_clampedProb_of_mem_Icc hp0 hp1, smul_eq_mul, smul_eq_mul]

end BernoulliPrimitive

section ClusterMeasures

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Independent `Bern(p)` cluster treatment law on `C.parts → Bool`. -/
noncomputable def bernoulliClusterMeasure (C : Finpartition (Finset.univ : Finset V)) (p : ℝ) :
    Measure (C.parts → Bool) :=
  Measure.pi fun _ : C.parts ↦ bernoulliBoolMeasure p

lemma bernoulliClusterMeasure_def (C : Finpartition (Finset.univ : Finset V)) (p : ℝ) :
    bernoulliClusterMeasure C p = Measure.pi fun _ : C.parts ↦ bernoulliBoolMeasure p := by rfl

/-- `bernoulliClusterMeasure C p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliCluster (C : Finpartition (Finset.univ : Finset V))
    (p : ℝ) : IsProbabilityMeasure (bernoulliClusterMeasure C p) := by
  rw [bernoulliClusterMeasure_def]; infer_instance

/-- Bernoulli graph cluster randomized design `GCR(C, p)` on `V → Bool` (`subsec:designs`). -/
noncomputable def gcrMeasure (C : Finpartition (Finset.univ : Finset V)) (p : ℝ) :
    Measure (V → Bool) :=
  (bernoulliClusterMeasure C p).map (clusterToUnit C)

lemma gcrMeasure_def (C : Finpartition (Finset.univ : Finset V)) (p : ℝ) :
    gcrMeasure C p = (bernoulliClusterMeasure C p).map (clusterToUnit C) := by rfl

/-- `gcrMeasure C p` is a probability measure. -/
instance instIsProbabilityMeasureGcr (C : Finpartition (Finset.univ : Finset V)) (p : ℝ) :
    IsProbabilityMeasure (gcrMeasure C p) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

theorem integral_gcrMeasure (C : Finpartition (Finset.univ : Finset V)) (p : ℝ)
    (f : (V → Bool) → ℝ) :
    ∫ z, f z ∂gcrMeasure C p = ∫ w, f (clusterToUnit C w) ∂bernoulliClusterMeasure C p :=
  integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable

/-- Indicator vector on `C.parts → Bool` associated with a subset `S ⊆ C.parts` of treated
clusters. -/
def subsetToClusterTreat (C : Finpartition (Finset.univ : Finset V))
    (S : Finset (Finset V)) : C.parts → Bool :=
  fun K ↦ decide (K.1 ∈ S)

lemma subsetToClusterTreat_def (C : Finpartition (Finset.univ : Finset V))
    (S : Finset (Finset V)) :
    subsetToClusterTreat C S = fun K ↦ decide (K.1 ∈ S) := by rfl

@[simp]
theorem subsetToClusterTreat_apply (C : Finpartition (Finset.univ : Finset V))
    (S : Finset (Finset V)) (K : C.parts) :
    subsetToClusterTreat C S K = decide (K.1 ∈ S) := by rfl

/-- Completely randomized cluster law `CRD(k)` selecting `k` out of `|C|` clusters uniformly at
random (`sec:crd`). -/
noncomputable def crdClusterMeasure (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) :
    Measure (C.parts → Bool) :=
  (Measure.uniformOfFinset (C.parts.powersetCard k)).map (subsetToClusterTreat C)

lemma crdClusterMeasure_def (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) :
    crdClusterMeasure C k =
      (Measure.uniformOfFinset (C.parts.powersetCard k)).map (subsetToClusterTreat C) := by rfl

theorem isProbabilityMeasure_crdClusterMeasure {C : Finpartition (Finset.univ : Finset V)}
    {k : ℕ} (hk : k ≤ #C.parts) :
    IsProbabilityMeasure (crdClusterMeasure C k) := by
  have hne : (C.parts.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  have hcard : (#(C.parts.powersetCard k) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hne
  have hunif : IsProbabilityMeasure (Measure.uniformOfFinset (C.parts.powersetCard k)) := by
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self hcard (ENNReal.natCast_ne_top _)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr hunif

theorem integral_crdClusterMeasure (C : Finpartition (Finset.univ : Finset V)) (k : ℕ)
    (f : (C.parts → Bool) → ℝ) :
    ∫ w, f w ∂crdClusterMeasure C k =
      (((#C.parts).choose k : ℕ) : ℝ)⁻¹ *
        ∑ S ∈ C.parts.powersetCard k, f (subsetToClusterTreat C S) := by
  rw [crdClusterMeasure_def, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  have hfin : IsFiniteMeasure (Measure.uniformOfFinset (C.parts.powersetCard k)) := by
    refine ⟨?_⟩
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    by_cases h0 : #(C.parts.powersetCard k) = 0
    · simp [h0]
    · exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (by exact_mod_cast h0)
  rw [integral_fintype Integrable.of_finite]
  have hterm : ∀ S : Finset (Finset V),
      (Measure.uniformOfFinset (C.parts.powersetCard k)).real {S} •
        f (subsetToClusterTreat C S) =
      if S ∈ C.parts.powersetCard k then
        (((#C.parts).choose k : ℕ) : ℝ)⁻¹ * f (subsetToClusterTreat C S)
      else 0 := by
    intro S
    rw [Measure.real, Measure.uniformOfFinset_apply_singleton, smul_eq_mul,
      Finset.card_powersetCard]
    split_ifs with hS
    · simp
    · simp
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.mul_sum]

/-- Completely randomized graph cluster design `GCR_Comp(C, k)` on `V → Bool` (`sec:crd`). -/
noncomputable def crdGcrMeasure (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) :
    Measure (V → Bool) :=
  (crdClusterMeasure C k).map (clusterToUnit C)

lemma crdGcrMeasure_def (C : Finpartition (Finset.univ : Finset V)) (k : ℕ) :
    crdGcrMeasure C k = (crdClusterMeasure C k).map (clusterToUnit C) := by rfl

theorem isProbabilityMeasure_crdGcrMeasure {C : Finpartition (Finset.univ : Finset V)}
    {k : ℕ} (hk : k ≤ #C.parts) :
    IsProbabilityMeasure (crdGcrMeasure C k) :=
  have := isProbabilityMeasure_crdClusterMeasure hk
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

theorem integral_crdGcrMeasure (C : Finpartition (Finset.univ : Finset V)) (k : ℕ)
    (f : (V → Bool) → ℝ) :
    ∫ z, f z ∂crdGcrMeasure C k = ∫ w, f (clusterToUnit C w) ∂crdClusterMeasure C k :=
  integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite _).aestronglyMeasurable

end ClusterMeasures

end Papers.arxiv_2405_07979
