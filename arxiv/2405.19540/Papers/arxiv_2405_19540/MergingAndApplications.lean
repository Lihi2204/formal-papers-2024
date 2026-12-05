module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Sokota, Dylan Sam, Christian
   Schroeder de Witt, Spencer Compton, Jakob Foerster, J. Zico Kolter, "Computing Low-Entropy
   Couplings for Large-Support Distributions", arXiv:2405.19540 (v1),
   https://arxiv.org/abs/2405.19540v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DistributedTesting.Exponents
public import Papers.arxiv_2405_19540.CouplingAndPartitions

/-!
# Posterior-Equivalence Merging and Information-Theoretic Steganography

Formalization of Section 5 (merging) and Section 6.2 / Appendix D.4 (information-theoretic
steganography) of Sokota, Sam, Schroeder de Witt, Compton, Foerster, and Kolter, *Computing
Low-Entropy Couplings for Large-Support Distributions* (`arXiv:2405.19540v1`):

1. **Mitigating Entropy Waste via Merging**: entropy-waste lower bound, posterior-equivalence
   grouping, merged coupling, posterior invariance, entropy reduction, fiber conditionals,
   recursive multi-round merging, and the worked $2 \times 3$ example.
2. **Information-Theoretic Steganography**: stochastic encodings, $\varepsilon$- and perfect
   security via $\mathrm{KL}(\mathcal{C}, \mathcal{S})$, mutual information, MAP error rate,
   OTP XOR uniformity, the two-step OTP stegosystem, and coupling/MEC characterizations.

## Main declarations

- Merging (`Section 5`): `entropyWasteLowerBound`, `entropyWasteLowerBound_le_jointEntropy_sub`,
  `mergingGroupOf`, `mergingPartition`, `mergedCoupling`, `isPMFCoupling_mergedCoupling`,
  `posteriorPMF_mergedCoupling_blockFun`, `jointEntropy_mergedCoupling_le`,
  `jointEntropy_mergedCoupling_lt_of_merged_pair`, `mergingSubgroupCond`,
  `bind_blockPMF_mergingSubgroupCond`, `mergingSubgroupCond_eq_pure_of_card_eq_one`,
  `mergingSubgroupCond_support_subset_block`, `mergingRecursiveCoupling`,
  `isPMFCoupling_mergingRecursiveCoupling`, `exampleMu`, `exampleNu`, `exampleCoupling`,
  `exampleCoupling_offDiagonal_zero`, `isMinimumEntropyCoupling_exampleCoupling`,
  `posteriorPMF_exampleCoupling_zero_eq_one`, `blockPMF_mergingPartition_exampleCoupling_values`,
  `mergingSubgroupCond_exampleCoupling_zero_one`, `jointEntropy_mergedCoupling_exampleCoupling_lt`.
- Steganography (`Section 6.2 & Appendix D.4`): `stegoJointPMF`, `stegotextPMF`, `pmfKLDiv`,
  `IsEpsSecureStego`, `IsPerfectlySecureStego`, `isPerfectlySecureStego_iff_stegotextPMF_eq`,
  `mutualInformation_of_isPMFCoupling`, `mapDecodingErrorRate`, `mapDecodingErrorRate_eq_one_sub`,
  `xorBitVec`, `map_xorBitVec_indepCoupling_uniformFintype`, `IsInducedByCoupling`,
  `isPerfectlySecureStego_iff_isInducedByCoupling`, `IsInducedByMEC`,
  `maximizes_mutualInformation_among_perfectlySecure_iff_isInducedByMEC`, `twoStepStegoJointPMF`,
  `twoStepMsgStegoPMF`, `twoStepStegoMarginal`, `condMutualInfoGivenKey`,
  `isPerfectlySecureStego_twoStep_of_isInducedByCoupling`,
  `mutualInformation_message_stego_eq_zero_of_otp`, `condMutualInfoGivenKey_twoStep_eq`,
  `maximizes_condMutualInfoGivenKey_among_perfectlySecure_iff_isInducedByMEC`.

## Source correspondence (`uai2024-template.tex`)

- Section 5 (`\label{sec:waste}`, lines 526–565): `entropyWasteLowerBound`, `mergingGroupOf`,
  `mergingPartition`, `mergedCoupling`, `mergingSubgroupCond`,
  `mergingSubgroupCond_eq_pure_of_card_eq_one`, `mergingSubgroupCond_support_subset_block`,
  `mergingRecursiveCoupling`, `isPMFCoupling_mergingRecursiveCoupling`, `exampleCoupling`,
  `exampleCoupling_offDiagonal_zero`, `blockPMF_mergingPartition_exampleCoupling_values`,
  `mergingSubgroupCond_exampleCoupling_zero_one`, `jointEntropy_mergedCoupling_exampleCoupling_lt`.
- Section 6.2 & Appendix D.4 (`\label{app:its}`, lines 615–625, 1004–1066): `stegoJointPMF`,
  `stegotextPMF`, `pmfKLDiv`, `IsEpsSecureStego`, `IsPerfectlySecureStego`,
  `mutualInformation_of_isPMFCoupling`, `mapDecodingErrorRate`, `mapDecodingErrorRate_eq_one_sub`,
  `BitVecSpace`, `xorBitVec`, `couplingEncoding`, `IsInducedByCoupling`,
  `isPerfectlySecureStego_iff_isInducedByCoupling`, `IsInducedByMEC`,
  `maximizes_mutualInformation_among_perfectlySecure_iff_isInducedByMEC`, `twoStepStegoJointPMF`,
  `twoStepMsgStegoPMF`, `twoStepStegoMarginal`, `condMutualInfoGivenKey`,
  `isPerfectlySecureStego_twoStep_of_isInducedByCoupling`,
  `mutualInformation_message_stego_eq_zero_of_otp`, `condMutualInfoGivenKey_twoStep_eq`,
  `maximizes_condMutualInfoGivenKey_among_perfectlySecure_iff_isInducedByMEC`.

## Formalization notes: None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2405_19540

/-! ## Section 5: Mitigating Entropy Waste via Merging -/

section EntropyWasteAndMerging

variable {X B Y : Type*}

/-- Lower bound $\mathcal{H}(q) - \mathcal{H}(p(B_{\mathcal{P}}))$ on the excess information of $Y$
relative to a partition $P$ of $X$ under marginals $p : \mathrm{PMF}(X)$ and
$q : \mathrm{PMF}(Y)$. -/
def entropyWasteLowerBound [Fintype X] [DecidableEq X] [Fintype Y]
    (P : SetPartition X) (p : PMF X) (q : PMF Y) : ℝ :=
  pmfShannonEntropyReal q - P.partitionEntropy p

/-- Definitional unfolding of `entropyWasteLowerBound`. -/
lemma entropyWasteLowerBound_def [Fintype X] [DecidableEq X] [Fintype Y]
    (P : SetPartition X) (p : PMF X) (q : PMF Y) :
    entropyWasteLowerBound P p q = pmfShannonEntropyReal q - P.partitionEntropy p := rfl

/-- The entropy excess `entropyWasteLowerBound P p q` is strictly positive if and only if
$\mathcal{H}(p(B_{\mathcal{P}})) < \mathcal{H}(q)$. -/
@[simp, grind =]
lemma entropyWasteLowerBound_pos_iff [Fintype X] [DecidableEq X] [Fintype Y]
    (P : SetPartition X) (p : PMF X) (q : PMF Y) :
    0 < entropyWasteLowerBound P p q ↔ P.partitionEntropy p < pmfShannonEntropyReal q :=
  sub_pos

/-- For every block coupling $\gamma_B \in \Gamma(p(B_{\mathcal{P}}), q)$, the remaining conditional
entropy $\mathcal{H}(Y \mid B_{\mathcal{P}}) = \mathcal{H}(\gamma_B) -
\mathcal{H}(p(B_{\mathcal{P}}))$ is at least `entropyWasteLowerBound P p q`. -/
theorem entropyWasteLowerBound_le_jointEntropy_sub [Fintype X] [DecidableEq X] [Fintype Y]
    (P : SetPartition X) (p : PMF X) (q : PMF Y)
    {γB : PMF (P.blocks × Y)} (hγB : IsPMFCoupling γB (P.blockPMF p) q) :
    entropyWasteLowerBound P p q ≤ jointEntropy γB - P.partitionEntropy p :=
  sub_le_sub_right (pmfShannonEntropyReal_snd_le_jointEntropy hγB) (P.partitionEntropy p)

/-- Whenever $\mathcal{H}(q) - \mathcal{H}(p(B_{\mathcal{P}})) > 0$, every block coupling
$\gamma_B \in \Gamma(p(B_{\mathcal{P}}), q)$ has strictly positive remaining conditional entropy
$\mathcal{H}(\gamma_B) - \mathcal{H}(p(B_{\mathcal{P}})) > 0$. -/
theorem pos_jointEntropy_sub_of_entropyWasteLowerBound_pos [Fintype X] [DecidableEq X] [Fintype Y]
    (P : SetPartition X) (p : PMF X) (q : PMF Y)
    {γB : PMF (P.blocks × Y)} (hγB : IsPMFCoupling γB (P.blockPMF p) q)
    (hw : 0 < entropyWasteLowerBound P p q) :
    0 < jointEntropy γB - P.partitionEntropy p :=
  hw.trans_le (entropyWasteLowerBound_le_jointEntropy_sub P p q hγB)

/-- The posterior-equivalence fiber $\{y' \in Y \mid \gamma(B \mid Y = y') = \gamma(B \mid Y = y)\}$
grouping all realizations of $Y$ that induce the same posterior over $B$ as $y$. -/
def mergingGroupOf [Fintype B] [Fintype Y] (γ : PMF (B × Y)) (y : Y) : Finset Y :=
  by classical exact Finset.univ.filter (fun y' ↦ posteriorPMF γ y' = posteriorPMF γ y)

/-- Membership in `mergingGroupOf γ y` is equivalent to inducing the same posterior over $B$ as
$y$. -/
@[simp, grind =]
lemma mem_mergingGroupOf_iff [Fintype B] [Fintype Y] (γ : PMF (B × Y)) (y' y : Y) :
    y' ∈ mergingGroupOf γ y ↔ posteriorPMF γ y' = posteriorPMF γ y := by
  classical
  change y' ∈ Finset.univ.filter (fun z ↦ posteriorPMF γ z = posteriorPMF γ y) ↔ _
  simp

/-- Every realization $y \in Y$ belongs to its own posterior-equivalence group
`mergingGroupOf γ y`. -/
lemma self_mem_mergingGroupOf [Fintype B] [Fintype Y] (γ : PMF (B × Y)) (y : Y) :
    y ∈ mergingGroupOf γ y :=
  (mem_mergingGroupOf_iff γ y y).2 rfl

/-- Two realizations $y_1, y_2 \in Y$ generate the same posterior-equivalence group if and only if
they induce the same posterior over $B$. -/
lemma mergingGroupOf_eq_iff [Fintype B] [Fintype Y] (γ : PMF (B × Y)) (y₁ y₂ : Y) :
    mergingGroupOf γ y₁ = mergingGroupOf γ y₂ ↔ posteriorPMF γ y₁ = posteriorPMF γ y₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : y₁ ∈ mergingGroupOf γ y₂ := h ▸ self_mem_mergingGroupOf γ y₁
    exact (mem_mergingGroupOf_iff γ y₁ y₂).1 hmem
  · ext y
    simp [mem_mergingGroupOf_iff, h]

/-- The partition of $Y$ into posterior-equivalence groups induced by a joint distribution
$\gamma : \mathrm{PMF}(B \times Y)$. -/
def mergingPartition [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) : SetPartition Y where
  blocks := Finset.univ.image (mergingGroupOf γ)
  pairwiseDisjoint := by
    rintro G₁ hG₁ G₂ hG₂ hne
    rcases Finset.mem_image.1 hG₁ with ⟨y₁, -, rfl⟩
    rcases Finset.mem_image.1 hG₂ with ⟨y₂, -, rfl⟩
    change Disjoint (mergingGroupOf γ y₁) (mergingGroupOf γ y₂)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have h₁ := (mem_mergingGroupOf_iff γ y y₁).1 hy₁
    have h₂ := (mem_mergingGroupOf_iff γ y y₂).1 hy₂
    exact hne ((mergingGroupOf_eq_iff γ y₁ y₂).2 (h₁.symm.trans h₂))
  cover := fun y ↦
    ⟨mergingGroupOf γ y, Finset.mem_image.2 ⟨y, Finset.mem_univ y, rfl⟩,
      self_mem_mergingGroupOf γ y⟩

/-- The blocks of `mergingPartition γ` are the posterior-equivalence groups `mergingGroupOf γ y`. -/
lemma mergingPartition_blocks [Fintype B] [Fintype Y] [DecidableEq Y] (γ : PMF (B × Y)) :
    (mergingPartition γ).blocks = Finset.univ.image (mergingGroupOf γ) := rfl

/-- Under `mergingPartition γ`, the block containing $y$ is `mergingGroupOf γ y`. -/
@[simp, grind =]
lemma blockOf_mergingPartition [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) (y : Y) :
    (mergingPartition γ).blockOf y = mergingGroupOf γ y :=
  ((mergingPartition γ).blockOf_eq_iff
    (Finset.mem_image.2 ⟨y, Finset.mem_univ y, rfl⟩)).2 (self_mem_mergingGroupOf γ y)

/-- A realization $y' \in Y$ lies in `(mergingPartition γ).blockOf y` if and only if
`posteriorPMF γ y' = posteriorPMF γ y`. -/
@[grind =]
lemma mem_blockOf_mergingPartition_iff [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) (y' y : Y) :
    y' ∈ (mergingPartition γ).blockOf y ↔ posteriorPMF γ y' = posteriorPMF γ y := by
  rw [blockOf_mergingPartition, mem_mergingGroupOf_iff]

/-- Two realizations $y_1, y_2 \in Y$ map to the same merged group under
`(mergingPartition γ).blockFun` if and only if they induce the same posterior over $B$. -/
lemma blockFun_mergingPartition_eq_iff [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) (y₁ y₂ : Y) :
    (mergingPartition γ).blockFun y₁ = (mergingPartition γ).blockFun y₂ ↔
      posteriorPMF γ y₁ = posteriorPMF γ y₂ := by
  rw [Subtype.ext_iff, SetPartition.coe_blockFun, SetPartition.coe_blockFun,
    blockOf_mergingPartition, blockOf_mergingPartition, mergingGroupOf_eq_iff]

/-- The post-processed merged coupling obtained from $\gamma : \mathrm{PMF}(B \times Y)$ by
pushing the second coordinate forward to its posterior-equivalence group in
`(mergingPartition γ).blocks`. -/
def mergedCoupling [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) : PMF (B × (mergingPartition γ).blocks) :=
  γ.map (fun z ↦ (z.1, (mergingPartition γ).blockFun z.2))

/-- Definitional unfolding of `mergedCoupling`. -/
lemma mergedCoupling_def [Fintype B] [Fintype Y] [DecidableEq Y] (γ : PMF (B × Y)) :
    mergedCoupling γ = γ.map (fun z ↦ (z.1, (mergingPartition γ).blockFun z.2)) := rfl

/-- Pointwise evaluation of `mergedCoupling γ` at $(b, G)$ is the sum $\sum_{y \in G} \gamma(b, y)$
of joint masses over the posterior-equivalence group $G$. -/
@[simp, grind =]
theorem mergedCoupling_apply [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) (b : B) (G : (mergingPartition γ).blocks) :
    mergedCoupling γ (b, G) = ∑ y ∈ G.1, γ (b, y) := by
  classical
  rw [mergedCoupling_def, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single b]
  · rw [← (mergingPartition γ).filter_blockOf_eq G.2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : (mergingPartition γ).blockOf y = G.1
    · have hpair : (b, G) = (b, (mergingPartition γ).blockFun y) :=
        Prod.ext rfl (Subtype.ext hy.symm)
      rw [ite_eq_left hpair, ite_eq_left hy]
    · have hpair : (b, G) ≠ (b, (mergingPartition γ).blockFun y) :=
        fun h ↦ hy (congrArg Subtype.val (congrArg Prod.snd h)).symm
      rw [ite_eq_right hpair, ite_eq_right hy]
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right fun h ↦ hb' (congrArg Prod.fst h).symm
  · intro hb; exact (hb (Finset.mem_univ b)).elim

/-- If $\gamma \in \Gamma(\mu, \nu)$, then `mergedCoupling γ` is a coupling of $\mu$ and the merged
group distribution `(mergingPartition γ).blockPMF ν`. -/
theorem isPMFCoupling_mergedCoupling [Fintype B] [Fintype Y] [DecidableEq Y]
    {γ : PMF (B × Y)} {μ : PMF B} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν) :
    IsPMFCoupling (mergedCoupling γ) μ ((mergingPartition γ).blockPMF ν) := by
  refine ⟨?_, ?_⟩
  · rw [mergedCoupling_def, PMF.map_comp]
    exact hγ.map_fst
  · rw [mergedCoupling_def, PMF.map_comp, SetPartition.blockPMF_def, ← hγ.map_snd, PMF.map_comp]
    rfl

/-- For a coupling $\gamma \in \Gamma(\mu, \nu)$ and any $y \in Y$ with $\nu(y) \ne 0$, the merged
group `(mergingPartition γ).blockFun y` has nonzero probability mass under
`(mergingPartition γ).blockPMF ν`. -/
theorem blockPMF_mergingPartition_blockFun_ne_zero [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) {ν : PMF Y} {y : Y} (hy : ν y ≠ 0) :
    (mergingPartition γ).blockPMF ν ((mergingPartition γ).blockFun y) ≠ 0 := by
  rw [SetPartition.blockPMF_apply]
  intro hsum
  have hle : ν y ≤ ∑ y' ∈ ((mergingPartition γ).blockFun y).1, ν y' :=
    Finset.single_le_sum (fun _ _ ↦ zero_le) ((mergingPartition γ).mem_blockOf_self y)
  exact hy (le_antisymm (hle.trans_eq hsum) zero_le)

private lemma apply_eq_posteriorPMF_mul_of_mem_mergingGroupOf [Fintype B] [Fintype Y]
    {γ : PMF (B × Y)} {μ : PMF B} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν)
    {y y' : Y} (hy' : y' ∈ mergingGroupOf γ y) (b : B) :
    γ (b, y') = posteriorPMF γ y b * ν y' := by
  have hpost : posteriorPMF γ y' = posteriorPMF γ y := (mem_mergingGroupOf_iff γ y' y).1 hy'
  by_cases hνy' : ν y' = 0
  · have hγ0 : γ (b, y') = 0 := by
      have hle : γ (b, y') ≤ ∑ b' : B, γ (b', y') :=
        Finset.single_le_sum (f := fun b' ↦ γ (b', y')) (fun _ _ ↦ zero_le) (Finset.mem_univ b)
      exact le_antisymm (hle.trans_eq ((hγ.sum_fst_eq y').trans hνy')) zero_le
    simp [hνy', hγ0]
  · rw [← hpost, posteriorPMF_apply_of_isPMFCoupling hγ hνy' b, mul_assoc,
      ENNReal.inv_mul_cancel hνy' (ν.apply_ne_top y'), mul_one]

/-- **Posterior invariance under merging**: for any coupling $\gamma \in \Gamma(\mu, \nu)$ and any
realization $y \in Y$ with positive marginal probability $\nu(y) \ne 0$, conditioning the merged
coupling `mergedCoupling γ` on the group `(mergingPartition γ).blockFun y` produces the exact same
posterior distribution over $B$ as conditioning $\gamma$ on $y$. -/
theorem posteriorPMF_mergedCoupling_blockFun [Fintype B] [Fintype Y] [DecidableEq Y]
    {γ : PMF (B × Y)} {μ : PMF B} {ν : PMF Y} (hγ : IsPMFCoupling γ μ ν)
    {y : Y} (hy : ν y ≠ 0) :
    posteriorPMF (mergedCoupling γ) ((mergingPartition γ).blockFun y) = posteriorPMF γ y := by
  have hG : (mergingPartition γ).blockPMF ν ((mergingPartition γ).blockFun y) ≠ 0 :=
    blockPMF_mergingPartition_blockFun_ne_zero γ hy
  ext b
  rw [posteriorPMF_apply_of_isPMFCoupling (isPMFCoupling_mergedCoupling hγ) hG b,
    mergedCoupling_apply]
  have hsum : (∑ y' ∈ ((mergingPartition γ).blockFun y).1, γ (b, y')) =
      posteriorPMF γ y b * (mergingPartition γ).blockPMF ν ((mergingPartition γ).blockFun y) := by
    rw [SetPartition.blockPMF_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' hy' ↦ ?_
    rw [SetPartition.coe_blockFun, blockOf_mergingPartition] at hy'
    exact apply_eq_posteriorPMF_mul_of_mem_mergingGroupOf hγ hy' b
  rw [hsum, mul_assoc,
    ENNReal.mul_inv_cancel hG (((mergingPartition γ).blockPMF ν).apply_ne_top _), mul_one]

/-- Post-processing a coupling $\gamma$ by merging posterior-equivalent realizations never increases
joint Shannon entropy: $\mathcal{H}(\mathrm{mergedCoupling}(\gamma)) \le \mathcal{H}(\gamma)$. -/
theorem jointEntropy_mergedCoupling_le [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) :
    jointEntropy (mergedCoupling γ) ≤ jointEntropy γ :=
  pmfShannonEntropyReal_map_le γ (fun z ↦ (z.1, (mergingPartition γ).blockFun z.2))

/-- Merging preserves joint entropy if and only if no two distinct realizations $y_1 \ne y_2$
sharing a posterior over $B$ both have positive joint mass with the same $b \in B$. -/
theorem jointEntropy_mergedCoupling_eq_iff [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) :
    jointEntropy (mergedCoupling γ) = jointEntropy γ ↔
      ∀ (b : B) (y₁ y₂ : Y),
        posteriorPMF γ y₁ = posteriorPMF γ y₂ → γ (b, y₁) ≠ 0 → γ (b, y₂) ≠ 0 → y₁ = y₂ := by
  rw [jointEntropy_def, jointEntropy_def, mergedCoupling_def, pmfShannonEntropyReal_map_eq_iff]
  refine ⟨fun hinj b y₁ y₂ hpost h₁ h₂ ↦ ?_, fun h ⟨b₁, y₁⟩ hz₁ ⟨b₂, y₂⟩ hz₂ hEq ↦ ?_⟩
  · have hpair : (b, (mergingPartition γ).blockFun y₁) = (b, (mergingPartition γ).blockFun y₂) :=
      Prod.ext rfl ((blockFun_mergingPartition_eq_iff γ y₁ y₂).2 hpost)
    exact congrArg Prod.snd (hinj ((γ.mem_support_iff _).2 h₁) ((γ.mem_support_iff _).2 h₂) hpair)
  · have hb : b₁ = b₂ := congrArg Prod.fst hEq
    subst hb
    have hpost : posteriorPMF γ y₁ = posteriorPMF γ y₂ :=
      (blockFun_mergingPartition_eq_iff γ y₁ y₂).1 (congrArg Prod.snd hEq)
    exact Prod.ext rfl
      (h b₁ y₁ y₂ hpost ((γ.mem_support_iff _).1 hz₁) ((γ.mem_support_iff _).1 hz₂))

/-- Whenever two distinct realizations $y_1 \ne y_2$ induce the same posterior over $B$ and both
have positive joint mass with some $b \in B$, merging strictly reduces joint Shannon entropy:
$\mathcal{H}(\mathrm{mergedCoupling}(\gamma)) < \mathcal{H}(\gamma)$. -/
theorem jointEntropy_mergedCoupling_lt_of_merged_pair [Fintype B] [Fintype Y] [DecidableEq Y]
    {γ : PMF (B × Y)} {b : B} {y₁ y₂ : Y} (hne : y₁ ≠ y₂)
    (hpost : posteriorPMF γ y₁ = posteriorPMF γ y₂)
    (hγ₁ : γ (b, y₁) ≠ 0) (hγ₂ : γ (b, y₂) ≠ 0) :
    jointEntropy (mergedCoupling γ) < jointEntropy γ := by
  refine lt_of_le_of_ne (jointEntropy_mergedCoupling_le γ) fun heq ↦ ?_
  exact hne ((jointEntropy_mergedCoupling_eq_iff γ).1 heq b y₁ y₂ hpost hγ₁ hγ₂)

/-- The conditional distribution $\nu(Y_j \mid Y_j \in G)$ over a sampled posterior-equivalence
group $G \in (\mathrm{mergingPartition}(\gamma)).\mathrm{blocks}$ with positive block mass, used for
the subsequent coupling when $|G| > 1$. -/
def mergingSubgroupCond [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) (ν : PMF Y) (G : (mergingPartition γ).blocks)
    (hG : (mergingPartition γ).blockPMF ν G ≠ 0) : PMF Y :=
  ν.fiberCond (mergingPartition γ).blockFun G hG

/-- Definitional unfolding of `mergingSubgroupCond`. -/
lemma mergingSubgroupCond_def [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) (ν : PMF Y) (G : (mergingPartition γ).blocks)
    (hG : (mergingPartition γ).blockPMF ν G ≠ 0) :
    mergingSubgroupCond γ ν G hG = ν.fiberCond (mergingPartition γ).blockFun G hG := rfl

/-- The support of `mergingSubgroupCond γ ν G hG` is `{y | y ∈ G.1} ∩ ν.support`. -/
@[simp]
lemma support_mergingSubgroupCond [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) (ν : PMF Y) (G : (mergingPartition γ).blocks)
    (hG : (mergingPartition γ).blockPMF ν G ≠ 0) :
    (mergingSubgroupCond γ ν G hG).support = {y : Y | y ∈ G.1} ∩ ν.support := by
  have h : (mergingSubgroupCond γ ν G hG).support =
      (mergingPartition γ).blockFun ⁻¹' {G} ∩ ν.support :=
    PMF.support_fiberCond ν (mergingPartition γ).blockFun G hG
  rw [h]
  ext y
  simp [(mergingPartition γ).blockFun_eq_iff G]

/-- Pointwise evaluation of `mergingSubgroupCond γ ν G hG` at $y \in Y$. -/
@[simp, grind =]
lemma mergingSubgroupCond_apply [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) (ν : PMF Y) (G : (mergingPartition γ).blocks)
    (hG : (mergingPartition γ).blockPMF ν G ≠ 0) (y : Y) :
    mergingSubgroupCond γ ν G hG y =
      if y ∈ G.1 then ν y * ((mergingPartition γ).blockPMF ν G)⁻¹ else 0 := by
  have h : mergingSubgroupCond γ ν G hG y =
      ((mergingPartition γ).blockFun ⁻¹' {G}).indicator ν y *
        ((mergingPartition γ).blockPMF ν G)⁻¹ :=
    PMF.fiberCond_apply ν (mergingPartition γ).blockFun G hG y
  rw [h]
  by_cases hy : y ∈ G.1
  · have hmem : y ∈ (mergingPartition γ).blockFun ⁻¹' {G} := by
      simp [((mergingPartition γ).blockFun_eq_iff G).2 hy]
    rw [Set.indicator_of_mem hmem, ite_eq_left hy]
  · have hnot : y ∉ (mergingPartition γ).blockFun ⁻¹' {G} := by
      simp [((mergingPartition γ).blockFun_eq_iff G).not.2 hy]
    rw [Set.indicator_of_notMem hnot, zero_mul, ite_eq_right hy]

/-- Sampling a merged group $G \sim (\mathrm{mergingPartition}(\gamma)).\mathrm{blockPMF}(\nu)$ and
then sampling $Y \sim \nu(\cdot \mid Y \in G)$ recovers the exact marginal distribution $\nu$ on
$Y$. -/
theorem bind_blockPMF_mergingSubgroupCond [Fintype B] [Fintype Y] [DecidableEq Y]
    (γ : PMF (B × Y)) (ν : PMF Y) :
    ((mergingPartition γ).blockPMF ν).bind
      (fun G ↦ if hG : (mergingPartition γ).blockPMF ν G ≠ 0 then
        mergingSubgroupCond γ ν G hG else ν) = ν := by
  ext y
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ((mergingPartition γ).blockFun y)]
  · by_cases hG : (mergingPartition γ).blockPMF ν ((mergingPartition γ).blockFun y) = 0
    · have hy0 : ν y = 0 := by
        by_contra hne
        exact blockPMF_mergingPartition_blockFun_ne_zero γ hne hG
      simp [hG, hy0]
    · have hy_mem : y ∈ ((mergingPartition γ).blockFun y).1 :=
        (mergingPartition γ).mem_blockOf_self y
      rw [dite_eq_left hG, mergingSubgroupCond_apply, ite_eq_left hy_mem, mul_comm (ν y),
        ← mul_assoc,
        ENNReal.mul_inv_cancel hG (((mergingPartition γ).blockPMF ν).apply_ne_top _), one_mul]
  · intro G _ hne
    by_cases hG : (mergingPartition γ).blockPMF ν G = 0
    · simp [hG]
    · have hyG : y ∉ G.1 := fun hy ↦ hne (((mergingPartition γ).blockFun_eq_iff G).2 hy).symm
      rw [dite_eq_left hG, mergingSubgroupCond_apply, ite_eq_right hyG, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- When a merged group $G = \{y\}$ is a singleton with positive block mass,
`mergingSubgroupCond γB q G hG = PMF.pure y`. -/
theorem mergingSubgroupCond_eq_pure_of_card_eq_one [Fintype B] [Fintype Y] [DecidableEq Y]
    (γB : PMF (B × Y)) (q : PMF Y) (G : (mergingPartition γB).blocks)
    (hG : (mergingPartition γB).blockPMF q G ≠ 0) {y : Y} (hGeq : G.1 = {y}) :
    mergingSubgroupCond γB q G hG = PMF.pure y := by
  have hmass : (mergingPartition γB).blockPMF q G = q y := by
    rw [SetPartition.blockPMF_apply, hGeq, Finset.sum_singleton]
  have hqy : q y ≠ 0 := hmass ▸ hG
  ext y'
  rw [mergingSubgroupCond_apply, hGeq, hmass, PMF.pure_apply]
  by_cases hy' : y' = y <;> simp [hy', ENNReal.mul_inv_cancel hqy (q.apply_ne_top y)]

/-- The support of `mergingSubgroupCond γB q G hG` is contained in $G \cap \mathrm{supp}(q)$. -/
theorem mergingSubgroupCond_support_subset_block [Fintype B] [Fintype Y] [DecidableEq Y]
    (γB : PMF (B × Y)) (q : PMF Y) (G : (mergingPartition γB).blocks)
    (hG : (mergingPartition γB).blockPMF q G ≠ 0) :
    (mergingSubgroupCond γB q G hG).support ⊆ (G.1 : Set Y) ∩ q.support := by
  rw [support_mergingSubgroupCond]; exact subset_rfl

/-- Lifts a block distribution $b : \mathrm{PMF}(P.\mathrm{blocks})$ back to $\mathrm{PMF}(X)$
via within-block conditionals $p(\cdot \mid x \in B)$. -/
def liftBlockPrior [Fintype X] [DecidableEq X]
    (P : SetPartition X) (p : PMF X) (b : PMF P.blocks) : PMF X :=
  b.bind fun B ↦ if hB : P.blockPMF p B ≠ 0 then p.fiberCond P.blockFun B hB else p

private lemma bind_posteriorPMF_eq_fst {A C : Type*} [Fintype A] (γ : PMF (A × C)) :
    (γ.map Prod.snd).bind (posteriorPMF γ) = γ.map Prod.fst := by
  ext a; rw [PMF.bind_apply, γ.map_fst_apply]
  refine tsum_congr fun c ↦ ?_
  by_cases hc : γ.map Prod.snd c = 0
  · have hle : γ (a, c) ≤ γ.map Prod.snd c :=
      (le_tsum (fun a' ↦ γ (a', c)) a).trans_eq (γ.map_snd_apply c).symm
    simp [hc, le_antisymm (hle.trans_eq hc) zero_le]
  · rw [posteriorPMF_apply_of_ne_zero hc, mul_comm (γ (a, c)), ← mul_assoc,
      ENNReal.mul_inv_cancel hc ((γ.map Prod.snd).apply_ne_top c), one_mul]

private lemma bind_blockPMF_fiberCond [Fintype X] [DecidableEq X]
    (P : SetPartition X) (p : PMF X) :
    (P.blockPMF p).bind
      (fun B ↦ if hB : P.blockPMF p B ≠ 0 then p.fiberCond P.blockFun B hB else p) = p := by
  ext x; rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (P.blockFun x)]
  · by_cases hB : P.blockPMF p (P.blockFun x) = 0
    · have hle : p x ≤ P.blockPMF p (P.blockFun x) := by
        rw [SetPartition.blockPMF_apply]
        exact Finset.single_le_sum (fun _ _ ↦ zero_le) (P.mem_blockOf_self x)
      simp [hB, le_antisymm (hle.trans_eq hB) zero_le]
    · rw [dite_eq_left hB, PMF.fiberCond_apply p P.blockFun (P.blockFun x) hB x,
        Set.indicator_of_mem (rfl : x ∈ P.blockFun ⁻¹' {P.blockFun x}), ← SetPartition.blockPMF_def,
        mul_comm (p x), ← mul_assoc, ENNReal.mul_inv_cancel hB ((P.blockPMF p).apply_ne_top _),
        one_mul]
  · intro B _ hne
    by_cases hB : P.blockPMF p B = 0
    · simp [hB]
    · have hxB : x ∉ P.blockFun ⁻¹' {B} := fun hx ↦ hne hx.symm
      rw [dite_eq_left hB, PMF.fiberCond_apply p P.blockFun B hB x,
        Set.indicator_of_notMem hxB, zero_mul, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Recursive multi-round merging coupling of $p$ and $q$ with budget $r$. -/
def mergingRecursiveCoupling [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (stepOracle : ∀ (p' : PMF X) (q' : PMF Y),
      Σ P : SetPartition X,
        { γB : PMF (P.blocks × Y) // IsPMFCoupling γB (P.blockPMF p') q' }) :
    ℕ → PMF X → PMF Y → PMF (X × Y)
  | 0, p, q => indepCoupling p q
  | r + 1, p, q =>
    let ⟨P, γB, _⟩ := stepOracle p q
    let M := mergingPartition γB
    (M.blockPMF q).bind fun G ↦
      let pG := liftBlockPrior P p (posteriorPMF (mergedCoupling γB) G)
      let qG := if hG : M.blockPMF q G ≠ 0 then mergingSubgroupCond γB q G hG else q
      if G.1.card ≤ 1 then indepCoupling pG qG else mergingRecursiveCoupling stepOracle r pG qG

/-- For all $r \in \mathbb{N}$, `mergingRecursiveCoupling stepOracle r p q` couples $p$ and $q$. -/
theorem isPMFCoupling_mergingRecursiveCoupling [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y]
    (stepOracle : ∀ (p' : PMF X) (q' : PMF Y),
      Σ P : SetPartition X,
        { γB : PMF (P.blocks × Y) // IsPMFCoupling γB (P.blockPMF p') q' })
    (r : ℕ) (p : PMF X) (q : PMF Y) :
    IsPMFCoupling (mergingRecursiveCoupling stepOracle r p q) p q := by
  induction r generalizing p q with
  | zero => exact isPMFCoupling_indepCoupling p q
  | succ r ih =>
    rcases hstep : stepOracle p q with ⟨P, γB, hγB⟩
    dsimp only [mergingRecursiveCoupling]; rw [hstep]; dsimp only
    let M := mergingPartition γB
    let pG := fun G ↦ liftBlockPrior P p (posteriorPMF (mergedCoupling γB) G)
    let qG := fun G ↦ if hG : M.blockPMF q G ≠ 0 then mergingSubgroupCond γB q G hG else q
    have hsub : ∀ G : M.blocks,
        IsPMFCoupling (if G.1.card ≤ 1 then indepCoupling (pG G) (qG G)
          else mergingRecursiveCoupling stepOracle r (pG G) (qG G)) (pG G) (qG G) := fun G ↦ by
      by_cases hcard : G.1.card ≤ 1 <;> simp only [hcard, ↓reduceIte]
      exacts [isPMFCoupling_indepCoupling _ _, ih _ _]
    have hmc := isPMFCoupling_mergedCoupling hγB
    have hbind : (M.blockPMF q).bind (posteriorPMF (mergedCoupling γB)) = P.blockPMF p := by
      rw [← hmc.map_snd]; exact (bind_posteriorPMF_eq_fst (mergedCoupling γB)).trans hmc.map_fst
    refine ⟨?_, ?_⟩
    · rw [PMF.map_bind, show (fun G ↦ _ ) = pG from funext fun G ↦ (hsub G).map_fst]
      simp_rw [pG, liftBlockPrior, ← PMF.bind_bind]
      rw [hbind, bind_blockPMF_fiberCond P p]
    · rw [PMF.map_bind, show (fun G ↦ _ ) = qG from funext fun G ↦ (hsub G).map_snd]
      exact bind_blockPMF_mergingSubgroupCond γB q

end EntropyWasteAndMerging

/-! ### Worked $2 \times 3$ Example of Merging (Section 5, lines 538–564) -/

section MergingWorkedExample

private lemma inv_four_add_inv_four : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
  have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  rw [h4, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- The block marginal $\gamma(B_{\mathcal{P}} \mid Y_{1:j-1}) = [1/2, 1/2]$ on `Fin 2` from the
worked merging example of Section 5. -/
def exampleMu : PMF (Fin 2) :=
  PMF.ofFintype ![(2⁻¹ : ℝ≥0∞), 2⁻¹] (by
    rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ENNReal.inv_two_add_inv_two])

/-- Pointwise evaluation of `exampleMu`. -/
@[simp, grind =]
lemma exampleMu_apply (b : Fin 2) : exampleMu b = 2⁻¹ := by
  fin_cases b <;> rfl

/-- `exampleMu` coincides with the uniform distribution on `Fin 2`. -/
lemma exampleMu_eq_uniformFintype : exampleMu = PMF.uniformFintype (Fin 2) := by
  ext b
  rw [exampleMu_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  rfl

/-- The observation marginal $\nu(Y_j \mid Y_{1:j-1}) = [1/4, 1/4, 1/2]$ on `Fin 3` from the worked
merging example of Section 5. -/
def exampleNu : PMF (Fin 3) :=
  PMF.ofFintype ![(4⁻¹ : ℝ≥0∞), 4⁻¹, 2⁻¹] (by
    rw [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    change (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 2⁻¹ = 1
    rw [inv_four_add_inv_four, ENNReal.inv_two_add_inv_two])

/-- Pointwise evaluation of `exampleNu` at `0 : Fin 3`. -/
@[simp, grind =] lemma exampleNu_zero : exampleNu 0 = 4⁻¹ := rfl

/-- Pointwise evaluation of `exampleNu` at `1 : Fin 3`. -/
@[simp, grind =] lemma exampleNu_one : exampleNu 1 = 4⁻¹ := rfl

/-- Pointwise evaluation of `exampleNu` at `2 : Fin 3`. -/
@[simp, grind =] lemma exampleNu_two : exampleNu 2 = 2⁻¹ := rfl

/-- The $2 \times 3$ coupling weight table
$\begin{pmatrix} 1/4 & 1/4 & 0 \\ 0 & 0 & 1/2 \end{pmatrix}$ from Section 5. -/
def exampleCouplingWeight : Fin 2 × Fin 3 → ℝ≥0∞
  | (0, 0) => 4⁻¹
  | (0, 1) => 4⁻¹
  | (0, 2) => 0
  | (1, 0) => 0
  | (1, 1) => 0
  | (1, 2) => 2⁻¹

private lemma sum_exampleCouplingWeight_snd (b : Fin 2) :
    ∑ y : Fin 3, exampleCouplingWeight (b, y) = exampleMu b := by
  fin_cases b
  · rw [Fin.sum_univ_three]
    change (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 0 = 2⁻¹
    rw [add_zero, inv_four_add_inv_four]
  · rw [Fin.sum_univ_three]
    change (0 : ℝ≥0∞) + 0 + 2⁻¹ = 2⁻¹
    simp

private lemma sum_exampleCouplingWeight_fst (y : Fin 3) :
    ∑ b : Fin 2, exampleCouplingWeight (b, y) = exampleNu y := by
  fin_cases y <;> rw [Fin.sum_univ_two]
  · change (4⁻¹ : ℝ≥0∞) + 0 = 4⁻¹; simp
  · change (4⁻¹ : ℝ≥0∞) + 0 = 4⁻¹; simp
  · change (0 : ℝ≥0∞) + 2⁻¹ = 2⁻¹; simp

/-- The $2 \times 3$ coupling `exampleCoupling : PMF (Fin 2 × Fin 3)` from the worked merging
example of Section 5. -/
def exampleCoupling : PMF (Fin 2 × Fin 3) :=
  PMF.ofFintype exampleCouplingWeight (by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_exampleCouplingWeight_snd, exampleMu_apply, Fin.sum_univ_two,
      ENNReal.inv_two_add_inv_two])

/-- Pointwise evaluation of `exampleCoupling`. -/
@[simp, grind =]
lemma exampleCoupling_apply (z : Fin 2 × Fin 3) :
    exampleCoupling z = exampleCouplingWeight z := rfl

/-- `exampleCoupling` is a coupling of `exampleMu` and `exampleNu`. -/
theorem isPMFCoupling_exampleCoupling :
    IsPMFCoupling exampleCoupling exampleMu exampleNu :=
  (isPMFCoupling_iff_sum_fintype exampleCoupling exampleMu exampleNu).2
    ⟨sum_exampleCouplingWeight_fst, sum_exampleCouplingWeight_snd⟩

/-- The joint Shannon entropy of `exampleCoupling` equals $\mathcal{H}(\mathrm{exampleNu})$ because
the second projection is injective on the support $\{(0, 0), (0, 1), (1, 2)\}$ of
`exampleCoupling`. -/
theorem jointEntropy_exampleCoupling_eq :
    jointEntropy exampleCoupling = pmfShannonEntropyReal exampleNu := by
  rw [← isPMFCoupling_exampleCoupling.map_snd, jointEntropy_def]
  refine ((pmfShannonEntropyReal_map_eq_iff exampleCoupling Prod.snd).2 ?_).symm
  rintro ⟨b₁, y₁⟩ h₁ ⟨b₂, y₂⟩ h₂ ( rfl : y₁ = y₂ )
  rw [PMF.mem_support_iff, exampleCoupling_apply] at h₁ h₂
  fin_cases y₁ <;> fin_cases b₁ <;> fin_cases b₂ <;> first | rfl | contradiction

/-- `exampleCoupling` is an exact minimum-entropy coupling of `exampleMu` and `exampleNu`. -/
theorem isMinimumEntropyCoupling_exampleCoupling :
    IsMinimumEntropyCoupling exampleCoupling exampleMu exampleNu := by
  refine ⟨isPMFCoupling_exampleCoupling, fun γ' hγ' ↦ ?_⟩
  rw [jointEntropy_exampleCoupling_eq]
  exact pmfShannonEntropyReal_snd_le_jointEntropy hγ'

/-- Conditioning `exampleCoupling` on $y = 0$ yields the point mass `PMF.pure 0` on $b_1 = 0$. -/
theorem posteriorPMF_exampleCoupling_zero :
    posteriorPMF exampleCoupling 0 = PMF.pure 0 := by
  have h0 : exampleNu 0 ≠ 0 := by simp
  ext b
  rw [posteriorPMF_apply_of_isPMFCoupling isPMFCoupling_exampleCoupling h0 b,
    exampleCoupling_apply, exampleNu_zero, PMF.pure_apply]
  fin_cases b <;> simp [exampleCouplingWeight, ENNReal.inv_mul_cancel]

/-- Conditioning `exampleCoupling` on $y = 1$ yields the point mass `PMF.pure 0` on $b_1 = 0$. -/
theorem posteriorPMF_exampleCoupling_one :
    posteriorPMF exampleCoupling 1 = PMF.pure 0 := by
  have h1 : exampleNu 1 ≠ 0 := by simp
  ext b
  rw [posteriorPMF_apply_of_isPMFCoupling isPMFCoupling_exampleCoupling h1 b,
    exampleCoupling_apply, exampleNu_one, PMF.pure_apply]
  fin_cases b <;> simp [exampleCouplingWeight, ENNReal.inv_mul_cancel]

/-- Conditioning `exampleCoupling` on $y = 2$ yields the point mass `PMF.pure 1` on $b_2 = 1$. -/
theorem posteriorPMF_exampleCoupling_two :
    posteriorPMF exampleCoupling 2 = PMF.pure 1 := by
  have h2 : exampleNu 2 ≠ 0 := by simp
  ext b
  rw [posteriorPMF_apply_of_isPMFCoupling isPMFCoupling_exampleCoupling h2 b,
    exampleCoupling_apply, exampleNu_two, PMF.pure_apply]
  fin_cases b <;> simp [exampleCouplingWeight, ENNReal.inv_mul_cancel]

/-- Realizations $0$ and $1$ induce identical posteriors under `exampleCoupling`, whereas
realization $2$ induces a distinct posterior. -/
theorem posteriorPMF_exampleCoupling_zero_eq_one :
    posteriorPMF exampleCoupling 0 = posteriorPMF exampleCoupling 1 ∧
      posteriorPMF exampleCoupling 0 ≠ posteriorPMF exampleCoupling 2 := by
  refine ⟨posteriorPMF_exampleCoupling_zero.trans posteriorPMF_exampleCoupling_one.symm, ?_⟩
  rw [posteriorPMF_exampleCoupling_zero, posteriorPMF_exampleCoupling_two]
  intro h
  have h0 := congrArg (fun p : PMF (Fin 2) ↦ p 0) h
  simp [PMF.pure_apply] at h0

/-- Under `mergingPartition exampleCoupling`, the posterior-equivalence block of $0$ is
$\{0, 1\}$. -/
theorem blockOf_mergingPartition_exampleCoupling_zero :
    (mergingPartition exampleCoupling).blockOf 0 = ({0, 1} : Finset (Fin 3)) := by
  ext y
  rw [mem_blockOf_mergingPartition_iff]
  fin_cases y
  · simp
  · simp [posteriorPMF_exampleCoupling_zero_eq_one.1.symm]
  · simp [Ne.symm posteriorPMF_exampleCoupling_zero_eq_one.2]

/-- Under `mergingPartition exampleCoupling`, the posterior-equivalence block of $1$ is
$\{0, 1\}$. -/
theorem blockOf_mergingPartition_exampleCoupling_one :
    (mergingPartition exampleCoupling).blockOf 1 = ({0, 1} : Finset (Fin 3)) := by
  rw [← blockOf_mergingPartition_exampleCoupling_zero, blockOf_mergingPartition,
    blockOf_mergingPartition, mergingGroupOf_eq_iff]
  exact posteriorPMF_exampleCoupling_zero_eq_one.1.symm

/-- Under `mergingPartition exampleCoupling`, the posterior-equivalence block of $2$ is $\{2\}$. -/
theorem blockOf_mergingPartition_exampleCoupling_two :
    (mergingPartition exampleCoupling).blockOf 2 = ({2} : Finset (Fin 3)) := by
  ext y
  rw [mem_blockOf_mergingPartition_iff]
  fin_cases y
  · simp [posteriorPMF_exampleCoupling_zero_eq_one.2]
  · have h12 : posteriorPMF exampleCoupling 1 ≠ posteriorPMF exampleCoupling 2 := by
      rw [← posteriorPMF_exampleCoupling_zero_eq_one.1]
      exact posteriorPMF_exampleCoupling_zero_eq_one.2
    simp [h12]
  · simp

/-- The merged $2 \times 2$ coupling table of `exampleCoupling` assigns mass $1/2$ to
$(b_1, \{y_1, y_2\})$ and mass $1/2$ to $(b_2, \{y_3\})$. -/
theorem mergedCoupling_exampleCoupling_values :
    mergedCoupling exampleCoupling (0, (mergingPartition exampleCoupling).blockFun 0) = 2⁻¹ ∧
      mergedCoupling exampleCoupling (1, (mergingPartition exampleCoupling).blockFun 2) = 2⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [mergedCoupling_apply, SetPartition.coe_blockFun,
      blockOf_mergingPartition_exampleCoupling_zero, Finset.sum_pair (by decide)]
    exact inv_four_add_inv_four
  · rw [mergedCoupling_apply, SetPartition.coe_blockFun,
      blockOf_mergingPartition_exampleCoupling_two, Finset.sum_singleton]
    rfl

private lemma sum_mergingGroupOf_exampleCoupling_eq_zero_of_zero {y : Fin 3}
    (h : ∑ y' ∈ mergingGroupOf exampleCoupling y, exampleCoupling (0, y') ≠ 0) :
    mergingGroupOf exampleCoupling y = {0, 1} := by
  rw [← blockOf_mergingPartition] at h ⊢
  fin_cases y <;> dsimp at h ⊢
  · exact blockOf_mergingPartition_exampleCoupling_zero
  · exact blockOf_mergingPartition_exampleCoupling_one
  · rw [blockOf_mergingPartition_exampleCoupling_two, Finset.sum_singleton] at h
    exact (h rfl).elim

private lemma sum_mergingGroupOf_exampleCoupling_eq_two_of_one {y : Fin 3}
    (h : ∑ y' ∈ mergingGroupOf exampleCoupling y, exampleCoupling (1, y') ≠ 0) :
    mergingGroupOf exampleCoupling y = {2} := by
  rw [← blockOf_mergingPartition] at h ⊢
  fin_cases y <;> dsimp at h ⊢
  · rw [blockOf_mergingPartition_exampleCoupling_zero, Finset.sum_pair (by decide)] at h
    exact (h (by simp [exampleCouplingWeight])).elim
  · rw [blockOf_mergingPartition_exampleCoupling_one, Finset.sum_pair (by decide)] at h
    exact (h (by simp [exampleCouplingWeight])).elim
  · exact blockOf_mergingPartition_exampleCoupling_two

/-- Merging strictly reduces the joint entropy of `exampleCoupling` to
$\mathcal{H}(\mathrm{exampleMu}) < \mathcal{H}(\mathrm{exampleCoupling})$. -/
theorem jointEntropy_mergedCoupling_exampleCoupling_lt :
    jointEntropy (mergedCoupling exampleCoupling) = pmfShannonEntropyReal exampleMu ∧
      jointEntropy (mergedCoupling exampleCoupling) < jointEntropy exampleCoupling := by
  refine ⟨?_, ?_⟩
  · rw [← (isPMFCoupling_mergedCoupling isPMFCoupling_exampleCoupling).map_fst, jointEntropy_def]
    refine ((pmfShannonEntropyReal_map_eq_iff (mergedCoupling exampleCoupling) Prod.fst).2 ?_).symm
    rintro ⟨b₁, G₁⟩ h₁ ⟨b₂, G₂⟩ h₂ ( rfl : b₁ = b₂ )
    rw [PMF.mem_support_iff, mergedCoupling_apply] at h₁ h₂
    rcases G₁ with ⟨G₁, hG₁⟩
    rcases G₂ with ⟨G₂, hG₂⟩
    dsimp at h₁ h₂
    rcases Finset.mem_image.1 hG₁ with ⟨y₁, -, rfl⟩
    rcases Finset.mem_image.1 hG₂ with ⟨y₂, -, rfl⟩
    fin_cases b₁
    · exact Prod.ext rfl (Subtype.ext
        ((sum_mergingGroupOf_exampleCoupling_eq_zero_of_zero h₁).trans
          (sum_mergingGroupOf_exampleCoupling_eq_zero_of_zero h₂).symm))
    · exact Prod.ext rfl (Subtype.ext
        ((sum_mergingGroupOf_exampleCoupling_eq_two_of_one h₁).trans
          (sum_mergingGroupOf_exampleCoupling_eq_two_of_one h₂).symm))
  · exact jointEntropy_mergedCoupling_lt_of_merged_pair (b := 0) (y₁ := 0) (y₂ := 1)
      (by decide) posteriorPMF_exampleCoupling_zero_eq_one.1 (by simp [exampleCouplingWeight])
      (by simp [exampleCouplingWeight])

/-- Off-diagonal entries of `exampleCoupling` vanish. -/
theorem exampleCoupling_offDiagonal_zero :
    exampleCoupling (0, 2) = 0 ∧ exampleCoupling (1, 0) = 0 ∧ exampleCoupling (1, 1) = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The merged block masses under `exampleNu` assign $1/2$ to $\{0, 1\}$ and $1/2$ to $\{2\}$. -/
theorem blockPMF_mergingPartition_exampleCoupling_values :
    (mergingPartition exampleCoupling).blockPMF exampleNu
        ((mergingPartition exampleCoupling).blockFun 0) = 2⁻¹ ∧
      (mergingPartition exampleCoupling).blockPMF exampleNu
        ((mergingPartition exampleCoupling).blockFun 2) = 2⁻¹ := by
  refine ⟨?_, ?_⟩
  · rw [SetPartition.blockPMF_apply, SetPartition.coe_blockFun,
      blockOf_mergingPartition_exampleCoupling_zero, Finset.sum_pair (by decide)]
    exact inv_four_add_inv_four
  · rw [SetPartition.blockPMF_apply, SetPartition.coe_blockFun,
      blockOf_mergingPartition_exampleCoupling_two, Finset.sum_singleton]
    rfl

/-- Conditioning `exampleNu` on $G_0 = \{0, 1\}$ yields the uniform $[1/2, 1/2, 0]$ distribution. -/
theorem mergingSubgroupCond_exampleCoupling_zero_one
    (hG₀ : (mergingPartition exampleCoupling).blockPMF exampleNu
      ((mergingPartition exampleCoupling).blockFun 0) ≠ 0) :
    let G₀ := (mergingPartition exampleCoupling).blockFun 0
    mergingSubgroupCond exampleCoupling exampleNu G₀ hG₀ 0 = 2⁻¹ ∧
      mergingSubgroupCond exampleCoupling exampleNu G₀ hG₀ 1 = 2⁻¹ ∧
      mergingSubgroupCond exampleCoupling exampleNu G₀ hG₀ 2 = 0 := by
  intro G₀
  have hmem : G₀.1 = ({0, 1} : Finset (Fin 3)) := by
    rw [SetPartition.coe_blockFun, blockOf_mergingPartition_exampleCoupling_zero]
  have hmass : (mergingPartition exampleCoupling).blockPMF exampleNu G₀ = 2⁻¹ :=
    blockPMF_mergingPartition_exampleCoupling_values.1
  have h2inv : (4⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞)⁻¹ = 2⁻¹ := by
    have h4 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    rw [h4, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [mergingSubgroupCond_apply, ite_eq_left (by simp [hmem]), hmass, exampleNu_zero]; exact h2inv
  · rw [mergingSubgroupCond_apply, ite_eq_left (by simp [hmem]), hmass, exampleNu_one]; exact h2inv
  · rw [mergingSubgroupCond_apply, hmem]; simp

end MergingWorkedExample

/-! ## Section 6.2 & Appendix D.4: Information-Theoretic Steganography -/

section Steganography

variable {X C : Type*}

/-- Joint distribution $\gamma_f(x, c) = \mathcal{X}(x)\,f(x)(c)$ on $X \times C$ induced by a
message/ciphertext distribution $\mathcal{X} : \mathrm{PMF}(X)$ and a stochastic encoding procedure
$f : X \to \mathrm{PMF}(C)$. -/
def stegoJointPMF (𝒳 : PMF X) (f : X → PMF C) : PMF (X × C) :=
  𝒳.bind (fun x ↦ (f x).map (fun c ↦ (x, c)))

/-- Definitional unfolding of `stegoJointPMF`. -/
lemma stegoJointPMF_def (𝒳 : PMF X) (f : X → PMF C) :
    stegoJointPMF 𝒳 f = 𝒳.bind (fun x ↦ (f x).map (fun c ↦ (x, c))) := rfl

/-- Pointwise evaluation of `stegoJointPMF 𝒳 f` at $z = (z.1, z.2)$:
$\gamma_f(x, c) = \mathcal{X}(x)\,f(x)(c)$. -/
@[simp, grind =]
lemma stegoJointPMF_apply (𝒳 : PMF X) (f : X → PMF C) (z : X × C) :
    stegoJointPMF 𝒳 f z = 𝒳 z.1 * f z.1 z.2 := by
  classical
  rcases z with ⟨x, c⟩
  rw [stegoJointPMF_def, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single c]
    · simp
    · intro c' hc'; simp [hc'.symm]
  · intro x' hx'
    rw [PMF.map_apply, (tsum_congr fun c' ↦ by simp [hx'.symm]).trans tsum_zero, mul_zero]

/-- The stegotext distribution $\mathcal{S} = \mathcal{X} \gg\!= f : \mathrm{PMF}(C)$ communicated
by the sender under message/ciphertext distribution $\mathcal{X}$ and encoding procedure $f$. -/
def stegotextPMF (𝒳 : PMF X) (f : X → PMF C) : PMF C :=
  𝒳.bind f

/-- Definitional unfolding of `stegotextPMF`. -/
lemma stegotextPMF_def (𝒳 : PMF X) (f : X → PMF C) :
    stegotextPMF 𝒳 f = 𝒳.bind f := rfl

/-- Pointwise evaluation of `stegotextPMF 𝒳 f` on a finite message space $X$. -/
@[simp, grind =]
lemma stegotextPMF_apply [Fintype X] (𝒳 : PMF X) (f : X → PMF C) (c : C) :
    stegotextPMF 𝒳 f c = ∑ x : X, 𝒳 x * f x c := by
  rw [stegotextPMF_def, PMF.bind_apply, tsum_fintype]

/-- The first marginal of `stegoJointPMF 𝒳 f` is the message/ciphertext distribution
$\mathcal{X}$. -/
@[simp]
theorem map_fst_stegoJointPMF (𝒳 : PMF X) (f : X → PMF C) :
    (stegoJointPMF 𝒳 f).map Prod.fst = 𝒳 := by
  refine (PMF.map_fst_eq_iff _ 𝒳).2 fun x ↦ ?_
  simp_rw [stegoJointPMF_apply, ENNReal.tsum_mul_left, (f x).tsum_coe, mul_one]

/-- The second marginal of `stegoJointPMF 𝒳 f` is the stegotext distribution `stegotextPMF 𝒳 f`. -/
@[simp]
theorem map_snd_stegoJointPMF (𝒳 : PMF X) (f : X → PMF C) :
    (stegoJointPMF 𝒳 f).map Prod.snd = stegotextPMF 𝒳 f := by
  refine (PMF.map_snd_eq_iff _ (stegotextPMF 𝒳 f)).2 fun c ↦ ?_
  simp_rw [stegoJointPMF_apply]
  rfl

/-- `stegoJointPMF 𝒳 f` is always a coupling of $\mathcal{X}$ and `stegotextPMF 𝒳 f`. -/
theorem isPMFCoupling_stegoJointPMF (𝒳 : PMF X) (f : X → PMF C) :
    IsPMFCoupling (stegoJointPMF 𝒳 f) 𝒳 (stegotextPMF 𝒳 f) :=
  ⟨map_fst_stegoJointPMF 𝒳 f, map_snd_stegoJointPMF 𝒳 f⟩

/-- `stegoJointPMF 𝒳 f` is a coupling of $\mathcal{X}$ and $\mathcal{C}$ if and only if the induced
stegotext distribution `stegotextPMF 𝒳 f` equals the covertext distribution $\mathcal{C}$. -/
@[grind =]
theorem isPMFCoupling_stegoJointPMF_iff (𝒳 : PMF X) (𝒞 : PMF C) (f : X → PMF C) :
    IsPMFCoupling (stegoJointPMF 𝒳 f) 𝒳 𝒞 ↔ stegotextPMF 𝒳 f = 𝒞 := by
  rw [isPMFCoupling_iff, map_fst_stegoJointPMF, map_snd_stegoJointPMF, and_iff_right rfl]

/-- Extended-real Kullback–Leibler divergence $\mathrm{KL}(p, q) \in [0, \infty]$ between
probability mass functions $p, q : \mathrm{PMF}(C)$. -/
def pmfKLDiv (p q : PMF C) : ℝ≥0∞ :=
  @klDiv C ⊤ (@PMF.toMeasure C ⊤ p) (@PMF.toMeasure C ⊤ q)

/-- Definitional unfolding of `pmfKLDiv`. -/
lemma pmfKLDiv_def (p q : PMF C) :
    pmfKLDiv p q = @klDiv C ⊤ (@PMF.toMeasure C ⊤ p) (@PMF.toMeasure C ⊤ q) := rfl

/-- `pmfKLDiv p p = 0`. -/
@[simp, grind =]
theorem pmfKLDiv_self (p : PMF C) : pmfKLDiv p p = 0 := by
  let _ : MeasurableSpace C := ⊤
  exact klDiv_self p.toMeasure

/-- `pmfKLDiv p q = 0` if and only if $p = q$. -/
@[simp, grind =]
theorem pmfKLDiv_eq_zero_iff (p q : PMF C) : pmfKLDiv p q = 0 ↔ p = q := by
  let _ : MeasurableSpace C := ⊤
  have _ : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  change klDiv p.toMeasure q.toMeasure = 0 ↔ p = q
  rw [klDiv_eq_zero_iff, PMF.toMeasure_inj]

/-- On a finite type $C$ with $p.\mathrm{support} \subseteq q.\mathrm{support}$, `pmfKLDiv p q`
coincides with `ENNReal.ofReal (discreteKLDiv (fun c ↦ (p c).toReal) (fun c ↦ (q c).toReal))`. -/
theorem pmfKLDiv_eq_ofReal_discreteKLDiv [Fintype C] {p q : PMF C}
    (hsub : p.support ⊆ q.support) :
    pmfKLDiv p q =
      ENNReal.ofReal (discreteKLDiv (fun c ↦ (p c).toReal) (fun c ↦ (q c).toReal)) := by
  have hcross := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top p q
  rw [← pmfKLDiv_def, pmfCrossEntropy_fintype hsub,
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hcross
  have hkl_nn : 0 ≤ discreteKLDiv (fun c ↦ (p c).toReal) (fun c ↦ (q c).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      p.sum_toReal_eq_one q.sum_toReal_eq_one fun c hqc ↦ by
        have hq0 : q c = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hqc).resolve_right (q.apply_ne_top c)
        have hp0 : p c = 0 := by
          by_contra hne
          exact hsub ((p.mem_support_iff c).2 hne) hq0
        simp [hp0]
  have hsum_eq : (∑ c : C, -(p c).toReal * Real.log (q c).toReal) =
      pmfShannonEntropyReal p +
        discreteKLDiv (fun c ↦ (p c).toReal) (fun c ↦ (q c).toReal) := by
    rw [pmfShannonEntropyReal_def, discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hpc : p c = 0
    · simp [hpc]
    · have hqc : q c ≠ 0 := hsub ((p.mem_support_iff c).2 hpc)
      have hp_pos : (p c).toReal ≠ 0 := (ENNReal.toReal_pos hpc (p.apply_ne_top c)).ne'
      have hq_pos : (q c).toReal ≠ 0 := (ENNReal.toReal_pos hqc (q.apply_ne_top c)).ne'
      rw [Real.negMulLog, Real.log_div hp_pos hq_pos]
      ring
  rw [hsum_eq, ENNReal.ofReal_add (pmfShannonEntropyReal_nonneg p) hkl_nn] at hcross
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hcross.symm

/-- A steganographic system $(\mathcal{C}, \mathcal{X}, f)$ is $\varepsilon$-secure against passive
adversaries if $\mathrm{KL}(\mathcal{C}, \mathcal{S}) < \varepsilon$, where
$\mathcal{S} = \mathrm{stegotextPMF}(\mathcal{X}, f)$. -/
def IsEpsSecureStego (𝒞 : PMF C) (𝒳 : PMF X) (f : X → PMF C) (ε : ℝ≥0∞) : Prop :=
  pmfKLDiv 𝒞 (stegotextPMF 𝒳 f) < ε

/-- Definitional unfolding of `IsEpsSecureStego`. -/
lemma isEpsSecureStego_def (𝒞 : PMF C) (𝒳 : PMF X) (f : X → PMF C) (ε : ℝ≥0∞) :
    IsEpsSecureStego 𝒞 𝒳 f ε = (pmfKLDiv 𝒞 (stegotextPMF 𝒳 f) < ε) := rfl

/-- Characterization of `IsEpsSecureStego`. -/
@[simp, grind =]
lemma isEpsSecureStego_iff (𝒞 : PMF C) (𝒳 : PMF X) (f : X → PMF C) (ε : ℝ≥0∞) :
    IsEpsSecureStego 𝒞 𝒳 f ε ↔ pmfKLDiv 𝒞 (stegotextPMF 𝒳 f) < ε := Iff.rfl

/-- A steganographic system $(\mathcal{C}, \mathcal{X}, f)$ is perfectly secure against passive
adversaries if $\mathrm{KL}(\mathcal{C}, \mathcal{S}) = 0$. -/
def IsPerfectlySecureStego (𝒞 : PMF C) (𝒳 : PMF X) (f : X → PMF C) : Prop :=
  pmfKLDiv 𝒞 (stegotextPMF 𝒳 f) = 0

/-- Definitional unfolding of `IsPerfectlySecureStego`. -/
lemma isPerfectlySecureStego_def (𝒞 : PMF C) (𝒳 : PMF X) (f : X → PMF C) :
    IsPerfectlySecureStego 𝒞 𝒳 f = (pmfKLDiv 𝒞 (stegotextPMF 𝒳 f) = 0) := rfl

/-- Every perfectly secure steganographic system is $\varepsilon$-secure for all
$\varepsilon > 0$. -/
theorem IsPerfectlySecureStego.isEpsSecureStego {𝒞 : PMF C} {𝒳 : PMF X} {f : X → PMF C}
    (h : IsPerfectlySecureStego 𝒞 𝒳 f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    IsEpsSecureStego 𝒞 𝒳 f ε := by
  rwa [isEpsSecureStego_iff, h]

/-- A steganographic system is perfectly secure if and only if the stegotext distribution
$\mathcal{S} = \mathrm{stegotextPMF}(\mathcal{X}, f)$ is identical to the covertext distribution
$\mathcal{C}$. -/
@[simp, grind =]
theorem isPerfectlySecureStego_iff_stegotextPMF_eq (𝒞 : PMF C) (𝒳 : PMF X) (f : X → PMF C) :
    IsPerfectlySecureStego 𝒞 𝒳 f ↔ stegotextPMF 𝒳 f = 𝒞 := by
  rw [isPerfectlySecureStego_def, pmfKLDiv_eq_zero_iff, eq_comm]

/-- On a finite covertext space $C$ with $\mathrm{supp}(\mathcal{C}) \subseteq
\mathrm{supp}(\mathcal{S})$, perfect security is equivalent to
$\mathrm{discreteKLDiv}(\mathcal{C}, \mathcal{S}) = 0$. -/
theorem isPerfectlySecureStego_iff_discreteKLDiv_eq_zero [Fintype C]
    {𝒞 : PMF C} {𝒳 : PMF X} {f : X → PMF C}
    (hsub : 𝒞.support ⊆ (stegotextPMF 𝒳 f).support) :
    IsPerfectlySecureStego 𝒞 𝒳 f ↔
      discreteKLDiv (fun c ↦ (𝒞 c).toReal) (fun c ↦ (stegotextPMF 𝒳 f c).toReal) = 0 := by
  have hkl_nn : 0 ≤ discreteKLDiv (fun c ↦ (𝒞 c).toReal) (fun c ↦ (stegotextPMF 𝒳 f c).toReal) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
      𝒞.sum_toReal_eq_one (stegotextPMF 𝒳 f).sum_toReal_eq_one fun c hsc ↦ by
        have hs0 : stegotextPMF 𝒳 f c = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hsc).resolve_right ((stegotextPMF 𝒳 f).apply_ne_top c)
        have hc0 : 𝒞 c = 0 := by
          by_contra hne
          exact hsub ((𝒞.mem_support_iff c).2 hne) hs0
        simp [hc0]
  rw [isPerfectlySecureStego_def, pmfKLDiv_eq_ofReal_discreteKLDiv hsub, ENNReal.ofReal_eq_zero,
    le_antisymm_iff, and_iff_left hkl_nn]

/-- For any coupling $\gamma \in \Gamma(\mathcal{X}, \mathcal{C})$,
$\mathcal{I}(M; S) = \mathcal{H}(\mathcal{X}) + \mathcal{H}(\mathcal{C}) - \mathcal{H}(\gamma)$. -/
theorem mutualInformation_of_isPMFCoupling [Fintype X] [Fintype C]
    {γ : PMF (X × C)} {𝒳 : PMF X} {𝒞 : PMF C} (hγ : IsPMFCoupling γ 𝒳 𝒞) :
    pmfMutualInfo γ =
      pmfShannonEntropyReal 𝒳 + pmfShannonEntropyReal 𝒞 - jointEntropy γ := by
  rw [pmfMutualInfo_def, hγ.map_fst, hγ.map_snd, jointEntropy_def]

/-- Decoding error rate $\mathbb{E}[\mathbb{I}[X \neq \mathrm{dec}(S)]]$ of `dec : C → X`. -/
def mapDecodingErrorRate [Fintype X] [DecidableEq X] [Fintype C]
    (γ : PMF (X × C)) (dec : C → X) : ℝ :=
  ∑ z : X × C, (γ z).toReal * if z.1 ≠ dec z.2 then 1 else 0

/-- The decoding error rate equals $1$ minus expected posterior accuracy at `dec c`. -/
theorem mapDecodingErrorRate_eq_one_sub [Fintype X] [DecidableEq X] [Fintype C]
    (γ : PMF (X × C)) (dec : C → X) :
    mapDecodingErrorRate γ dec =
      1 - ∑ c : C, (γ.map Prod.snd c).toReal * (posteriorPMF γ c (dec c)).toReal := by
  have hsplit : ∀ z : X × C, (γ z).toReal * (if z.1 ≠ dec z.2 then 1 else 0) =
      (γ z).toReal - (γ z).toReal * (if z.1 = dec z.2 then 1 else 0) := fun z ↦ by
    by_cases h : z.1 = dec z.2 <;> simp [h]
  rw [mapDecodingErrorRate]; simp_rw [hsplit, Finset.sum_sub_distrib, γ.sum_toReal_eq_one]
  congr 1; rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only; rw [Finset.sum_eq_single (dec c)]
  · simp only [↓reduceIte, mul_one]
    by_cases hc : γ.map Prod.snd c = 0
    · have hle : γ (dec c, c) ≤ ∑ x : X, γ (x, c) :=
        Finset.single_le_sum (f := fun x ↦ γ (x, c)) (fun _ _ ↦ zero_le) (Finset.mem_univ (dec c))
      rw [← γ.map_snd_apply_fintype c] at hle
      simp [hc, le_antisymm (hle.trans_eq hc) zero_le]
    · rw [posteriorPMF_apply_of_ne_zero hc, ← ENNReal.toReal_mul, mul_comm (γ (dec c, c)),
        ← mul_assoc, ENNReal.mul_inv_cancel hc ((γ.map Prod.snd).apply_ne_top c), one_mul]
  · intro x _ hx; simp [hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Footnote 5: One-Time-Pad XOR Encryption and Uniform Ciphertext Invariance -/

/-- The space $\{0, 1\}^\ell = \mathrm{Fin}\,\ell \to \mathrm{Bool}$ of $\ell$-bit binary
strings. -/
abbrev BitVecSpace (ℓ : ℕ) : Type := Fin ℓ → Bool

/-- Component-wise exclusive-or $\mathrm{XOR}(x, k)$ on $\ell$-bit binary strings. -/
def xorBitVec {ℓ : ℕ} (x k : BitVecSpace ℓ) : BitVecSpace ℓ :=
  fun i ↦ xor (x i) (k i)

/-- Definitional unfolding of `xorBitVec`. -/
lemma xorBitVec_def {ℓ : ℕ} (x k : BitVecSpace ℓ) :
    xorBitVec x k = fun i ↦ xor (x i) (k i) := rfl

/-- Component-wise evaluation of `xorBitVec`. -/
@[simp, grind =]
lemma xorBitVec_apply {ℓ : ℕ} (x k : BitVecSpace ℓ) (i : Fin ℓ) :
    xorBitVec x k i = xor (x i) (k i) := rfl

/-- Applying $\mathrm{XOR}(\cdot, k)$ twice with the same private key $k$ recovers the original bit
vector $x$. -/
@[simp, grind =]
theorem xorBitVec_self_right {ℓ : ℕ} (x k : BitVecSpace ℓ) :
    xorBitVec (xorBitVec x k) k = x := by
  ext i
  simp only [xorBitVec_apply]
  cases x i <;> cases k i <;> rfl

/-- Applying $\mathrm{XOR}(x, \cdot)$ twice with the same bit vector $x$ recovers $k$. -/
@[simp, grind =]
theorem xorBitVec_self_left {ℓ : ℕ} (x k : BitVecSpace ℓ) :
    xorBitVec x (xorBitVec x k) = k := by
  ext i
  simp only [xorBitVec_apply]
  cases x i <;> cases k i <;> rfl

/-- Component-wise XOR with a fixed bit string $x$ is an involution on $\{0, 1\}^\ell$, hence
bijective. -/
theorem xorBitVec_left_bijective {ℓ : ℕ} (x : BitVecSpace ℓ) :
    Function.Bijective (xorBitVec x) :=
  Function.Involutive.bijective (xorBitVec_self_left x)

/-- Pushing the uniform distribution on $\{0, 1\}^\ell$ forward by `xorBitVec x` yields the uniform
distribution on $\{0, 1\}^\ell$. -/
@[simp]
theorem map_xorBitVec_uniformFintype {ℓ : ℕ} (x : BitVecSpace ℓ) :
    (PMF.uniformFintype (BitVecSpace ℓ)).map (xorBitVec x) =
      PMF.uniformFintype (BitVecSpace ℓ) := by
  ext y
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (xorBitVec x y)]
  · rw [ite_eq_left (xorBitVec_self_left x y).symm, PMF.uniformFintype_apply,
      PMF.uniformFintype_apply]
  · intro k _ hk
    refine ite_eq_right fun h ↦ hk ?_
    rw [h, xorBitVec_self_left]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Uniform ciphertext invariance under XOR encryption**: for any distribution $\mathcal{X}$ on
$\{0, 1\}^\ell$ and an independent uniformly random private key
$K \sim \mathrm{uniformFintype}(\{0, 1\}^\ell)$, the ciphertext $X = \mathrm{XOR}(B, K)$ is
uniformly distributed on $\{0, 1\}^\ell$. -/
theorem map_xorBitVec_indepCoupling_uniformFintype (ℓ : ℕ) (𝒳 : PMF (BitVecSpace ℓ)) :
    (indepCoupling 𝒳 (PMF.uniformFintype (BitVecSpace ℓ))).map (fun z ↦ xorBitVec z.1 z.2) =
      PMF.uniformFintype (BitVecSpace ℓ) := by
  rw [indepCoupling_def, PMF.map_bind]
  simp_rw [PMF.map_comp, Function.comp_def, map_xorBitVec_uniformFintype]
  exact PMF.bind_const 𝒳 (PMF.uniformFintype (BitVecSpace ℓ))

/-- For any plaintext message distribution $\mathcal{M} : \mathrm{PMF}(M)$ and any binarization map
$\mathrm{bin} : M \to \{0, 1\}^\ell$, XORing $\mathrm{bin}(M)$ with an independent uniformly random
private key $K \sim \mathrm{uniformFintype}(\{0, 1\}^\ell)$ produces a uniformly random ciphertext
distribution on $\{0, 1\}^\ell$. -/
theorem map_xorBitVec_bin_indepCoupling_uniformFintype {M : Type*} (ℓ : ℕ)
    (ℳ : PMF M) (bin : M → BitVecSpace ℓ) :
    (indepCoupling (ℳ.map bin) (PMF.uniformFintype (BitVecSpace ℓ))).map
        (fun z ↦ xorBitVec z.1 z.2) =
      PMF.uniformFintype (BitVecSpace ℓ) :=
  map_xorBitVec_indepCoupling_uniformFintype ℓ (ℳ.map bin)

/-! ### Encoding Procedures Induced by Couplings (Definition D.3, Theorems D.4 and D.5) -/

/-- Canonical steganographic encoding procedure $f_\gamma(x)(c) = \gamma(C = c \mid X = x)$ induced
by a joint distribution $\gamma : \mathrm{PMF}(X \times C)$. -/
def couplingEncoding [Fintype C] (γ : PMF (X × C)) (x : X) : PMF C :=
  posteriorPMF (γ.map Prod.swap) x

/-- Definitional unfolding of `couplingEncoding`. -/
lemma couplingEncoding_def [Fintype C] (γ : PMF (X × C)) (x : X) :
    couplingEncoding γ x = posteriorPMF (γ.map Prod.swap) x := rfl

/-- Pointwise evaluation of `couplingEncoding γ x` when `𝒳 x ≠ 0`. -/
theorem couplingEncoding_apply_of_isPMFCoupling [Fintype C]
    {γ : PMF (X × C)} {𝒳 : PMF X} {𝒞 : PMF C} (hγ : IsPMFCoupling γ 𝒳 𝒞)
    {x : X} (hx : 𝒳 x ≠ 0) (c : C) :
    couplingEncoding γ x c = γ (x, c) * (𝒳 x)⁻¹ := by
  rw [couplingEncoding_def, posteriorPMF_apply_of_isPMFCoupling hγ.swap hx c]
  congr 1
  classical
  rw [PMF.map_apply, tsum_eq_single (x, c)]
  · simp
  · rintro ⟨x', c'⟩ hne
    exact ite_eq_right fun h ↦ hne (Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm)

private lemma mul_couplingEncoding_apply_of_isPMFCoupling [Fintype C]
    {γ : PMF (X × C)} {𝒳 : PMF X} {𝒞 : PMF C} (hγ : IsPMFCoupling γ 𝒳 𝒞) (x : X) (c : C) :
    𝒳 x * couplingEncoding γ x c = γ (x, c) := by
  by_cases hx : 𝒳 x = 0
  · have hle : γ (x, c) ≤ ∑ c' : C, γ (x, c') :=
      Finset.single_le_sum (f := fun c' ↦ γ (x, c')) (fun _ _ ↦ zero_le) (Finset.mem_univ c)
    simp [hx, le_antisymm (hle.trans_eq ((hγ.sum_snd_eq x).trans hx)) zero_le]
  · rw [couplingEncoding_apply_of_isPMFCoupling hγ hx c, mul_comm (γ (x, c)), ← mul_assoc,
      ENNReal.mul_inv_cancel hx (𝒳.apply_ne_top x), one_mul]

/-- The joint distribution induced by $\mathcal{X}$ and `couplingEncoding γ` recovers $\gamma$. -/
theorem stegoJointPMF_couplingEncoding [Fintype C]
    {γ : PMF (X × C)} {𝒳 : PMF X} {𝒞 : PMF C} (hγ : IsPMFCoupling γ 𝒳 𝒞) :
    stegoJointPMF 𝒳 (couplingEncoding γ) = γ := by
  ext ⟨x, c⟩; rw [stegoJointPMF_apply]; exact mul_couplingEncoding_apply_of_isPMFCoupling hγ x c

/-- The stegotext distribution induced by `couplingEncoding γ` equals $\mathcal{C}$. -/
theorem stegotextPMF_couplingEncoding [Fintype C]
    {γ : PMF (X × C)} {𝒳 : PMF X} {𝒞 : PMF C} (hγ : IsPMFCoupling γ 𝒳 𝒞) :
    stegotextPMF 𝒳 (couplingEncoding γ) = 𝒞 := by
  ext c; rw [stegotextPMF_def, PMF.bind_apply]
  simp_rw [mul_couplingEncoding_apply_of_isPMFCoupling hγ _ c]
  rw [← γ.map_snd_apply c, hγ.map_snd]

/-- An encoding procedure $f : X \to \mathrm{PMF}(C)$ is induced by a coupling of $\mathcal{X}$ and
$\mathcal{C}$ if there exists a coupling $\gamma \in \Gamma(\mathcal{X}, \mathcal{C})$ such that
$f(x)(c) = \gamma(C = c \mid X = x)$ for all $x \in \mathrm{supp}(\mathcal{X})$ and $c \in C$. -/
def IsInducedByCoupling [Fintype C] (𝒳 : PMF X) (𝒞 : PMF C) (f : X → PMF C) : Prop :=
  ∃ γ ∈ couplings 𝒳 𝒞, ∀ x ∈ 𝒳.support, ∀ c : C, f x c = couplingEncoding γ x c

/-- Definitional unfolding of `IsInducedByCoupling`. -/
lemma isInducedByCoupling_def [Fintype C] (𝒳 : PMF X) (𝒞 : PMF C) (f : X → PMF C) :
    IsInducedByCoupling 𝒳 𝒞 f =
      (∃ γ ∈ couplings 𝒳 𝒞, ∀ x ∈ 𝒳.support, ∀ c : C, f x c = couplingEncoding γ x c) := rfl

/-- For every coupling $\gamma \in \Gamma(\mathcal{X}, \mathcal{C})$, `couplingEncoding γ` is
induced by $\gamma$. -/
theorem isInducedByCoupling_couplingEncoding [Fintype C]
    {γ : PMF (X × C)} {𝒳 : PMF X} {𝒞 : PMF C} (hγ : IsPMFCoupling γ 𝒳 𝒞) :
    IsInducedByCoupling 𝒳 𝒞 (couplingEncoding γ) :=
  ⟨γ, hγ, fun _ _ _ ↦ rfl⟩

/-- An encoding procedure $f : X \to \mathrm{PMF}(C)$ is induced by a coupling of $\mathcal{X}$ and
$\mathcal{C}$ if and only if its induced joint distribution `stegoJointPMF 𝒳 f` belongs to
$\Gamma(\mathcal{X}, \mathcal{C})$. -/
theorem isInducedByCoupling_iff_stegoJointPMF_mem_couplings [Fintype C]
    (𝒳 : PMF X) (𝒞 : PMF C) (f : X → PMF C) :
    IsInducedByCoupling 𝒳 𝒞 f ↔ stegoJointPMF 𝒳 f ∈ couplings 𝒳 𝒞 := by
  refine ⟨?_, fun h ↦ ⟨stegoJointPMF 𝒳 f, h, fun x hx c ↦ ?_⟩⟩
  · rintro ⟨γ, hγ, hfc⟩
    have hEq : stegoJointPMF 𝒳 f = γ := by
      rw [← stegoJointPMF_couplingEncoding hγ]
      ext ⟨x, c⟩
      rw [stegoJointPMF_apply, stegoJointPMF_apply]
      by_cases hx : 𝒳 x = 0
      · simp [hx]
      · rw [hfc x ((𝒳.mem_support_iff x).2 hx) c]
    rwa [hEq]
  · have hx0 : 𝒳 x ≠ 0 := (𝒳.mem_support_iff x).1 hx
    rw [couplingEncoding_apply_of_isPMFCoupling h hx0 c, stegoJointPMF_apply,
      mul_comm (𝒳 x), mul_assoc, ENNReal.mul_inv_cancel hx0 (𝒳.apply_ne_top x), mul_one]

/-- **Perfect security characterization by couplings**: a steganographic encoding procedure
$f : X \to \mathrm{PMF}(C)$ is perfectly secure if and only if it is induced by a coupling in
$\Gamma(\mathcal{X}, \mathcal{C})$. -/
theorem isPerfectlySecureStego_iff_isInducedByCoupling [Fintype C]
    (𝒳 : PMF X) (𝒞 : PMF C) (f : X → PMF C) :
    IsPerfectlySecureStego 𝒞 𝒳 f ↔ IsInducedByCoupling 𝒳 𝒞 f := by
  rw [isPerfectlySecureStego_iff_stegotextPMF_eq, ← isPMFCoupling_stegoJointPMF_iff,
    ← mem_couplings_iff, isInducedByCoupling_iff_stegoJointPMF_mem_couplings]

/-- An encoding procedure $f : X \to \mathrm{PMF}(C)$ is induced by a minimum-entropy coupling of
$\mathcal{X}$ and $\mathcal{C}$ if there exists a minimum-entropy coupling $\gamma$ of
$\mathcal{X}$ and $\mathcal{C}$ such that $f(x)(c) = \gamma(C = c \mid X = x)$ for all
$x \in \mathrm{supp}(\mathcal{X})$ and $c \in C$. -/
def IsInducedByMEC [Fintype X] [Fintype C] (𝒳 : PMF X) (𝒞 : PMF C) (f : X → PMF C) : Prop :=
  ∃ γ : PMF (X × C), IsMinimumEntropyCoupling γ 𝒳 𝒞 ∧
    ∀ x ∈ 𝒳.support, ∀ c : C, f x c = couplingEncoding γ x c

/-- Definitional unfolding of `IsInducedByMEC`. -/
lemma isInducedByMEC_def [Fintype X] [Fintype C] (𝒳 : PMF X) (𝒞 : PMF C) (f : X → PMF C) :
    IsInducedByMEC 𝒳 𝒞 f =
      (∃ γ : PMF (X × C), IsMinimumEntropyCoupling γ 𝒳 𝒞 ∧
        ∀ x ∈ 𝒳.support, ∀ c : C, f x c = couplingEncoding γ x c) := rfl

/-- An encoding procedure $f$ is induced by a minimum-entropy coupling of $\mathcal{X}$ and
$\mathcal{C}$ if and only if `stegoJointPMF 𝒳 f` is a minimum-entropy coupling of $\mathcal{X}$ and
$\mathcal{C}$. -/
theorem isInducedByMEC_iff_isMinimumEntropyCoupling_stegoJointPMF [Fintype X] [Fintype C]
    (𝒳 : PMF X) (𝒞 : PMF C) (f : X → PMF C) :
    IsInducedByMEC 𝒳 𝒞 f ↔ IsMinimumEntropyCoupling (stegoJointPMF 𝒳 f) 𝒳 𝒞 := by
  refine ⟨?_, fun h ↦ ⟨stegoJointPMF 𝒳 f, h, fun x hx c ↦ ?_⟩⟩
  · rintro ⟨γ, hγ, hfc⟩
    have hEq : stegoJointPMF 𝒳 f = γ := by
      rw [← stegoJointPMF_couplingEncoding hγ.isPMFCoupling]
      ext ⟨x, c⟩
      rw [stegoJointPMF_apply, stegoJointPMF_apply]
      by_cases hx : 𝒳 x = 0
      · simp [hx]
      · rw [hfc x ((𝒳.mem_support_iff x).2 hx) c]
    rwa [hEq]
  · have hx0 : 𝒳 x ≠ 0 := (𝒳.mem_support_iff x).1 hx
    rw [couplingEncoding_apply_of_isPMFCoupling h.isPMFCoupling hx0 c, stegoJointPMF_apply,
      mul_comm (𝒳 x), mul_assoc, ENNReal.mul_inv_cancel hx0 (𝒳.apply_ne_top x), mul_one]

/-- **Maximum mutual information characterization by minimum-entropy couplings**: for a perfectly
secure encoding procedure $f : X \to \mathrm{PMF}(C)$, $f$ maximizes mutual information
$\mathcal{I}(M; S)$ among all perfectly secure encoding procedures if and only if
`stegoJointPMF 𝒳 f` is a minimum-entropy coupling of $\mathcal{X}$ and $\mathcal{C}$. -/
theorem maximizes_mutualInformation_among_perfectlySecure_iff_isMinimumEntropyCoupling
    [Fintype X] [Fintype C] {𝒳 : PMF X} {𝒞 : PMF C} {f : X → PMF C}
    (hf : IsPerfectlySecureStego 𝒞 𝒳 f) :
    (∀ g : X → PMF C, IsPerfectlySecureStego 𝒞 𝒳 g →
        pmfMutualInfo (stegoJointPMF 𝒳 g) ≤ pmfMutualInfo (stegoJointPMF 𝒳 f)) ↔
      IsMinimumEntropyCoupling (stegoJointPMF 𝒳 f) 𝒳 𝒞 := by
  have hf_coup : IsPMFCoupling (stegoJointPMF 𝒳 f) 𝒳 𝒞 :=
    (isPMFCoupling_stegoJointPMF_iff 𝒳 𝒞 f).2
      ((isPerfectlySecureStego_iff_stegotextPMF_eq 𝒞 𝒳 f).1 hf)
  rw [isMinimumEntropyCoupling_iff, and_iff_right hf_coup]
  refine ⟨fun hmax γ' hγ' ↦ ?_, fun hmin g hg ↦ ?_⟩
  · let g : X → PMF C := couplingEncoding γ'
    have hg_sec : IsPerfectlySecureStego 𝒞 𝒳 g :=
      (isPerfectlySecureStego_iff_stegotextPMF_eq 𝒞 𝒳 g).2 (stegotextPMF_couplingEncoding hγ')
    have hle := hmax g hg_sec
    rw [stegoJointPMF_couplingEncoding hγ', mutualInformation_of_isPMFCoupling hγ',
      mutualInformation_of_isPMFCoupling hf_coup] at hle
    linarith
  · have hg_coup : IsPMFCoupling (stegoJointPMF 𝒳 g) 𝒳 𝒞 :=
      (isPMFCoupling_stegoJointPMF_iff 𝒳 𝒞 g).2
        ((isPerfectlySecureStego_iff_stegotextPMF_eq 𝒞 𝒳 g).1 hg)
    have hle := hmin (stegoJointPMF 𝒳 g) hg_coup
    rw [mutualInformation_of_isPMFCoupling hg_coup, mutualInformation_of_isPMFCoupling hf_coup]
    linarith

/-- **Throughput optimality of minimum-entropy-coupling steganography**: an encoding procedure
$f : X \to \mathrm{PMF}(C)$ is perfectly secure and maximizes mutual information
$\mathcal{I}(M; S)$ among all perfectly secure encoding procedures if and only if $f$ is induced by
a minimum-entropy coupling of $\mathcal{X}$ and $\mathcal{C}$. -/
theorem maximizes_mutualInformation_among_perfectlySecure_iff_isInducedByMEC
    [Fintype X] [Fintype C] (𝒳 : PMF X) (𝒞 : PMF C) (f : X → PMF C) :
    (IsPerfectlySecureStego 𝒞 𝒳 f ∧
        ∀ g : X → PMF C, IsPerfectlySecureStego 𝒞 𝒳 g →
          pmfMutualInfo (stegoJointPMF 𝒳 g) ≤ pmfMutualInfo (stegoJointPMF 𝒳 f)) ↔
      IsInducedByMEC 𝒳 𝒞 f := by
  rw [isInducedByMEC_iff_isMinimumEntropyCoupling_stegoJointPMF]
  refine ⟨fun ⟨hf, hmax⟩ ↦
    (maximizes_mutualInformation_among_perfectlySecure_iff_isMinimumEntropyCoupling hf).1 hmax,
    fun hMEC ↦ ?_⟩
  have hf : IsPerfectlySecureStego 𝒞 𝒳 f :=
    (isPerfectlySecureStego_iff_stegotextPMF_eq 𝒞 𝒳 f).2
      ((isPMFCoupling_stegoJointPMF_iff 𝒳 𝒞 f).1 hMEC.isPMFCoupling)
  exact ⟨hf,
    (maximizes_mutualInformation_among_perfectlySecure_iff_isMinimumEntropyCoupling hf).2 hMEC⟩

/-- The encoding procedure `couplingEncoding (exactMEC 𝒳 𝒞)` induced by `exactMEC 𝒳 𝒞` is perfectly
secure and maximizes mutual information among all perfectly secure encoding procedures. -/
theorem isInducedByMEC_couplingEncoding_exactMEC [Fintype X] [Fintype C]
    (𝒳 : PMF X) (𝒞 : PMF C) :
    IsInducedByMEC 𝒳 𝒞 (couplingEncoding (exactMEC 𝒳 𝒞)) :=
  ⟨exactMEC 𝒳 𝒞, isMinimumEntropyCoupling_exactMEC 𝒳 𝒞, fun _ _ _ ↦ rfl⟩

/-! ### Two-Step One-Time-Pad Stegosystem (Appendix D.4, lines 1046–1065) -/

/-- Joint distribution over $(M, K, S)$ of the two-step OTP stegosystem. -/
def twoStepStegoJointPMF {M : Type*} (ℓ : ℕ) (ℳ : PMF M) (bin : M → BitVecSpace ℓ)
    (f : BitVecSpace ℓ → PMF C) : PMF (M × BitVecSpace ℓ × C) :=
  ℳ.bind fun m ↦ (PMF.uniformFintype (BitVecSpace ℓ)).bind fun k ↦
    (f (xorBitVec (bin m) k)).map fun s ↦ (m, k, s)

/-- Joint message-stegotext marginal $(M, S)$ of `twoStepStegoJointPMF`. -/
def twoStepMsgStegoPMF {M : Type*} (ℓ : ℕ) (ℳ : PMF M) (bin : M → BitVecSpace ℓ)
    (f : BitVecSpace ℓ → PMF C) : PMF (M × C) :=
  (twoStepStegoJointPMF ℓ ℳ bin f).map fun z ↦ (z.1, z.2.2)

/-- Stegotext marginal $S$ of `twoStepStegoJointPMF`. -/
def twoStepStegoMarginal {M : Type*} (ℓ : ℕ) (ℳ : PMF M) (bin : M → BitVecSpace ℓ)
    (f : BitVecSpace ℓ → PMF C) : PMF C :=
  (twoStepStegoJointPMF ℓ ℳ bin f).map fun z ↦ z.2.2

/-- Key-conditioned message-stegotext distribution $(M, S) \mid K = k$. -/
def twoStepCondMsgStegoPMF {M : Type*} (ℓ : ℕ) (ℳ : PMF M) (bin : M → BitVecSpace ℓ)
    (f : BitVecSpace ℓ → PMF C) (k : BitVecSpace ℓ) : PMF (M × C) :=
  stegoJointPMF ℳ fun m ↦ f (xorBitVec (bin m) k)

/-- The two-step OTP stegotext marginal equals `stegotextPMF (uniformFintype _) f`. -/
theorem twoStepStegoMarginal_eq_stegotextPMF {M : Type*} (ℓ : ℕ) (ℳ : PMF M)
    (bin : M → BitVecSpace ℓ) (f : BitVecSpace ℓ → PMF C) :
    twoStepStegoMarginal ℓ ℳ bin f = stegotextPMF (PMF.uniformFintype (BitVecSpace ℓ)) f := by
  rw [twoStepStegoMarginal, twoStepStegoJointPMF, PMF.map_bind]
  have hinner : ∀ m : M, ((PMF.uniformFintype (BitVecSpace ℓ)).bind fun k ↦
      (f (xorBitVec (bin m) k)).map fun s ↦ (m, k, s)).map (fun z ↦ z.2.2) =
      stegotextPMF (PMF.uniformFintype (BitVecSpace ℓ)) f := fun m ↦ by
    rw [PMF.map_bind]
    simp_rw [fun k ↦ (by rw [PMF.map_comp]; exact PMF.map_id _ :
      ((f (xorBitVec (bin m) k)).map fun s ↦ (m, k, s)).map (fun z ↦ z.2.2) =
        f (xorBitVec (bin m) k))]
    conv_rhs => rw [stegotextPMF_def, ← map_xorBitVec_uniformFintype (bin m), PMF.bind_map]
    rfl
  simp_rw [hinner]; exact PMF.bind_const ℳ _

/-- Couplings in $\Gamma(\mathrm{uniformFintype}(\{0, 1\}^\ell), \mathcal{C})$ give
`twoStepStegoMarginal = 𝒞` and $\mathrm{KL}(\mathcal{C}, \mathcal{S}) = 0$. -/
theorem isPerfectlySecureStego_twoStep_of_isInducedByCoupling {M : Type*} [Fintype C] (ℓ : ℕ)
    (ℳ : PMF M) (bin : M → BitVecSpace ℓ) {𝒞 : PMF C} {f : BitVecSpace ℓ → PMF C}
    (hf : IsInducedByCoupling (PMF.uniformFintype (BitVecSpace ℓ)) 𝒞 f) :
    pmfKLDiv 𝒞 (twoStepStegoMarginal ℓ ℳ bin f) = 0 ∧ twoStepStegoMarginal ℓ ℳ bin f = 𝒞 := by
  have hS : twoStepStegoMarginal ℓ ℳ bin f = 𝒞 := by
    rw [twoStepStegoMarginal_eq_stegotextPMF]
    exact (isPerfectlySecureStego_iff_stegotextPMF_eq _ _ _).1
      ((isPerfectlySecureStego_iff_isInducedByCoupling _ _ _).2 hf)
  exact ⟨hS ▸ pmfKLDiv_self 𝒞, hS⟩

/-- Without the private key $K$, $M$ and $S$ are independent, so $\mathcal{I}(M; S) = 0$. -/
theorem mutualInformation_message_stego_eq_zero_of_otp {M : Type*} [Fintype M] [Fintype C]
    (ℓ : ℕ) (ℳ : PMF M) (bin : M → BitVecSpace ℓ) (f : BitVecSpace ℓ → PMF C) :
    pmfMutualInfo (twoStepMsgStegoPMF ℓ ℳ bin f) = 0 := by
  have hindep : twoStepMsgStegoPMF ℓ ℳ bin f =
      indepCoupling ℳ (twoStepStegoMarginal ℓ ℳ bin f) := by
    rw [twoStepMsgStegoPMF, twoStepStegoJointPMF, PMF.map_bind,
      twoStepStegoMarginal_eq_stegotextPMF, indepCoupling_def, stegotextPMF_def]
    congr 1; ext m; rw [PMF.map_bind, PMF.map_bind]; simp_rw [PMF.map_comp, Function.comp_def]
    conv_rhs => rw [← map_xorBitVec_uniformFintype (bin m), PMF.bind_map]
    rfl
  rw [hindep, mutualInformation_of_isPMFCoupling (isPMFCoupling_indepCoupling _ _),
    jointEntropy_indepCoupling]; ring

/-- Key-conditioned mutual information $\sum_k \kappa(k)\,\mathcal{I}(M; S \mid K = k)$. -/
def condMutualInfoGivenKey {M K : Type*} [Fintype M] [Fintype K] [Fintype C]
    (π : K → PMF (M × C)) (κ : PMF K) : ℝ :=
  ∑ k : K, (κ k).toReal * pmfMutualInfo (π k)

private def xorEquivLeft {ℓ : ℕ} (k : BitVecSpace ℓ) : BitVecSpace ℓ ≃ BitVecSpace ℓ where
  toFun x := xorBitVec x k; invFun x := xorBitVec x k
  left_inv x := xorBitVec_self_right x k; right_inv x := xorBitVec_self_right x k

private lemma mutualInformation_map_equiv_fst {M Y : Type*} [Fintype M] [Fintype Y] [Fintype C]
    (γ : PMF (M × C)) (e : M ≃ Y) :
    pmfMutualInfo (γ.map fun z ↦ (e z.1, z.2)) = pmfMutualInfo γ := by
  have hinj : Function.Injective (fun z : M × C ↦ (e z.1, z.2)) := fun ⟨m₁, c₁⟩ ⟨m₂, c₂⟩ h ↦
    Prod.ext (e.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  rw [pmfMutualInfo_def, pmfMutualInfo_def, PMF.map_comp, PMF.map_comp,
    pmfShannonEntropyReal_map_of_injective γ hinj]
  change pmfShannonEntropyReal (γ.map (e ∘ Prod.fst)) +
      pmfShannonEntropyReal (γ.map Prod.snd) - pmfShannonEntropyReal γ = _
  rw [← PMF.map_comp, pmfShannonEntropyReal_map_of_injective _ e.injective]

/-- When $\mathcal{M}$ is uniform and $\mathrm{bin} : M \simeq \{0, 1\}^\ell$,
$\mathcal{I}(M; S \mid K) = \mathcal{I}(X; S)$. -/
theorem condMutualInfoGivenKey_twoStep_eq {M : Type*} [Fintype M] [Nonempty M] [Fintype C]
    (ℓ : ℕ) (bin : M ≃ BitVecSpace ℓ) (f : BitVecSpace ℓ → PMF C) :
    condMutualInfoGivenKey (twoStepCondMsgStegoPMF ℓ (PMF.uniformFintype M) bin f)
        (PMF.uniformFintype (BitVecSpace ℓ)) =
      pmfMutualInfo (stegoJointPMF (PMF.uniformFintype (BitVecSpace ℓ)) f) := by
  have hterm : ∀ k : BitVecSpace ℓ,
      pmfMutualInfo (twoStepCondMsgStegoPMF ℓ (PMF.uniformFintype M) bin f k) =
        pmfMutualInfo (stegoJointPMF (PMF.uniformFintype (BitVecSpace ℓ)) f) := fun k ↦ by
    let e := bin.trans (xorEquivLeft k)
    have hmap : (twoStepCondMsgStegoPMF ℓ (PMF.uniformFintype M) bin f k).map
        (fun z ↦ (e z.1, z.2)) = stegoJointPMF (PMF.uniformFintype (BitVecSpace ℓ)) f := by
      ext ⟨x, c⟩; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm x, c)]
      · have hex : xorBitVec (bin (e.symm x)) k = x := e.apply_symm_apply x
        have hc : (x, c) = (e (e.symm x, c).1, (e.symm x, c).2) := Prod.ext hex.symm rfl
        rw [ite_eq_left hc, twoStepCondMsgStegoPMF, stegoJointPMF_apply, stegoJointPMF_apply,
          PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_congr bin]
        dsimp only; rw [hex]
      · rintro ⟨m, c'⟩ _ hne
        exact ite_eq_right fun h ↦
          hne (Prod.ext (e.eq_symm_apply.2 (Prod.mk.inj h).1.symm) (Prod.mk.inj h).2.symm)
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← hmap, mutualInformation_map_equiv_fst]
  rw [condMutualInfoGivenKey]
  simp_rw [hterm, ← Finset.sum_mul, (PMF.uniformFintype (BitVecSpace ℓ)).sum_toReal_eq_one, one_mul]

/-- When $\mathcal{M}$ is uniform and $\mathrm{bin} : M \simeq \{0, 1\}^\ell$, $f$ is perfectly
secure and maximizes $\mathcal{I}(M; S \mid K)$ iff $f$ is induced by a MEC. -/
theorem maximizes_condMutualInfoGivenKey_among_perfectlySecure_iff_isInducedByMEC
    {M : Type*} [Fintype M] [Nonempty M] [Fintype C] (ℓ : ℕ)
    (bin : M ≃ BitVecSpace ℓ) (𝒞 : PMF C) (f : BitVecSpace ℓ → PMF C) :
    (pmfKLDiv 𝒞 (twoStepStegoMarginal ℓ (PMF.uniformFintype M) bin f) = 0 ∧
        ∀ g : BitVecSpace ℓ → PMF C,
          pmfKLDiv 𝒞 (twoStepStegoMarginal ℓ (PMF.uniformFintype M) bin g) = 0 →
            condMutualInfoGivenKey (twoStepCondMsgStegoPMF ℓ (PMF.uniformFintype M) bin g)
                (PMF.uniformFintype (BitVecSpace ℓ)) ≤
              condMutualInfoGivenKey (twoStepCondMsgStegoPMF ℓ (PMF.uniformFintype M) bin f)
                (PMF.uniformFintype (BitVecSpace ℓ))) ↔
      IsInducedByMEC (PMF.uniformFintype (BitVecSpace ℓ)) 𝒞 f := by
  simp_rw [twoStepStegoMarginal_eq_stegotextPMF, condMutualInfoGivenKey_twoStep_eq,
    ← isPerfectlySecureStego_def]
  exact maximizes_mutualInformation_among_perfectlySecure_iff_isInducedByMEC _ 𝒞 f

end Steganography

end Papers.arxiv_2405_19540

end
