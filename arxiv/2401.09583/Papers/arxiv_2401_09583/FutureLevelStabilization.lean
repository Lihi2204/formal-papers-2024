module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2401_09583.HaarDyadic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Future-Level Stabilization for Haar-Diagonal Operators

This module formalizes the uniform sign cube `{-1, 1}^B`, expectation and variance of Rademacher
linear combinations, the random Haar block `b^θ = ∑_{J ∈ B} θ_J h_J` with positive/negative
supports `Γ⁺(θ)` and `Γ⁻(θ)`, and Lemma 5.1 of arXiv:2401.09583 in both
infinite-dimensional (`L_p⁰`) and finite-dimensional (`L_pᴹ'⁰`) forms.

## Main declarations

* `Papers.arxiv_2401_09583.BRS.SignCube`, `Papers.arxiv_2401_09583.BRS.signMeasure`,
  `Papers.arxiv_2401_09583.BRS.signExpect`, `Papers.arxiv_2401_09583.BRS.signVariance`: the
  uniform probability space on `{-1, 1}^B` and its expectation/variance operators.
* `Papers.arxiv_2401_09583.BRS.randHaarBlock`, `Papers.arxiv_2401_09583.BRS.gammaPos`,
  `Papers.arxiv_2401_09583.BRS.gammaNeg`, `Papers.arxiv_2401_09583.BRS.subLevelPos`,
  `Papers.arxiv_2401_09583.BRS.subLevelNeg`, `Papers.arxiv_2401_09583.BRS.subLevelUnion`:
  random Haar blocks and level-`k` subcollections.
* `Papers.arxiv_2401_09583.BRS.lambdaPos`, `Papers.arxiv_2401_09583.BRS.lambdaNeg`,
  `Papers.arxiv_2401_09583.BRS.lemma_future_level_stabilization`: Lemma 5.1 for Haar-diagonal
  operators on `L_p⁰`.
* `Papers.arxiv_2401_09583.BRS.lambdaPosFin`, `Papers.arxiv_2401_09583.BRS.lambdaNegFin`,
  `Papers.arxiv_2401_09583.BRS.lemma_future_level_stabilization_fin`: Lemma 5.1 for
  Haar-diagonal operators on `L_pᴹ'⁰` (`m < k < M`).

## Source correspondence

Formalizes Lemma 5.1 of arXiv:2401.09583.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset ProbabilityTheory TauCeti.unitInterval
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2401_09583.BRS

/-! ### Uniform sign cube, expectation, and variance -/

/-- The finite cube `{-1, 1}^B` of sign assignments indexed by `B` (`true ↦ 1`, `false ↦ -1`). -/
abbrev SignCube (B : Finset DyadicIdx) : Type := B → Bool

/-- Conversion from `Bool` to the Rademacher sign `±1 : ℝ`. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

@[simp, grind =] theorem radSign_true : radSign true = 1 := rfl
@[simp, grind =] theorem radSign_false : radSign false = -1 := rfl
@[simp, grind =] theorem radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> norm_num [radSign]
@[simp, grind =] theorem radSign_not (b : Bool) : radSign (!b) = -radSign b := by
  cases b <;> norm_num [radSign]

/-- Uniform probability measure on `SignCube B` (with discrete σ-algebra `⊤`). -/
def signMeasure (B : Finset DyadicIdx) : @Measure (SignCube B) ⊤ :=
  @Measure.uniformOfFinset (SignCube B) ⊤ (Finset.univ : Finset (SignCube B))

/-- Expectation of a real-valued function on `SignCube B` under the uniform distribution. -/
def signExpect {B : Finset DyadicIdx} (f : SignCube B → ℝ) : ℝ := 𝔼 θ : SignCube B, f θ

/-- Variance of a real-valued function on `SignCube B` under the uniform distribution. -/
def signVariance {B : Finset DyadicIdx} (f : SignCube B → ℝ) : ℝ :=
  signExpect fun θ ↦ (f θ - signExpect f) ^ 2

/-- Definitional unfolding of `signVariance`. -/
theorem signVariance_def {B : Finset DyadicIdx} (f : SignCube B → ℝ) :
    signVariance f = signExpect fun θ ↦ (f θ - signExpect f) ^ 2 := rfl

theorem signExpect_eq_inv_card_mul_sum {B : Finset DyadicIdx} (f : SignCube B → ℝ) :
    signExpect f = (Fintype.card (SignCube B) : ℝ)⁻¹ * ∑ θ : SignCube B, f θ := by
  rw [signExpect, Finset.expect_univ, NNRat.smul_def]; simp

/-- The uniform measure on `SignCube B` is a probability measure. -/
theorem isProbabilityMeasure_signMeasure (B : Finset DyadicIdx) :
    @IsProbabilityMeasure (SignCube B) ⊤ (signMeasure B) := by
  let _ : MeasurableSpace (SignCube B) := ⊤
  have _ : MeasurableSingletonClass (SignCube B) := ⟨fun _ ↦ trivial⟩
  refine ⟨?_⟩; change Measure.uniformOfFinset (Finset.univ : Finset (SignCube B)) Set.univ = 1
  rw [Measure.uniformOfFinset_apply]; have hne0 : ((2 : ℝ≥0∞) ^ B.card) ≠ 0 := by positivity
  simpa using ENNReal.div_self hne0 (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- `signExpect` agrees with the Bochner integral against `signMeasure B`. -/
theorem signExpect_eq_integral {B : Finset DyadicIdx} (f : SignCube B → ℝ) :
    signExpect f = @integral (SignCube B) ℝ _ _ ⊤ (signMeasure B) f := by
  let _ : MeasurableSpace (SignCube B) := ⊤
  have _ : MeasurableSingletonClass (SignCube B) := ⟨fun _ ↦ trivial⟩
  let μ : SignCube B → Measure (SignCube B) :=
    fun θ ↦ ((Fintype.card (SignCube B) : ℝ≥0∞)⁻¹) • Measure.dirac θ
  have hmeas : signMeasure B = Measure.sum μ := by
    change Measure.uniformOfFinset (Finset.univ : Finset (SignCube B)) = _
    rw [Measure.uniformOfFinset, Measure.sum_fintype, Finset.card_univ]
  have hint_dirac : ∀ θ : SignCube B, Integrable f (μ θ) := fun _ ↦
    (integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero))
  rw [hmeas, integral_sum_measure (integrable_sum_measure hint_dirac Summable.of_finite),
    tsum_fintype, signExpect_eq_inv_card_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- `signVariance` agrees with `ProbabilityTheory.variance` against `signMeasure B`. -/
theorem signVariance_eq_variance {B : Finset DyadicIdx} (f : SignCube B → ℝ) :
    signVariance f = @ProbabilityTheory.variance (SignCube B) ⊤ f (signMeasure B) := by
  let _ : MeasurableSpace (SignCube B) := ⊤; have hf_meas : Measurable f := fun _ _ ↦ trivial
  rw [ProbabilityTheory.variance_eq_integral hf_meas.aemeasurable, ← signExpect_eq_integral,
    ← signExpect_eq_integral, signVariance]

private theorem signExpect_eq_zero_of_flip {B : Finset DyadicIdx} (K : B) (g : SignCube B → ℝ)
    (hflip : ∀ θ : SignCube B, g (Function.update θ K (!θ K)) = -g θ) : signExpect g = 0 := by
  let flip : SignCube B → SignCube B := fun θ ↦ Function.update θ K (!θ K)
  have hinv : Function.Involutive flip := fun θ ↦ by
    funext J; by_cases h : J = K
    · subst h; simp [flip]
    · simp [flip, h]
  have hsum : ∑ θ : SignCube B, g θ = ∑ θ : SignCube B, g (flip θ) :=
    (Fintype.sum_equiv hinv.toPerm _ _ fun _ ↦ rfl).symm
  have hneg : ∑ θ : SignCube B, g (flip θ) = -(∑ θ : SignCube B, g θ) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun θ _ ↦ hflip θ
  rw [signExpect_eq_inv_card_mul_sum, (by linarith : ∑ θ : SignCube B, g θ = 0), mul_zero]

theorem signExpect_radSign (B : Finset DyadicIdx) (K : B) :
    signExpect (fun θ : SignCube B ↦ radSign (θ K)) = 0 :=
  signExpect_eq_zero_of_flip K _ fun θ ↦ by simp

theorem signExpect_radSign_mul_ne {B : Finset DyadicIdx} {K₁ K₂ : B} (hne : K₁ ≠ K₂) :
    signExpect (fun θ : SignCube B ↦ radSign (θ K₁) * radSign (θ K₂)) = 0 :=
  signExpect_eq_zero_of_flip K₁ _ fun θ ↦ by simp [hne.symm]

/-- Variance of a linear combination of Rademacher signs equals the sum of squared coefficients. -/
theorem signVariance_rademacher_sum {B : Finset DyadicIdx} (a : B → ℝ) :
    signVariance (fun θ : SignCube B ↦ ∑ K : B, a K * radSign (θ K)) = ∑ K : B, a K ^ 2 := by
  have hexp : signExpect (fun θ : SignCube B ↦ ∑ K : B, a K * radSign (θ K)) = 0 := by
    simp only [signExpect_eq_inv_card_mul_sum]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm, ← signExpect_eq_inv_card_mul_sum, signExpect_radSign,
      mul_zero]
  rw [signVariance, hexp]; simp only [sub_zero, sq, Finset.sum_mul, Finset.mul_sum]
  rw [signExpect_eq_inv_card_mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single K₁]
  · have hterm : ∑ θ : SignCube B, a K₁ * radSign (θ K₁) * (a K₁ * radSign (θ K₁)) =
        (Fintype.card (SignCube B) : ℝ) * (a K₁ * a K₁) := by
      have hconst : ∀ θ : SignCube B,
          a K₁ * radSign (θ K₁) * (a K₁ * radSign (θ K₁)) = a K₁ * a K₁ := fun θ ↦ by
        calc a K₁ * radSign (θ K₁) * (a K₁ * radSign (θ K₁))
            = (a K₁ * a K₁) * radSign (θ K₁) ^ 2 := by ring
          _ = a K₁ * a K₁ := by rw [radSign_sq, mul_one]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hterm, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]
  · intro K₂ _ hne
    have hfactor : ∑ θ : SignCube B, a K₂ * radSign (θ K₂) * (a K₁ * radSign (θ K₁)) =
        (a K₂ * a K₁) * ∑ θ : SignCube B, radSign (θ K₂) * radSign (θ K₁) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun θ _ ↦ by ring
    rw [hfactor, mul_left_comm, ← signExpect_eq_inv_card_mul_sum,
      signExpect_radSign_mul_ne hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ K₁) h

theorem signVariance_add_const {B : Finset DyadicIdx} (f : SignCube B → ℝ) (c : ℝ) :
    signVariance (fun θ ↦ c + f θ) = signVariance f := by
  have hexp : signExpect (fun θ ↦ c + f θ) = c + signExpect f := by
    simp only [signExpect_eq_inv_card_mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_add]
    rw [inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]
  rw [signVariance, signVariance, hexp]; congr 1; funext θ; ring

/-! ### Random Haar blocks and level-`k` subcollections -/

/-- The random Haar block `b^θ = ∑_{J ∈ B} θ_J h_J` evaluated pointwise on `[0, 1]`. -/
def randHaarBlock (B : Finset DyadicIdx) (θ : SignCube B) (t : unitInterval) : ℝ :=
  ∑ J ∈ B.attach, radSign (θ J) * J.1.haarFun t

theorem randHaarBlock_def (B : Finset DyadicIdx) (θ : SignCube B) (t : unitInterval) :
    randHaarBlock B θ t = ∑ J ∈ B.attach, radSign (θ J) * J.1.haarFun t := rfl

/-- Positive support `Γ⁺(θ) = {t ∈ [0, 1] : b^θ(t) = 1}` of the random Haar block. -/
def gammaPos (B : Finset DyadicIdx) (θ : SignCube B) : Set unitInterval :=
  {t | randHaarBlock B θ t = 1}

@[simp, grind =] theorem mem_gammaPos {B : Finset DyadicIdx} {θ : SignCube B} {t : unitInterval} :
    t ∈ gammaPos B θ ↔ randHaarBlock B θ t = 1 := Iff.rfl

/-- Negative support `Γ⁻(θ) = {t ∈ [0, 1] : b^θ(t) = -1}` of the random Haar block. -/
def gammaNeg (B : Finset DyadicIdx) (θ : SignCube B) : Set unitInterval :=
  {t | randHaarBlock B θ t = -1}

@[simp, grind =] theorem mem_gammaNeg {B : Finset DyadicIdx} {θ : SignCube B} {t : unitInterval} :
    t ∈ gammaNeg B θ ↔ randHaarBlock B θ t = -1 := Iff.rfl

/-- Level-`k` dyadic intervals contained in `Γ⁺(θ)`. -/
def subLevelPos (B : Finset DyadicIdx) (k : ℕ) (θ : SignCube B) : Finset DyadicIdx :=
  let _ := Classical.decPred fun J : DyadicIdx ↦ J.toSet ⊆ gammaPos B θ
  (dyadicLevel k).filter fun J ↦ J.toSet ⊆ gammaPos B θ

/-- Level-`k` dyadic intervals contained in `Γ⁻(θ)`. -/
def subLevelNeg (B : Finset DyadicIdx) (k : ℕ) (θ : SignCube B) : Finset DyadicIdx :=
  let _ := Classical.decPred fun J : DyadicIdx ↦ J.toSet ⊆ gammaNeg B θ
  (dyadicLevel k).filter fun J ↦ J.toSet ⊆ gammaNeg B θ

/-- Level-`k` dyadic intervals contained in `⋃ B`. -/
def subLevelUnion (B : Finset DyadicIdx) (k : ℕ) : Finset DyadicIdx :=
  (dyadicLevel k).filter fun J ↦ ∃ K ∈ B, J.IsDescendantOf K

theorem mem_subLevelPos {B : Finset DyadicIdx} {k : ℕ} {θ : SignCube B} {J : DyadicIdx} :
    J ∈ subLevelPos B k θ ↔ J ∈ dyadicLevel k ∧ J.toSet ⊆ gammaPos B θ := by
  classical simp [subLevelPos]
theorem mem_subLevelNeg {B : Finset DyadicIdx} {k : ℕ} {θ : SignCube B} {J : DyadicIdx} :
    J ∈ subLevelNeg B k θ ↔ J ∈ dyadicLevel k ∧ J.toSet ⊆ gammaNeg B θ := by
  classical simp [subLevelNeg]
theorem mem_subLevelUnion {B : Finset DyadicIdx} {k : ℕ} {J : DyadicIdx} :
    J ∈ subLevelUnion B k ↔ J ∈ dyadicLevel k ∧ ∃ K ∈ B, J.toSet ⊆ K.toSet := by
  simp only [subLevelUnion, Finset.mem_filter, DyadicIdx.toSet_subset_iff]

theorem randHaarBlock_eq_of_mem {m : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (θ : SignCube B) {K : B} {t : unitInterval} (ht : t ∈ K.1.toSet) :
    randHaarBlock B θ t = radSign (θ K) * K.1.haarFun t := by
  rw [randHaarBlock, Finset.sum_eq_single K]
  · intro J _ hJK; have hdisj := DyadicIdx.disjoint_toSet_of_level_eq
      ((mem_dyadicLevel.1 (hB K.2)).trans (mem_dyadicLevel.1 (hB J.2)).symm)
      (fun h ↦ hJK (Subtype.ext h.symm))
    rw [DyadicIdx.haarFun_eq_zero_of_notMem (Set.disjoint_left.1 hdisj ht), mul_zero]
  · intro h; exact absurd (Finset.mem_attach B K) h

theorem randHaarBlock_eq_zero_of_notMem {B : Finset DyadicIdx} (θ : SignCube B)
    {t : unitInterval} (ht : ∀ K ∈ B, t ∉ K.toSet) : randHaarBlock B θ t = 0 := by
  rw [randHaarBlock]; exact Finset.sum_eq_zero fun K _ ↦ by
    rw [DyadicIdx.haarFun_eq_zero_of_notMem (ht K.1 K.2), mul_zero]

private theorem bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

private theorem mem_biUnion_half_iff {m k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (hmk : m < k) (θ : SignCube B) (s : Bool) (J : DyadicIdx) :
    (J ∈ dyadicLevel k ∧ ∀ t ∈ J.toSet, randHaarBlock B θ t = radSign s) ↔
      J ∈ B.attach.biUnion fun K ↦
        if θ K = s then dyadicDescendants K.1.left k else dyadicDescendants K.1.right k := by
  classical simp only [Finset.mem_biUnion, Finset.mem_attach, true_and]; constructor
  · rintro ⟨hJk, hJval⟩; obtain ⟨t₀, ht₀⟩ := J.toSet_nonempty; have hval := hJval t₀ ht₀
    have hexK : ∃ K ∈ B, t₀ ∈ K.toSet := by
      by_contra hnone; push Not at hnone; rw [randHaarBlock_eq_zero_of_notMem θ hnone] at hval
      cases s <;> norm_num [radSign] at hval
    obtain ⟨K, hKB, ht₀K⟩ := hexK; have hKm : K.level = m := mem_dyadicLevel.1 (hB hKB)
    have hJK : J.toSet ⊆ K.toSet := by
      rw [DyadicIdx.toSet_subset_iff]; refine ⟨by rw [mem_dyadicLevel.1 hJk]; omega, ?_⟩
      have hdiv := cellIdx_mul_div (m := 2 ^ K.level)
        (n := 2 ^ (J.level - K.level)) (Nat.two_pow_pos _) t₀
      rw [← pow_add, Nat.add_sub_cancel' (by rw [mem_dyadicLevel.1 hJk]; omega),
        DyadicIdx.mem_toSet_iff_cellIdx.1 ht₀,
        DyadicIdx.mem_toSet_iff_cellIdx.1 ht₀K] at hdiv; exact hdiv
    have hpart := (card_descendants_at_level (hB hKB) hmk).2.2.2
    have hJmem := mem_dyadicDescendants.2 ⟨mem_dyadicLevel.1 hJk, hJK⟩
    rw [← hpart, Finset.mem_union] at hJmem; refine ⟨⟨K, hKB⟩, ?_⟩
    have h1 := randHaarBlock_eq_of_mem hB θ (K := ⟨K, hKB⟩) ht₀K
    by_cases hθs : θ ⟨K, hKB⟩ = s
    · rw [ite_eq_left hθs]; rcases hJmem with hL | hR
      · exact hL
      · exfalso; rw [DyadicIdx.haarFun_eq_neg_one_of_mem_right
          ((mem_dyadicDescendants.1 hR).2 ht₀), hθs] at h1
        cases s <;> norm_num [radSign] at h1 hval <;> linarith
    · rw [ite_eq_right hθs]; rcases hJmem with hL | hR
      · exfalso; rw [DyadicIdx.haarFun_eq_one_of_mem_left ((mem_dyadicDescendants.1 hL).2 ht₀),
          mul_one, bool_eq_not_of_ne hθs, radSign_not] at h1
        cases s <;> norm_num [radSign] at h1 hval <;> linarith
      · exact hR
  · rintro ⟨K, hJK⟩; by_cases hθs : θ K = s
    · rw [ite_eq_left hθs] at hJK; obtain ⟨hlev, hsub⟩ := mem_dyadicDescendants.1 hJK
      refine ⟨mem_dyadicLevel.2 hlev, fun t ht ↦ ?_⟩
      rw [randHaarBlock_eq_of_mem hB θ (K.1.toSet_left_subset (hsub ht)), hθs,
        DyadicIdx.haarFun_eq_one_of_mem_left (hsub ht), mul_one]
    · rw [ite_eq_right hθs] at hJK; obtain ⟨hlev, hsub⟩ := mem_dyadicDescendants.1 hJK
      refine ⟨mem_dyadicLevel.2 hlev, fun t ht ↦ ?_⟩
      rw [randHaarBlock_eq_of_mem hB θ (K.1.toSet_right_subset (hsub ht)),
        bool_eq_not_of_ne hθs, radSign_not,
        DyadicIdx.haarFun_eq_neg_one_of_mem_right (hsub ht), neg_mul_neg, mul_one]

theorem subLevelPos_eq_biUnion {m k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (hmk : m < k) (θ : SignCube B) :
    subLevelPos B k θ =
      B.attach.biUnion fun K ↦
        if θ K then dyadicDescendants K.1.left k else dyadicDescendants K.1.right k := by
  ext J; rw [mem_subLevelPos]; have h := mem_biUnion_half_iff hB hmk θ true J
  simpa only [Set.subset_def, gammaPos, Set.mem_ofPred_eq, radSign_true, eq_iff_iff, iff_true]
    using h

theorem subLevelNeg_eq_biUnion {m k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (hmk : m < k) (θ : SignCube B) :
    subLevelNeg B k θ =
      B.attach.biUnion fun K ↦
        if (!θ K) then dyadicDescendants K.1.left k else dyadicDescendants K.1.right k := by
  ext J; rw [mem_subLevelNeg]; have h := mem_biUnion_half_iff hB hmk θ false J
  have hiff : ∀ K : B, (θ K = false) ↔ ((!θ K) = true) := fun K ↦ by cases θ K <;> decide
  simpa only [Set.subset_def, gammaNeg, Set.mem_ofPred_eq, radSign_false, hiff] using h

theorem subLevelUnion_eq_biUnion {k : ℕ} {B : Finset DyadicIdx} :
    subLevelUnion B k = B.biUnion fun K ↦ dyadicDescendants K k := by
  ext J
  rw [Finset.mem_biUnion, mem_subLevelUnion]
  constructor
  · rintro ⟨hJk, K, hKB, hsub⟩
    exact ⟨K, hKB, mem_dyadicDescendants.2 ⟨mem_dyadicLevel.1 hJk, hsub⟩⟩
  · rintro ⟨K, hKB, hmem⟩
    obtain ⟨hlev, hsub⟩ := mem_dyadicDescendants.1 hmem
    exact ⟨mem_dyadicLevel.2 hlev, K, hKB, hsub⟩

private theorem pairwiseDisjoint_half_descendants {m k : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel m) (f : B → Bool) :
    (B.attach : Set B).PairwiseDisjoint fun K ↦
      if f K then dyadicDescendants K.1.left k else dyadicDescendants K.1.right k := by
  intro K₁ _ K₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro J h1 h2
  have hsub1 : J.toSet ⊆ K₁.1.toSet := by split_ifs at h1 <;>
    [(exact (mem_dyadicDescendants.1 h1).2.trans K₁.1.toSet_left_subset);
     (exact (mem_dyadicDescendants.1 h1).2.trans K₁.1.toSet_right_subset)]
  have hsub2 : J.toSet ⊆ K₂.1.toSet := by split_ifs at h2 <;>
    [(exact (mem_dyadicDescendants.1 h2).2.trans K₂.1.toSet_left_subset);
     (exact (mem_dyadicDescendants.1 h2).2.trans K₂.1.toSet_right_subset)]
  obtain ⟨x, hx⟩ := J.toSet_nonempty
  have hdisj := DyadicIdx.disjoint_toSet_of_level_eq
    ((mem_dyadicLevel.1 (hB K₁.2)).trans (mem_dyadicLevel.1 (hB K₂.2)).symm)
    (fun h ↦ hne (Subtype.ext h))
  exact Set.disjoint_left.1 hdisj (hsub1 hx) (hsub2 hx)

private theorem card_biUnion_half {m k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (hmk : m < k) (f : B → Bool) :
    (B.attach.biUnion fun K ↦
      if f K then dyadicDescendants K.1.left k else dyadicDescendants K.1.right k).card =
      B.card * 2 ^ (k - m - 1) := by
  rw [Finset.card_biUnion (pairwiseDisjoint_half_descendants hB f)]
  calc ∑ K ∈ B.attach,
        (if f K then dyadicDescendants K.1.left k else dyadicDescendants K.1.right k).card
      = ∑ _K ∈ B.attach, 2 ^ (k - m - 1) := Finset.sum_congr rfl fun K _ ↦ by
        have hc := card_descendants_at_level (hB K.2) hmk
        split_ifs
        · exact hc.1
        · exact hc.2.1
    _ = B.card * 2 ^ (k - m - 1) := by rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]

theorem card_subLevelPos {m k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (hmk : m < k) (θ : SignCube B) : (subLevelPos B k θ).card = B.card * 2 ^ (k - m - 1) := by
  rw [subLevelPos_eq_biUnion hB hmk θ]; exact card_biUnion_half hB hmk θ

theorem card_subLevelNeg {m k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (hmk : m < k) (θ : SignCube B) : (subLevelNeg B k θ).card = B.card * 2 ^ (k - m - 1) := by
  rw [subLevelNeg_eq_biUnion hB hmk θ]; exact card_biUnion_half hB hmk fun K ↦ !(θ K)

theorem card_subLevelUnion {m k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (hmk : m ≤ k) : (subLevelUnion B k).card = B.card * 2 ^ (k - m) := by
  rw [subLevelUnion_eq_biUnion, Finset.card_biUnion]
  · calc ∑ K ∈ B, (dyadicDescendants K k).card
        = ∑ _K ∈ B, 2 ^ (k - m) := Finset.sum_congr rfl fun K hK ↦ by
          rw [card_dyadicDescendants (by rw [mem_dyadicLevel.1 (hB hK)]; exact hmk),
            mem_dyadicLevel.1 (hB hK)]
      _ = B.card * 2 ^ (k - m) := by rw [Finset.sum_const, smul_eq_mul]
  · intro K₁ h₁ K₂ h₂ hne; exact disjoint_dyadicDescendants_of_level_eq
      ((mem_dyadicLevel.1 (hB h₁)).trans (mem_dyadicLevel.1 (hB h₂)).symm) hne

/-! ### Lemma 5.1 (future-level stabilization) -/

/-- Generic random level-`k` average `λ⁺` for a scalar sequence `d : DyadicIdx → ℝ`. -/
def lambdaPosSeq (d : DyadicIdx → ℝ) (B : Finset DyadicIdx) (k : ℕ) (θ : SignCube B) : ℝ :=
  ((subLevelPos B k θ).card : ℝ)⁻¹ * ∑ J ∈ subLevelPos B k θ, d J

/-- Generic random level-`k` average `λ⁻` for a scalar sequence `d : DyadicIdx → ℝ`. -/
def lambdaNegSeq (d : DyadicIdx → ℝ) (B : Finset DyadicIdx) (k : ℕ) (θ : SignCube B) : ℝ :=
  ((subLevelNeg B k θ).card : ℝ)⁻¹ * ∑ J ∈ subLevelNeg B k θ, d J

/-- Average of `d` over `{J ∈ 𝒟ᵏ : J ⊆ ⋃ B}`. -/
def levelUnionAvgSeq (d : DyadicIdx → ℝ) (B : Finset DyadicIdx) (k : ℕ) : ℝ :=
  ((subLevelUnion B k).card : ℝ)⁻¹ * ∑ J ∈ subLevelUnion B k, d J

private theorem sum_subLevelUnion_eq {m k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (hmk : m < k) (d : DyadicIdx → ℝ) :
    ∑ J ∈ subLevelUnion B k, d J =
      ∑ K : B, ((∑ J ∈ dyadicDescendants K.1.left k, d J) +
        (∑ J ∈ dyadicDescendants K.1.right k, d J)) := by
  rw [subLevelUnion_eq_biUnion, Finset.sum_biUnion]
  · rw [← Finset.sum_coe_sort B]; refine Finset.sum_congr rfl fun K _ ↦ ?_
    have hpart := card_descendants_at_level (hB K.2) hmk
    rw [← hpart.2.2.2, Finset.sum_union hpart.2.2.1]
  · intro K₁ h₁ K₂ h₂ hne; exact disjoint_dyadicDescendants_of_level_eq
      ((mem_dyadicLevel.1 (hB h₁)).trans (mem_dyadicLevel.1 (hB h₂)).symm) hne

private theorem avg_half_eq_mean_add_rademacher {m k : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel m) (hBne : B.Nonempty) (hmk : m < k) (d : DyadicIdx → ℝ)
    (f : B → Bool) :
    (((B.card * 2 ^ (k - m - 1) : ℕ) : ℝ)⁻¹ *
        ∑ J ∈ (B.attach.biUnion fun K ↦
          if f K then dyadicDescendants K.1.left k else dyadicDescendants K.1.right k), d J) =
      levelUnionAvgSeq d B k +
        ∑ K : B,
          ((((B.card : ℝ) * (2 : ℝ) ^ (k - m))⁻¹ *
            ((∑ J ∈ dyadicDescendants K.1.left k, d J) -
              (∑ J ∈ dyadicDescendants K.1.right k, d J))) * radSign (f K)) := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBne.card_pos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - m - 1) := by positivity
  have hpow : (2 : ℝ) ^ (k - m) = 2 * (2 : ℝ) ^ (k - m - 1) := by
    conv_lhs => rw [show k - m = (k - m - 1) + 1 by omega, pow_succ, mul_comm]
  have hcardU : ((subLevelUnion B k).card : ℝ) = (B.card : ℝ) * (2 : ℝ) ^ (k - m) := by
    rw [card_subLevelUnion hB hmk.le]; push_cast; rfl
  have hsum : (∑ J ∈ (B.attach.biUnion fun K ↦
        if f K then dyadicDescendants K.1.left k else dyadicDescendants K.1.right k), d J) =
      ∑ K : B, if f K then ∑ J ∈ dyadicDescendants K.1.left k, d J
        else ∑ J ∈ dyadicDescendants K.1.right k, d J := by
    rw [Finset.sum_biUnion (pairwiseDisjoint_half_descendants hB f), Finset.attach_eq_univ]
    exact Finset.sum_congr rfl fun K _ ↦ by split_ifs <;> rfl
  rw [levelUnionAvgSeq, hcardU, hsum, sum_subLevelUnion_eq hB hmk d]
  push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  set sL := ∑ J ∈ dyadicDescendants K.1.left k, d J
  set sR := ∑ J ∈ dyadicDescendants K.1.right k, d J
  cases f K <;>
    simp only [Bool.false_eq_true, ↓reduceIte, radSign_true, radSign_false, hpow] <;>
    field_simp <;> ring

private theorem abs_half_sum_le {m k : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (hmk : m < k) (d : DyadicIdx → ℝ) {C : ℝ} (hd : ∀ J ∈ subLevelUnion B k, |d J| ≤ C)
    (K : B) :
    |∑ J ∈ dyadicDescendants K.1.left k, d J| ≤ (2 : ℝ) ^ (k - m - 1) * C ∧
    |∑ J ∈ dyadicDescendants K.1.right k, d J| ≤ (2 : ℝ) ^ (k - m - 1) * C := by
  have hc := card_descendants_at_level (hB K.2) hmk; constructor
  · calc |∑ J ∈ dyadicDescendants K.1.left k, d J|
        ≤ ∑ J ∈ dyadicDescendants K.1.left k, |d J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ dyadicDescendants K.1.left k, C := Finset.sum_le_sum fun J hJ ↦ by
          rw [mem_dyadicDescendants] at hJ
          exact hd J (mem_subLevelUnion.2 ⟨mem_dyadicLevel.2 hJ.1, K.1, K.2,
            hJ.2.trans K.1.toSet_left_subset⟩)
      _ = (2 : ℝ) ^ (k - m - 1) * C := by
          rw [Finset.sum_const, hc.1, nsmul_eq_mul]; push_cast; rfl
  · calc |∑ J ∈ dyadicDescendants K.1.right k, d J|
        ≤ ∑ J ∈ dyadicDescendants K.1.right k, |d J| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _J ∈ dyadicDescendants K.1.right k, C := Finset.sum_le_sum fun J hJ ↦ by
          rw [mem_dyadicDescendants] at hJ
          exact hd J (mem_subLevelUnion.2 ⟨mem_dyadicLevel.2 hJ.1, K.1, K.2,
            hJ.2.trans K.1.toSet_right_subset⟩)
      _ = (2 : ℝ) ^ (k - m - 1) * C := by
          rw [Finset.sum_const, hc.2.1, nsmul_eq_mul]; push_cast; rfl

/-- Scalar version of Lemma 5.1: expectation and variance bounds for `lambdaPosSeq` and
`lambdaNegSeq` for any bounded sequence `|d_J| ≤ C` on `subLevelUnion B k`. -/
theorem future_level_stabilization_seq {m k : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel m) (hBne : B.Nonempty) (hmk : m < k)
    (d : DyadicIdx → ℝ) {C : ℝ} (hd : ∀ J ∈ subLevelUnion B k, |d J| ≤ C) :
    signExpect (lambdaPosSeq d B k) = levelUnionAvgSeq d B k ∧
    signExpect (lambdaNegSeq d B k) = levelUnionAvgSeq d B k ∧
    signVariance (lambdaPosSeq d B k) ≤
      ((2 : ℝ) ^ (-(m : ℤ)) / volume.real (⋃ J ∈ B, J.toSet)) * C ^ 2 ∧
    signVariance (lambdaNegSeq d B k) ≤
      ((2 : ℝ) ^ (-(m : ℤ)) / volume.real (⋃ J ∈ B, J.toSet)) * C ^ 2 := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hBne.card_pos
  have hpow : (2 : ℝ) ^ (k - m) = 2 * (2 : ℝ) ^ (k - m - 1) := by
    conv_lhs => rw [show k - m = (k - m - 1) + 1 by omega, pow_succ, mul_comm]
  have hvol : (2 : ℝ) ^ (-(m : ℤ)) / volume.real (⋃ J ∈ B, J.toSet) = (B.card : ℝ)⁻¹ := by
    rw [measureReal_biUnion_toSet hB]; have h2m : (2 : ℝ) ^ (-(m : ℤ)) ≠ 0 := by positivity
    rw [div_eq_mul_inv, mul_inv, mul_comm (B.card : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ h2m,
      one_mul]
  let a : B → ℝ := fun K ↦ ((B.card : ℝ) * (2 : ℝ) ^ (k - m))⁻¹ *
    ((∑ J ∈ dyadicDescendants K.1.left k, d J) - (∑ J ∈ dyadicDescendants K.1.right k, d J))
  have ha_bound : ∀ K : B, |a K| ≤ (B.card : ℝ)⁻¹ * C := fun K ↦ by
    obtain ⟨hsumL, hsumR⟩ := abs_half_sum_le hB hmk d hd K
    have hdiff : |(∑ J ∈ dyadicDescendants K.1.left k, d J) -
        (∑ J ∈ dyadicDescendants K.1.right k, d J)| ≤ (2 : ℝ) ^ (k - m) * C :=
      (abs_sub _ _).trans ((add_le_add hsumL hsumR).trans (by rw [hpow]; ring_nf; rfl))
    have hden_pos : 0 < (B.card : ℝ) * (2 : ℝ) ^ (k - m) := by positivity
    rw [show |a K| = ((B.card : ℝ) * (2 : ℝ) ^ (k - m))⁻¹ *
        |(∑ J ∈ dyadicDescendants K.1.left k, d J) -
          (∑ J ∈ dyadicDescendants K.1.right k, d J)| by
      simp only [a, abs_mul, abs_of_pos (inv_pos.2 hden_pos)]]
    calc ((B.card : ℝ) * (2 : ℝ) ^ (k - m))⁻¹ *
          |(∑ J ∈ dyadicDescendants K.1.left k, d J) -
            (∑ J ∈ dyadicDescendants K.1.right k, d J)|
        ≤ ((B.card : ℝ) * (2 : ℝ) ^ (k - m))⁻¹ * ((2 : ℝ) ^ (k - m) * C) := by gcongr
      _ = (B.card : ℝ)⁻¹ * C := by
          have h2km : (2 : ℝ) ^ (k - m) ≠ 0 := by positivity
          rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ h2km]
  have hvar_bound : ∑ K : B, a K ^ 2 ≤ (B.card : ℝ)⁻¹ * C ^ 2 := by
    calc ∑ K : B, a K ^ 2 = ∑ K : B, |a K| ^ 2 := by simp_rw [sq_abs]
      _ ≤ ∑ _K : B, ((B.card : ℝ)⁻¹ * C) ^ 2 :=
          Finset.sum_le_sum fun K _ ↦ pow_le_pow_left₀ (abs_nonneg _) (ha_bound K) 2
      _ = (B.card : ℝ) * (((B.card : ℝ)⁻¹ * C) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = (B.card : ℝ)⁻¹ * C ^ 2 := by field_simp
  have hfunP : lambdaPosSeq d B k =
      fun θ ↦ levelUnionAvgSeq d B k + ∑ K : B, a K * radSign (θ K) := funext fun θ ↦ by
    rw [lambdaPosSeq, card_subLevelPos hB hmk θ, subLevelPos_eq_biUnion hB hmk θ]
    exact avg_half_eq_mean_add_rademacher hB hBne hmk d θ
  have hfunN : lambdaNegSeq d B k =
      fun θ ↦ levelUnionAvgSeq d B k + ∑ K : B, (-a K) * radSign (θ K) := funext fun θ ↦ by
    rw [lambdaNegSeq, card_subLevelNeg hB hmk θ, subLevelNeg_eq_biUnion hB hmk θ,
      avg_half_eq_mean_add_rademacher hB hBne hmk d fun K ↦ !(θ K)]
    congr 1; exact Finset.sum_congr rfl fun K _ ↦ by simp only [a, radSign_not]; ring
  have hrad0 : ∀ b : B → ℝ, signExpect (fun θ : SignCube B ↦ ∑ K : B, b K * radSign (θ K)) = 0 := by
    intro b; rw [signExpect_eq_inv_card_mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm, ← signExpect_eq_inv_card_mul_sum, signExpect_radSign,
      mul_zero]
  have hadd_exp : ∀ (c : ℝ) (f : SignCube B → ℝ),
      signExpect (fun θ ↦ c + f θ) = c + signExpect f := fun c f ↦ by
    simp only [signExpect_eq_inv_card_mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_add]
    rw [inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfunP, hadd_exp, hrad0, add_zero]
  · rw [hfunN, hadd_exp, hrad0, add_zero]
  · rw [hfunP, signVariance_add_const, signVariance_rademacher_sum, hvol]; exact hvar_bound
  · rw [hfunN, signVariance_add_const, signVariance_rademacher_sum, hvol]
    simpa [neg_sq] using hvar_bound

section Lemma51

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Random level-`k` positive-support average `λ⁺(θ)` of the diagonal entries of `T`. -/
def lambdaPos (T : lpZero p →L[ℝ] lpZero p) (B : Finset DyadicIdx) (k : ℕ) (θ : SignCube B) : ℝ :=
  lambdaPosSeq (haarDiagEntry p T) B k θ

/-- Random level-`k` negative-support average `λ⁻(θ)` of the diagonal entries of `T`. -/
def lambdaNeg (T : lpZero p →L[ℝ] lpZero p) (B : Finset DyadicIdx) (k : ℕ) (θ : SignCube B) : ℝ :=
  lambdaNegSeq (haarDiagEntry p T) B k θ

/-- **Future-level stabilization for Haar-diagonal operators on `L_p⁰`** (`1 ≤ p < ∞`).
Given a nonempty collection `B ⊆ 𝒟ᵐ`, a future level `k > m`, and a Haar-diagonal operator
`T : L_p⁰ → L_p⁰`, the random level-`k` averages `λ⁺` and `λ⁻` on the positive and negative
supports of `b^θ = ∑_{J ∈ B} θ_J h_J` both have expectation equal to the average of the diagonal
entries over `{J ∈ 𝒟ᵏ : J ⊆ ⋃ B}`, and both have variance bounded by
`(2 ^ (-m) / |⋃ B|) * ‖T‖ ^ 2`. -/
theorem lemma_future_level_stabilization {m k : ℕ} {B : Finset DyadicIdx}
    (hB : B ⊆ dyadicLevel m) (hBne : B.Nonempty) (hmk : m < k)
    (hp : p ≠ ∞) {T : lpZero p →L[ℝ] lpZero p} (hT : IsHaarDiagonal p T) :
    signExpect (lambdaPos T B k) =
      ((subLevelUnion B k).card : ℝ)⁻¹ * ∑ J ∈ subLevelUnion B k, haarDiagEntry p T J ∧
    signExpect (lambdaNeg T B k) =
      ((subLevelUnion B k).card : ℝ)⁻¹ * ∑ J ∈ subLevelUnion B k, haarDiagEntry p T J ∧
    signVariance (lambdaPos T B k) ≤
      ((2 : ℝ) ^ (-(m : ℤ)) / volume.real (⋃ J ∈ B, J.toSet)) * ‖T‖ ^ 2 ∧
    signVariance (lambdaNeg T B k) ≤
      ((2 : ℝ) ^ (-(m : ℤ)) / volume.real (⋃ J ∈ B, J.toSet)) * ‖T‖ ^ 2 :=
  future_level_stabilization_seq hB hBne hmk (haarDiagEntry p T)
    fun J _ ↦ abs_haarDiagEntry_le_opNorm p hT hp J

/-- Totalized diagonal entry sequence of `T : L_pᴹ'⁰ → L_pᴹ'⁰`, equal to
`haarDiagEntryFin p hM T J hJ` for `J ∈ 𝒟_{M-1}` and `0` otherwise. -/
def haarDiagEntryFinTotal {M : ℕ} (hM : 1 ≤ M) (T : lpFinZero p M →L[ℝ] lpFinZero p M)
    (J : DyadicIdx) : ℝ :=
  if hJ : J ∈ dyadicUpTo (M - 1) then haarDiagEntryFin p hM T J hJ else 0

/-- Random level-`k` positive-support average `λ⁺(θ)` for `T : L_pᴹ'⁰ → L_pᴹ'⁰`. -/
def lambdaPosFin {M : ℕ} (hM : 1 ≤ M) (T : lpFinZero p M →L[ℝ] lpFinZero p M)
    (B : Finset DyadicIdx) (k : ℕ) (θ : SignCube B) : ℝ :=
  lambdaPosSeq (haarDiagEntryFinTotal hM T) B k θ

/-- Random level-`k` negative-support average `λ⁻(θ)` for `T : L_pᴹ'⁰ → L_pᴹ'⁰`. -/
def lambdaNegFin {M : ℕ} (hM : 1 ≤ M) (T : lpFinZero p M →L[ℝ] lpFinZero p M)
    (B : Finset DyadicIdx) (k : ℕ) (θ : SignCube B) : ℝ :=
  lambdaNegSeq (haarDiagEntryFinTotal hM T) B k θ

/-- **Finite-dimensional future-level stabilization** for Haar-diagonal operators
`T : L_pᴹ'⁰ → L_pᴹ'⁰` (`1 ≤ p < ∞`, `m < k < M`). -/
theorem lemma_future_level_stabilization_fin {m k M : ℕ} (hM : 1 ≤ M)
    {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m) (hBne : B.Nonempty)
    (hmk : m < k) (hkM : k < M) (hp : p ≠ ∞)
    {T : lpFinZero p M →L[ℝ] lpFinZero p M} (hT : IsHaarDiagonalFin p hM T) :
    signExpect (lambdaPosFin hM T B k) =
      ((subLevelUnion B k).card : ℝ)⁻¹ *
        ∑ J ∈ subLevelUnion B k, haarDiagEntryFinTotal hM T J ∧
    signExpect (lambdaNegFin hM T B k) =
      ((subLevelUnion B k).card : ℝ)⁻¹ *
        ∑ J ∈ subLevelUnion B k, haarDiagEntryFinTotal hM T J ∧
    signVariance (lambdaPosFin hM T B k) ≤
      ((2 : ℝ) ^ (-(m : ℤ)) / volume.real (⋃ J ∈ B, J.toSet)) * ‖T‖ ^ 2 ∧
    signVariance (lambdaNegFin hM T B k) ≤
      ((2 : ℝ) ^ (-(m : ℤ)) / volume.real (⋃ J ∈ B, J.toSet)) * ‖T‖ ^ 2 := by
  refine future_level_stabilization_seq hB hBne hmk (haarDiagEntryFinTotal hM T) ?_
  intro J hJ
  have hJk : J.level = k := mem_dyadicLevel.1 (mem_subLevelUnion.1 hJ).1
  have hJM : J ∈ dyadicUpTo (M - 1) := by rw [mem_dyadicUpTo]; omega
  rw [haarDiagEntryFinTotal, dite_eq_left hJM]
  exact abs_haarDiagEntryFin_le_opNorm p hM hT hp J hJM

end Lemma51

end Papers.arxiv_2401_09583.BRS
