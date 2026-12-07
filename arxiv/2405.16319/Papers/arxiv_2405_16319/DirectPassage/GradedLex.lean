module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.Parrott
public import Mathlib.Order.PiLex
public import Papers.arxiv_2405_16319.Caratheodory.FeatureSpace
public import Papers.arxiv_2405_16319.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Graded-Lexicographic Multi-Index Enumeration, Basis Vectors, and Projection Continuity

This module establishes the foundational Hilbert-space projection continuity lemma, the
graded-lexicographic well-order and canonical enumeration of `Fin g → ℕ`, the weighted-exponent
realization separating initial graded-lexicographic segments from their tails, and the standard
orthonormal monomial basis of `ℓ²(ℕ^g)` for Section 5.4 of McCullough
and Tsikalas, *"The complete Pick property for pairs of kernels and Shimorin's factorization"*
(`arXiv:2405.16319v3`), proved under standard Lean axioms:

1. **One-dimensional orthogonal projection limits**:
   `tendsto_starProjection_sup_span_singleton_nhdsWithin` and
   `tendsto_starProjection_sup_span_singleton_nhdsWithin_Ioi`.
2. **Graded-lexicographic order and canonical enumeration**:
   `gradedLexLt`, `gradedLexRank`, `gradedLexEnum`, `gradedLexInitial`, and `gradedLexTailKernel`,
   together with co-invariance, one-step insertion identities, and difference closure.
3. **Weighted-exponent realization**:
   `expWeights` and `weighted_sum_lt_of_gradedLexLt`, realizing `gradedLexLt` via integer inner
   products up to any prescribed multi-index length.
4. **Standard orthonormal basis of `ℓ²(ℕ^g)`**:
   `stdBasisVec`, coordinate/inner-product formulas, orthonormality, and evaluation of normalized
   diagonal feature vectors at the origin.

## Main declarations

* `Papers.arxiv_2405_16319.tendsto_starProjection_sup_span_singleton_nhdsWithin`,
  `Papers.arxiv_2405_16319.tendsto_starProjection_sup_span_singleton_nhdsWithin_Ioi`.
* `Papers.arxiv_2405_16319.gradedLexLt`, `Papers.arxiv_2405_16319.gradedLexRank`,
  `Papers.arxiv_2405_16319.gradedLexEnum`, `Papers.arxiv_2405_16319.gradedLexInitial`,
  `Papers.arxiv_2405_16319.gradedLexTailKernel`.
* `Papers.arxiv_2405_16319.isCoinvariant_gradedLexInitial`,
  `Papers.arxiv_2405_16319.gradedLexShift_eq_insert_erase_zero`,
  `Papers.arxiv_2405_16319.sub_mem_gradedLexInitial`,
  `Papers.arxiv_2405_16319.exists_subset_gradedLexInitial`.
* `Papers.arxiv_2405_16319.expWeights`,
  `Papers.arxiv_2405_16319.weighted_sum_lt_of_gradedLexLt`.
* `Papers.arxiv_2405_16319.stdBasisVec`,
  `Papers.arxiv_2405_16319.orthonormal_stdBasisVec`,
  `Papers.arxiv_2405_16319.diagFeatureVec_zero_eq`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Lemma 5.14 (l:Pconverge:1): `tendsto_starProjection_sup_span_singleton_nhdsWithin`,
  `tendsto_starProjection_sup_span_singleton_nhdsWithin_Ioi`.
* Section 5.4 (lines 1855–1869, 1931): `gradedLexLt`, `gradedLexRank`, `gradedLexEnum`,
  `gradedLexInitial`, `gradedLexTailKernel`, `stdBasisVec`, `diagFeatureVec_zero_eq`.
* Eq. (5.101) (expdiffrev) (lines 1877–1886): `expWeights`, `weighted_sum_lt_of_gradedLexLt`
  (using base `B = multiLen c + 2` so the strict inequality holds uniformly even when
  `multiLen c ≤ 1`).
* Section 5.4 (lines 2001–2003): `isCoinvariant_gradedLexInitial`,
  `gradedLexShift_eq_insert_erase_zero`, `sub_mem_gradedLexInitial`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder Submodule

/-! ### 1. Operator-Norm Convergence of One-Dimensional Projection Extensions -/

section ProjectionContinuity

/-- If `M` is a subspace of a complex inner product space admitting an orthogonal projection and
`γ : ℝ → H` is continuous on `Set.Icc 0 δ` (`δ > 0`) with `γ 0 ∉ M`, then the orthogonal
projections `(M ⊔ Submodule.span ℂ {γ t}).starProjection` converge in operator norm to
`(M ⊔ Submodule.span ℂ {γ 0}).starProjection` as `t → 0` within `Set.Icc 0 δ`. -/
theorem tendsto_starProjection_sup_span_singleton_nhdsWithin {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Submodule ℂ H) [M.HasOrthogonalProjection] {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → H}
    (hγ : ContinuousOn γ (Set.Icc 0 δ)) (hγ0 : γ 0 ∉ M) :
    Tendsto (fun t ↦ (M ⊔ Submodule.span ℂ {γ t}).starProjection)
      (𝓝[Set.Icc 0 δ] 0) (𝓝 (M ⊔ Submodule.span ℂ {γ 0}).starProjection) :=
  Submodule.tendsto_starProjection_sup_span_singleton M hγ0
    (hγ.continuousWithinAt ⟨le_rfl, hδ.le⟩)

/-- Right-hand limit version of `tendsto_starProjection_sup_span_singleton_nhdsWithin`: under the
same hypotheses, `(M ⊔ Submodule.span ℂ {γ t}).starProjection` converges in operator norm to
`(M ⊔ Submodule.span ℂ {γ 0}).starProjection` along `𝓝[Set.Ioi 0] 0`. -/
theorem tendsto_starProjection_sup_span_singleton_nhdsWithin_Ioi {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Submodule ℂ H) [M.HasOrthogonalProjection] {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → H}
    (hγ : ContinuousOn γ (Set.Icc 0 δ)) (hγ0 : γ 0 ∉ M) :
    Tendsto (fun t ↦ (M ⊔ Submodule.span ℂ {γ t}).starProjection)
      (𝓝[Set.Ioi 0] 0) (𝓝 (M ⊔ Submodule.span ℂ {γ 0}).starProjection) := by
  refine (tendsto_starProjection_sup_span_singleton_nhdsWithin M hδ hγ hγ0).mono_left ?_
  rw [nhdsWithin_le_iff]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht0 htδ
  exact ⟨ht0.le, htδ.le⟩

/-- Congruence of `Submodule.starProjection` across propositional equality of subspaces. -/
theorem starProjection_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M N : Submodule ℂ H} [M.HasOrthogonalProjection] [N.HasOrthogonalProjection] (h : M = N) :
    M.starProjection = N.starProjection := by
  subst h; rfl

end ProjectionContinuity

/-! ### 2. Graded-Lexicographic Order and Canonical Enumeration of `Fin g → ℕ` -/

section GradedLex

/-- The strict graded-lexicographic order on `Fin g → ℕ`: `a ≺ b` if either
`multiLen a < multiLen b` or `multiLen a = multiLen b` and `a` precedes `b` lexicographically. -/
def gradedLexLt {g : ℕ} (a b : Fin g → ℕ) : Prop :=
  multiLen a < multiLen b ∨ (multiLen a = multiLen b ∧ Pi.Lex (· < ·) (· < ·) a b)

/-- Definitional unfolding of `gradedLexLt`. -/
theorem gradedLexLt_def {g : ℕ} (a b : Fin g → ℕ) :
    gradedLexLt a b =
      (multiLen a < multiLen b ∨ (multiLen a = multiLen b ∧ Pi.Lex (· < ·) (· < ·) a b)) := by rfl

/-- Logical equivalence unfolding `gradedLexLt`. -/
@[grind =]
theorem gradedLexLt_iff {g : ℕ} {a b : Fin g → ℕ} :
    gradedLexLt a b ↔
      multiLen a < multiLen b ∨ (multiLen a = multiLen b ∧ Pi.Lex (· < ·) (· < ·) a b) := Iff.rfl

/-- `gradedLexLt` is irreflexive. -/
theorem gradedLexLt_irrefl {g : ℕ} (a : Fin g → ℕ) : ¬ gradedLexLt a a := by
  rintro (hlt | ⟨_, i, _, hi⟩)
  · exact lt_irrefl _ hlt
  · exact lt_irrefl _ hi

/-- `gradedLexLt` is transitive. -/
theorem gradedLexLt_trans {g : ℕ} {a b c : Fin g → ℕ}
    (hab : gradedLexLt a b) (hbc : gradedLexLt b c) : gradedLexLt a c := by
  rcases hab with h1 | ⟨he1, hl1⟩ <;> rcases hbc with h2 | ⟨he2, hl2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2,
      (inferInstance : IsStrictOrder (Lex (Fin g → ℕ)) (· < ·)).trans (toLex a) (toLex b)
        (toLex c) hl1 hl2⟩

/-- `gradedLexLt` is asymmetric. -/
theorem gradedLexLt_asymm {g : ℕ} {a b : Fin g → ℕ} (h : gradedLexLt a b) : ¬ gradedLexLt b a :=
  fun hba ↦ gradedLexLt_irrefl a (gradedLexLt_trans h hba)

/-- `gradedLexLt` is trichotomous on `Fin g → ℕ`. -/
theorem gradedLexLt_trichotomous {g : ℕ} (a b : Fin g → ℕ) :
    gradedLexLt a b ∨ a = b ∨ gradedLexLt b a := by
  rcases lt_trichotomy (multiLen a) (multiLen b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy (toLex a) (toLex b) with hl | hl | hl
    · exact Or.inl (Or.inr ⟨heq, hl⟩)
    · exact Or.inr (Or.inl (ofLex_inj.mp (congrArg ofLex hl)))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hl⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Strict componentwise inequality implies `gradedLexLt`. -/
theorem gradedLexLt_of_lt {g : ℕ} {a b : Fin g → ℕ} (h : a < b) : gradedLexLt a b :=
  Or.inl (multiLen_lt_of_lt h)

/-- Componentwise inequality `a ≤ b` with `a ≠ b` implies `gradedLexLt a b`. -/
theorem gradedLexLt_of_le_of_ne {g : ℕ} {a b : Fin g → ℕ} (hle : a ≤ b) (hne : a ≠ b) :
    gradedLexLt a b :=
  gradedLexLt_of_lt (lt_of_le_of_ne hle hne)

/-- Every nonzero multi-index is strictly greater than `0` in the graded-lex order. -/
theorem gradedLexLt_zero_of_ne_zero {g : ℕ} {a : Fin g → ℕ} (ha : a ≠ 0) : gradedLexLt 0 a :=
  Or.inl (by rw [multiLen_zero]; exact Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp ha))

/-- Monotonicity of `multiLen` with respect to `gradedLexLt`. -/
theorem multiLen_le_of_gradedLexLt {g : ℕ} {a b : Fin g → ℕ} (h : gradedLexLt a b) :
    multiLen a ≤ multiLen b := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private def gradedLexPredFinset {g : ℕ} (b : Fin g → ℕ) : Finset (Fin g → ℕ) := by
  classical
  exact (multiBox fun _ : Fin g ↦ multiLen b).filter fun a ↦ gradedLexLt a b

private lemma mem_gradedLexPredFinset {g : ℕ} {a b : Fin g → ℕ} :
    a ∈ gradedLexPredFinset b ↔ gradedLexLt a b := by
  classical
  simp only [gradedLexPredFinset, Finset.mem_filter, mem_multiBox_iff, Pi.le_def,
    and_iff_right_iff_imp]
  intro hab j
  exact (apply_le_multiLen a j).trans (multiLen_le_of_gradedLexLt hab)

/-- The rank (number of strict graded-lex predecessors) of `b : Fin g → ℕ`. -/
def gradedLexRank {g : ℕ} (b : Fin g → ℕ) : ℕ := (gradedLexPredFinset b).card

/-- Strict monotonicity of `gradedLexRank` with respect to `gradedLexLt`. -/
theorem gradedLexRank_lt_iff {g : ℕ} {a b : Fin g → ℕ} :
    gradedLexRank a < gradedLexRank b ↔ gradedLexLt a b := by
  have hmono : ∀ {x y : Fin g → ℕ}, gradedLexLt x y → gradedLexRank x < gradedLexRank y := by
    intro x y hxy
    refine Finset.card_lt_card ⟨fun z hz ↦ mem_gradedLexPredFinset.mpr
      (gradedLexLt_trans (mem_gradedLexPredFinset.mp hz) hxy), ?_⟩
    intro hsub
    exact gradedLexLt_irrefl x (mem_gradedLexPredFinset.mp (hsub (mem_gradedLexPredFinset.mpr hxy)))
  refine ⟨fun hlt ↦ ?_, hmono⟩
  rcases gradedLexLt_trichotomous a b with hab | rfl | hba
  · exact hab
  · exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (hmono hba)).elim

/-- Injectivity of `gradedLexRank`. -/
theorem gradedLexRank_injective {g : ℕ} : Function.Injective (gradedLexRank (g := g)) := by
  intro a b hab
  rcases gradedLexLt_trichotomous a b with hlt | rfl | hgt
  · exact (ne_of_lt (gradedLexRank_lt_iff.mpr hlt) hab).elim
  · rfl
  · exact (ne_of_gt (gradedLexRank_lt_iff.mpr hgt) hab).elim

/-- The graded-lexicographic rank of `0` is `0`. -/
@[simp]
theorem gradedLexRank_zero {g : ℕ} : gradedLexRank (0 : Fin g → ℕ) = 0 := by
  simp only [gradedLexRank]
  have hemp : gradedLexPredFinset (0 : Fin g → ℕ) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hlt := mem_gradedLexPredFinset.mp ha
    by_cases ha0 : a = 0
    · subst ha0; exact gradedLexLt_irrefl 0 hlt
    · exact gradedLexLt_asymm (gradedLexLt_zero_of_ne_zero ha0) hlt
  rw [hemp, Finset.card_empty]

/-- For `g ≥ 1` (`[NeZero g]`), `gradedLexRank` is surjective onto `ℕ`. -/
theorem gradedLexRank_surjective {g : ℕ} [NeZero g] :
    Function.Surjective (gradedLexRank (g := g)) := by
  classical
  have hle_card (n : ℕ) : ∃ b : Fin g → ℕ, n ≤ gradedLexRank b := by
    let S : Finset (Fin g → ℕ) := (Finset.range (n + 1)).image fun k ↦ Pi.single (0 : Fin g) k
    have hcard : S.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
        have := congr_fun h 0; simpa using this), Finset.card_range]
    let b : Fin g → ℕ := Pi.single (0 : Fin g) (n + 1)
    refine ⟨b, ?_⟩
    have hsub : S ⊆ gradedLexPredFinset b := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
      rw [mem_gradedLexPredFinset]
      refine Or.inl ?_
      rw [multiLen_single, multiLen_single]
      exact Finset.mem_range.mp hk
    have hle := Finset.card_le_card hsub
    rw [hcard] at hle
    exact Nat.le_of_succ_le hle
  intro n
  obtain ⟨b₀, hb₀⟩ := hle_card n
  let T : Finset (Fin g → ℕ) :=
    (insert b₀ (gradedLexPredFinset b₀)).filter fun a ↦ n ≤ gradedLexRank a
  have hT_ne : T.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hb₀⟩⟩
  obtain ⟨m, hmT, hm_min⟩ := Finset.exists_min_image T gradedLexRank hT_ne
  obtain ⟨_, hnm⟩ := Finset.mem_filter.mp hmT
  refine ⟨m, le_antisymm ?_ hnm⟩
  by_contra hgt
  push Not at hgt
  have hlt_sub : ∀ a ∈ gradedLexPredFinset m, gradedLexRank a < n := by
    intro a ha
    have ham : gradedLexLt a m := mem_gradedLexPredFinset.mp ha
    have ha_in : a ∈ insert b₀ (gradedLexPredFinset b₀) := by
      rcases Finset.mem_insert.mp (Finset.mem_filter.mp hmT).1 with rfl | hmb₀
      · exact Finset.mem_insert_of_mem ha
      · exact Finset.mem_insert_of_mem
          (mem_gradedLexPredFinset.mpr (gradedLexLt_trans ham (mem_gradedLexPredFinset.mp hmb₀)))
    by_contra hge
    push Not at hge
    have hmin := hm_min a (Finset.mem_filter.mpr ⟨ha_in, hge⟩)
    exact (lt_irrefl _ ((gradedLexRank_lt_iff.mpr ham).trans_le hmin)).elim
  have hcard_le : (gradedLexPredFinset m).card ≤ n := by
    have hinj : Set.InjOn gradedLexRank (gradedLexPredFinset m : Set (Fin g → ℕ)) :=
      fun _ _ _ _ h ↦ gradedLexRank_injective h
    have hsub : (gradedLexPredFinset m).image gradedLexRank ⊆ Finset.range n := by
      intro r hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (hlt_sub a ha)
    calc (gradedLexPredFinset m).card
        = ((gradedLexPredFinset m).image gradedLexRank).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card hsub
      _ = n := Finset.card_range n
  exact not_lt_of_ge hcard_le hgt

/-- Canonical graded-lexicographic enumeration `ℕ ≃ (Fin g → ℕ)` for `g ≥ 1`. -/
def gradedLexEnum (g : ℕ) [NeZero g] : ℕ ≃ (Fin g → ℕ) :=
  (Equiv.ofBijective (gradedLexRank (g := g))
    ⟨gradedLexRank_injective, gradedLexRank_surjective⟩).symm

/-- The inverse of `gradedLexEnum g` is `gradedLexRank`. -/
@[simp]
theorem gradedLexEnum_symm_apply {g : ℕ} [NeZero g] (a : Fin g → ℕ) :
    (gradedLexEnum g).symm a = gradedLexRank a := by
  rw [gradedLexEnum, Equiv.symm_symm]
  rfl

/-- Order-isomorphism property of `gradedLexEnum`:
`i < j ↔ gradedLexLt (gradedLexEnum g i) (gradedLexEnum g j)`. -/
theorem gradedLexEnum_lt_iff {g : ℕ} [NeZero g] {i j : ℕ} :
    i < j ↔ gradedLexLt (gradedLexEnum g i) (gradedLexEnum g j) := by
  rw [← gradedLexRank_lt_iff, ← gradedLexEnum_symm_apply (g := g),
    ← gradedLexEnum_symm_apply (g := g), Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The `0`-th multi-index in the graded-lexicographic enumeration is `0`. -/
@[simp]
theorem gradedLexEnum_zero (g : ℕ) [NeZero g] : gradedLexEnum g 0 = 0 := by
  apply (gradedLexEnum g).symm.injective
  simp

/-- For `i > 0`, `gradedLexEnum g i ≠ 0`. -/
theorem gradedLexEnum_ne_zero {g : ℕ} [NeZero g] {i : ℕ} (hi : 0 < i) :
    gradedLexEnum g i ≠ 0 := by
  intro h
  have := congrArg (gradedLexEnum g).symm h
  rw [Equiv.symm_apply_apply, ← gradedLexEnum_zero g, Equiv.symm_apply_apply] at this
  omega

/-- Monotonicity of `multiLen` along `gradedLexEnum`. -/
theorem multiLen_gradedLexEnum_mono {g : ℕ} [NeZero g] {i j : ℕ} (hij : i ≤ j) :
    multiLen (gradedLexEnum g i) ≤ multiLen (gradedLexEnum g j) := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact multiLen_le_of_gradedLexLt (gradedLexEnum_lt_iff.mp hlt)

/-- The initial segment `F_n = {a^0, ..., a^n}` of the graded-lexicographic enumeration. -/
def gradedLexInitial (g : ℕ) [NeZero g] (n : ℕ) : Finset (Fin g → ℕ) :=
  (Finset.range (n + 1)).image (gradedLexEnum g)

/-- Definitional unfolding of `gradedLexInitial`. -/
theorem gradedLexInitial_def (g : ℕ) [NeZero g] (n : ℕ) :
    gradedLexInitial g n = (Finset.range (n + 1)).image (gradedLexEnum g) := by rfl

/-- Membership characterization for `gradedLexInitial`. -/
@[simp]
theorem mem_gradedLexInitial_iff {g : ℕ} [NeZero g] {n : ℕ} {a : Fin g → ℕ} :
    a ∈ gradedLexInitial g n ↔ (gradedLexEnum g).symm a ≤ n := by
  rw [gradedLexInitial, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  · intro hle
    exact ⟨(gradedLexEnum g).symm a, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
      (gradedLexEnum g).apply_symm_apply a⟩

/-- Order characterization of `gradedLexInitial g n`: `a ∈ gradedLexInitial g n` if and only if
`gradedLexLt a (gradedLexEnum g (n + 1))`. -/
theorem mem_gradedLexInitial_iff_gradedLexLt {g : ℕ} [NeZero g] {n : ℕ} {a : Fin g → ℕ} :
    a ∈ gradedLexInitial g n ↔ gradedLexLt a (gradedLexEnum g (n + 1)) := by
  rw [mem_gradedLexInitial_iff, ← Nat.lt_succ_iff, gradedLexEnum_lt_iff (g := g),
    (gradedLexEnum g).apply_symm_apply]

/-- The `0`-th graded-lexicographic initial segment is `{0}`. -/
@[simp]
theorem gradedLexInitial_zero (g : ℕ) [NeZero g] :
    gradedLexInitial g 0 = {0} := by
  rw [gradedLexInitial, Finset.range_one, Finset.image_singleton, gradedLexEnum_zero g]

/-- Step formula
`gradedLexInitial g (n + 1) = insert (gradedLexEnum g (n + 1)) (gradedLexInitial g n)`. -/
theorem gradedLexInitial_succ_eq_insert (g : ℕ) [NeZero g] (n : ℕ) :
    gradedLexInitial g (n + 1) = insert (gradedLexEnum g (n + 1)) (gradedLexInitial g n) := by
  rw [gradedLexInitial, Finset.range_add_one, Finset.image_insert, ← gradedLexInitial]

/-- `gradedLexEnum g (n + 1)` does not belong to `gradedLexInitial g n`. -/
theorem gradedLexEnum_succ_notMem_gradedLexInitial (g : ℕ) [NeZero g] (n : ℕ) :
    gradedLexEnum g (n + 1) ∉ gradedLexInitial g n := by
  rw [mem_gradedLexInitial_iff, Equiv.symm_apply_apply]
  omega

/-- Every finite subset `G : Finset (Fin g → ℕ)` is contained in `gradedLexInitial g N` for some
`N : ℕ`. -/
theorem exists_subset_gradedLexInitial {g : ℕ} [NeZero g] (G : Finset (Fin g → ℕ)) :
    ∃ N : ℕ, G ⊆ gradedLexInitial g N :=
  ⟨G.sup (gradedLexEnum g).symm, fun _ ha ↦ mem_gradedLexInitial_iff.mpr (Finset.le_sup ha)⟩

/-- Every initial graded-lexicographic segment `gradedLexInitial g n` is co-invariant. -/
theorem isCoinvariant_gradedLexInitial (g : ℕ) [NeZero g] (n : ℕ) :
    IsCoinvariant ((gradedLexInitial g n : Finset (Fin g → ℕ)) : Set (Fin g → ℕ)) := by
  rw [isCoinvariant_iff]
  refine ⟨⟨0, Finset.mem_coe.mpr (mem_gradedLexInitial_iff.mpr (by
    rw [gradedLexEnum_symm_apply, gradedLexRank_zero]; exact Nat.zero_le n))⟩,
    fun b hb a hab ↦ ?_⟩
  simp only [Finset.mem_coe, mem_gradedLexInitial_iff] at hb ⊢
  rcases hab.eq_or_lt with rfl | hlt
  · exact hb
  · have hlt' : (gradedLexEnum g).symm a < (gradedLexEnum g).symm b := by
      rw [gradedLexEnum_lt_iff (g := g), (gradedLexEnum g).apply_symm_apply,
        (gradedLexEnum g).apply_symm_apply]
      exact gradedLexLt_of_lt hlt
    exact hlt'.le.trans hb

/-- Identification of `(Finset.Icc 1 (n + 1)).image (gradedLexEnum g)` with
`(Finset.range (n + 1)).image (fun j ↦ gradedLexEnum g (j + 1))`. -/
theorem image_Icc_one_succ_gradedLexEnum (g : ℕ) [NeZero g] (n : ℕ) :
    (Finset.Icc 1 (n + 1)).image (gradedLexEnum g) =
      (Finset.range (n + 1)).image (fun j ↦ gradedLexEnum g (j + 1)) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨i, ⟨hi1, hin⟩, rfl⟩
    exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel hi1]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, ⟨by omega, by omega⟩, rfl⟩

/-- The shifted segment `{a^1, ..., a^{n+1}}` equals
`(insert (a^{n+1}) (gradedLexInitial g n)).erase 0`. -/
theorem gradedLexShift_eq_insert_erase_zero (g : ℕ) [NeZero g] (n : ℕ) :
    (Finset.range (n + 1)).image (fun j ↦ gradedLexEnum g (j + 1)) =
      (insert (gradedLexEnum g (n + 1)) (gradedLexInitial g n)).erase 0 := by
  ext a
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_erase, Finset.mem_insert,
    mem_gradedLexInitial_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨gradedLexEnum_ne_zero (Nat.succ_pos j), ?_⟩
    by_cases hjn : j = n
    · subst hjn; exact Or.inl rfl
    · right; rw [Equiv.symm_apply_apply]; omega
  · rintro ⟨ha0, rfl | hle⟩
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · have hkpos : 0 < (gradedLexEnum g).symm a := by
        by_contra h0
        have heq : (gradedLexEnum g).symm a = 0 := by omega
        exact ha0 (by rw [← (gradedLexEnum g).apply_symm_apply a, heq, gradedLexEnum_zero])
      refine ⟨(gradedLexEnum g).symm a - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hkpos, (gradedLexEnum g).apply_symm_apply]

/-- For `a, b ∈ {a^1, ..., a^{n+1}}` with `a ≤ b`, the difference `b - a` lies in
`gradedLexInitial g n`. -/
theorem sub_mem_gradedLexInitial {g : ℕ} [NeZero g] {n : ℕ} {a b : Fin g → ℕ}
    (ha : a ∈ (Finset.range (n + 1)).image (fun j ↦ gradedLexEnum g (j + 1)))
    (hb : b ∈ (Finset.range (n + 1)).image (fun j ↦ gradedLexEnum g (j + 1)))
    (hab : a ≤ b) : b - a ∈ gradedLexInitial g n := by
  rw [gradedLexShift_eq_insert_erase_zero] at ha hb
  obtain ⟨ha0, _⟩ := Finset.mem_erase.mp ha
  rcases Finset.mem_insert.mp (Finset.mem_erase.mp hb).2 with hb_eq | hbF
  · have hlt : b - a < b := lt_of_le_of_ne (fun j ↦ Nat.sub_le (b j) (a j)) fun heq ↦ by
      have hapos : 0 < multiLen a := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp ha0)
      have hlen := multiLen_sub hab
      rw [heq] at hlen
      have hmono := multiLen_mono hab
      omega
    have hlt_idx : (gradedLexEnum g).symm (b - a) < n + 1 := by
      rw [← Equiv.symm_apply_apply (gradedLexEnum g) (n + 1), gradedLexEnum_lt_iff (g := g),
        (gradedLexEnum g).apply_symm_apply, (gradedLexEnum g).apply_symm_apply, ← hb_eq]
      exact gradedLexLt_of_lt hlt
    exact mem_gradedLexInitial_iff.mpr (Nat.lt_succ_iff.mp hlt_idx)
  · exact (isCoinvariant_gradedLexInitial g n).sub_mem hbF a

/-- The graded-lexicographic tail kernel `L^n(z, w) = ∑_{a ∉ F_n} ℓc_a (z conj w)^a`. -/
def gradedLexTailKernel {g : ℕ} [NeZero g] (ℓc : (Fin g → ℕ) → ℝ) (n : ℕ)
    (z w : Fin g → ℂ) : ℂ :=
  Complex.diagSeriesKernel (fun a ↦ if a ∈ gradedLexInitial g n then 0 else ℓc a) z w

/-- Definitional unfolding of `gradedLexTailKernel`. -/
theorem gradedLexTailKernel_def {g : ℕ} [NeZero g] (ℓc : (Fin g → ℕ) → ℝ) (n : ℕ)
    (z w : Fin g → ℂ) :
    gradedLexTailKernel ℓc n z w =
      Complex.diagSeriesKernel (fun a ↦ if a ∈ gradedLexInitial g n then 0 else ℓc a) z w := by
  rfl

end GradedLex

/-! ### 3. Weighted-Exponent Realization of the Graded-Lexicographic Order -/

section ExpWeights

/-- Integer weight vector `r_j = (multiLen c + 2)^(g - 1 - j) + ((multiLen c + 2)^g + 1)`
realizing the graded-lexicographic order strictly up to `multiLen c`. -/
def expWeights (g : ℕ) (c : Fin g → ℕ) (j : Fin g) : ℕ :=
  (multiLen c + 2) ^ (g - 1 - j.1) + ((multiLen c + 2) ^ g + 1)

/-- Definitional unfolding of `expWeights`. -/
theorem expWeights_def (g : ℕ) (c : Fin g → ℕ) (j : Fin g) :
    expWeights g c j = (multiLen c + 2) ^ (g - 1 - j.1) + ((multiLen c + 2) ^ g + 1) := by rfl

/-- Every coordinate of `expWeights g c` is strictly positive. -/
theorem expWeights_pos (g : ℕ) (c : Fin g → ℕ) (j : Fin g) : 0 < expWeights g c j := by
  rw [expWeights_def]; positivity

/-- If `multiLen a ≤ multiLen c` and `gradedLexLt a b`, then `a` has strictly smaller
`expWeights g c`-weighted sum than `b`. -/
theorem weighted_sum_lt_of_gradedLexLt {g : ℕ} {c a b : Fin g → ℕ}
    (ha : multiLen a ≤ multiLen c) (hab : gradedLexLt a b) :
    ∑ j : Fin g, a j * expWeights g c j < ∑ j : Fin g, b j * expWeights g c j := by
  set B : ℕ := multiLen c + 2
  set N : ℕ := B ^ g + 1
  have hB2 : 2 ≤ B := by omega
  have hsplit (x : Fin g → ℕ) :
      ∑ j : Fin g, x j * expWeights g c j =
        (∑ j : Fin g, x j * B ^ (g - 1 - j.1)) + multiLen x * N := by
    simp only [expWeights_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [← multiLen_def x]
    dsimp only [B, N]; ring
  rw [hsplit a, hsplit b]
  rcases hab with hlt | ⟨heq, i, hpre, hi⟩
  · have hbound : ∑ j : Fin g, a j * B ^ (g - 1 - j.1) < N := by
      have h1 : ∑ j : Fin g, a j * B ^ (g - 1 - j.1) ≤ ∑ j : Fin g, a j * B ^ (g - 1) :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
      rw [← Finset.sum_mul, ← multiLen_def a] at h1
      have h2 : multiLen a * B ^ (g - 1) < B * B ^ (g - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
      have hgpos : 0 < g := by
        by_contra h0; push Not at h0
        have hg0 : g = 0 := Nat.le_zero.mp h0
        subst hg0; rw [multiLen_def, multiLen_def] at hlt; simp at hlt
      have hpow : B * B ^ (g - 1) = B ^ g := by
        rw [← pow_succ', Nat.sub_add_cancel hgpos]
      have h3 : ∑ j : Fin g, a j * B ^ (g - 1 - j.1) < B ^ g := by
        calc ∑ j : Fin g, a j * B ^ (g - 1 - j.1) ≤ multiLen a * B ^ (g - 1) := h1
          _ < B * B ^ (g - 1) := h2
          _ = B ^ g := hpow
      omega
    have hmul : (multiLen a + 1) * N ≤ multiLen b * N := Nat.mul_le_mul_right N hlt
    rw [add_mul, one_mul] at hmul
    omega
  · rw [heq]
    refine Nat.add_lt_add_right ?_ _
    let tailA : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ i < j), a j * B ^ (g - 1 - j.1)
    let tailB : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ i < j), b j * B ^ (g - 1 - j.1)
    have htail_lt : tailA < B ^ (g - 1 - i.1) := by
      have h1 : tailA ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ i < j),
          a j * B ^ (g - 1 - (i.1 + 1)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hij : i.1 + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hij _))
      rw [← Finset.sum_mul] at h1
      have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ i < j), a j ≤ multiLen a := by
        rw [multiLen_def]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      by_cases hi_last : g - 1 ≤ i.1
      · have hemp : Finset.univ.filter (fun j : Fin g ↦ i < j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          have := (Finset.mem_filter.mp hj).2
          have := j.2
          omega
        simp only [tailA, hemp, Finset.sum_empty]
        exact pow_pos (by omega) _
      · have hstep : B * B ^ (g - 1 - (i.1 + 1)) = B ^ (g - 1 - i.1) := by
          rw [← pow_succ', show g - 1 - (i.1 + 1) + 1 = g - 1 - i.1 by omega]
        calc tailA ≤ (∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ i < j), a j) *
                B ^ (g - 1 - (i.1 + 1)) := h1
          _ ≤ multiLen a * B ^ (g - 1 - (i.1 + 1)) := Nat.mul_le_mul_right _ hsum_le
          _ < B * B ^ (g - 1 - (i.1 + 1)) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
          _ = B ^ (g - 1 - i.1) := hstep
    have hpart (x : Fin g → ℕ) :
        ∑ j : Fin g, x j * B ^ (g - 1 - j.1) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ j < i), x j * B ^ (g - 1 - j.1)) +
          x i * B ^ (g - 1 - i.1) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ i < j), x j * B ^ (g - 1 - j.1) := by
      have hdisj1 : Disjoint (Finset.univ.filter (fun j : Fin g ↦ j < i)) ({i} : Finset (Fin g)) :=
        Finset.disjoint_singleton_right.mpr (by simp)
      have hdisj2 : Disjoint (Finset.univ.filter (fun j : Fin g ↦ j < i) ∪ {i})
          (Finset.univ.filter (fun j : Fin g ↦ i < j)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ,
          true_and] at hj1 hj2
        rcases hj1 with h | rfl
        · exact lt_asymm h hj2
        · exact lt_irrefl _ hj2
      have huniv : Finset.univ =
          (Finset.univ.filter (fun j : Fin g ↦ j < i) ∪ {i}) ∪
            Finset.univ.filter (fun j : Fin g ↦ i < j) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]
        rcases lt_trichotomy j i with h | rfl | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h
      conv_lhs => rw [huniv]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
    rw [hpart a, hpart b]
    have hpre_eq :
        ∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ j < i), a j * B ^ (g - 1 - j.1) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin g ↦ j < i), b j * B ^ (g - 1 - j.1) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_filter.mp hj).2]
    rw [hpre_eq]
    have hmul : (a i + 1) * B ^ (g - 1 - i.1) ≤ b i * B ^ (g - 1 - i.1) :=
      Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at hmul
    change _ + a i * B ^ (g - 1 - i.1) + tailA < _ + b i * B ^ (g - 1 - i.1) + tailB
    omega

end ExpWeights

/-! ### 4. Standard Orthonormal Basis of `ℓ²(ℕ^g)` -/

section StdBasis

variable {g : ℕ}

/-- The `a`-th standard orthonormal basis vector of `ℓ²(ℕ^g)`. -/
def stdBasisVec (a : Fin g → ℕ) : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 :=
  lp.single 2 a (1 : ℂ)

/-- Definitional unfolding of `stdBasisVec`. -/
theorem stdBasisVec_def (a : Fin g → ℕ) :
    stdBasisVec a = lp.single 2 a (1 : ℂ) := by rfl

/-- Coordinate evaluation of `stdBasisVec`. -/
@[simp]
theorem stdBasisVec_apply (a b : Fin g → ℕ) :
    stdBasisVec a b = if b = a then 1 else 0 := by
  classical
  simp [stdBasisVec, lp.single_apply, Pi.single_apply]

/-- Inner product of `stdBasisVec a` with any `f ∈ ℓ²(ℕ^g)` extracts the `a`-th coordinate. -/
theorem inner_stdBasisVec_left (a : Fin g → ℕ) (f : lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :
    ⟪stdBasisVec a, f⟫_ℂ = f a := by
  classical
  simpa [stdBasisVec] using lp.inner_single_left (𝕜 := ℂ) a (1 : ℂ) f

/-- Inner product of any `f ∈ ℓ²(ℕ^g)` with `stdBasisVec a` extracts `conj (f a)`. -/
theorem inner_stdBasisVec_right (a : Fin g → ℕ) (f : lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :
    ⟪f, stdBasisVec a⟫_ℂ = starRingEnd ℂ (f a) := by
  classical
  simpa [stdBasisVec] using lp.inner_single_right (𝕜 := ℂ) a (1 : ℂ) f

/-- `stdBasisVec` is orthonormal in `ℓ²(ℕ^g)`. -/
theorem orthonormal_stdBasisVec : Orthonormal ℂ (stdBasisVec (g := g)) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [inner_stdBasisVec_left, stdBasisVec_apply, eq_comm]

/-- Every `stdBasisVec a` has unit norm in `ℓ²(ℕ^g)`. -/
@[simp]
theorem norm_stdBasisVec (a : Fin g → ℕ) : ‖stdBasisVec a‖ = 1 :=
  orthonormal_stdBasisVec.1 a

/-- For a normalized nonnegative sequence `ℓc` (`ℓc 0 = 1`), the feature vector at `0` equals
`stdBasisVec 0`. -/
theorem diagFeatureVec_zero_eq {ℓc : (Fin g → ℕ) → ℝ} (hℓ : ∀ a, 0 ≤ ℓc a) (hℓ0 : ℓc 0 = 1)
    (h0D : (0 : Fin g → ℂ) ∈ Complex.diagConvDomain ℓc) :
    diagFeatureVec ℓc hℓ 0 h0D = stdBasisVec 0 := by
  ext a
  rw [diagFeatureVec_apply, stdBasisVec_apply]
  by_cases ha : a = 0
  · subst ha; simp [hℓ0]
  · simp only [ha, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero]

/-- The finite-dimensional subspace of `ℓ²(ℕ^g)` spanned by `{stdBasisVec a : a ∈ A}`. -/
def monomialSpanSubspace (A : Finset (Fin g → ℕ)) : Submodule ℂ (lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ (stdBasisVec '' (A : Set (Fin g → ℕ)))

/-- Definitional unfolding of `monomialSpanSubspace`. -/
theorem monomialSpanSubspace_def (A : Finset (Fin g → ℕ)) :
    monomialSpanSubspace A = Submodule.span ℂ (stdBasisVec '' (A : Set (Fin g → ℕ))) := by rfl

/-- `monomialSpanSubspace A` is finite-dimensional. -/
instance instFiniteDimensionalMonomialSpanSubspace (A : Finset (Fin g → ℕ)) :
    FiniteDimensional ℂ (monomialSpanSubspace A) :=
  FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet A).image _)

/-- `monomialSpanSubspace A` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionMonomialSpanSubspace (A : Finset (Fin g → ℕ)) :
    (monomialSpanSubspace A).HasOrthogonalProjection := by
  have : CompleteSpace (monomialSpanSubspace A) :=
    FiniteDimensional.completeSpace ℂ (monomialSpanSubspace A)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (monomialSpanSubspace A)

/-- Membership of `stdBasisVec a` in `monomialSpanSubspace A` when `a ∈ A`. -/
theorem mem_monomialSpanSubspace_of_mem {A : Finset (Fin g → ℕ)} {a : Fin g → ℕ} (ha : a ∈ A) :
    stdBasisVec a ∈ monomialSpanSubspace A :=
  Submodule.subset_span ⟨a, ha, rfl⟩

/-- Explicit sum formula for the orthogonal projection onto `monomialSpanSubspace A`. -/
theorem starProjection_monomialSpanSubspace_eq_sum (A : Finset (Fin g → ℕ))
    (f : lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :
    (monomialSpanSubspace A).starProjection f = ∑ a ∈ A, f a • stdBasisVec a := by
  let q : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 := ∑ a ∈ A, f a • stdBasisVec a
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (K := monomialSpanSubspace A) ?_ ?_
  · exact Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ (mem_monomialSpanSubspace_of_mem ha)
  · rw [monomialSpanSubspace_def, Submodule.mem_orthogonal']
    intro y hy
    refine Submodule.span_induction (p := fun y _ ↦ ⟪f - q, y⟫_ℂ = 0) ?_ (by simp)
      (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [inner_add_right, hx₁, hx₂, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hy
    rintro _ ⟨a, ha, rfl⟩
    rw [inner_sub_left, inner_stdBasisVec_right, inner_stdBasisVec_right]
    have hqa : q a = f a := by
      simp only [q, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        stdBasisVec_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro hna; exact (hna ha).elim
    rw [hqa, sub_self]

/-- Coordinate evaluation of `(monomialSpanSubspace A).starProjection`. -/
@[simp]
theorem starProjection_monomialSpanSubspace_apply (A : Finset (Fin g → ℕ))
    (f : lp (fun _ : Fin g → ℕ ↦ ℂ) 2) (a : Fin g → ℕ) :
    (monomialSpanSubspace A).starProjection f a = if a ∈ A then f a else 0 := by
  rw [starProjection_monomialSpanSubspace_eq_sum]
  simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    stdBasisVec_apply]
  by_cases ha : a ∈ A
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro hna; exact (hna ha).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
    exact Finset.sum_eq_zero fun b hb ↦ by
      have hne : a ≠ b := fun h ↦ ha (h ▸ hb)
      simp [hne]

end StdBasis

end Papers.arxiv_2405_16319
