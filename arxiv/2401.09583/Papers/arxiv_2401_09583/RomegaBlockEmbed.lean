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

public import Papers.arxiv_2401_09583.DiagonalVariance
public import Papers.arxiv_2401_09583.RomegaSpace

/-!
# Block Embeddings and Level-Wise Distributional Equivalence in `R_ω^{p,0}`

This module provides reusable block-level distributional equivalence and isometric linear
extension machinery for `R_ω^{p,0}` (`1 < p < ∞`), shared by both the diagonal and scalar
reduction proofs of `arXiv:2401.09583`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti.unitInterval
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2401_09583.BRS

/-- Conjugacy and `ENNReal` exponent properties for `p > 1` and `q = p / (p - 1)`. -/
lemma conjExponent_dr {p : ℝ} (hp : 1 < p) :
    0 < p ∧ p.HolderConjugate (p / (p - 1)) ∧ 1 ≤ ENNReal.ofReal (p / (p - 1)) ∧
    (ENNReal.ofReal p).toReal = p ∧ (ENNReal.ofReal (p / (p - 1))).toReal = p / (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  refine ⟨hp0, Real.HolderConjugate.conjExponent hp, ?_,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal hq0.le⟩
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by linarith)).2 (by linarith))

private lemma dyadicIdx_pos_level_of_ne_root {I : DyadicIdx} (hI : I ≠ DyadicIdx.root) :
    0 < I.level := by
  by_contra h; push Not at h; have hl : I.level = 0 := Nat.eq_zero_of_le_zero h
  exact hI (DyadicIdx.ext hl
    (by have := I.pos_lt; rw [hl, pow_zero] at this; rw [DyadicIdx.root_pos]; omega))

private lemma dyadicIdx_eq_left_or_right {I : DyadicIdx} (hI : I ≠ DyadicIdx.root) :
    (I.pos % 2 = 0 ∧ I = (I.parent hI).left) ∨ (I.pos % 2 = 1 ∧ I = (I.parent hI).right) := by
  have := dyadicIdx_pos_level_of_ne_root hI; by_cases hpar : I.pos % 2 = 0
  · exact Or.inl ⟨hpar, DyadicIdx.ext
      (by rw [DyadicIdx.left_level, DyadicIdx.parent_level]; omega)
      (by rw [DyadicIdx.left_pos, DyadicIdx.parent_pos]; omega)⟩
  · exact Or.inr ⟨by omega, DyadicIdx.ext
      (by rw [DyadicIdx.right_level, DyadicIdx.parent_level]; omega)
      (by rw [DyadicIdx.right_pos, DyadicIdx.parent_pos]; omega)⟩

private lemma sum_measure_child_eq {k₀ : ℕ} {B B' : Finset DyadicIdx} {J I : DyadicIdx}
    (hB : B ⊆ dyadicLevel (k₀ + J.level)) (hB' : B' ⊆ dyadicLevel (k₀ + I.level))
    (hcard : B'.card = B.card) (hlev : I.level = J.level + 1)
    (hmeas : ∑ K ∈ B, K.measure = J.measure) : ∑ K ∈ B', K.measure = I.measure := by
  rw [sum_measure_eq_card_mul hB', hcard, DyadicIdx.measure_def, hlev,
    show k₀ + (J.level + 1) = (k₀ + J.level) + 1 by ring]
  rw [sum_measure_eq_card_mul hB] at hmeas
  have hpow : ∀ m : ℕ, (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (-1 : ℤ) := fun m ↦ by
    push_cast; rw [neg_add, zpow_add₀ (by positivity)]
  rw [hpow (k₀ + J.level), hpow J.level, ← mul_assoc, hmeas, DyadicIdx.measure_def]

/-! ### Level-wise distributional equivalence and embedding `j` -/

private lemma biUnion_dyadicLevel_toSet (k : ℕ) : (⋃ K ∈ dyadicLevel k, K.toSet) = Set.univ := by
  ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨⟨k, cellIdx (2 ^ k) t, cellIdx_lt (Nat.two_pow_pos k) t⟩,
    mem_dyadicLevel.2 rfl, DyadicIdx.mem_toSet_iff_cellIdx.2 rfl⟩

private lemma biUnion_subLevel_half_toSet {m : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (θ : SignCube B) (s : Bool) :
    (⋃ K ∈ (if s then subLevelPos B (m + 1) θ else subLevelNeg B (m + 1) θ), K.toSet) =
      if s then gammaPos B θ else gammaNeg B θ := by
  ext t; have hmem : ∀ K, K ∈ (if s then subLevelPos B (m + 1) θ else subLevelNeg B (m + 1) θ) ↔
      K ∈ dyadicLevel (m + 1) ∧ K.toSet ⊆ (if s then gammaPos B θ else gammaNeg B θ) := fun K ↦ by
    cases s <;> simp [mem_subLevelPos, mem_subLevelNeg]
  simp only [Set.mem_iUnion, hmem]; refine ⟨fun ⟨K, ⟨_, hsub⟩, htK⟩ ↦ hsub htK, fun ht ↦ ?_⟩
  have hval_t : randHaarBlock B θ t = radSign s := by
    cases s
    · exact mem_gammaNeg.1 ht
    · exact mem_gammaPos.1 ht
  obtain ⟨K, hKB, htK⟩ : ∃ K ∈ B, t ∈ K.toSet := by
    by_contra hnone; push Not at hnone; rw [randHaarBlock_eq_zero_of_notMem θ hnone] at hval_t
    cases s <;> [rw [radSign_false] at hval_t; rw [radSign_true] at hval_t] <;> linarith
  have hKm := mem_dyadicLevel.1 (hB hKB)
  have hval := randHaarBlock_eq_of_mem hB θ (K := ⟨K, hKB⟩) htK; rw [hval_t] at hval
  rcases K.toSet_eq_union.subset htK with htL | htR
  · rw [K.haarFun_eq_one_of_mem_left htL, mul_one] at hval
    refine ⟨K.left, ⟨mem_dyadicLevel.2 (by rw [DyadicIdx.left_level, hKm]), fun u hu ↦ ?_⟩, htL⟩
    have hvu := randHaarBlock_eq_of_mem hB θ (K := ⟨K, hKB⟩) (K.toSet_left_subset hu)
    rw [K.haarFun_eq_one_of_mem_left hu, mul_one, ← hval] at hvu
    cases s
    · exact mem_gammaNeg.2 hvu
    · exact mem_gammaPos.2 hvu
  · rw [K.haarFun_eq_neg_one_of_mem_right htR] at hval
    refine ⟨K.right, ⟨mem_dyadicLevel.2 (by rw [DyadicIdx.right_level, hKm]), fun u hu ↦ ?_⟩, htR⟩
    have hvu := randHaarBlock_eq_of_mem hB θ (K := ⟨K, hKB⟩) (K.toSet_right_subset hu)
    rw [K.haarFun_eq_neg_one_of_mem_right hu, ← hval] at hvu
    cases s
    · exact mem_gammaNeg.2 hvu
    · exact mem_gammaPos.2 hvu

private lemma gammaPos_union_gammaNeg {m : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m)
    (θ : SignCube B) : gammaPos B θ ∪ gammaNeg B θ = ⋃ K ∈ B, K.toSet := by
  ext t; simp only [Set.mem_union, Set.mem_iUnion]
  refine ⟨fun h ↦ by
    by_contra hnone; push Not at hnone; have := randHaarBlock_eq_zero_of_notMem θ hnone
    rcases h with h1 | h1
    · rw [mem_gammaPos] at h1; linarith
    · rw [mem_gammaNeg] at h1; linarith, fun ⟨K, hKB, htK⟩ ↦ ?_⟩
  have hval := randHaarBlock_eq_of_mem hB θ (K := ⟨K, hKB⟩) htK
  rcases K.toSet_eq_union.subset htK with htL | htR
  · rw [K.haarFun_eq_one_of_mem_left htL, mul_one] at hval
    cases hθ : θ ⟨K, hKB⟩
    · right; simpa [hθ, radSign_false, mem_gammaNeg] using hval
    · left; simpa [hθ, radSign_true, mem_gammaPos] using hval
  · rw [K.haarFun_eq_neg_one_of_mem_right htR] at hval
    cases hθ : θ ⟨K, hKB⟩
    · left; simpa [hθ, radSign_false, mem_gammaPos] using hval
    · right; simpa [hθ, radSign_true, mem_gammaNeg] using hval

private lemma measurable_randHaarBlock (B : Finset DyadicIdx) (θ : SignCube B) :
    Measurable (randHaarBlock B θ) :=
  Finset.measurable_sum _ fun K _ ↦ measurable_const.mul (measurable_haarFun K.1.toBreadthFirst)

/-- Tree specification of random Haar blocks up to level `n - 1` rooted at level `k₀`. -/
structure BlockLevelSpec (n k₀ : ℕ) where
  hn : 1 ≤ n
  /-- Family of level-`(k₀ + I.level)` dyadic intervals supporting the block `b_I`. -/
  B : ∀ I, I ∈ dyadicUpTo (n - 1) → Finset DyadicIdx
  /-- Rademacher sign choice on `B I hI`. -/
  θ : ∀ I (hI : I ∈ dyadicUpTo (n - 1)), SignCube (B I hI)
  hB_sub : ∀ I hI, B I hI ⊆ dyadicLevel (k₀ + I.level)
  hB_meas : ∀ I hI, ∑ K ∈ B I hI, K.measure = I.measure
  hB_root : B DyadicIdx.root (mem_dyadicUpTo.2 (Nat.zero_le _)) = dyadicLevel k₀
  hB_left : ∀ J hJ (hJL : J.left ∈ dyadicUpTo (n - 1)),
    B J.left hJL = subLevelPos (B J hJ) (k₀ + J.level + 1) (θ J hJ)
  hB_right : ∀ J hJ (hJR : J.right ∈ dyadicUpTo (n - 1)),
    B J.right hJR = subLevelNeg (B J hJ) (k₀ + J.level + 1) (θ J hJ)

private def atomSet {n k₀ : ℕ} (S : BlockLevelSpec n k₀) (L : DyadicIdx) : Set unitInterval :=
  if hL : L ∈ dyadicUpTo (n - 1) then ⋃ K ∈ S.B L hL, K.toSet
  else if hLn : L ∈ dyadicUpTo n then
    have hLne : L ≠ DyadicIdx.root := fun h ↦ hL (h ▸ mem_dyadicUpTo.2 (Nat.zero_le _))
    have hJ : L.parent hLne ∈ dyadicUpTo (n - 1) :=
      mem_dyadicUpTo.2 (by have := mem_dyadicUpTo.1 hLn; rw [DyadicIdx.parent_level]; omega)
    if L.pos % 2 = 0 then gammaPos (S.B (L.parent hLne) hJ) (S.θ (L.parent hLne) hJ)
    else gammaNeg (S.B (L.parent hLne) hJ) (S.θ (L.parent hLne) hJ)
  else ∅

private lemma measurableSet_atomSet {n k₀ : ℕ} (S : BlockLevelSpec n k₀) (L : DyadicIdx) :
    MeasurableSet (atomSet S L) := by
  rw [atomSet]; split_ifs
  · exact Finset.measurableSet_biUnion _ fun K _ ↦ K.measurableSet_toSet
  · exact (measurable_randHaarBlock _ _) (measurableSet_singleton 1)
  · exact (measurable_randHaarBlock _ _) (measurableSet_singleton (-1))
  · exact MeasurableSet.empty

private lemma atomSet_left {n k₀ : ℕ} (S : BlockLevelSpec n k₀)
    {J : DyadicIdx} (hJ : J ∈ dyadicUpTo (n - 1)) :
    atomSet S J.left = gammaPos (S.B J hJ) (S.θ J hJ) := by
  have hn1 := S.hn; have hJlev := mem_dyadicUpTo.1 hJ
  have hLmem : J.left ∈ dyadicUpTo n := mem_dyadicUpTo.2 (by rw [DyadicIdx.left_level]; omega)
  by_cases hL1 : J.left ∈ dyadicUpTo (n - 1)
  · rw [atomSet, dite_eq_left hL1, S.hB_left J hJ hL1]
    simpa only [↓reduceIte] using biUnion_subLevel_half_toSet (S.hB_sub J hJ) (S.θ J hJ) true
  · rw [atomSet, dite_eq_right hL1, dite_eq_left hLmem, ite_eq_left (by simp [DyadicIdx.left_pos])]
    have hsub : ∀ {I : DyadicIdx} (hI : I ∈ dyadicUpTo (n - 1)), I = J →
        gammaPos (S.B I hI) (S.θ I hI) = gammaPos (S.B J hJ) (S.θ J hJ) := fun _ h ↦ by
      subst h; rfl
    exact hsub _ (DyadicIdx.parent_left J)

private lemma atomSet_right {n k₀ : ℕ} (S : BlockLevelSpec n k₀)
    {J : DyadicIdx} (hJ : J ∈ dyadicUpTo (n - 1)) :
    atomSet S J.right = gammaNeg (S.B J hJ) (S.θ J hJ) := by
  have hn1 := S.hn; have hJlev := mem_dyadicUpTo.1 hJ
  have hRmem : J.right ∈ dyadicUpTo n := mem_dyadicUpTo.2 (by rw [DyadicIdx.right_level]; omega)
  by_cases hR1 : J.right ∈ dyadicUpTo (n - 1)
  · rw [atomSet, dite_eq_left hR1, S.hB_right J hJ hR1]
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      biUnion_subLevel_half_toSet (S.hB_sub J hJ) (S.θ J hJ) false
  · rw [atomSet, dite_eq_right hR1, dite_eq_left hRmem,
      ite_eq_right (by simp [DyadicIdx.right_pos])]
    have hsub : ∀ {I : DyadicIdx} (hI : I ∈ dyadicUpTo (n - 1)), I = J →
        gammaNeg (S.B I hI) (S.θ I hI) = gammaNeg (S.B J hJ) (S.θ J hJ) := fun _ h ↦ by
      subst h; rfl
    exact hsub _ (DyadicIdx.parent_right J)

private lemma atomSet_left_union_right {n k₀ : ℕ} (S : BlockLevelSpec n k₀)
    {J : DyadicIdx} (hJ : J ∈ dyadicUpTo (n - 1)) :
    atomSet S J.left ∪ atomSet S J.right = atomSet S J := by
  rw [atomSet_left S hJ, atomSet_right S hJ, gammaPos_union_gammaNeg (S.hB_sub J hJ),
    atomSet, dite_eq_left hJ]

private lemma atomSet_parent_subset {n k₀ : ℕ} (S : BlockLevelSpec n k₀)
    {K : DyadicIdx} (hKn : K ∈ dyadicUpTo n) (hKne : K ≠ DyadicIdx.root) :
    atomSet S K ⊆ atomSet S (K.parent hKne) := by
  have hJ : K.parent hKne ∈ dyadicUpTo (n - 1) :=
    mem_dyadicUpTo.2 (by have := mem_dyadicUpTo.1 hKn; rw [DyadicIdx.parent_level]; omega)
  rcases dyadicIdx_eq_left_or_right hKne with ⟨_, h⟩ | ⟨_, h⟩
  · rw [congrArg (atomSet S) h, ← atomSet_left_union_right S hJ]; exact Set.subset_union_left
  · rw [congrArg (atomSet S) h, ← atomSet_left_union_right S hJ]; exact Set.subset_union_right

private lemma volume_biUnion_of_level {m : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m) :
    volume (⋃ K ∈ B, K.toSet) = ENNReal.ofReal (∑ K ∈ B, K.measure) := by
  rw [measure_biUnion_finset (fun K₁ h₁ K₂ h₂ hne ↦ DyadicIdx.disjoint_toSet_of_level_eq
    ((mem_dyadicLevel.1 (hB h₁)).trans (mem_dyadicLevel.1 (hB h₂)).symm) hne)
    fun K _ ↦ K.measurableSet_toSet]
  simp_rw [DyadicIdx.volume_toSet]
  exact (ENNReal.ofReal_sum_of_nonneg fun K _ ↦ K.measure_pos.le).symm

private lemma volume_atomSet {n k₀ : ℕ} (S : BlockLevelSpec n k₀)
    {L : DyadicIdx} (hL : L ∈ dyadicUpTo n) :
    volume (atomSet S L) = ENNReal.ofReal L.measure := by
  by_cases hL1 : L ∈ dyadicUpTo (n - 1)
  · rw [atomSet, dite_eq_left hL1, volume_biUnion_of_level (S.hB_sub L hL1), S.hB_meas L hL1]
  · have hLne : L ≠ DyadicIdx.root := fun h ↦ hL1 (h ▸ mem_dyadicUpTo.2 (Nat.zero_le _))
    let J := L.parent hLne
    have hJ : J ∈ dyadicUpTo (n - 1) := mem_dyadicUpTo.2 (by
      have := mem_dyadicUpTo.1 hL; dsimp only [J]; rw [DyadicIdx.parent_level]; omega)
    have hlevL : L.level = J.level + 1 := by
      have := dyadicIdx_pos_level_of_ne_root hLne
      dsimp only [J]; rw [DyadicIdx.parent_level]; omega
    have hhalf : ∀ s : Bool, ∀ B', B' ⊆ dyadicLevel (k₀ + L.level) → B'.card = (S.B J hJ).card →
        (if s then gammaPos (S.B J hJ) (S.θ J hJ) else gammaNeg (S.B J hJ) (S.θ J hJ)) =
          ⋃ K ∈ B', K.toSet →
        volume (if s then gammaPos (S.B J hJ) (S.θ J hJ) else gammaNeg (S.B J hJ) (S.θ J hJ)) =
          ENNReal.ofReal L.measure := fun s B' hB' hcard heq ↦ by
      rw [heq, volume_biUnion_of_level hB',
        sum_measure_child_eq (S.hB_sub J hJ) hB' hcard hlevL (S.hB_meas J hJ)]
    rcases dyadicIdx_eq_left_or_right hLne with ⟨_, hJL⟩ | ⟨_, hJR⟩
    · rw [congrArg (atomSet S) hJL, atomSet_left S hJ]
      refine hhalf true (subLevelPos (S.B J hJ) (k₀ + L.level) (S.θ J hJ))
        (fun _ hK ↦ (mem_subLevelPos.1 hK).1)
        (by rw [card_subLevelPos (S.hB_sub J hJ) (by omega) (S.θ J hJ),
          show k₀ + L.level - (k₀ + J.level) - 1 = 0 by omega, pow_zero, mul_one])
        (by simpa [hlevL, ← add_assoc] using
          (biUnion_subLevel_half_toSet (S.hB_sub J hJ) (S.θ J hJ) true).symm)
    · rw [congrArg (atomSet S) hJR, atomSet_right S hJ]
      refine hhalf false (subLevelNeg (S.B J hJ) (k₀ + L.level) (S.θ J hJ))
        (fun _ hK ↦ (mem_subLevelNeg.1 hK).1)
        (by rw [card_subLevelNeg (S.hB_sub J hJ) (by omega) (S.θ J hJ),
          show k₀ + L.level - (k₀ + J.level) - 1 = 0 by omega, pow_zero, mul_one])
        (by simpa [hlevL, ← add_assoc] using
          (biUnion_subLevel_half_toSet (S.hB_sub J hJ) (S.θ J hJ) false).symm)

private lemma pairwiseDisjoint_atomSet_level {n k₀ : ℕ} (S : BlockLevelSpec n k₀) :
    ∀ {m : ℕ}, m ≤ n → (dyadicLevel m : Set DyadicIdx).PairwiseDisjoint (atomSet S) := by
  intro m hm; induction m with
  | zero =>
    intro K₁ h₁ K₂ h₂ hne
    have h0 : ∀ K ∈ (dyadicLevel 0 : Set DyadicIdx), K = DyadicIdx.root := fun K hK ↦
      have hl := mem_dyadicLevel.1 (Finset.mem_coe.1 hK)
      DyadicIdx.ext hl (by have := K.pos_lt; rw [hl, pow_zero] at this; rw [DyadicIdx.root_pos]
                           omega)
    exact absurd ((h0 K₁ h₁).trans (h0 K₂ h₂).symm) hne
  | succ m ih =>
    intro K₁ h₁ K₂ h₂ hne
    have hl₁ := mem_dyadicLevel.1 (Finset.mem_coe.1 h₁)
    have hl₂ := mem_dyadicLevel.1 (Finset.mem_coe.1 h₂)
    have hne₁ : K₁ ≠ DyadicIdx.root := fun h ↦ by simp [h] at hl₁
    have hne₂ : K₂ ≠ DyadicIdx.root := fun h ↦ by simp [h] at hl₂
    by_cases hJ : K₁.parent hne₁ = K₂.parent hne₂
    · have hdisj : Disjoint (atomSet S (K₂.parent hne₂).left)
          (atomSet S (K₂.parent hne₂).right) := by
        rw [atomSet_left S (mem_dyadicUpTo.2 (by rw [DyadicIdx.parent_level]; omega)),
          atomSet_right S (mem_dyadicUpTo.2 (by rw [DyadicIdx.parent_level]; omega))]
        exact Set.disjoint_left.2 fun _ h1 h2 ↦ by
          rw [mem_gammaPos] at h1; rw [mem_gammaNeg] at h2; linarith
      dsimp only [Function.onFun]
      rcases dyadicIdx_eq_left_or_right hne₁ with ⟨_, hL₁⟩ | ⟨_, hR₁⟩ <;>
        rcases dyadicIdx_eq_left_or_right hne₂ with ⟨_, hL₂⟩ | ⟨_, hR₂⟩
      · exact absurd (hL₁.trans (by rw [hJ, ← hL₂])) hne
      · rw [congrArg (atomSet S) hL₁, congrArg (atomSet S) hR₂, hJ]; exact hdisj
      · rw [congrArg (atomSet S) hR₁, congrArg (atomSet S) hL₂, hJ]; exact hdisj.symm
      · exact absurd (hR₁.trans (by rw [hJ, ← hR₂])) hne
    · exact (ih (by omega)
        (mem_dyadicLevel.2 (by rw [DyadicIdx.parent_level]; omega))
        (mem_dyadicLevel.2 (by rw [DyadicIdx.parent_level]; omega)) hJ).mono
        (atomSet_parent_subset S (mem_dyadicUpTo.2 (by omega)) hne₁)
        (atomSet_parent_subset S (mem_dyadicUpTo.2 (by omega)) hne₂)

private lemma biUnion_atomSet_level {n k₀ : ℕ} (S : BlockLevelSpec n k₀) :
    ∀ {m : ℕ}, m ≤ n → (⋃ L ∈ dyadicLevel m, atomSet S L) = Set.univ := by
  intro m hm; induction m with
  | zero =>
    refine Set.eq_univ_iff_forall.2 fun t ↦ Set.mem_biUnion (mem_dyadicLevel.2 DyadicIdx.root_level)
      ?_
    rw [atomSet, dite_eq_left (mem_dyadicUpTo.2 (Nat.zero_le _)), S.hB_root,
      biUnion_dyadicLevel_toSet]; trivial
  | succ m ih =>
    refine Set.eq_univ_iff_forall.2 fun t ↦ ?_
    obtain ⟨J, hJm, htJ⟩ := Set.mem_iUnion₂.1 (show t ∈ ⋃ J ∈ dyadicLevel m, atomSet S J by
      rw [ih (by omega)]; trivial)
    rw [← atomSet_left_union_right S (mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 hJm]; omega))]
      at htJ
    exact htJ.elim
      (Set.mem_biUnion (mem_dyadicLevel.2 (by rw [DyadicIdx.left_level, mem_dyadicLevel.1 hJm])))
      (Set.mem_biUnion (mem_dyadicLevel.2 (by rw [DyadicIdx.right_level, mem_dyadicLevel.1 hJm])))

private lemma atomSet_subset_of_isDescendant {n k₀ : ℕ} (S : BlockLevelSpec n k₀) :
    ∀ {d : ℕ} {L K : DyadicIdx},
      L.level - K.level = d → L ∈ dyadicUpTo n → K ∈ dyadicUpTo n → L.IsDescendantOf K →
      atomSet S L ⊆ atomSet S K := by
  intro d; induction d with
  | zero =>
    intro L K hd _ _ hdesc; have hlev : L.level = K.level := by have := hdesc.1; omega
    have hpos := hdesc.2; rw [hlev, Nat.sub_self, pow_zero, Nat.div_one] at hpos
    rw [DyadicIdx.ext hlev hpos]
  | succ d ih =>
    intro L K hd hLn hKn hdesc
    have hlev_lt : K.level < L.level := by have := hdesc.1; omega
    have hLne : L ≠ DyadicIdx.root := fun h ↦ by simp [h] at hlev_lt
    have hP_desc : (L.parent hLne).IsDescendantOf K :=
      ⟨by rw [DyadicIdx.parent_level]; omega, by
        rw [DyadicIdx.parent_pos, DyadicIdx.parent_level, Nat.div_div_eq_div_mul, ← pow_succ',
          show L.level - 1 - K.level + 1 = L.level - K.level by omega]
        exact hdesc.2⟩
    exact (atomSet_parent_subset S hLn hLne).trans
      (ih (by rw [DyadicIdx.parent_level]; omega)
        (mem_dyadicUpTo.2 (by have := mem_dyadicUpTo.1 hLn; rw [DyadicIdx.parent_level]; omega))
        hKn hP_desc)

private def haarAtomVal (I L : DyadicIdx) : ℝ :=
  if L.IsDescendantOf I.left then 1 else if L.IsDescendantOf I.right then -1 else 0

private lemma haarFun_eq_haarAtomVal {I L : DyadicIdx} (hIL : I.level < L.level)
    {t : unitInterval} (htL : t ∈ L.toSet) : I.haarFun t = haarAtomVal I L := by
  classical
  rw [haarAtomVal, I.haarFun_eq_indicator_sub, Pi.sub_apply]
  have hmem : ∀ J : DyadicIdx, J.level ≤ L.level → (t ∈ J.toSet ↔ L.IsDescendantOf J) :=
    fun J hJL ↦ ⟨fun htJ ↦ ⟨hJL, by
      have hdiv := cellIdx_mul_div (m := 2 ^ J.level) (n := 2 ^ (L.level - J.level))
        (Nat.two_pow_pos _) t
      rw [← pow_add, Nat.add_sub_cancel' hJL, DyadicIdx.mem_toSet_iff_cellIdx.1 htL,
        DyadicIdx.mem_toSet_iff_cellIdx.1 htJ] at hdiv; exact hdiv⟩,
      fun hdesc ↦ (DyadicIdx.toSet_subset_iff.2 hdesc) htL⟩
  rw [Set.indicator_apply, Set.indicator_apply, Pi.one_apply, hmem I.left (by simp; omega),
    hmem I.right (by simp; omega)]
  split_ifs with hL hR
  · exact absurd ((DyadicIdx.toSet_subset_iff.2 hR) htL)
      (Set.disjoint_left.1 I.disjoint_toSet_left_right ((DyadicIdx.toSet_subset_iff.2 hL) htL))
  all_goals norm_num

private lemma randHaarBlock_eq_haarAtomVal {n k₀ : ℕ} (S : BlockLevelSpec n k₀)
    {I : DyadicIdx} (hI : I ∈ dyadicUpTo (n - 1)) {L : DyadicIdx} (hL : L ∈ dyadicLevel n)
    {t : unitInterval} (htL : t ∈ atomSet S L) :
    randHaarBlock (S.B I hI) (S.θ I hI) t = haarAtomVal I L := by
  have hn1 := S.hn; have hIlev := mem_dyadicUpTo.1 hI; have hLlev := mem_dyadicLevel.1 hL
  have hLn : L ∈ dyadicUpTo n := mem_dyadicUpTo.2 hLlev.le
  rw [haarAtomVal]; split_ifs with hdescL hdescR
  · exact mem_gammaPos.1 ((atomSet_left S hI).subset (atomSet_subset_of_isDescendant S rfl hLn
      (mem_dyadicUpTo.2 (by rw [DyadicIdx.left_level]; omega)) hdescL htL))
  · exact mem_gammaNeg.1 ((atomSet_right S hI).subset (atomSet_subset_of_isDescendant S rfl hLn
      (mem_dyadicUpTo.2 (by rw [DyadicIdx.right_level]; omega)) hdescR htL))
  · obtain ⟨t₀, ht₀⟩ := L.toSet_nonempty
    let K : DyadicIdx := ⟨I.level + 1, cellIdx (2 ^ (I.level + 1)) t₀,
      cellIdx_lt (Nat.two_pow_pos _) t₀⟩
    have hKm : K ∈ dyadicLevel (I.level + 1) := mem_dyadicLevel.2 rfl
    have hdescK : L.IsDescendantOf K := ⟨by dsimp only [K]; omega, by
      have hdiv := cellIdx_mul_div (m := 2 ^ K.level) (n := 2 ^ (L.level - K.level))
        (Nat.two_pow_pos _) t₀
      rw [← pow_add, Nat.add_sub_cancel' (by dsimp only [K]; omega),
        DyadicIdx.mem_toSet_iff_cellIdx.1 ht₀] at hdiv; exact hdiv⟩
    have htK := atomSet_subset_of_isDescendant S rfl hLn
      (mem_dyadicUpTo.2 (by rw [mem_dyadicLevel.1 hKm]; omega)) hdescK htL
    have hdisj := pairwiseDisjoint_atomSet_level S (by omega : I.level + 1 ≤ n)
    have ht_notI : t ∉ atomSet S I := by
      rw [← atomSet_left_union_right S hI]
      exact fun h ↦ h.elim
        (Set.disjoint_left.1 (hdisj hKm (mem_dyadicLevel.2 (DyadicIdx.left_level I))
          fun h' ↦ hdescL (h' ▸ hdescK)) htK)
        (Set.disjoint_left.1 (hdisj hKm (mem_dyadicLevel.2 (DyadicIdx.right_level I))
          fun h' ↦ hdescR (h' ▸ hdescK)) htK)
    rw [atomSet, dite_eq_left hI] at ht_notI
    exact randHaarBlock_eq_zero_of_notMem _ fun M hMB htM ↦ ht_notI (Set.mem_biUnion hMB htM)

/-- Level-wise joint identical distribution of Haar functions and random Haar blocks specified by
`S`. -/
lemma identDistrib_level_pi_of_spec {n k₀ : ℕ} (S : BlockLevelSpec n k₀) :
    IdentDistrib (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦ I.1.haarFun t)
      (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦
        randHaarBlock (S.B I.1 I.2) (S.θ I.1 I.2) t) volume volume := by
  classical
  have hn1 := S.hn
  let F : unitInterval → (dyadicUpTo (n - 1) → ℝ) := fun t I ↦ I.1.haarFun t
  let G : unitInterval → (dyadicUpTo (n - 1) → ℝ) := fun t I ↦
    randHaarBlock (S.B I.1 I.2) (S.θ I.1 I.2) t
  have hFm : Measurable F := measurable_pi_iff.2 fun I ↦ measurable_haarFun I.1.toBreadthFirst
  have hGm : Measurable G := measurable_pi_iff.2 fun I ↦ measurable_randHaarBlock _ _
  refine ⟨hFm.aemeasurable, hGm.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hFm hs, Measure.map_apply hGm hs]
  let Tset : Finset DyadicIdx := (dyadicLevel n).filter fun L ↦ (fun I : dyadicUpTo (n - 1) ↦
    haarAtomVal I.1 L) ∈ s
  have hpreF : F ⁻¹' s = ⋃ L ∈ Tset, L.toSet := by
    ext t; obtain ⟨L, hLn, htL⟩ := Set.mem_iUnion₂.1 (show t ∈ ⋃ L ∈ dyadicLevel n, L.toSet by
      rw [biUnion_dyadicLevel_toSet n]; trivial)
    have hFt : ∀ {K}, K ∈ dyadicLevel n → t ∈ K.toSet → F t = fun I ↦ haarAtomVal I.1 K :=
      fun hK htK ↦ funext fun I ↦ haarFun_eq_haarAtomVal
        (by have := mem_dyadicUpTo.1 I.2; rw [mem_dyadicLevel.1 hK]; omega) htK
    simp only [Set.mem_preimage, Set.mem_iUnion, Tset, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨L, ⟨hLn, hFt hLn htL ▸ h⟩, htL⟩, fun ⟨K, ⟨hK, hKs⟩, htK⟩ ↦ hFt hK htK ▸ hKs⟩
  have hpreG : G ⁻¹' s = ⋃ L ∈ Tset, atomSet S L := by
    ext t; obtain ⟨L, hLn, htL⟩ := Set.mem_iUnion₂.1 (show t ∈ ⋃ L ∈ dyadicLevel n, atomSet S L by
      rw [biUnion_atomSet_level S le_rfl]; trivial)
    have hGt : ∀ {K}, K ∈ dyadicLevel n → t ∈ atomSet S K → G t = fun I ↦ haarAtomVal I.1 K :=
      fun hK htK ↦ funext fun I ↦ randHaarBlock_eq_haarAtomVal S I.2 hK htK
    simp only [Set.mem_preimage, Set.mem_iUnion, Tset, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨L, ⟨hLn, hGt hLn htL ▸ h⟩, htL⟩, fun ⟨K, ⟨hK, hKs⟩, htK⟩ ↦ hGt hK htK ▸ hKs⟩
  rw [hpreF, hpreG,
    measure_biUnion_finset (fun L₁ h₁ L₂ h₂ hne ↦ DyadicIdx.disjoint_toSet_of_level_eq
      ((mem_dyadicLevel.1 (Finset.mem_filter.1 h₁).1).trans
        (mem_dyadicLevel.1 (Finset.mem_filter.1 h₂).1).symm) hne)
      (fun L _ ↦ L.measurableSet_toSet),
    measure_biUnion_finset (fun L₁ h₁ L₂ h₂ hne ↦ (pairwiseDisjoint_atomSet_level S le_rfl)
      (Finset.mem_coe.2 (Finset.mem_filter.1 h₁).1)
      (Finset.mem_coe.2 (Finset.mem_filter.1 h₂).1) hne) (fun L _ ↦ measurableSet_atomSet S L)]
  exact Finset.sum_congr rfl fun L hL ↦ by rw [DyadicIdx.volume_toSet,
    volume_atomSet S (mem_dyadicUpTo.2 (mem_dyadicLevel.1 (Finset.mem_filter.1 hL).1).le)]

private lemma coeFn_finset_sum_smul {p : ℝ≥0∞} (s : Finset DOmegaIdx) (c : DOmegaIdx → ℝ)
    (f : DOmegaIdx → Lp ℝ p (volume : Measure unitInterval))
    (g : DOmegaIdx → unitInterval → ℝ) (hfg : ∀ x, (f x : unitInterval → ℝ) =ᵐ[volume] g x) :
    ((∑ x ∈ s, c x • f x : Lp ℝ p (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
      fun t ↦ ∑ x ∈ s, c x * g x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ p volume
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ x ∈ s, c x • f x),
      Lp.coeFn_smul (c a) (f a), hfg a, ih] with t hadd hsm ha hs
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, ha, hs]

private lemma identDistrib_pi_of_indep_coord {S : Finset ℕ}
    (f g : ℕ → unitInterval → ℝ) (hf_meas : ∀ n, Measurable (f n))
    (hg_meas : ∀ n, Measurable (g n)) (N : ℕ → ℕ) (hN : Function.Injective N)
    (hcoord : ∀ n : S, IdentDistrib (fun t ↦ f n.1 (romegaSeqMap t n.1))
      (fun t ↦ g n.1 (romegaSeqMap t (N n.1))) volume volume) :
    IdentDistrib (fun t (n : S) ↦ f n.1 (romegaSeqMap t n.1))
      (fun t (n : S) ↦ g n.1 (romegaSeqMap t (N n.1))) volume volume := by
  have hm1 : Measurable (fun t (n : S) ↦ f n.1 (romegaSeqMap t n.1)) := measurable_pi_iff.2 fun n ↦
    (hf_meas n.1).comp ((measurable_pi_apply n.1).comp measurable_romegaSeqMap)
  have hm2 : Measurable (fun t (n : S) ↦ g n.1 (romegaSeqMap t (N n.1))) :=
    measurable_pi_iff.2 fun n ↦
      (hg_meas n.1).comp ((measurable_pi_apply (N n.1)).comp measurable_romegaSeqMap)
  have hmap1 := ((iIndepFun_romegaCoord.comp f hf_meas).restrict S).map_fun_eq_pi_map fun (n : S) ↦
    ((hf_meas n.1).comp ((measurable_pi_apply n.1).comp measurable_romegaSeqMap)).aemeasurable
  have hmap2 := (((iIndepFun_romegaCoord.precomp hN).comp g hg_meas).restrict S).map_fun_eq_pi_map
    fun (n : S) ↦
      ((hg_meas n.1).comp ((measurable_pi_apply (N n.1)).comp measurable_romegaSeqMap)).aemeasurable
  refine ⟨hm1.aemeasurable, hm2.aemeasurable, ?_⟩
  change Measure.map (fun t (n : S) ↦ (f n.1 ∘ (fun h ↦ h n.1) ∘ romegaSeqMap) t) volume =
    Measure.map (fun t (n : S) ↦ (g n.1 ∘ (fun h ↦ h (N n.1)) ∘ romegaSeqMap) t) volume
  rw [hmap1, hmap2]; congr 1; funext n; exact (hcoord n).map_eq

private lemma sum_support_eq_sum_level (c : DOmegaIdx →₀ ℝ) (val : DOmegaIdx → ℝ)
    {S : Finset ℕ} (hS : S = c.support.image DOmegaIdx.level) :
    ∑ x ∈ c.support, c x * val x = ∑ n : S, ∑ x ∈ DOmegaIdx.levelFinset n.1, c x * val x := by
  classical
  conv_rhs => rw [Finset.sum_coe_sort S (fun n ↦ ∑ x ∈ DOmegaIdx.levelFinset n, c x * val x),
    ← Finset.sum_biUnion fun _ _ _ _ h ↦ DOmegaIdx.disjoint_levelFinset h]
  exact Finset.sum_subset_zero_on_sdiff (fun x hx ↦ Finset.mem_biUnion.2
      ⟨x.level, hS ▸ Finset.mem_image_of_mem _ hx, DOmegaIdx.mem_levelFinset.2 rfl⟩)
    (fun x hx ↦ by
      rw [Finsupp.notMem_support_iff.1 (fun hx' ↦ (Finset.mem_sdiff.1 hx).2 hx'), zero_mul])
    (fun _ _ ↦ rfl)

private lemma sum_levelFinset_eq_sum_upTo {n : ℕ} (hn : 1 ≤ n) (val : DOmegaIdx → ℝ) :
    ∑ x ∈ DOmegaIdx.levelFinset n, val x =
      ∑ I : dyadicUpTo (n - 1), val ⟨n, hn, I.1, I.2⟩ := by
  rw [Finset.sum_coe_sort_eq_attach (dyadicUpTo (n - 1))]
  refine Finset.sum_bij (fun x hx ↦ ⟨x.interval, (DOmegaIdx.mem_levelFinset.1 hx) ▸ x.interval_mem⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) (fun x₁ hx₁ x₂ hx₂ h ↦ DOmegaIdx.ext
      ((DOmegaIdx.mem_levelFinset.1 hx₁).trans (DOmegaIdx.mem_levelFinset.1 hx₂).symm)
      (congrArg Subtype.val h))
    (fun I _ ↦ ⟨⟨n, hn, I.1, I.2⟩, DOmegaIdx.mem_levelFinset.2 rfl, rfl⟩)
    (fun x hx ↦ congrArg val (DOmegaIdx.ext (DOmegaIdx.mem_levelFinset.1 hx) rfl))

private lemma identDistrib_level_comp_coord {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : DOmegaIdx →₀ ℝ)
    (B : DOmegaIdx → Finset DyadicIdx) (θ : ∀ x, SignCube (B x))
    (hlevel : IdentDistrib (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦ I.1.haarFun t)
      (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦
        randHaarBlock (B ⟨n, hn, I.1, I.2⟩) (θ ⟨n, hn, I.1, I.2⟩) t) volume volume) :
    IdentDistrib
      (fun t ↦ ∑ x ∈ DOmegaIdx.levelFinset n, c x * x.interval.haarFun (romegaSeqMap t n))
      (fun t ↦ ∑ x ∈ DOmegaIdx.levelFinset n, c x * randHaarBlock (B x) (θ x) (romegaSeqMap t m))
      volume volume := by
  let f : unitInterval → ℝ := fun t ↦ ∑ x ∈ DOmegaIdx.levelFinset n, c x * x.interval.haarFun t
  let g : unitInterval → ℝ :=
    fun t ↦ ∑ x ∈ DOmegaIdx.levelFinset n, c x * randHaarBlock (B x) (θ x) t
  have hfm : Measurable f := Finset.measurable_sum _ fun x _ ↦
    measurable_const.mul (measurable_haarFun x.interval.toBreadthFirst)
  have hgm : Measurable g := Finset.measurable_sum _ fun x _ ↦
    measurable_const.mul (measurable_randHaarBlock _ _)
  let u : (dyadicUpTo (n - 1) → ℝ) → ℝ := fun v ↦
    ∑ I : dyadicUpTo (n - 1), c ⟨n, hn, I.1, I.2⟩ * v I
  have hid0 := hlevel.comp (by fun_prop : Measurable u)
  rw [show u ∘ (fun t (I : dyadicUpTo (n - 1)) ↦ I.1.haarFun t) = f from funext fun t ↦
      (sum_levelFinset_eq_sum_upTo hn fun x ↦ c x * x.interval.haarFun t).symm,
    show u ∘ (fun t (I : dyadicUpTo (n - 1)) ↦
      randHaarBlock (B ⟨n, hn, I.1, I.2⟩) (θ ⟨n, hn, I.1, I.2⟩) t) = g from funext fun t ↦
      (sum_levelFinset_eq_sum_upTo hn fun x ↦ c x * randHaarBlock (B x) (θ x) t).symm] at hid0
  have hmp1 := measurePreserving_romegaCoord n; have hmp2 := measurePreserving_romegaCoord m
  exact ((IdentDistrib.mk (hfm.comp hmp1.measurable).aemeasurable hfm.aemeasurable
    (by rw [← Measure.map_map hfm hmp1.measurable, hmp1.map_eq])).trans hid0).trans
    ⟨hgm.aemeasurable, (hgm.comp hmp2.measurable).aemeasurable, by
      rw [show (fun t ↦ ∑ x ∈ DOmegaIdx.levelFinset n, c x * randHaarBlock (B x) (θ x)
          (romegaSeqMap t m)) = g ∘ (fun t ↦ romegaSeqMap t m) from rfl,
        ← Measure.map_map hgm hmp2.measurable, hmp2.map_eq]⟩

/-- Finite linear combinations of `romegaHaarZero` have the same distribution as the corresponding
linear combinations of random Haar blocks embedded at distinct coordinates `N x.level`. -/
lemma identDistrib_finsupp_sum_of_level {p : ℝ} (N : ℕ → ℕ) [Fact (1 ≤ ENNReal.ofReal p)]
    (hN : Function.Injective N)
    (B : DOmegaIdx → Finset DyadicIdx) (θ : ∀ x, SignCube (B x))
    (bZero : DOmegaIdx → romegaZeroSubspace (ENNReal.ofReal p))
    (hb : ∀ x, (bZero x : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) =
      romegaRandBlockLp (ENNReal.ofReal p) (B x) (N x.level) (θ x))
    (hlevel : ∀ (n : ℕ) (hn : 1 ≤ n), IdentDistrib
      (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦ I.1.haarFun t)
      (fun (t : unitInterval) (I : dyadicUpTo (n - 1)) ↦
        randHaarBlock (B ⟨n, hn, I.1, I.2⟩) (θ ⟨n, hn, I.1, I.2⟩) t) volume volume)
    (c : DOmegaIdx →₀ ℝ) :
    IdentDistrib
      (((∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x :
          romegaZeroSubspace (ENNReal.ofReal p)) :
        Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) : unitInterval → ℝ)
      (((∑ x ∈ c.support, c x • bZero x : romegaZeroSubspace (ENNReal.ofReal p)) :
        Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) : unitInterval → ℝ)
      volume volume := by
  classical
  let S : Finset ℕ := c.support.image DOmegaIdx.level
  have hS_pos : ∀ n : S, 1 ≤ n.1 := fun n ↦ by
    obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.1 n.2; exact hx₀ ▸ x₀.level_pos
  have hsum_id := (identDistrib_pi_of_indep_coord
    (fun n u ↦ ∑ x ∈ DOmegaIdx.levelFinset n, c x * x.interval.haarFun u)
    (fun n u ↦ ∑ x ∈ DOmegaIdx.levelFinset n, c x * randHaarBlock (B x) (θ x) u)
    (fun n ↦ Finset.measurable_sum _ fun x _ ↦
      measurable_const.mul (measurable_haarFun x.interval.toBreadthFirst))
    (fun n ↦ Finset.measurable_sum _ fun x _ ↦ measurable_const.mul (measurable_randHaarBlock _ _))
    N hN fun n ↦ identDistrib_level_comp_coord (hS_pos n) (N n.1) c B θ
      (hlevel n.1 (hS_pos n))).comp (u := fun v : S → ℝ ↦ ∑ n : S, v n) (by fun_prop)
  have hae_L : (((∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x :
        romegaZeroSubspace (ENNReal.ofReal p)) :
      Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
      fun t ↦ ∑ n : S, ∑ x ∈ DOmegaIdx.levelFinset n.1,
        c x * x.interval.haarFun (romegaSeqMap t n.1) := by
    rw [show ((∑ x ∈ c.support, c x • romegaHaarZero (ENNReal.ofReal p) x :
          romegaZeroSubspace (ENNReal.ofReal p)) : Lp ℝ (ENNReal.ofReal p) volume) =
        ∑ x ∈ c.support, c x • romegaHaarLp (ENNReal.ofReal p) x.level x.interval by
      rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Submodule.coe_smul, coe_romegaHaarZero]]
    refine (coeFn_finset_sum_smul c.support c _ (fun x t ↦ romegaHaarFun x.level x.interval t)
      (fun x ↦ coeFn_romegaHaarLp _ _ _)).trans (Eventually.of_forall fun t ↦ ?_); dsimp only
    rw [sum_support_eq_sum_level c (fun x ↦ romegaHaarFun x.level x.interval t) rfl]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun x hx ↦ by
      rw [DOmegaIdx.mem_levelFinset.1 hx, romegaHaarFun_apply]
  have hae_R : (((∑ x ∈ c.support, c x • bZero x : romegaZeroSubspace (ENNReal.ofReal p)) :
      Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume]
      fun t ↦ ∑ n : S, ∑ x ∈ DOmegaIdx.levelFinset n.1,
        c x * randHaarBlock (B x) (θ x) (romegaSeqMap t (N n.1)) := by
    rw [show ((∑ x ∈ c.support, c x • bZero x : romegaZeroSubspace (ENNReal.ofReal p)) :
          Lp ℝ (ENNReal.ofReal p) volume) =
        ∑ x ∈ c.support, c x • romegaRandBlockLp (ENNReal.ofReal p) (B x) (N x.level) (θ x) by
      rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [Submodule.coe_smul, hb x]]
    refine (coeFn_finset_sum_smul c.support c _ (fun x t ↦ romegaRandBlockFun (B x) (N x.level)
        (θ x) t) (fun x ↦ coeFn_romegaRandBlockLp _ _ _ _)).trans (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [sum_support_eq_sum_level c
      (fun x ↦ romegaRandBlockFun (B x) (N x.level) (θ x) t) rfl]
    exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun x hx ↦ by
      rw [DOmegaIdx.mem_levelFinset.1 hx]; simp only [romegaRandBlockFun_apply, randHaarBlock_def,
        romegaHaarFun_apply]
  exact ((IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable _).aemeasurable hae_L).trans
    hsum_id).trans (IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable _).aemeasurable hae_R).symm

/-- Density of the linear span of `romegaHaarZero` in `R_ω^{p,0}`. -/
lemma dense_romegaHaarZero_span (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    Dense (SetLike.coe (Submodule.span ℝ
      (Set.range fun x : DOmegaIdx ↦ romegaHaarZero (ENNReal.ofReal p) x))) := by
  have h := (romegaBasis p hp).dense_span
  rwa [show Set.range (⇑(romegaBasis p hp)) =
      Set.range (fun x : DOmegaIdx ↦ romegaHaarZero (ENNReal.ofReal p) x) from by
    ext y; simp only [Set.mem_range, romegaBasis_apply]] at h

/-- Continuous linear distributional embedding extending `romegaHaarZero x ↦ v x` whenever all
finite linear combinations are identically distributed. -/
def linearExtendOfIdentDistrib {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (v : DOmegaIdx → romegaZeroSubspace (ENNReal.ofReal p))
    (hid : ∀ c : DOmegaIdx →₀ ℝ, IdentDistrib
      (((Finsupp.linearCombination ℝ (romegaHaarZero (ENNReal.ofReal p)) c :
        romegaZeroSubspace (ENNReal.ofReal p)) :
          Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) : unitInterval → ℝ)
      (((Finsupp.linearCombination ℝ v c : romegaZeroSubspace (ENNReal.ofReal p)) :
          Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) : unitInterval → ℝ)
      volume volume) :
    { j : DistributionalEmbedding (ENNReal.ofReal p)
        (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)) //
      ∀ x : DOmegaIdx, j (romegaHaarZero (ENNReal.ofReal p) x) = v x } := by
  let S₀ : Submodule ℝ (romegaZeroSubspace (ENNReal.ofReal p)) :=
    Submodule.span ℝ (Set.range fun x : DOmegaIdx ↦ romegaHaarZero (ENNReal.ofReal p) x)
  let LH := Finsupp.linearCombination ℝ (romegaHaarZero (ENNReal.ofReal p))
  let LB := Finsupp.linearCombination ℝ v
  have hwd : ∀ c₁ c₂ : DOmegaIdx →₀ ℝ, LH c₁ = LH c₂ → LB c₁ = LB c₂ := fun c₁ c₂ hsum ↦ by
    have hnorm : ‖((LB (c₁ - c₂) : romegaZeroSubspace (ENNReal.ofReal p)) :
        Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval))‖ = 0 := by
      rw [Lp.norm_def, ← (hid (c₁ - c₂)).eLpNorm_eq (ENNReal.ofReal p), ← Lp.norm_def,
        show LH (c₁ - c₂) = 0 by rw [map_sub, hsum, sub_self], Submodule.coe_zero, norm_zero]
    exact sub_eq_zero.1 (by rw [← map_sub]; exact norm_eq_zero.1 hnorm)
  let rawFun : S₀ → romegaZeroSubspace (ENNReal.ofReal p) := fun u ↦
    LB (Finsupp.mem_span_range_iff_exists_finsupp.1 u.2).choose
  have hraw : ∀ (u : S₀) (c : DOmegaIdx →₀ ℝ), u.1 = LH c → rawFun u = LB c :=
    fun u c hc ↦ hwd _ c ((Finsupp.mem_span_range_iff_exists_finsupp.1 u.2).choose_spec.trans hc)
  let rawLin : S₀ →ₗ[ℝ] romegaZeroSubspace (ENNReal.ofReal p) :=
    { toFun := rawFun
      map_add' := fun u w ↦ by
        obtain ⟨c₁, hc₁⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 u.2
        obtain ⟨c₂, hc₂⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 w.2
        change LH c₁ = u.1 at hc₁; change LH c₂ = w.1 at hc₂
        rw [hraw (u + w) (c₁ + c₂) (by change u.1 + w.1 = _; rw [map_add, hc₁, hc₂]),
          hraw u c₁ hc₁.symm, hraw w c₂ hc₂.symm, map_add]
      map_smul' := fun r u ↦ by
        obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 u.2; change LH c = u.1 at hc
        rw [hraw (r • u) (r • c) (by change r • u.1 = _; rw [map_smul, hc]),
          hraw u c hc.symm, map_smul, RingHom.id_apply] }
  have hraw_id : ∀ u : S₀,
      IdentDistrib (u.1.1 : unitInterval → ℝ) ((rawLin u).1 : unitInterval → ℝ) volume volume :=
    fun u ↦ by
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 u.2
      change IdentDistrib (u.1.1 : unitInterval → ℝ) ((rawFun u).1 : unitInterval → ℝ) volume volume
      rw [← hc, hraw u c hc.symm]; exact hid c
  have hraw_norm : ∀ u : S₀, ‖rawLin u‖ = ‖S₀.subtype u‖ := fun u ↦ by
    change ‖(rawLin u).1‖ = ‖u.1.1‖
    rw [Lp.norm_def, Lp.norm_def, (hraw_id u).eLpNorm_eq (ENNReal.ofReal p)]
  have hraw_basis : ∀ x : DOmegaIdx,
      rawLin ⟨romegaHaarZero (ENNReal.ofReal p) x, Submodule.subset_span ⟨x, rfl⟩⟩ = v x := by
    intro x; change rawFun ⟨romegaHaarZero (ENNReal.ofReal p) x, _⟩ = v x
    rw [hraw _ (Finsupp.single x 1) (by simp [LH])]; simp [LB]
  have hS₀_dense := dense_romegaHaarZero_span p hp
  have hS₀_dr : DenseRange S₀.subtype := denseRange_subtype_val.2 hS₀_dense
  let jLi := rawLin.extendOfIsometry hS₀_dr hraw_norm
  have hjLi_eq : ∀ u : S₀, jLi (S₀.subtype u) = rawLin u :=
    rawLin.extendOfIsometry_eq hS₀_dr hraw_norm
  refine ⟨⟨jLi.toLinearMap, fun f ↦ ?_⟩, fun x ↦
    (hjLi_eq ⟨romegaHaarZero (ENNReal.ofReal p) x, Submodule.subset_span ⟨x, rfl⟩⟩).trans
      (hraw_basis x)⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.1
    (show f ∈ closure (S₀ : Set _) by rw [hS₀_dense.closure_eq]; trivial)
  refine identDistrib_of_tendsto_Lp ((continuous_subtype_val.tendsto f).comp hu_lim)
    ((continuous_subtype_val.tendsto (jLi f)).comp ((jLi.continuous.tendsto f).comp hu_lim))
    fun k ↦ ?_
  change IdentDistrib ((u k).1 : unitInterval → ℝ) ((jLi (u k)).1 : unitInterval → ℝ) volume volume
  rw [show jLi (u k) = rawLin ⟨u k, hu_mem k⟩ from hjLi_eq ⟨u k, hu_mem k⟩]
  exact hraw_id ⟨u k, hu_mem k⟩

private lemma lpDualPairing_block_basis {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    {x z : DOmegaIdx} {B : Finset DyadicIdx} {M : ℕ} {θ : SignCube B}
    (hjx : (j (romegaHaarZero (ENNReal.ofReal p) x)).1 =
      romegaRandBlockLp (ENNReal.ofReal p) B M θ) :
    lpDualPairing (romegaRandBlockLp (ENNReal.ofReal (p / (p - 1))) B M θ)
        (j (romegaHaarZero (ENNReal.ofReal p) z)).1 =
      if x = z then x.interval.measure else 0 := by
  let q := ENNReal.ofReal (p / (p - 1)); rw [lpDualPairing_def]
  have hae1 : (fun t ↦ (romegaRandBlockLp q B M θ : unitInterval → ℝ) t *
        ((j (romegaHaarZero (ENNReal.ofReal p) z)).1 : unitInterval → ℝ) t) =ᵐ[volume]
      fun t ↦ ((j (romegaHaarZero (ENNReal.ofReal p) x)).1 : unitInterval → ℝ) t *
        ((j (romegaHaarZero (ENNReal.ofReal p) z)).1 : unitInterval → ℝ) t := by
    filter_upwards [coeFn_romegaRandBlockLp q B M θ,
      coeFn_romegaRandBlockLp (ENNReal.ofReal p) B M θ] with t hq' hp'
    rw [hjx, hq', hp']
  have hint := ((identDistrib_pi_of_isDistributional
    ((romegaZeroSubspace (ENNReal.ofReal p)).subtype.comp j.toLinearMap) j.isDistributionalMap
    ![romegaHaarZero (ENNReal.ofReal p) x, romegaHaarZero (ENNReal.ofReal p) z]).comp
      (u := fun v : Fin 2 → ℝ ↦ v 0 * v 1) (by fun_prop)).integral_eq.symm
  have hae2 : (fun t ↦ ((romegaHaarZero (ENNReal.ofReal p) x).1 : unitInterval → ℝ) t *
        ((romegaHaarZero (ENNReal.ofReal p) z).1 : unitInterval → ℝ) t) =ᵐ[volume]
      fun t ↦ (romegaHaarLp q x.level x.interval : unitInterval → ℝ) t *
        (romegaHaarLp (ENNReal.ofReal p) z.level z.interval : unitInterval → ℝ) t := by
    filter_upwards [coeFn_romegaHaarLp (ENNReal.ofReal p) x.level x.interval,
      coeFn_romegaHaarLp q x.level x.interval,
      coeFn_romegaHaarLp (ENNReal.ofReal p) z.level z.interval] with t hpx' hqx' hpz'
    rw [coe_romegaHaarZero, coe_romegaHaarZero, hpx', hqx', hpz']
  rw [integral_congr_ae hae1,
    show ∫ t, ((j (romegaHaarZero (ENNReal.ofReal p) x)).1 : unitInterval → ℝ) t *
        ((j (romegaHaarZero (ENNReal.ofReal p) z)).1 : unitInterval → ℝ) t =
      ∫ t, ((romegaHaarZero (ENNReal.ofReal p) x).1 : unitInterval → ℝ) t *
        ((romegaHaarZero (ENNReal.ofReal p) z).1 : unitInterval → ℝ) t from hint,
    integral_congr_ae hae2, ← lpDualPairing_def, lpDualPairing_romegaHaarLp]
  by_cases hxz : x = z
  · subst hxz; simp
  · have hne : ¬ (x.level = z.level ∧ x.interval = z.interval) := fun ⟨h1, h2⟩ ↦
      hxz (DOmegaIdx.ext h1 h2)
    simp [hxz, hne]

private lemma orthogProjL2_randBlock2_eq {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    (x : DOmegaIdx) (B : Finset DyadicIdx) (M : ℕ) (θ : SignCube B)
    (hjx : (j (romegaHaarZero (ENNReal.ofReal p) x)).1 =
      romegaRandBlockLp (ENNReal.ofReal p) B M θ) :
    (hR0.of_distributionalIso j.isoRange).orthogProjL2 (romegaRandBlockLp 2 B M θ) =
      romegaRandBlockLp 2 B M θ := by
  let hY := hR0.of_distributionalIso j.isoRange; let bx2 := romegaRandBlockLp 2 B M θ
  have hbx_mem : MemLp (bx2 : unitInterval → ℝ) (ENNReal.ofReal p) volume :=
    (Lp.memLp (j (romegaHaarZero (ENNReal.ofReal p) x)).1).ae_eq (by
      rw [hjx]; exact (coeFn_romegaRandBlockLp _ _ _ _).trans
        (coeFn_romegaRandBlockLp 2 _ _ _).symm)
  have hbx_toLp : hbx_mem.toLp (bx2 : unitInterval → ℝ) =
      (j (romegaHaarZero (ENNReal.ofReal p) x)).1 := by
    refine Lp.ext (hbx_mem.coeFn_toLp.trans ?_); rw [hjx]
    exact (coeFn_romegaRandBlockLp 2 _ _ _).trans (coeFn_romegaRandBlockLp _ _ _ _).symm
  have h1 := hY.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hY.ne_top bx2 hbx_mem
  rw [← hY.orthogProjLp_def, hbx_toLp,
    hY.orthogProjLp_apply_of_mem (j.mem_range.2 ⟨romegaHaarZero (ENNReal.ofReal p) x, rfl⟩),
    hjx] at h1
  exact Lp.ext (h1.symm.trans
    ((coeFn_romegaRandBlockLp _ _ _ _).trans (coeFn_romegaRandBlockLp 2 _ _ _).symm))

private lemma lpDualPairing_romegaCopyLq_eq_of_mem {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    {x : DOmegaIdx} {B : Finset DyadicIdx} {M : ℕ} {θ : SignCube B}
    (hjx : (j (romegaHaarZero (ENNReal.ofReal p) x)).1 =
      romegaRandBlockLp (ENNReal.ofReal p) B M θ)
    (ψ φ : Lp ℝ (ENNReal.ofReal p) volume →L[ℝ] ℝ)
    (hψ : ∀ g, ψ g = lpDualPairing (romegaRandBlockLp (ENNReal.ofReal (p / (p - 1))) B M θ) g)
    (hφ : ∀ g, φ g = lpDualPairing (romegaCopyLq p j x) g)
    {f : Lp ℝ (ENNReal.ofReal p) volume}
    (hf : f ∈ lpTwoSubmodule (E := ℝ) (p := ENNReal.ofReal p) (μ := volume)) :
    φ f = ψ f := by
  obtain ⟨_, hpq_r, hq1, _, _⟩ := conjExponent_dr hp
  have _ := hpq_r.ennrealOfReal; have _ : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨hq1⟩
  let q := ENNReal.ofReal (p / (p - 1)); let hY := hR0.of_distributionalIso j.isoRange
  let bx2 := romegaRandBlockLp 2 B M θ
  have hL : ψ (hY.orthogProjLp f) = φ f := by
    have hsum := (hasSum_orthogProjLp_distributionalEmbedding hp hR0 j f).map ψ ψ.continuous
    have hterm : (fun z : DOmegaIdx ↦ ψ ((z.interval.measure⁻¹ * lpDualPairing
          (romegaCopyLq p j z) f) • (j (romegaHaarZero (ENNReal.ofReal p) z)).1)) =
        fun z : DOmegaIdx ↦ if z = x then φ f else 0 := funext fun z ↦ by
      rw [map_smul, smul_eq_mul, hψ, lpDualPairing_block_basis j hjx]
      by_cases hxz : z = x
      · subst hxz; rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm _ z.interval.measure,
          ← mul_assoc, mul_inv_cancel₀ z.interval.measure_pos.ne', one_mul, hφ]
      · rw [ite_eq_right (Ne.symm hxz), ite_eq_right hxz, mul_zero]
    change HasSum (fun z : DOmegaIdx ↦ ψ ((z.interval.measure⁻¹ *
      lpDualPairing (romegaCopyLq p j z) f) • (j (romegaHaarZero (ENNReal.ofReal p) z)).1))
      (ψ (hY.orthogProjLp f)) at hsum
    rw [hterm] at hsum
    exact hsum.unique (hasSum_ite_eq x _ (SummationFilter.unconditional DOmegaIdx))
  let f₂ := lpTwoSubmodule.toL2 ⟨f, hf⟩
  have hfp : MemLp (f₂ : unitInterval → ℝ) (ENNReal.ofReal p) volume :=
    (Lp.memLp f).ae_eq (lpTwoSubmodule.toL2_ae ⟨f, hf⟩).symm
  have hQf : (hY.orthogProjLp f : unitInterval → ℝ) =ᵐ[volume]
      (hY.orthogProjL2 f₂ : unitInterval → ℝ) := by
    rw [← show hfp.toLp (f₂ : unitInterval → ℝ) = f from
      Lp.ext (hfp.coeFn_toLp.trans (lpTwoSubmodule.toL2_ae ⟨f, hf⟩)), hY.orthogProjLp_def]
    exact hY.isLpBoundedOrthogProj_orthogProjL2.extendLp_apply_of_memLp hY.ne_top f₂ hfp
  have hR1 : ψ (hY.orthogProjLp f) = ⟪bx2, hY.orthogProjL2 f₂⟫_ℝ := by
    rw [hψ, lpDualPairing_def, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [coeFn_romegaRandBlockLp q _ _ _,
      coeFn_romegaRandBlockLp 2 _ _ _, hQf] with t hq' h2' hQf'
    rw [RCLike.inner_apply, conj_trivial, hq', h2', hQf', mul_comm]
  have hR2 : ψ f = ⟪bx2, f₂⟫_ℝ := by
    rw [hψ, lpDualPairing_def, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [coeFn_romegaRandBlockLp q _ _ _,
      coeFn_romegaRandBlockLp 2 _ _ _, lpTwoSubmodule.toL2_ae ⟨f, hf⟩] with t hq' h2' hf'
    rw [RCLike.inner_apply, conj_trivial, hq', h2', hf', mul_comm]
  rw [← hL, hR1, ← hY.isLpBoundedOrthogProj_orthogProjL2.1.inner_eq bx2 f₂,
    orthogProjL2_randBlock2_eq hR0 j x B M θ hjx, ← hR2]

/-- Identification of `romegaCopyLq` dual pairings with `romegaRandBlockLp` pairings when `j`
maps `romegaHaarZero x` to `romegaRandBlockLp B M θ`. -/
lemma lpDualPairing_romegaCopyLq_eq {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (hR0 : IsOrthogComplemented (ENNReal.ofReal p) (romegaConst p)
      (romegaZeroSubspace (ENNReal.ofReal p)))
    (j : DistributionalEmbedding (ENNReal.ofReal p)
      (romegaZeroSubspace (ENNReal.ofReal p)) (romegaZeroSubspace (ENNReal.ofReal p)))
    {x : DOmegaIdx} {B : Finset DyadicIdx} {M : ℕ} {θ : SignCube B}
    (hjx : (j (romegaHaarZero (ENNReal.ofReal p) x)).1 =
      romegaRandBlockLp (ENNReal.ofReal p) B M θ)
    (g : Lp ℝ (ENNReal.ofReal p) (volume : Measure unitInterval)) :
    lpDualPairing (romegaCopyLq p j x) g =
      lpDualPairing (romegaRandBlockLp (ENNReal.ofReal (p / (p - 1))) B M θ) g := by
  obtain ⟨_, hpq_r, hq1, _, _⟩ := conjExponent_dr hp
  have _ := hpq_r.ennrealOfReal; have _ : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨hq1⟩
  let bxq := romegaRandBlockLp (ENNReal.ofReal (p / (p - 1))) B M θ
  let ψ : Lp ℝ (ENNReal.ofReal p) volume →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := lpDualPairing bxq, map_add' := lpDualPairing_add_right bxq,
      map_smul' := fun c f ↦ lpDualPairing_smul_right c bxq f }
    ‖bxq‖ (fun f ↦ abs_lpDualPairing_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top bxq f)
  let φ : Lp ℝ (ENNReal.ofReal p) volume →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := lpDualPairing (romegaCopyLq p j x), map_add' := lpDualPairing_add_right _,
      map_smul' := fun c f ↦ lpDualPairing_smul_right c _ f } ‖romegaCopyLq p j x‖
    (fun f ↦ abs_lpDualPairing_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top _ f)
  exact (isClosed_eq φ.continuous ψ.continuous).closure_subset_iff.2
    (fun f hf ↦ lpDualPairing_romegaCopyLq_eq_of_mem hp hR0 j hjx ψ φ (fun _ ↦ rfl)
      (fun _ ↦ rfl) hf)
    ((dense_lpTwoSubmodule (α := unitInterval) (E := ℝ) (p := ENNReal.ofReal p) (μ := volume)
      ENNReal.ofReal_ne_top).closure_eq ▸ Set.mem_univ g)

/-! ### Level cardinality and basis coordinate bounds -/

/-- The number of `DOmegaIdx` elements at level `n` is at most `2 ^ n`. -/
lemma card_levelFinset_le (n : ℕ) : (DOmegaIdx.levelFinset n).card ≤ 2 ^ n := by
  by_cases hn : 1 ≤ n
  · have hsub : (DOmegaIdx.levelFinset n).image DOmegaIdx.interval ⊆ dyadicUpTo (n - 1) := by
      intro I hI; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hI
      exact (DOmegaIdx.mem_levelFinset.1 hx) ▸ x.interval_mem
    have hinj : ∀ x₁ ∈ DOmegaIdx.levelFinset n, ∀ x₂ ∈ DOmegaIdx.levelFinset n,
        x₁.interval = x₂.interval → x₁ = x₂ := fun x₁ hx₁ x₂ hx₂ h ↦
      DOmegaIdx.ext
        ((DOmegaIdx.mem_levelFinset.1 hx₁).trans (DOmegaIdx.mem_levelFinset.1 hx₂).symm) h
    calc (DOmegaIdx.levelFinset n).card =
      ((DOmegaIdx.levelFinset n).image DOmegaIdx.interval).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (dyadicUpTo (n - 1)).card := Finset.card_le_card hsub
      _ = 2 ^ (n - 1 + 1) - 1 := card_dyadicUpTo _
      _ ≤ 2 ^ n := by rw [Nat.sub_add_cancel hn]; exact Nat.sub_le _ _
  · have hem : DOmegaIdx.levelFinset n = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
      have := DOmegaIdx.mem_levelFinset.1 hx; have := x.level_pos; omega
    rw [hem]; simp

/-- Inverse measure bound `x.interval.measure⁻¹ ≤ 2 ^ x.level` for `x : DOmegaIdx`. -/
lemma inv_measure_le_two_pow (x : DOmegaIdx) :
    x.interval.measure⁻¹ ≤ (2 : ℝ) ^ x.level := by
  have := mem_dyadicUpTo.1 x.interval_mem; have := x.level_pos
  rw [DyadicIdx.measure_def, zpow_neg, zpow_natCast,
    inv_inv]; exact pow_le_pow_right₀ one_le_two (by omega)

/-- Norm bound `‖romegaHaarZero (ENNReal.ofReal p) x‖ ≤ 1` for `1 < p`. -/
lemma norm_romegaHaarZero_le_one {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : DOmegaIdx) : ‖romegaHaarZero (ENNReal.ofReal p) x‖ ≤ 1 := by
  have hp0 : 0 < p := by linarith
  rw [← Submodule.norm_coe, coe_romegaHaarZero, norm_romegaHaarLp Fact.out ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  exact Real.rpow_le_one x.interval.measure_pos.le
    (by rw [DyadicIdx.measure_def]; exact zpow_le_one_of_nonpos₀ one_le_two (by omega))
      (by positivity)

/-- Upper bound `|(romegaBasis p hp).coord x f| ≤ 2 ^ (x.level / p) * ‖f‖` on basis
coordinates. -/
lemma abs_romegaBasis_coord_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (x : DOmegaIdx) (f : romegaZeroSubspace (ENNReal.ofReal p)) :
    |(romegaBasis p hp).coord x f| ≤ (2 : ℝ) ^ ((x.level : ℝ) / p) * ‖f‖ := by
  obtain ⟨_, hpq, hq1, _, hq_toReal⟩ := conjExponent_dr hp
  have _ := hpq.ennrealOfReal; have _ : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨hq1⟩
  rw [romegaBasis_coord, romegaCoordCLM_apply, abs_mul,
    abs_of_pos (inv_pos.2 x.interval.measure_pos)]
  have hholder := abs_lpDualPairing_le (p := ENNReal.ofReal p) (q := ENNReal.ofReal (p / (p - 1)))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (romegaHaarLp _ x.level x.interval) f.1
  rw [norm_romegaHaarLp Fact.out ENNReal.ofReal_ne_top, hq_toReal] at hholder
  have hinv_sum : (-1 : ℝ) + 1 / (p / (p - 1)) = -(1 / p) := by
    have := hpq.inv_add_inv_eq_one; simp only [one_div] at this ⊢; linarith
  have hpow : x.interval.measure⁻¹ * x.interval.measure ^ (1 / (p / (p - 1))) ≤
      (2 : ℝ) ^ ((x.level : ℝ) / p) := by
    rw [← Real.rpow_neg_one x.interval.measure, ← Real.rpow_add x.interval.measure_pos,
      hinv_sum, Real.rpow_neg x.interval.measure_pos.le, ← Real.inv_rpow x.interval.measure_pos.le]
    calc (x.interval.measure⁻¹) ^ (1 / p) ≤ ((2 : ℝ) ^ x.level) ^ (1 / p) := Real.rpow_le_rpow
            (inv_nonneg.2 x.interval.measure_pos.le) (inv_measure_le_two_pow x) (by positivity)
      _ = (2 : ℝ) ^ ((x.level : ℝ) / p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_one_div]
  calc x.interval.measure⁻¹ * _ ≤
    x.interval.measure⁻¹ * (x.interval.measure ^ (1 / (p / (p - 1))) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hholder (inv_nonneg.2 x.interval.measure_pos.le)
    _ = (x.interval.measure⁻¹ * x.interval.measure ^ (1 / (p / (p - 1)))) * ‖f‖ := by ring
    _ ≤ (2 : ℝ) ^ ((x.level : ℝ) / p) * ‖f‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg f)

end Papers.arxiv_2401_09583.BRS
