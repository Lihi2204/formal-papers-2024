module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.PicardTheorem
public import Papers.arxiv_2401_08479.VariationContent

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Metric-Tree Covering Numbers and Discretised $(p, r)$-Variation Equivalence

Formalization of Section 4 Proposition 4.6 and Corollary 4.7 from Gröger and Troscheit (*On
continuum real trees of circle
maps and their graphs*, `arXiv:2401.08479`) under standard Lean axioms.

## Main declarations

- `one_le_lowerBoxDim_circleTree_univ`: $1 \le \underline{\dim}_{\mathrm{B}} \mathcal{T}(f)$.
- `discretisedStepCount_le_two_mul_separatedCardNumber`,
  `discretisedStepCount_le_two_mul_diamCoveringNumber`,
  `discretisedPVariation_div_two_le_separatedCardNumber`,
  `discretisedPVariation_div_two_le_separatedCardNumber_half`,
  `discretisedPVariation_div_two_le_diamCoveringNumber`,
  `separatedCardNumber_sub_one_le_discretisedStepCount`,
  `separatedCardNumber_mul_rpow_le_four_rpow_discretisedPVariation`,
  `comparable_separatedCardNumber_discretisedPVariation`,
  `comparable_diamCoveringNumber_discretisedPVariation`: Proposition 4.6(1) bounds.
- `lowerBoxDim_circleTree_eq_max_one_lowerVariationIndex`,
  `lowerBoxDim_circleTree_eq_lowerVariationIndex`,
  `upperBoxDim_circleTree_eq_max_one_upperVariationIndex`,
  `upperBoxDim_circleTree_eq_upperVariationIndex`: Proposition 4.6(2) dimension identities.
- `doubling_comparable_separatedCardNumber_of_isDoublingWith`,
  `doubling_comparable_separatedCardNumber`, `doubling_comparable_diamCoveringNumber`:
  Corollary 4.7 uniform equivalence in doubling trees (`ContinuumTreeDuals.tex`, ll. 1023–1135).
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Lower Box-Counting Dimension Lower Bound for Nontrivial Circle Trees -/

/-- For every non-constant continuous circle map $f \in C(\mathbb{S}^1)$, the real tree
$\mathcal{T}(f)$ contains an isometric copy of a non-degenerate compact interval $[0, M]$
($M > 0$), so `1 ≤ Metric.lowerBoxDim (univ : Set (CircleTree f))`. -/
theorem one_le_lowerBoxDim_circleTree_univ {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    1 ≤ Metric.lowerBoxDim (univ : Set (CircleTree f)) := by
  let g := circleExcursion f; have hg := isExcursion_circleExcursion f
  obtain ⟨s₀, hs₀, t₀, ht₀, hst⟩ := (nontrivial_circleExcursion_iff f).mp hf
  obtain ⟨t₁, ht₁, hgt₁⟩ : ∃ t₁ ∈ Icc (0 : ℝ) 1, 0 < g t₁ := by
    by_cases hs : 0 < g s₀
    · exact ⟨s₀, hs₀, hs⟩
    · exact ⟨t₀, ht₀, lt_of_le_of_ne (hg.nonneg ht₀) fun ht0 ↦
        hst (by simpa [g, ht0] using le_antisymm (not_lt.mp hs) (hg.nonneg hs₀))⟩
  let M := g t₁
  let F : Icc (0 : ℝ) M → Set ℝ := fun h ↦ {t ∈ Icc (0 : ℝ) t₁ | g t ≤ h.1}
  have hF_ne : ∀ h, (F h).Nonempty := fun h ↦
    ⟨0, ⟨le_rfl, ht₁.1⟩, by simpa [g, hg.zero_eq] using h.2.1⟩
  have hF_comp : ∀ h, IsCompact (F h) := fun h ↦
    isCompact_Icc.inter_right (isClosed_le (continuous_circleExcursion f) continuous_const)
  let σ : Icc (0 : ℝ) M → ℝ := fun h ↦ sSup (F h)
  have hσ_mem : ∀ h, σ h ∈ F h := fun h ↦ (hF_comp h).sSup_mem (hF_ne h)
  have hσ_Icc : ∀ h, σ h ∈ Icc (0 : ℝ) 1 := fun h ↦ ⟨(hσ_mem h).1.1, (hσ_mem h).1.2.trans ht₁.2⟩
  have hσ_gt : ∀ h, ∀ z ∈ Ioc (σ h) t₁, h.1 < g z := fun h z hz ↦ by
    by_contra hle; exact hz.1.not_ge (le_csSup (hF_comp h).bddAbove
      ⟨⟨(hσ_mem h).1.1.trans hz.1.le, hz.2⟩, not_lt.mp hle⟩)
  have hσ_val : ∀ h, g (σ h) = h.1 := fun h ↦ le_antisymm (hσ_mem h).2 <| by
    by_contra! hlt
    have hσ_lt : σ h < t₁ := lt_of_le_of_ne (hσ_mem h).1.2 fun heq ↦
      hlt.not_ge (heq ▸ h.2.2)
    obtain ⟨δ, _, hball⟩ := Metric.continuous_iff.mp (continuous_circleExcursion f) (σ h)
      (h.1 - g (σ h)) (sub_pos.mpr hlt)
    let z := min t₁ (σ h + δ / 2); have hz_gt : σ h < z := lt_min hσ_lt (by linarith)
    have hz_dist : dist z (σ h) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]; linarith [min_le_right t₁ (σ h + δ / 2)]
    have hgz_lt : g z < h.1 := by
      have := hball z hz_dist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    exact (hσ_gt h z ⟨hz_gt, min_le_left _ _⟩).not_ge hgz_lt.le
  have hσ_mono : Monotone σ := fun _ _ h12 ↦
    csSup_le_csSup (hF_comp _).bddAbove (hF_ne _) fun _ ht ↦ ⟨ht.1, ht.2.trans h12⟩
  let γ : Icc (0 : ℝ) M → CircleTree f := fun h ↦ circleTreeProj f ⟨σ h, hσ_Icc h⟩
  have hγ_isom : Isometry γ := Isometry.of_dist_eq fun h₁ h₂ ↦ by
    wlog h12 : h₁ ≤ h₂ generalizing h₁ h₂
    · rw [dist_comm, this h₂ h₁ (le_of_not_ge h12), dist_comm]
    have hinf : Metric.contourInf g (σ h₁) (σ h₂) = h₁.1 := by
      refine le_antisymm (by simpa [g, hσ_val h₁] using
        Metric.contourInf_le_left hg.continuousOn (hσ_Icc h₁) (hσ_Icc h₂))
        (Metric.le_contourInf fun z hz ↦ ?_)
      rw [min_eq_left (hσ_mono h12), max_eq_right (hσ_mono h12)] at hz
      rcases eq_or_lt_of_le hz.1 with rfl | hz_gt
      · rw [hσ_val h₁]
      · exact (hσ_gt h₁ z ⟨hz_gt, hz.2.trans (hσ_mem h₂).1.2⟩).le
    rw [dist_circleTreeProj, Metric.contourDist_def, Subtype.dist_eq, Real.dist_eq]
    dsimp only [g] at hσ_val hinf ⊢; simp only [hσ_val, hinf]
    rw [abs_of_nonpos (sub_nonpos.mpr (Subtype.coe_le_coe.mpr h12))]; ring
  let Mnn : ℝ≥0 := ⟨M, hgt₁.le⟩
  let ψ : ℝ → CircleTree f := fun t ↦
    γ ⟨max 0 (min M (M * t)), le_max_left _ _, max_le hgt₁.le (min_le_left _ _)⟩
  have hψ_dist : ∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1,
      dist (ψ t₁) (ψ t₂) = M * dist t₁ t₂ := fun t₁ ht₁ t₂ ht₂ ↦ by
    have hclamp : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min M (M * t)) = M * t := fun t ht ↦ by
      rw [min_eq_right (mul_le_of_le_one_right hgt₁.le ht.2),
        max_eq_right (mul_nonneg hgt₁.le ht.1)]
    dsimp only [ψ]; rw [hγ_isom.dist_eq, Subtype.dist_eq]; dsimp only
    rw [hclamp t₁ ht₁, hclamp t₂ ht₂]
    dsimp only [M]
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hgt₁]
  have hM_nn : ENNReal.ofReal M = (Mnn : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := Mnn)
  have hM_pos : 0 < M := hgt₁
  have hψ_bilip : BiLipschitzOnWith Mnn⁻¹ Mnn ψ (Icc (0 : ℝ) 1) :=
    ⟨fun x₁ hx₁ x₂ hx₂ ↦ by
      rw [edist_dist, edist_dist, hψ_dist x₁ hx₁ x₂ hx₂, ENNReal.ofReal_mul hM_pos.le, hM_nn,
        ← mul_assoc, ← ENNReal.coe_mul,
        inv_mul_cancel₀ (show Mnn ≠ 0 from fun h ↦ hM_pos.ne' (congrArg NNReal.toReal h)),
        ENNReal.coe_one, one_mul],
     LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ (hψ_dist x₁ hx₁ x₂ hx₂).le⟩
  calc (1 : ℝ≥0∞) = Metric.lowerBoxDim (Icc (0 : ℝ) 1) := Metric.lowerBoxDim_Icc_zero_one.symm
    _ = Metric.lowerBoxDim (ψ '' Icc (0 : ℝ) 1) := hψ_bilip.lowerBoxDim_image.symm
    _ ≤ Metric.lowerBoxDim (univ : Set (CircleTree f)) := Metric.lowerBoxDim_mono (subset_univ _)

/-! ### 2. Private Covering and Separation Helpers -/

private lemma totallyBounded_circleTree_univ (f : C(UnitAddCircle, ℝ)) :
    TotallyBounded (univ : Set (CircleTree f)) :=
  (Metric.compactSpace_contourTree
    (hf := (isExcursion_circleExcursion f).continuousOn)).isCompact_univ.totallyBounded

private lemma card_le_diamCoveringNumber_half_of_le_dist {X : Type*} [MetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) {A : Finset X}
    (hAS : (A : Set X) ⊆ S) (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r ≤ dist x y) :
    A.card ≤ Metric.diamCoveringNumber (r / 2) S := by
  rcases Metric.hasDiamCover_diamCoveringNumber_of_totallyBounded hS (half_pos hr) with
    ⟨U, hU_cov, hU_diam⟩
  choose φ hφ using fun a : A ↦ mem_iUnion.mp (hU_cov (hAS a.2))
  have hinj : Function.Injective φ := fun a b hab ↦ by
    by_contra hne
    linarith [hA a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hne),
      (Metric.dist_le_diam_of_mem (hU_diam (φ a)).1 (hφ a) (hab ▸ hφ b)).trans
        (hU_diam (φ a)).2]
  simpa using Fintype.card_le_of_injective φ hinj

private lemma bddAbove_separatedCardSet {X : Type*} [MetricSpace X] {S : Set X}
    (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    BddAbove {n : ℕ | ∃ A : Finset X, (A : Set X) ⊆ S ∧
      IsStrictSeparated r (A : Set X) ∧ A.card = n} :=
  ⟨Metric.diamCoveringNumber (r / 2) S, fun _ ⟨_, hAS, hAsep, hcard⟩ ↦
    hcard ▸ card_le_diamCoveringNumber_half_of_le_dist hS hr hAS
      fun x hx y hy hne ↦ (hAsep x hx y hy hne).le⟩

private lemma exists_finset_isStrictSeparated_card_eq {X : Type*} [MetricSpace X] {S : Set X}
    (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    ∃ A : Finset X, (A : Set X) ⊆ S ∧ IsStrictSeparated r (A : Set X) ∧
      A.card = separatedCardNumber r S := by
  have hne : {n : ℕ | ∃ A : Finset X, (A : Set X) ⊆ S ∧
      IsStrictSeparated r (A : Set X) ∧ A.card = n}.Nonempty := ⟨0, ⟨∅, by simp, by simp, rfl⟩⟩
  exact Nat.sSup_mem hne (bddAbove_separatedCardSet hS hr)

private lemma separatedCardNumber_anti {X : Type*} [MetricSpace X] {S : Set X}
    (hS : TotallyBounded S) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    separatedCardNumber r₂ S ≤ separatedCardNumber r₁ S := by
  rw [separatedCardNumber_def]; refine csSup_le ⟨0, ⟨∅, by simp, by simp, rfl⟩⟩ ?_
  rintro _ ⟨A, hAS, hAsep, rfl⟩
  exact le_csSup (bddAbove_separatedCardSet hS hr₁)
    ⟨A, hAS, fun x hx y hy hne ↦ lt_of_le_of_lt h12 (hAsep x hx y hy hne), rfl⟩

private lemma separatedCardNumber_le_packingNumber_half {X : Type*} [MetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    (separatedCardNumber r S : ℕ∞) ≤ Metric.packingNumber (r / 2).toNNReal S := by
  rcases exists_finset_isStrictSeparated_card_eq hS hr with ⟨A, hAS, hAsep, hcard⟩
  have hAsep' : Metric.IsSeparated (r / 2).toNNReal (A : Set X) := fun x hx y hy hne ↦ by
    have hlt : r / 2 < dist x y := (half_lt_self hr).trans (hAsep x hx y hy hne)
    dsimp only; rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff ((half_pos hr).trans hlt)).mpr hlt
  calc (separatedCardNumber r S : ℕ∞) = (A : Set X).encard := by
        rw [← hcard, Set.encard_coe_eq_coe_finsetCard]
    _ ≤ Metric.packingNumber (r / 2).toNNReal S := hAsep'.encard_le_packingNumber hAS

private lemma coveringNumber_six_mul_le_separatedCardNumber {X : Type*} [MetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    Metric.coveringNumber (Real.toNNReal (6 * r)) S ≤ separatedCardNumber r S := by
  have h6r : 0 < Real.toNNReal (6 * r) := Real.toNNReal_pos.mpr (mul_pos (by norm_num) hr)
  calc Metric.coveringNumber (Real.toNNReal (6 * r)) S
      ≤ (Metric.diamCoveringNumber ((Real.toNNReal (6 * r) : ℝ)) S : ℕ∞) :=
        Metric.coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded h6r hS
    _ = (Metric.diamCoveringNumber (6 * r) S : ℕ∞) := by
        rw [Real.coe_toNNReal (6 * r) (by positivity)]
    _ ≤ (separatedCardNumber r S : ℕ∞) := by
        exact_mod_cast ((diamCoveringNumber_le_openBallCoveringNumber_half hS
          (mul_pos (by norm_num) hr)).trans_eq (by congr 1; ring)).trans
          ((openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hS hr).trans
            (disjointClosedBallNumber_le_separatedCardNumber hS hr))

/-! ### 3. Proposition 4.6(1): Finite-Scale and Asymptotic Tree-Variation Equivalence -/

private lemma exists_pos_lt_forall {ι : Type*} [Finite ι] (φ : ι → ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ ∀ p : ι, 0 < φ p → δ < φ p := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hind : ∀ s : Finset ι, ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ ∀ p ∈ s, 0 < φ p → δ < φ p := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨b / 2, half_pos hb, half_lt_self hb, by simp⟩
    | insert a s _ ih =>
      obtain ⟨δ, hδ0, hδb, hδs⟩ := ih
      by_cases hφ : 0 < φ a
      · refine ⟨min δ (φ a / 2), lt_min hδ0 (half_pos hφ), (min_le_left _ _).trans_lt hδb, ?_⟩
        intro p hp hp0
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hps
        · exact (min_le_right _ _).trans_lt (half_lt_self hp0)
        · exact (min_le_left _ _).trans_lt (hδs p hps hp0)
      · refine ⟨δ, hδ0, hδb, fun p hp hp0 ↦ ?_⟩
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hps
        · exact absurd hp0 hφ
        · exact hδs p hps hp0
  obtain ⟨δ, hδ0, hδb, hδs⟩ := hind Finset.univ
  exact ⟨δ, hδ0, hδb, fun p ↦ hδs p (Finset.mem_univ p)⟩

private lemma exists_step_strictSeparated_pair (f : C(UnitAddCircle, ℝ)) {r : ℝ} (hr : 0 < r) :
    ∃ A B : Finset (CircleTree f),
      discretisedStepCount r (circleExcursion f) ≤ A.card + B.card ∧
      IsStrictSeparated r (A : Set (CircleTree f)) ∧
      IsStrictSeparated r (B : Set (CircleTree f)) := by
  classical
  let g := circleExcursion f
  have hg := isExcursion_circleExcursion f
  let m := discretisedStepCount r g
  obtain ⟨x, hx_mono, hx_step⟩ := hasDiscretisedStepPartition_iff.mp
    (exists_hasDiscretisedStepPartition_of_continuousOn hr hg.continuousOn)
  let U := (Finset.univ : Finset (Fin m)).filter fun i ↦ g (x i.succ).1 = g (x i.castSucc).1 + r
  let V := (Finset.univ : Finset (Fin m)).filter fun i ↦ g (x i.castSucc).1 = g (x i.succ).1 + r
  have huniv_sub : (Finset.univ : Finset (Fin m)) ⊆ U ∪ V := fun i _ ↦ by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases (abs_eq hr.le).mp (hx_step i) with hup | hdn
    · exact Or.inl ⟨Finset.mem_univ i, by linarith⟩
    · exact Or.inr ⟨Finset.mem_univ i, by linarith⟩
  have hm_le : m ≤ U.card + V.card := (Finset.card_fin m).symm.trans_le
    ((Finset.card_le_card huniv_sub).trans (Finset.card_union_le U V))
  let φGap : Bool × Fin m × Fin m → ℝ := fun
    | (true, i, j) => (g (x i.succ).1 - (g (x j.succ).1 - r)) / 2
    | (false, i, j) => (g (x j.castSucc).1 - (g (x i.castSucc).1 - r)) / 2
  obtain ⟨δ, hδ0, hδ_lt, hδ_gap⟩ := exists_pos_lt_forall φGap (half_pos hr)
  have hε_bound : ∀ y : Icc (0 : ℝ) 1, 0 < δ / (1 + g y.1) ∧ δ / (1 + g y.1) ≤ δ ∧
      δ / (1 + g y.1) < r := fun y ↦ by
    have hgy : 0 ≤ g y.1 := hg.nonneg y.2
    refine ⟨div_pos hδ0 (by linarith), div_le_self hδ0.le (by linarith), ?_⟩
    exact (div_le_self hδ0.le (by linarith)).trans_lt (hδ_lt.trans (half_lt_self hr))
  have hex_zU : ∀ i ∈ U, ∃ z : Icc (0 : ℝ) 1,
      z.1 ∈ Icc (x i.castSucc).1 (x i.succ).1 ∧
      g z.1 = g (x i.succ).1 - δ / (1 + g (x i.succ).1) := fun i hi ↦ by
    have hstep := (Finset.mem_filter.mp hi).2
    have hbd := hε_bound (x i.succ)
    have hle_ab : (x i.castSucc).1 ≤ (x i.succ).1 :=
      Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.castSucc_le_succ i))
    have hmem : g (x i.succ).1 - δ / (1 + g (x i.succ).1) ∈
        Icc (g (x i.castSucc).1) (g (x i.succ).1) :=
      ⟨by linarith [hstep, hbd.2.2], by linarith [hbd.1]⟩
    obtain ⟨z, hz_mem, hgz⟩ := intermediate_value_Icc hle_ab
      (hg.continuousOn.mono (Icc_subset_Icc (x i.castSucc).2.1 (x i.succ).2.2)) hmem
    exact ⟨⟨z, (x i.castSucc).2.1.trans hz_mem.1, hz_mem.2.trans (x i.succ).2.2⟩, hz_mem, hgz⟩
  have hex_zV : ∀ i ∈ V, ∃ z : Icc (0 : ℝ) 1,
      z.1 ∈ Icc (x i.castSucc).1 (x i.succ).1 ∧
      g z.1 = g (x i.castSucc).1 - δ / (1 + g (x i.castSucc).1) := fun i hi ↦ by
    have hstep := (Finset.mem_filter.mp hi).2
    have hbd := hε_bound (x i.castSucc)
    have hle_ab : (x i.castSucc).1 ≤ (x i.succ).1 :=
      Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.castSucc_le_succ i))
    have hmem : g (x i.castSucc).1 - δ / (1 + g (x i.castSucc).1) ∈
        Icc (g (x i.succ).1) (g (x i.castSucc).1) :=
      ⟨by linarith [hstep, hbd.2.2], by linarith [hbd.1]⟩
    obtain ⟨z, hz_mem, hgz⟩ := intermediate_value_Icc' hle_ab
      (hg.continuousOn.mono (Icc_subset_Icc (x i.castSucc).2.1 (x i.succ).2.2)) hmem
    exact ⟨⟨z, (x i.castSucc).2.1.trans hz_mem.1, hz_mem.2.trans (x i.succ).2.2⟩, hz_mem, hgz⟩
  let zU : Fin m → Icc (0 : ℝ) 1 := fun i ↦ if hi : i ∈ U then (hex_zU i hi).choose else x i.succ
  let zV : Fin m → Icc (0 : ℝ) 1 :=
    fun i ↦ if hi : i ∈ V then (hex_zV i hi).choose else x i.castSucc
  have hzU_spec : ∀ i ∈ U, (zU i).1 ∈ Icc (x i.castSucc).1 (x i.succ).1 ∧
      g (zU i).1 = g (x i.succ).1 - δ / (1 + g (x i.succ).1) := fun i hi ↦ by
    simpa [zU, hi] using (hex_zU i hi).choose_spec
  have hzV_spec : ∀ i ∈ V, (zV i).1 ∈ Icc (x i.castSucc).1 (x i.succ).1 ∧
      g (zV i).1 = g (x i.castSucc).1 - δ / (1 + g (x i.castSucc).1) := fun i hi ↦ by
    simpa [zV, hi] using (hex_zV i hi).choose_spec
  let φU : Fin m → CircleTree f := fun i ↦ circleTreeProj f (zU i)
  let φV : Fin m → CircleTree f := fun i ↦ circleTreeProj f (zV i)
  have hU_dist : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → r < dist (φU i) (φU j) := by
    intro i hi j hj hne
    wlog hij : i < j generalizing i j
    · rw [dist_comm]; exact this j hj i hi hne.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
    have hstep_j := (Finset.mem_filter.mp hj).2
    have hzi := hzU_spec i hi
    have hzj := hzU_spec j hj
    have hij_le : (x i.succ).1 ≤ (x j.castSucc).1 :=
      Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))
    have horder : (zU i).1 ≤ (zU j).1 := hzi.1.2.trans (hij_le.trans hzj.1.1)
    have hIcc_ij : Icc (zU i).1 (zU j).1 = Icc (min (zU i).1 (zU j).1) (max (zU i).1 (zU j).1) := by
      rw [min_eq_left horder, max_eq_right horder]
    have hinf_z : Metric.contourInf g (zU i).1 (zU j).1 ≤ g (zU i).1 :=
      Metric.contourInf_le_left hg.continuousOn (zU i).2 (zU j).2
    have hinf_a : Metric.contourInf g (zU i).1 (zU j).1 ≤ g (x j.castSucc).1 :=
      Metric.contourInf_le_of_mem_Icc hg.continuousOn (zU i).2 (zU j).2
        (hIcc_ij ▸ ⟨hzi.1.2.trans hij_le, hzj.1.1⟩)
    dsimp only [φU]
    rw [dist_circleTreeProj, Metric.contourDist_def]
    dsimp only [g] at hstep_j hinf_z hinf_a hzi hzj ⊢
    rcases le_or_gt (g (x i.succ).1) (g (x j.succ).1 - r) with hle | hlt
    · have hlt_g : g (x i.succ).1 < g (x j.succ).1 := by linarith
      have hε_lt : δ / (1 + g (x j.succ).1) < δ / (1 + g (x i.succ).1) :=
        div_lt_div_of_pos_left hδ0 (by linarith [hg.nonneg (x i.succ).2]) (by linarith)
      linarith [hzi.2, hzj.2, hinf_z]
    · have hgap := hδ_gap (true, i, j) (by dsimp [φGap]; linarith)
      dsimp [φGap] at hgap
      have hεi := (hε_bound (x i.succ)).2.1
      have hεj := (hε_bound (x j.succ)).2.1
      linarith [hzi.2, hzj.2, hinf_a, hstep_j]
  have hV_dist : ∀ i ∈ V, ∀ j ∈ V, i ≠ j → r < dist (φV i) (φV j) := by
    intro i hi j hj hne
    wlog hij : i < j generalizing i j
    · rw [dist_comm]; exact this j hj i hi hne.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
    have hstep_i := (Finset.mem_filter.mp hi).2
    have hzi := hzV_spec i hi
    have hzj := hzV_spec j hj
    have hij_le : (x i.succ).1 ≤ (x j.castSucc).1 :=
      Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))
    have horder : (zV i).1 ≤ (zV j).1 := hzi.1.2.trans (hij_le.trans hzj.1.1)
    have hIcc_ij : Icc (zV i).1 (zV j).1 = Icc (min (zV i).1 (zV j).1) (max (zV i).1 (zV j).1) := by
      rw [min_eq_left horder, max_eq_right horder]
    have hinf_z : Metric.contourInf g (zV i).1 (zV j).1 ≤ g (zV j).1 :=
      Metric.contourInf_le_right hg.continuousOn (zV i).2 (zV j).2
    have hinf_b : Metric.contourInf g (zV i).1 (zV j).1 ≤ g (x i.succ).1 :=
      Metric.contourInf_le_of_mem_Icc hg.continuousOn (zV i).2 (zV j).2
        (hIcc_ij ▸ ⟨hzi.1.2, hij_le.trans hzj.1.1⟩)
    dsimp only [φV]
    rw [dist_circleTreeProj, Metric.contourDist_def]
    dsimp only [g] at hstep_i hinf_z hinf_b hzi hzj ⊢
    rcases le_or_gt (g (x j.castSucc).1) (g (x i.castSucc).1 - r) with hle | hlt
    · have hlt_g : g (x j.castSucc).1 < g (x i.castSucc).1 := by linarith
      have hε_lt : δ / (1 + g (x i.castSucc).1) < δ / (1 + g (x j.castSucc).1) :=
        div_lt_div_of_pos_left hδ0 (by linarith [hg.nonneg (x j.castSucc).2]) (by linarith)
      linarith [hzi.2, hzj.2, hinf_z]
    · have hgap := hδ_gap (false, i, j) (by dsimp [φGap]; linarith)
      dsimp [φGap] at hgap
      have hεi := (hε_bound (x i.castSucc)).2.1
      have hεj := (hε_bound (x j.castSucc)).2.1
      linarith [hzi.2, hzj.2, hinf_b, hstep_i]
  have hinj : ∀ {W : Finset (Fin m)} {φ : Fin m → CircleTree f},
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → r < dist (φ i) (φ j)) → Set.InjOn φ (W : Set (Fin m)) :=
    fun hW i hi j hj heq ↦ by
      by_contra hne; have := hW i hi j hj hne; rw [heq, dist_self] at this; linarith
  refine ⟨U.image φU, V.image φV, ?_, ?_, ?_⟩
  · simpa only [Finset.card_image_of_injOn (hinj hU_dist),
      Finset.card_image_of_injOn (hinj hV_dist)] using hm_le
  · rintro _ hx _ hy hne; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hU_dist i hi j hj fun h ↦ hne (h ▸ rfl)
  · rintro _ hx _ hy hne; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hV_dist i hi j hj fun h ↦ hne (h ▸ rfl)

private lemma separatedCardNumber_le_diamCoveringNumber {X : Type*} [MetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    separatedCardNumber r S ≤ Metric.diamCoveringNumber r S := by
  obtain ⟨A, hAS, hAsep, hcard⟩ := exists_finset_isStrictSeparated_card_eq hS hr
  obtain ⟨U, hU_cov, hU_diam⟩ := Metric.hasDiamCover_diamCoveringNumber_of_totallyBounded hS hr
  choose φ hφ using fun a : A ↦ mem_iUnion.mp (hU_cov (hAS a.2))
  have hinj : Function.Injective φ := fun a b hab ↦ by
    by_contra hne
    have hlt : r < dist a.1 b.1 := hAsep a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hne)
    have hle : dist a.1 b.1 ≤ r :=
      (Metric.dist_le_diam_of_mem (hU_diam (φ a)).1 (hφ a) (hab ▸ hφ b)).trans (hU_diam (φ a)).2
    linarith
  rw [← hcard]
  simpa using Fintype.card_le_of_injective φ hinj

/-- The discretised step count at scale $r > 0$ is bounded by twice the strict
$r$-separation number of $\mathcal{T}(f)$. -/
theorem discretisedStepCount_le_two_mul_separatedCardNumber (f : C(UnitAddCircle, ℝ))
    {r : ℝ} (hr : 0 < r) :
    discretisedStepCount r (circleExcursion f) ≤
      2 * separatedCardNumber r (univ : Set (CircleTree f)) := by
  obtain ⟨A, B, hm_le, hA_sep, hB_sep⟩ := exists_step_strictSeparated_pair f hr
  have hbdd := bddAbove_separatedCardSet (totallyBounded_circleTree_univ f) hr
  have hA_le : A.card ≤ separatedCardNumber r (univ : Set (CircleTree f)) :=
    le_csSup hbdd ⟨A, subset_univ _, hA_sep, rfl⟩
  have hB_le : B.card ≤ separatedCardNumber r (univ : Set (CircleTree f)) :=
    le_csSup hbdd ⟨B, subset_univ _, hB_sep, rfl⟩
  omega

/-- The discretised step count at scale $r > 0$ is bounded by twice the
$r$-diameter covering number of $\mathcal{T}(f)$. -/
theorem discretisedStepCount_le_two_mul_diamCoveringNumber (f : C(UnitAddCircle, ℝ))
    {r : ℝ} (hr : 0 < r) :
    discretisedStepCount r (circleExcursion f) ≤
      2 * Metric.diamCoveringNumber r (univ : Set (CircleTree f)) :=
  (discretisedStepCount_le_two_mul_separatedCardNumber f hr).trans
    (Nat.mul_le_mul_left 2 (separatedCardNumber_le_diamCoveringNumber
      (totallyBounded_circleTree_univ f) hr))

/-- Half of the discretised $(p, r)$-variation is bounded above by the strict
$r$-separation number of $\mathcal{T}(f)$ times $r^p$. -/
theorem discretisedPVariation_div_two_le_separatedCardNumber (f : C(UnitAddCircle, ℝ))
    {p r : ℝ} (hr : 0 < r) :
    discretisedPVariation p r f / 2 ≤
      (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p := by
  rw [discretisedPVariation_def, discretisedPVariationOn_def, div_le_iff₀ two_pos]
  have hcount : (discretisedStepCount r (circleExcursion f) : ℝ) ≤
      2 * (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) :=
    mod_cast discretisedStepCount_le_two_mul_separatedCardNumber f hr
  nlinarith [Real.rpow_nonneg hr.le p]

/-- Half of the discretised $(p, r)$-variation is bounded above by the strict
$(r / 2)$-separation number of $\mathcal{T}(f)$ times $r^p$. -/
theorem discretisedPVariation_div_two_le_separatedCardNumber_half (f : C(UnitAddCircle, ℝ))
    {p r : ℝ} (hr : 0 < r) :
    discretisedPVariation p r f / 2 ≤
      (separatedCardNumber (r / 2) (univ : Set (CircleTree f)) : ℝ) * r ^ p := by
  have hanti : (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) ≤
      (separatedCardNumber (r / 2) (univ : Set (CircleTree f)) : ℝ) :=
    Nat.cast_le.mpr (separatedCardNumber_anti (totallyBounded_circleTree_univ f) (half_pos hr)
      (half_le_self hr.le))
  exact (discretisedPVariation_div_two_le_separatedCardNumber f hr).trans
    (mul_le_mul_of_nonneg_right hanti (Real.rpow_nonneg hr.le p))

/-- Half of the discretised $(p, r)$-variation is bounded above by the $r$-diameter covering
number of $\mathcal{T}(f)$ times $r^p$. -/
theorem discretisedPVariation_div_two_le_diamCoveringNumber (f : C(UnitAddCircle, ℝ))
    {p r : ℝ} (hr : 0 < r) :
    discretisedPVariation p r f / 2 ≤
      (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p := by
  rw [discretisedPVariation_def, discretisedPVariationOn_def, div_le_iff₀ two_pos]
  have hcount : (discretisedStepCount r (circleExcursion f) : ℝ) ≤
      2 * (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) :=
    mod_cast discretisedStepCount_le_two_mul_diamCoveringNumber f hr
  nlinarith [Real.rpow_nonneg hr.le p]

/-- Every strictly $r$-separated finite subset of $\mathcal{T}(f)$ has cardinality at most
`discretisedStepCount (r / 4) (circleExcursion f) + 1`. -/
theorem separatedCardNumber_sub_one_le_discretisedStepCount (f : C(UnitAddCircle, ℝ))
    {r : ℝ} (hr : 0 < r) :
    separatedCardNumber r (univ : Set (CircleTree f)) - 1 ≤
      discretisedStepCount (r / 4) (circleExcursion f) := by
  classical
  let g := circleExcursion f; have hg := isExcursion_circleExcursion f
  obtain ⟨A, _, hA_sep, hA_card⟩ :=
    exists_finset_isStrictSeparated_card_eq (totallyBounded_circleTree_univ f) hr
  rw [← hA_card]
  let xPt : CircleTree f → Icc (0 : ℝ) 1 := fun c ↦
    (Metric.surjective_contourTreeMk hg.continuousOn c).choose
  have hxPt_proj : ∀ c : CircleTree f, circleTreeProj f (xPt c) = c := fun c ↦
    (circleTreeProj_def f _).symm ▸ (Metric.surjective_contourTreeMk hg.continuousOn c).choose_spec
  have hxPt_inj : Set.InjOn (fun c ↦ (xPt c).1) (A : Set (CircleTree f)) := fun c _ d _ hcd ↦ by
    rw [← hxPt_proj c, ← hxPt_proj d, Subtype.ext hcd]
  let X : Finset ℝ := A.image (fun c ↦ (xPt c).1)
  have hX_card : X.card = A.card := Finset.card_image_of_injOn hxPt_inj
  let e : Fin A.card ↪o ℝ := X.orderEmbOfFin hX_card
  have hc_of : ∀ i : Fin A.card, ∃ c ∈ A, (xPt c).1 = e i := fun i ↦
    Finset.mem_image.mp (X.orderEmbOfFin_mem hX_card i)
  have he_Icc : ∀ i : Fin A.card, e i ∈ Icc (0 : ℝ) 1 := fun i ↦
    (hc_of i).choose_spec.2 ▸ (xPt (hc_of i).choose).2
  let cPt : Fin A.card → CircleTree f := fun i ↦ (hc_of i).choose
  have hcPt_proj : ∀ i : Fin A.card, circleTreeProj f ⟨e i, he_Icc i⟩ = cPt i := fun i ↦ by
    rw [show (⟨e i, he_Icc i⟩ : Icc (0 : ℝ) 1) = xPt (cPt i) from
      Subtype.ext (hc_of i).choose_spec.2.symm, hxPt_proj]
  let m := A.card - 1
  have hex_z : ∀ k : Fin m, ∃ z ∈ Icc (e ⟨k.1, by omega⟩) (e ⟨k.1 + 1, by omega⟩),
      g z = Metric.contourInf g (e ⟨k.1, by omega⟩) (e ⟨k.1 + 1, by omega⟩) := fun k ↦ by
    have hlt := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1) :
      (⟨k.1, by omega⟩ : Fin A.card) < ⟨k.1 + 1, by omega⟩)
    obtain ⟨z, hz_mem, hgz⟩ := Metric.exists_mem_Icc_eq_contourInf hg.continuousOn
      (he_Icc ⟨k.1, by omega⟩) (he_Icc ⟨k.1 + 1, by omega⟩)
    rw [min_eq_left hlt.le, max_eq_right hlt.le] at hz_mem; exact ⟨z, hz_mem, hgz⟩
  let zPt : Fin m → ℝ := fun k ↦ (hex_z k).choose
  have hz_mem : ∀ k : Fin m, zPt k ∈ Icc (e ⟨k.1, by omega⟩) (e ⟨k.1 + 1, by omega⟩) :=
    fun k ↦ (hex_z k).choose_spec.1
  have hz_Icc : ∀ k : Fin m, zPt k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨(he_Icc ⟨k.1, by omega⟩).1.trans (hz_mem k).1,
      (hz_mem k).2.trans (he_Icc ⟨k.1 + 1, by omega⟩).2⟩
  let a : Fin m → Icc (0 : ℝ) 1 := fun k ↦ if r / 2 ≤ g (e ⟨k.1, by omega⟩) - g (zPt k)
    then ⟨e ⟨k.1, by omega⟩, he_Icc _⟩ else ⟨zPt k, hz_Icc k⟩
  let b : Fin m → Icc (0 : ℝ) 1 := fun k ↦ if r / 2 ≤ g (e ⟨k.1, by omega⟩) - g (zPt k)
    then ⟨zPt k, hz_Icc k⟩ else ⟨e ⟨k.1 + 1, by omega⟩, he_Icc _⟩
  have hab : ∀ k : Fin m, (a k).1 ≤ (b k).1 := fun k ↦ by
    dsimp only [a, b]; split_ifs <;> [exact (hz_mem k).1; exact (hz_mem k).2]
  have hsep : ∀ k : Fin m, ∀ hk : k.1 + 1 < m, (b k).1 ≤ (a ⟨k.1 + 1, hk⟩).1 := fun k hk ↦
    le_trans (by dsimp only [b]; split_ifs <;> [exact (hz_mem k).2; exact le_rfl])
      (by dsimp only [a]; split_ifs <;> [exact le_rfl; exact (hz_mem ⟨k.1 + 1, hk⟩).1])
  have hvar : ∀ k : Fin m, r / 2 ≤ |g (b k).1 - g (a k).1| := fun k ↦ by
    let i₀ : Fin A.card := ⟨k.1, by omega⟩; let i₁ : Fin A.card := ⟨k.1 + 1, by omega⟩
    have hne_c : cPt i₀ ≠ cPt i₁ := fun h ↦
      (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))).ne
        (by rw [← (hc_of i₀).choose_spec.2, ← (hc_of i₁).choose_spec.2]
            exact congrArg (fun c ↦ (xPt c).1) h)
    have hdist_gt : r < dist (cPt i₀) (cPt i₁) :=
      hA_sep (cPt i₀) (hc_of i₀).choose_spec.1 (cPt i₁) (hc_of i₁).choose_spec.1 hne_c
    rw [← hcPt_proj i₀, ← hcPt_proj i₁, dist_circleTreeProj, Metric.contourDist_def] at hdist_gt
    have hz_k := (hex_z k).choose_spec.2
    have hsum_gt : r < (g (e i₀) - g (zPt k)) + (g (e i₁) - g (zPt k)) := by
      dsimp only [g, i₀, i₁] at hdist_gt hz_k ⊢; linarith
    dsimp only [a, b]; split_ifs with hleft
    · rw [abs_sub_comm]; exact hleft.trans (le_abs_self _)
    · exact (by linarith : r / 2 ≤ g (e i₁) - g (zPt k)).trans (le_abs_self _)
  have hpart := exists_exact_half_step_of_disjoint_intervals hg.continuousOn (half_pos hr)
    a b hab hsep hvar
  rw [show r / 2 / 2 = r / 4 by ring] at hpart
  exact hpart.le_discretisedStepCount (by positivity) hg.continuousOn

/-- Finite-scale upper comparison bound between tree separation counts and discretised
$(p, r)$-variation:
`separatedCardNumber r univ * r ^ p ≤ 4 ^ p * discretisedPVariation p (r / 4) f + r ^ p`. -/
theorem separatedCardNumber_mul_rpow_le_four_rpow_discretisedPVariation
    (f : C(UnitAddCircle, ℝ)) {p r : ℝ} (hr : 0 < r) :
    (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ≤
      4 ^ p * discretisedPVariation p (r / 4) f + r ^ p := by
  have hcount : (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) ≤
      (discretisedStepCount (r / 4) (circleExcursion f) : ℝ) + 1 := by
    have h := separatedCardNumber_sub_one_le_discretisedStepCount f hr; exact_mod_cast (by omega :
      separatedCardNumber r (univ : Set (CircleTree f)) ≤
        discretisedStepCount (r / 4) (circleExcursion f) + 1)
  have hr_split : r ^ p = 4 ^ p * (r / 4) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by positivity), show (4 : ℝ) * (r / 4) = r by ring]
  rw [discretisedPVariation_def, discretisedPVariationOn_def]
  calc (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p
      ≤ ((discretisedStepCount (r / 4) (circleExcursion f) : ℝ) + 1) * r ^ p :=
        mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hr.le p)
    _ = 4 ^ p * ((discretisedStepCount (r / 4) (circleExcursion f) : ℝ) * (r / 4) ^ p) + r ^ p := by
        rw [add_mul, one_mul, hr_split]; ring

/-- Asymptotic equivalence of tree separation counts and discretised $(p, r)$-variation as
$r \to 0^+$ at exact scale $r$. -/
theorem comparable_separatedCardNumber_discretisedPVariation {f : C(UnitAddCircle, ℝ)}
    {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      discretisedPVariation p r f / 2 - ε ≤
        (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ∧
      (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ≤
        4 ^ p * discretisedPVariation p (r / 4) f + ε := by
  refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε (1 / p), fun r ⟨hr0, hr_lt⟩ ↦ ⟨?_, ?_⟩⟩
  · linarith [discretisedPVariation_div_two_le_separatedCardNumber f (p := p) hr0]
  · have hrp_lt : r ^ p < ε := by
      calc r ^ p < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow hr0.le hr_lt hp
        _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    linarith [separatedCardNumber_mul_rpow_le_four_rpow_discretisedPVariation f (p := p) hr0]

private lemma diamCoveringNumber_le_separatedCardNumber_half {X : Type*} [MetricSpace X]
    {S : Set X} (hS : TotallyBounded S) {r : ℝ} (hr : 0 < r) :
    Metric.diamCoveringNumber r S ≤ separatedCardNumber (r / 2) S := by
  classical
  obtain ⟨A, hAS, hA_sep, hcard⟩ :=
    exists_finset_isStrictSeparated_card_eq hS (half_pos hr)
  have hcov : S ⊆ ⋃ a ∈ A, Metric.closedBall a (r / 2) := by
    intro x hx
    by_contra hnot
    have hins : IsStrictSeparated (r / 2) ((insert x A : Finset X) : Set X) := by
      intro u hu v hv huv
      rw [Finset.coe_insert, mem_insert_iff] at hu hv
      rcases hu with rfl | huA <;> rcases hv with rfl | hvA
      · exact (huv rfl).elim
      · exact not_le.mp fun hle ↦ hnot (mem_iUnion₂.mpr ⟨v, hvA, Metric.mem_closedBall.mpr hle⟩)
      · exact not_le.mp fun hle ↦ hnot <| mem_iUnion₂.mpr
          ⟨u, huA, Metric.mem_closedBall.mpr (dist_comm u v ▸ hle)⟩
      · exact hA_sep u huA v hvA huv
    by_cases hxA : x ∈ A
    · exact hnot (mem_iUnion₂.mpr ⟨x, hxA, Metric.mem_closedBall_self (half_pos hr).le⟩)
    · have hle : (insert x A).card ≤ separatedCardNumber (r / 2) S :=
        le_csSup (bddAbove_separatedCardSet hS (half_pos hr))
          ⟨insert x A, by rw [Finset.coe_insert]; exact insert_subset_iff.mpr ⟨hx, hAS⟩, hins, rfl⟩
      rw [Finset.card_insert_of_notMem hxA, hcard] at hle
      omega
  let e := A.equivFin
  have hdiam : Metric.HasDiamCover r S A.card := by
    refine ⟨fun i ↦ Metric.closedBall (e.symm i).1 (r / 2), fun x hx ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨a, haA, hxa⟩ := mem_iUnion₂.mp (hcov hx)
      exact mem_iUnion.mpr ⟨e ⟨a, haA⟩, by simpa using hxa⟩
    · exact ⟨Metric.isBounded_closedBall,
        (Metric.diam_closedBall (half_pos hr).le).trans_eq (by ring)⟩
  exact (Metric.diamCoveringNumber_le_of_hasDiamCover hdiam).trans_eq hcard

/-- Asymptotic equivalence between diameter covering counts $N_r(\mathcal{T}(f))$ and
discretised $(p, r)$-variation as $r \to 0^+$ at exact scale $r$ (with $(8^p, r / 8)$
upper bound). -/
theorem comparable_diamCoveringNumber_discretisedPVariation {f : C(UnitAddCircle, ℝ)}
    {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      discretisedPVariation p r f / 2 - ε ≤
        (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ∧
      (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ≤
        8 ^ p * discretisedPVariation p (r / 8) f + ε := by
  refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε (1 / p), fun r ⟨hr0, hr_lt⟩ ↦ ⟨?_, ?_⟩⟩
  · linarith [discretisedPVariation_div_two_le_diamCoveringNumber f (p := p) hr0]
  · have hcov_le : (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) ≤
        (separatedCardNumber (r / 2) (univ : Set (CircleTree f)) : ℝ) :=
      Nat.cast_le.mpr (diamCoveringNumber_le_separatedCardNumber_half
        (totallyBounded_circleTree_univ f) hr0)
    have hsep := separatedCardNumber_mul_rpow_le_four_rpow_discretisedPVariation f (p := p)
      (half_pos hr0)
    have hr_pow : r ^ p = 2 ^ p * (r / 2) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity), show (2 : ℝ) * (r / 2) = r by ring]
    have h8_pow : (2 : ℝ) ^ p * 4 ^ p = 8 ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hrp_lt : r ^ p < ε := by
      calc r ^ p < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow hr0.le hr_lt hp
        _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    calc (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p
        ≤ (separatedCardNumber (r / 2) (univ : Set (CircleTree f)) : ℝ) * r ^ p :=
          mul_le_mul_of_nonneg_right hcov_le (Real.rpow_nonneg hr0.le p)
      _ = 2 ^ p * ((separatedCardNumber (r / 2) (univ : Set (CircleTree f)) : ℝ) *
            (r / 2) ^ p) := by rw [hr_pow]; ring
      _ ≤ 2 ^ p * (4 ^ p * discretisedPVariation p (r / 2 / 4) f + (r / 2) ^ p) :=
          mul_le_mul_of_nonneg_left hsep (by positivity)
      _ = 8 ^ p * discretisedPVariation p (r / 8) f + r ^ p := by
          rw [show r / 2 / 4 = r / 8 by ring, mul_add, ← mul_assoc, h8_pow, ← hr_pow]
      _ ≤ 8 ^ p * discretisedPVariation p (r / 8) f + ε := by linarith

/-! ### 4. Proposition 4.6(2): Box Dimensions Equal Variation Indices -/

/-- For every non-constant continuous circle map $f \in C(\mathbb{S}^1)$, the lower box-counting
dimension of $\mathcal{T}(f)$ equals $\max(1, \underline{I}(f))$. -/
theorem lowerBoxDim_circleTree_eq_max_one_lowerVariationIndex {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    Metric.lowerBoxDim (univ : Set (CircleTree f)) = max 1 (lowerVariationIndex f) := by
  let T := CircleTree f
  have hT_tb : TotallyBounded (univ : Set T) := totallyBounded_circleTree_univ f
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨p, _, hp_gt, hp_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨s, _, hs_gt, hs_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp_lt
    have hp1 : 1 < p := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp
      (by rw [ENNReal.ofReal_one]; exact (le_max_left 1 _).trans_lt hp_gt)
    have hp_pos : 0 < p := zero_lt_one.trans hp1
    have hps : p < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hp_pos.le).mp hs_gt
    have hs_pos : 0 < s := hp_pos.trans hps
    have hfreq_var : ∃ᶠ r in 𝓝[>] 0, ENNReal.ofReal (discretisedPVariation p r f) < 1 := by
      have hz := lowerVariationContent_eq_zero_of_gt_index hp_gt ENNReal.ofReal_lt_top
      rw [lowerVariationContent_def, ENNReal.toReal_ofReal hp_pos.le] at hz
      exact frequently_lt_of_liminf_lt (by isBoundedDefault) (by rw [hz]; exact zero_lt_one)
    let N : ℝ → ℕ := fun r ↦ separatedCardNumber (4 * r) (univ : Set T)
    have hev_log : ∀ᶠ r in 𝓝[>] 0,
        ENNReal.ofReal s < ENNReal.ofReal (Real.log (N r : ℝ) / (-Real.log r)) := by
      refine eventually_lt_of_lt_liminf (hs_lt.trans_le ?_) (by isBoundedDefault)
      refine Metric.lowerBoxDim_le_liminf_log_div_neg_log hT_tb.isBounded
        (c := 24) (r₀ := 1) (by norm_num) one_pos fun r hr ↦ ?_
      rw [show (24 : ℝ) * r = 6 * (4 * r) by ring]
      exact coveringNumber_six_mul_le_separatedCardNumber hT_tb (mul_pos (by norm_num) hr.1)
    have hev_pow : ∀ᶠ r in 𝓝[>] 0, (2 : ℝ) < r ^ (p - s) := by
      refine (((tendsto_rpow_atTop (sub_pos.mpr hps)).comp tendsto_inv_nhdsGT_zero).congr'
        ?_).eventually (eventually_gt_atTop (2 : ℝ))
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      dsimp only [Function.comp_apply]; rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_sub]
    obtain ⟨r, hr_var, hr_log, hr_pow, hr_pos, hr_lt1⟩ :=
      (hfreq_var.and_eventually (hev_log.and (hev_pow.and (Ioo_mem_nhdsGT one_pos)))).exists
    have hvar_lt1 : discretisedPVariation p r f < 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using hr_var)
    have hnlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr_lt1)
    have h1 : s * (-Real.log r) < Real.log (N r : ℝ) :=
      (lt_div_iff₀ hnlog).mp ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs_pos.le).mp hr_log)
    have hN_pos : (0 : ℝ) < (N r : ℝ) := by
      by_contra! hle; rw [le_antisymm hle (Nat.cast_nonneg _), Real.log_zero] at h1
      linarith [mul_pos hs_pos hnlog]
    have hrs_lt_N : r ^ (-s) < (N r : ℝ) := by
      have hexp := Real.exp_lt_exp.mpr (by linarith : Real.log r * (-s) < Real.log (N r : ℝ))
      rwa [← Real.rpow_def_of_pos hr_pos, Real.exp_log hN_pos] at hexp
    have hup := separatedCardNumber_mul_rpow_le_four_rpow_discretisedPVariation f (p := p)
      (mul_pos (by norm_num : (0 : ℝ) < 4) hr_pos)
    rw [show 4 * r / 4 = r by ring] at hup
    have h4r : (4 * r) ^ p = 4 ^ p * r ^ p := Real.mul_rpow (by norm_num) hr_pos.le
    have hrp := Real.rpow_le_one hr_pos.le hr_lt1.le hp_pos.le
    have hNr_le2 : (N r : ℝ) * r ^ p ≤ 2 := by
      refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) p)
      calc 4 ^ p * ((N r : ℝ) * r ^ p) = (N r : ℝ) * (4 * r) ^ p := by rw [h4r]; ring
        _ ≤ 4 ^ p * discretisedPVariation p r f + (4 * r) ^ p := hup
        _ ≤ 4 ^ p * 1 + 4 ^ p * 1 := by rw [h4r]; gcongr
        _ = 4 ^ p * 2 := by ring
    linarith [show r ^ (p - s) < 2 from calc
      r ^ (p - s) = r ^ (-s) * r ^ p := by rw [← Real.rpow_add hr_pos]; congr 1; ring
      _ < (N r : ℝ) * r ^ p := mul_lt_mul_of_pos_right hrs_lt_N (Real.rpow_pos_of_pos hr_pos p)
      _ ≤ 2 := hNr_le2]
  · refine max_le (one_le_lowerBoxDim_circleTree_univ hf) ?_
    by_contra! hlt
    obtain ⟨s, _, hs_gt, hs_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨p, _, hp_gt, hp_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs_lt
    have hs1 : 1 < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp
      (by rw [ENNReal.ofReal_one]; exact (one_le_lowerBoxDim_circleTree_univ hf).trans_lt hs_gt)
    have hs_pos : 0 < s := zero_lt_one.trans hs1
    have hsp : s < p := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs_pos.le).mp hp_gt
    have hp_pos : 0 < p := hs_pos.trans hsp
    have hev_var : ∀ᶠ r in 𝓝[>] 0, (1 : ℝ≥0∞) < ENNReal.ofReal (discretisedPVariation p r f) := by
      have htop := lowerVariationContent_eq_top_of_lt_index
        (ENNReal.one_le_ofReal.mpr (hs1.trans hsp).le) hp_lt
      rw [lowerVariationContent_def, ENNReal.toReal_ofReal hp_pos.le] at htop
      exact eventually_lt_of_lt_liminf
        (by rw [htop]; exact ENNReal.one_lt_top) (by isBoundedDefault)
    let M : ℝ → ℕ := fun r ↦ separatedCardNumber (r / 2) (univ : Set T)
    have hfreq_log : ∃ᶠ r in 𝓝[>] 0,
        ENNReal.ofReal (Real.log (M r : ℝ) / (-Real.log r)) < ENNReal.ofReal s := by
      refine frequently_lt_of_liminf_lt (by isBoundedDefault) (lt_of_le_of_lt ?_ hs_gt)
      refine Metric.liminf_log_div_neg_log_le_lowerBoxDim (c := 1 / 4) (r₀ := 1)
        (by norm_num) one_pos fun r hr ↦ ?_
      rw [show (1 / 4 : ℝ) * r = (r / 2) / 2 by ring]
      exact separatedCardNumber_le_packingNumber_half hT_tb (half_pos hr.1)
    have hev_pow : ∀ᶠ r in 𝓝[>] 0, r ^ (p - s) < (1 / 2 : ℝ) := by
      have htend : Tendsto (fun r : ℝ ↦ r ^ (p - s)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hsp).ne'] using
          ((continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hsp).le).tendsto 0).mono_left
            nhdsWithin_le_nhds
      exact htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨r, hr_log, hr_var, hr_pow, hr_pos, hr_lt1⟩ :=
      (hfreq_log.and_eventually (hev_var.and (hev_pow.and (Ioo_mem_nhdsGT one_pos)))).exists
    have hvar_gt1 : 1 < discretisedPVariation p r f :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mp (by simpa using hr_var)
    have hM_le : (M r : ℝ) ≤ r ^ (-s) := by
      rcases Nat.eq_zero_or_pos (M r) with hM0 | hMpos
      · rw [hM0, Nat.cast_zero]; exact Real.rpow_nonneg hr_pos.le _
      · have hnlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr_lt1)
        have h1 : Real.log (M r : ℝ) < Real.log r * (-s) := by
          have := (div_lt_iff₀ hnlog).mp ((ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hr_log)
          linarith
        have hexp := Real.exp_lt_exp.mpr h1
        rw [Real.exp_log (Nat.cast_pos.mpr hMpos), ← Real.rpow_def_of_pos hr_pos] at hexp
        exact hexp.le
    linarith [show discretisedPVariation p r f / 2 < 1 / 2 from calc
      discretisedPVariation p r f / 2
          ≤ (M r : ℝ) * r ^ p := discretisedPVariation_div_two_le_separatedCardNumber_half f hr_pos
      _ ≤ r ^ (-s) * r ^ p := mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hr_pos.le p)
      _ = r ^ (p - s) := by rw [← Real.rpow_add hr_pos]; congr 1; ring
      _ < 1 / 2 := hr_pow]

/-- For every non-constant continuous circle map $f \in C(\mathbb{S}^1)$ with infinite lower
$1$-variation content ($\underline{V}^1(f) = \infty$),
$\underline{\dim}_{\mathrm{B}} \mathcal{T}(f) = \underline{I}(f)$. -/
theorem lowerBoxDim_circleTree_eq_lowerVariationIndex {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) (h1 : lowerVariationContent 1 f = ⊤) :
    Metric.lowerBoxDim (univ : Set (CircleTree f)) = lowerVariationIndex f := by
  have h1_le : (1 : ℝ≥0∞) ≤ lowerVariationIndex f := by
    rw [lowerVariationIndex_def]; exact le_sSup ⟨le_rfl, ENNReal.one_ne_top, by simpa using h1⟩
  rw [lowerBoxDim_circleTree_eq_max_one_lowerVariationIndex hf, max_eq_right h1_le]

/-- For every non-constant continuous circle map $f \in C(\mathbb{S}^1)$, the upper box-counting
dimension of $\mathcal{T}(f)$ equals $\max(1, \overline{I}(f))$. -/
theorem upperBoxDim_circleTree_eq_max_one_upperVariationIndex {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    Metric.upperBoxDim (univ : Set (CircleTree f)) = max 1 (upperVariationIndex f) := by
  rw [picard_upperBoxDim_eq_max_one_variationIndex hf, upperVariationIndex_eq_variationIndex]

/-- For every non-constant continuous circle map $f \in C(\mathbb{S}^1)$ with infinite upper
$1$-variation content ($\overline{V}^1(f) = \infty$),
$\overline{\dim}_{\mathrm{B}} \mathcal{T}(f) = \overline{I}(f)$. -/
theorem upperBoxDim_circleTree_eq_upperVariationIndex {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) (h1 : upperVariationContent 1 f = ⊤) :
    Metric.upperBoxDim (univ : Set (CircleTree f)) = upperVariationIndex f := by
  have h1_le : (1 : ℝ≥0∞) ≤ upperVariationIndex f := by
    rw [upperVariationIndex_def]; exact le_sSup ⟨le_rfl, ENNReal.one_ne_top, by simpa using h1⟩
  rw [upperBoxDim_circleTree_eq_max_one_upperVariationIndex hf, max_eq_right h1_le]

/-! ### 5. Corollary 4.7: Uniform Scale-Matched Equivalence in Doubling Spaces -/

private lemma separatedCardNumber_div_two_pow_le_of_isDoublingWith {X : Type*} [MetricSpace X]
    (hX : TotallyBounded (univ : Set X)) {K : ℕ} (hK : Metric.IsDoublingWith K X)
    (j : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    separatedCardNumber (ρ / 2 ^ j) (univ : Set X) ≤
      K ^ (j + 1) * separatedCardNumber ρ (univ : Set X) := by
  classical
  obtain ⟨A₀, _, hA₀_sep, hA₀_card⟩ := exists_finset_isStrictSeparated_card_eq hX hρ
  have hcover_A₀ : ∀ z : X, ∃ a ∈ A₀, z ∈ Metric.closedBall a ρ := fun z ↦ by
    by_cases hz : z ∈ A₀
    · exact ⟨z, hz, Metric.mem_closedBall_self hρ.le⟩
    · by_contra! hfar
      have hins_sep : IsStrictSeparated ρ ((insert z A₀ : Finset X) : Set X) := by
        intro x hx y hy hne; rw [Finset.coe_insert, mem_insert_iff] at hx hy
        rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
        · exact (hne rfl).elim
        · exact lt_of_not_ge fun hle ↦ hfar y hyA (Metric.mem_closedBall.mpr hle)
        · exact lt_of_not_ge fun hle ↦ hfar x hxA (Metric.mem_closedBall.mpr (dist_comm x y ▸ hle))
        · exact hA₀_sep x hxA y hyA hne
      have hcard_le : (insert z A₀).card ≤ separatedCardNumber ρ (univ : Set X) :=
        le_csSup (bddAbove_separatedCardSet hX hρ) ⟨insert z A₀, subset_univ _, hins_sep, rfl⟩
      rw [Finset.card_insert_of_notMem hz, hA₀_card] at hcard_le; omega
  choose s hs_card hs_cov using fun a : X ↦ hK.exists_finset_cover_pow (j + 1) a hρ
  let S : Finset X := A₀.biUnion s
  have hS_card : S.card ≤ K ^ (j + 1) * separatedCardNumber ρ (univ : Set X) := calc
    S.card ≤ ∑ a ∈ A₀, (s a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A₀, K ^ (j + 1) := Finset.sum_le_sum fun a _ ↦ hs_card a
    _ = K ^ (j + 1) * separatedCardNumber ρ (univ : Set X) := by simp [hA₀_card, mul_comm]
  have hS_cov : ∀ z : X, ∃ y ∈ S, z ∈ Metric.closedBall y (ρ / 2 ^ (j + 1)) := fun z ↦ by
    obtain ⟨a, haA, hza⟩ := hcover_A₀ z
    rcases mem_iUnion₂.mp (hs_cov a hza) with ⟨y, hys, hzy⟩
    exact ⟨y, Finset.mem_biUnion.mpr ⟨a, haA, hys⟩, hzy⟩
  rw [separatedCardNumber_def]
  refine csSup_le ⟨0, ⟨∅, by simp, by simp, rfl⟩⟩ ?_
  rintro _ ⟨B, _, hB_sep, rfl⟩
  choose φ hφS hφ_ball using fun b : B ↦ hS_cov b.1
  have hinj : Function.Injective (fun b : B ↦ (⟨φ b, hφS b⟩ : S)) := fun b₁ b₂ heq ↦ by
    by_contra hne
    have hφ_eq : φ b₁ = φ b₂ := congrArg Subtype.val heq
    have h1 : dist b₁.1 (φ b₁) ≤ ρ / 2 ^ (j + 1) := Metric.mem_closedBall.mp (hφ_ball b₁)
    have h2 : dist (φ b₂) b₂.1 ≤ ρ / 2 ^ (j + 1) :=
      dist_comm b₂.1 (φ b₂) ▸ Metric.mem_closedBall.mp (hφ_ball b₂)
    have htri : dist b₁.1 b₂.1 ≤ ρ / 2 ^ j := calc
      dist b₁.1 b₂.1 ≤ dist b₁.1 (φ b₁) + dist (φ b₂) b₂.1 := by
        rw [← hφ_eq]; exact dist_triangle b₁.1 (φ b₁) b₂.1
      _ ≤ ρ / 2 ^ (j + 1) + ρ / 2 ^ (j + 1) := add_le_add h1 h2
      _ = ρ / 2 ^ j := by rw [pow_succ]; ring
    linarith [hB_sep b₁.1 b₁.2 b₂.1 b₂.2 (Subtype.coe_ne_coe.mpr hne)]
  calc B.card = Fintype.card B := (Fintype.card_coe B).symm
    _ ≤ Fintype.card S := Fintype.card_le_of_injective _ hinj
    _ ≤ K ^ (j + 1) * separatedCardNumber ρ (univ : Set X) := (Fintype.card_coe S).trans_le hS_card

private lemma one_le_isDoublingWith_circleTree (f : C(UnitAddCircle, ℝ)) {K : ℕ}
    (hK : Metric.IsDoublingWith K (CircleTree f)) : 1 ≤ K := by
  let x₀ : CircleTree f := circleTreeProj f ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨s, hs_card, hs_cov⟩ := hK x₀ one_pos
  rcases mem_iUnion₂.mp (hs_cov (Metric.mem_closedBall_self zero_le_one)) with ⟨y, hys, _⟩
  exact (Finset.card_pos.mpr ⟨y, hys⟩).trans_le hs_card

private lemma stepCount_le_two_mul_sep_half (f : C(UnitAddCircle, ℝ)) {r : ℝ} (hr : 0 < r) :
    (discretisedStepCount r (circleExcursion f) : ℝ) ≤
      2 * (separatedCardNumber (r / 2) (univ : Set (CircleTree f)) : ℝ) := by
  have h := (discretisedStepCount_le_two_mul_separatedCardNumber f hr).trans
    (Nat.mul_le_mul_left 2
      (separatedCardNumber_anti (totallyBounded_circleTree_univ f) (half_pos hr)
        (half_le_self hr.le)))
  exact_mod_cast h

private lemma sep_four_mul_le_stepCount_add_one (f : C(UnitAddCircle, ℝ)) {r : ℝ} (hr : 0 < r) :
    (separatedCardNumber (4 * r) (univ : Set (CircleTree f)) : ℝ) ≤
      (discretisedStepCount r (circleExcursion f) : ℝ) + 1 := by
  have h := separatedCardNumber_sub_one_le_discretisedStepCount f
    (mul_pos (by norm_num : (0 : ℝ) < 4) hr)
  rw [show 4 * r / 4 = r by ring] at h; exact_mod_cast (by omega :
    separatedCardNumber (4 * r) (univ : Set (CircleTree f)) ≤
      discretisedStepCount r (circleExcursion f) + 1)

private lemma doubling_comparable_aux {f : C(UnitAddCircle, ℝ)} (N : ℝ → ℕ)
    {C : ℝ} (hC_pos : 0 < C)
    (hlo : ∀ {r : ℝ}, 0 < r → (discretisedStepCount r (circleExcursion f) : ℝ) ≤ C * (N r : ℝ))
    (hhi : ∀ {r : ℝ}, 0 < r →
      (N r : ℝ) ≤ C * ((discretisedStepCount r (circleExcursion f) : ℝ) + 1)) :
    ∀ {p ε : ℝ}, 0 < p → 0 < ε → ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      C⁻¹ * discretisedPVariation p r f - ε ≤ (N r : ℝ) * r ^ p ∧
      (N r : ℝ) * r ^ p ≤ C * discretisedPVariation p r f + ε := by
  intro p ε hp hε
  refine ⟨(ε / C) ^ (1 / p), Real.rpow_pos_of_pos (div_pos hε hC_pos) (1 / p),
    fun r ⟨hr0, hr_lt⟩ ↦ ⟨?_, ?_⟩⟩
  · have h1 : discretisedPVariation p r f ≤ C * ((N r : ℝ) * r ^ p) := by
      rw [discretisedPVariation_def, discretisedPVariationOn_def, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hlo hr0) (by positivity)
    linarith [(inv_mul_le_iff₀ hC_pos).mpr h1]
  · have hCrp_lt : C * r ^ p < ε := (lt_div_iff₀' hC_pos).mp <| calc
      r ^ p < ((ε / C) ^ (1 / p)) ^ p := Real.rpow_lt_rpow hr0.le hr_lt hp
      _ = ε / C := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    calc (N r : ℝ) * r ^ p
        ≤ (C * ((discretisedStepCount r (circleExcursion f) : ℝ) + 1)) * r ^ p :=
          mul_le_mul_of_nonneg_right (hhi hr0) (by positivity)
      _ = C * discretisedPVariation p r f + C * r ^ p := by
          rw [discretisedPVariation_def, discretisedPVariationOn_def]; ring
      _ ≤ C * discretisedPVariation p r f + ε := by linarith

/-- Uniform scale-matched equivalence between $N_r^{(2)}(\mathcal{T}(f)) r^p$ and
$V_r^p(f)$ when $\mathcal{T}(f)$ satisfies `Metric.IsDoublingWith K`, with a universal constant
$C > 0$ independent of $p, \varepsilon, r$. -/
theorem doubling_comparable_separatedCardNumber_of_isDoublingWith
    {f : C(UnitAddCircle, ℝ)} {K : ℕ} (hK : Metric.IsDoublingWith K (CircleTree f)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {p ε : ℝ}, 0 < p → 0 < ε → ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      C⁻¹ * discretisedPVariation p r f - ε ≤
        (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ∧
      (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ≤
        C * discretisedPVariation p r f + ε := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast one_le_isDoublingWith_circleTree f hK
  let C : ℝ := 2 * (K : ℝ) ^ 3
  have hC_pos : 0 < C := by positivity
  have hT_tb := totallyBounded_circleTree_univ f
  refine ⟨C, hC_pos, doubling_comparable_aux
    (fun r ↦ separatedCardNumber r (univ : Set (CircleTree f))) hC_pos ?_ ?_⟩
  · intro r hr0
    have hsep : (separatedCardNumber (r / 2) (univ : Set (CircleTree f)) : ℝ) ≤
        (K : ℝ) ^ 2 * (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ).mpr
        (separatedCardNumber_div_two_pow_le_of_isDoublingWith hT_tb hK 1 hr0))
    calc (discretisedStepCount r (circleExcursion f) : ℝ)
        ≤ 2 * ((K : ℝ) ^ 2 * (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ)) :=
          (stepCount_le_two_mul_sep_half f hr0).trans (mul_le_mul_of_nonneg_left hsep zero_le_two)
      _ ≤ C * (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) := by
          dsimp only [C]; rw [← mul_assoc]; gcongr; decide
  · intro r hr0
    have h1 := separatedCardNumber_div_two_pow_le_of_isDoublingWith hT_tb hK 2 (ρ := 4 * r)
      (by positivity)
    rw [show (4 * r) / (2 : ℝ) ^ 2 = r by ring] at h1
    calc (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ)
        ≤ (K : ℝ) ^ 3 * ((discretisedStepCount r (circleExcursion f) : ℝ) + 1) :=
          (Nat.cast_le (α := ℝ).mpr h1 |>.trans_eq (by push_cast; rfl)).trans
            (mul_le_mul_of_nonneg_left (sep_four_mul_le_stepCount_add_one f hr0) (by positivity))
      _ ≤ C * ((discretisedStepCount r (circleExcursion f) : ℝ) + 1) := by
          dsimp only [C]; gcongr; linarith [pow_nonneg (zero_le_one.trans hK1) 3]

/-- Uniform scale-matched equivalence between $N_r^{(2)}(\mathcal{T}(f)) r^p$ and
$V_r^p(f)$ when $\mathcal{T}(f)$ is a metric doubling space, with a universal constant $C > 0$
independent of $p, \varepsilon, r$. -/
theorem doubling_comparable_separatedCardNumber (f : C(UnitAddCircle, ℝ))
    [Metric.IsDoubling (CircleTree f)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {p ε : ℝ}, 0 < p → 0 < ε → ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      C⁻¹ * discretisedPVariation p r f - ε ≤
        (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ∧
      (separatedCardNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ≤
        C * discretisedPVariation p r f + ε := by
  obtain ⟨K, hK⟩ := Metric.isDoubling_iff.mp ‹Metric.IsDoubling (CircleTree f)›
  exact doubling_comparable_separatedCardNumber_of_isDoublingWith hK

/-- Uniform scale-matched equivalence between $N_r(\mathcal{T}(f)) r^p$ and
$V_r^p(f)$ when $\mathcal{T}(f)$ is a metric doubling space, with a universal constant $C > 0$
independent of $p, \varepsilon, r$. -/
theorem doubling_comparable_diamCoveringNumber (f : C(UnitAddCircle, ℝ))
    [Metric.IsDoubling (CircleTree f)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {p ε : ℝ}, 0 < p → 0 < ε → ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      C⁻¹ * discretisedPVariation p r f - ε ≤
        (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ∧
      (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) * r ^ p ≤
        C * discretisedPVariation p r f + ε := by
  obtain ⟨K, hK⟩ := Metric.isDoubling_iff.mp ‹Metric.IsDoubling (CircleTree f)›
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast one_le_isDoublingWith_circleTree f hK
  let C : ℝ := 2 * (K : ℝ) ^ 6
  have hC_pos : 0 < C := by positivity
  have hT_tb := totallyBounded_circleTree_univ f
  refine ⟨C, hC_pos, doubling_comparable_aux
    (fun r ↦ Metric.diamCoveringNumber r (univ : Set (CircleTree f))) hC_pos ?_ ?_⟩
  · intro r hr0
    have h1 := separatedCardNumber_div_two_pow_le_of_isDoublingWith hT_tb hK 2 (ρ := 2 * r)
      (by positivity)
    rw [show (2 * r) / (2 : ℝ) ^ 2 = r / 2 by ring] at h1
    have h2 := separatedCardNumber_le_diamCoveringNumber_half hT_tb (mul_pos two_pos hr0)
    rw [show 2 * r / 2 = r by ring] at h2
    have h3 : (separatedCardNumber (r / 2) (univ : Set (CircleTree f)) : ℝ) ≤
        (K : ℝ) ^ 3 * (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
    calc (discretisedStepCount r (circleExcursion f) : ℝ)
        ≤ 2 * ((K : ℝ) ^ 3 * (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ)) :=
          (stepCount_le_two_mul_sep_half f hr0).trans (mul_le_mul_of_nonneg_left h3 zero_le_two)
      _ ≤ C * (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) := by
          dsimp only [C]; rw [← mul_assoc]; gcongr; decide
  · intro r hr0
    have h3 : r / 2 = 3 * (r / 6) := by ring
    have h1 := (diamCoveringNumber_le_openBallCoveringNumber_half hT_tb hr0).trans
      (h3 ▸ (openBallCoveringNumber_three_mul_le_disjointClosedBallNumber hT_tb
        (by positivity)).trans (disjointClosedBallNumber_le_separatedCardNumber hT_tb
          (by positivity)))
    have h2 := separatedCardNumber_div_two_pow_le_of_isDoublingWith hT_tb hK 5 (ρ := 4 * r)
      (by positivity)
    rw [show (4 * r) / (2 : ℝ) ^ 5 = r / 8 by ring] at h2
    have h4 : (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ) ≤
        (K : ℝ) ^ 6 * (separatedCardNumber (4 * r) (univ : Set (CircleTree f)) : ℝ) := by
      exact_mod_cast h1.trans
        ((separatedCardNumber_anti hT_tb (by positivity) (by linarith)).trans h2)
    calc (Metric.diamCoveringNumber r (univ : Set (CircleTree f)) : ℝ)
        ≤ (K : ℝ) ^ 6 * ((discretisedStepCount r (circleExcursion f) : ℝ) + 1) :=
          h4.trans (mul_le_mul_of_nonneg_left
            (sep_four_mul_le_stepCount_add_one f hr0) (by positivity))
      _ ≤ C * ((discretisedStepCount r (circleExcursion f) : ℝ) + 1) := by
          dsimp only [C]; gcongr; linarith [pow_nonneg (zero_le_one.trans hK1) 6]

end Papers.arxiv_2401_08479
