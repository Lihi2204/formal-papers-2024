module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.TwoSquareSplit

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polygonal Finite Union, Flow Invariance, and Eventual Capture (Theorem 1 (i)–(iii))

Part 2 of the proof of Theorem 1 of `arXiv:2404.00078` (*Irreversible and dissipative systems*,
J. Beck, W. W. L. Chen, Y. Yang) for the modified 2-square torus `twoSquareSystem B hB`:

- **Polygonal finite union (`thm1 (i)`)**: `reverseFlowZone_isExactSlopePolygonUnion`,
  `transientSet_isSlopePolygonUnion`, and `recurrentSet_isSlopePolygonUnion`.
- **Invariance and eventual capture (`thm1 (ii)`–`(iii)`)**: strict forward invariance of
  `P.reverseFlowComplement α` from `P.recurrentSet α`, a.e. forward invariance of
  `P.recurrentSet α`, and eventual entry into `P.recurrentSet α` from every starting point.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

/-! ### Part 3: Polygonal Finite Union (`thm1 (i)`) -/

section PolygonalFiniteUnion

private def IsFinOrdUnion (S : Set ℝ) : Prop :=
  ∃ F : Finset (Set ℝ), (∀ I ∈ F, I.OrdConnected) ∧ S = ⋃ I ∈ F, I

private lemma isFinOrdUnion_inter {S₁ S₂ : Set ℝ} (h₁ : IsFinOrdUnion S₁)
    (h₂ : IsFinOrdUnion S₂) : IsFinOrdUnion (S₁ ∩ S₂) := by
  classical
  obtain ⟨F₁, hF₁, rfl⟩ := h₁; obtain ⟨F₂, hF₂, rfl⟩ := h₂
  refine ⟨(F₁ ×ˢ F₂).image fun p ↦ p.1 ∩ p.2, fun K hK ↦ ?_, ?_⟩
  · obtain ⟨⟨I, J⟩, hp, rfl⟩ := Finset.mem_image.mp hK
    exact (hF₁ I (Finset.mem_product.mp hp).1).inter (hF₂ J (Finset.mem_product.mp hp).2)
  · ext z; simp only [mem_inter_iff, mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_product,
      Prod.exists]
    exact ⟨fun ⟨⟨I, hI, hzI⟩, ⟨J, hJ, hzJ⟩⟩ ↦ ⟨I ∩ J, ⟨I, J, ⟨hI, hJ⟩, rfl⟩, hzI, hzJ⟩,
      fun ⟨_, ⟨I, J, ⟨hI, hJ⟩, rfl⟩, hzI, hzJ⟩ ↦ ⟨⟨I, hI, hzI⟩, ⟨J, hJ, hzJ⟩⟩⟩

private lemma isFinOrdUnion_biInter (k : ℕ) {U : ℕ → Set ℝ} (hU : ∀ j, IsFinOrdUnion (U j)) :
    IsFinOrdUnion (⋂ j ∈ Finset.range k, U j) := by
  induction k with
  | zero => exact ⟨{univ}, fun _ h ↦ (Finset.mem_singleton.mp h) ▸ ordConnected_univ, by simp⟩
  | succ k ih =>
    have heq : (⋂ j ∈ Finset.range (k + 1), U j) = U k ∩ ⋂ j ∈ Finset.range k, U j := by
      ext z; simp only [mem_iInter, Finset.mem_range, mem_inter_iff]
      exact ⟨fun h ↦ ⟨h k (Nat.lt_succ_self k), fun j hj ↦ h j (Nat.lt_succ_of_lt hj)⟩,
        fun ⟨hk, h⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h j) fun he ↦ he ▸ hk⟩
    rw [heq]; exact isFinOrdUnion_inter (hU k) ih

private lemma isFinOrdUnion_interior_and_compl (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (∃ F : Finset (Set ℝ), (∀ I ∈ F, I.OrdConnected ∧ I ⊆ Ico 0 1) ∧ interior B = ⋃ I ∈ F, I) ∧
    (∃ F : Finset (Set ℝ),
      (∀ I ∈ F, I.OrdConnected ∧ I ⊆ Ico 0 1) ∧ Ioo 0 1 \ closure B = ⋃ I ∈ F, I) := by
  classical
  let F : Finset ℝ := insert 0 (insert 1 hB.finite_frontier.toFinset)
  have hF_bd : ∀ f ∈ F, 0 ≤ f ∧ f ≤ 1 := fun f hf ↦ by
    simp only [F, Finset.mem_insert, Set.Finite.mem_toFinset] at hf
    rcases hf with rfl | rfl | hfr
    exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
      (closure_minimal (hB.subset_Ico.trans Ico_subset_Icc_self) isClosed_Icc) hfr.1]
  let G : Finset (ℝ × ℝ) :=
    (F ×ˢ F).filter fun p ↦ p.1 < p.2 ∧ ∀ f ∈ F, ¬ (p.1 < f ∧ f < p.2)
  have hG_sub : ∀ p ∈ G, Ioo p.1 p.2 ⊆ Ioo 0 1 := fun p hp y hy ↦
    have hpF := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    ⟨(hF_bd p.1 hpF.1).1.trans_lt hy.1, hy.2.trans_le (hF_bd p.2 hpF.2).2⟩
  have hG_cover : ∀ y ∈ Ioo (0 : ℝ) 1 \ frontier B, ∃ p ∈ G, y ∈ Ioo p.1 p.2 :=
    fun y ⟨hyI, hyF⟩ ↦ by
      let Flo := F.filter (· < y); let Fhi := F.filter (y < ·)
      have hFlo : Flo.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hyI.1⟩⟩
      have hFhi : Fhi.Nonempty := ⟨1, Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hyI.2⟩⟩
      refine ⟨(Flo.max' hFlo, Fhi.min' hFhi), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp (Flo.max'_mem hFlo)).1,
         (Finset.mem_filter.mp (Fhi.min'_mem hFhi)).1⟩,
        (Finset.mem_filter.mp (Flo.max'_mem hFlo)).2.trans
          (Finset.mem_filter.mp (Fhi.min'_mem hFhi)).2, fun f hf ⟨haf, hfb⟩ ↦ ?_⟩,
        (Finset.mem_filter.mp (Flo.max'_mem hFlo)).2,
        (Finset.mem_filter.mp (Fhi.min'_mem hFhi)).2⟩
      rcases lt_trichotomy f y with hfy | rfl | hyf
      · exact not_le_of_gt haf (Flo.le_max' f (Finset.mem_filter.mpr ⟨hf, hfy⟩))
      · simp only [F, Finset.mem_insert, Set.Finite.mem_toFinset] at hf
        rcases hf with rfl | rfl | hfr
        exacts [lt_irrefl 0 hyI.1, lt_irrefl 1 hyI.2, hyF hfr]
      · exact not_le_of_gt hfb (Fhi.min'_le f (Finset.mem_filter.mpr ⟨hf, hyf⟩))
  have hG_dich : ∀ p ∈ G, Ioo p.1 p.2 ⊆ interior B ∨ Disjoint (Ioo p.1 p.2) (closure B) :=
    fun p hp ↦ by
      have hdisjF : Disjoint (Ioo p.1 p.2) (frontier B) := disjoint_left.mpr fun z hz hzf ↦
        (Finset.mem_filter.mp hp).2.2 z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (hB.finite_frontier.mem_toFinset.mpr hzf))) hz
      by_cases hne : (Ioo p.1 p.2 ∩ closure B).Nonempty
      · obtain ⟨x₀, hx₀, hx₀c⟩ := hne
        exact Or.inl <| isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior
          isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left (interior_subset.trans subset_closure))
          (fun z hz ↦ if hzc : z ∈ closure B then
            Or.inl (by_contra fun hzi ↦ disjoint_left.mp hdisjF hz ⟨hzc, hzi⟩) else Or.inr hzc)
          ⟨x₀, hx₀, by_contra fun hni ↦ disjoint_left.mp hdisjF hx₀ ⟨hx₀c, hni⟩⟩
      · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne))
  let G_int := G.filter fun p ↦ Ioo p.1 p.2 ⊆ interior B
  let G_ext := G.filter fun p ↦ Disjoint (Ioo p.1 p.2) (closure B)
  refine ⟨⟨G_int.image fun p ↦ Ioo p.1 p.2, fun I hI ↦ ?_, ?_⟩,
      ⟨G_ext.image fun p ↦ Ioo p.1 p.2, fun I hI ↦ ?_, ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨ordConnected_Ioo, fun _ hy ↦
      hB.subset_Ico (interior_subset ((Finset.mem_filter.mp hp).2 hy))⟩
  · ext y; simp only [mem_iUnion, exists_prop, Finset.mem_image]
    refine ⟨fun hy ↦ ?_, fun ⟨_, ⟨p, hp, rfl⟩, hy⟩ ↦ (Finset.mem_filter.mp hp).2 hy⟩
    have hyI : y ∈ Ioo 0 1 := ((interior_mono hB.subset_Ico).trans (by rw [interior_Ico])) hy
    obtain ⟨p, hpG, hyp⟩ := hG_cover y ⟨hyI, fun hf ↦ hf.2 hy⟩
    exact ⟨_, ⟨p, Finset.mem_filter.mpr ⟨hpG, (hG_dich p hpG).resolve_right fun hd ↦
      disjoint_left.mp hd hyp (interior_subset.trans subset_closure hy)⟩, rfl⟩, hyp⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨ordConnected_Ioo, (hG_sub p (Finset.mem_filter.mp hp).1).trans Ioo_subset_Ico_self⟩
  · ext y; simp only [mem_iUnion, exists_prop, Finset.mem_image]
    refine ⟨fun ⟨hyI, hyc⟩ ↦ ?_, fun ⟨_, ⟨p, hp, rfl⟩, hy⟩ ↦
      ⟨hG_sub p (Finset.mem_filter.mp hp).1 hy, disjoint_left.mp (Finset.mem_filter.mp hp).2 hy⟩⟩
    obtain ⟨p, hpG, hyp⟩ := hG_cover y ⟨hyI, fun hf ↦ hyc hf.1⟩
    exact ⟨_, ⟨p, Finset.mem_filter.mpr ⟨hpG, (hG_dich p hpG).resolve_left fun hs ↦
      hyc (interior_subset.trans subset_closure (hs hyp))⟩, rfl⟩, hyp⟩

private lemma isFinOrdUnion_preimage_fract_sub {α : ℝ} (j : ℕ) {U : Set ℝ} {F : Finset (Set ℝ)}
    (hF : ∀ I ∈ F, I.OrdConnected ∧ I ⊆ Ico 0 1) (hU : U = ⋃ I ∈ F, I) :
    IsFinOrdUnion { z ∈ Icc (-α) 1 | Int.fract (z - (j : ℝ) * α) ∈ U } := by
  classical
  let P : Finset (Set ℝ × ℤ) :=
    F ×ˢ Finset.Icc (⌊-α - (j : ℝ) * α⌋ - 1) (⌈1 - (j : ℝ) * α⌉ + 1)
  refine ⟨P.image fun p ↦ Icc (-α) 1 ∩ ((· - ((j : ℝ) * α + (p.2 : ℝ))) ⁻¹' p.1), fun K hK ↦ ?_,
    ?_⟩
  · obtain ⟨⟨I, k⟩, hp, rfl⟩ := Finset.mem_image.mp hK
    exact ordConnected_Icc.inter ⟨fun _ hx _ hy _ hz ↦
      (hF I (Finset.mem_product.mp hp).1).1.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  · ext z
    simp only [P, mem_ofPred_eq, hU, mem_iUnion, exists_prop, Finset.mem_image,
      Finset.mem_product, Finset.mem_Icc, Prod.exists]
    refine ⟨fun ⟨hz, I, hIF, hI_mem⟩ ↦ ⟨_, ⟨I, ⌊z - (j : ℝ) * α⌋, ⟨hIF,
        Int.le_floor.mpr (by push_cast; linarith [Int.floor_le (-α - (j : ℝ) * α), hz.1]),
        Int.floor_le_iff.mpr (by push_cast; linarith [Int.le_ceil (1 - (j : ℝ) * α), hz.2])⟩,
      rfl⟩, hz, ?_⟩, fun ⟨_, ⟨I, k, ⟨hIF, _⟩, rfl⟩, hz, hzk⟩ ↦ ?_⟩
    · rwa [mem_preimage, show z - ((j : ℝ) * α + (⌊z - (j : ℝ) * α⌋ : ℝ)) =
        Int.fract (z - (j : ℝ) * α) by rw [Int.fract]; ring]
    · have hfl : ⌊z - (j : ℝ) * α⌋ = k := Int.floor_eq_iff.mpr
        ⟨by linarith [((hF I hIF).2 hzk).1], by linarith [((hF I hIF).2 hzk).2]⟩
      exact ⟨hz, I, hIF, (show Int.fract (z - (j : ℝ) * α) = z - ((j : ℝ) * α + (k : ℝ)) by
        rw [Int.fract, hfl]; ring) ▸ hzk⟩

private lemma twoSquare_fract_mem_Icc {α : ℝ} (hα : 0 ≤ α) (z : ℝ) :
    Int.fract z ∈ Icc (-α) 1 :=
  ⟨by linarith [Int.fract_nonneg z], (Int.fract_lt_one z).le⟩

private lemma twoSquare_avoid_iff {B : Set ℝ}
    (c : twoSquareRegion.squares) (y : ℝ) :
    (¬ (c = twoSq1 ∧ y ∈ closure B) ∧ ¬ (c = twoSq0 ∧ y ∈ closure B)) ↔ y ∉ closure B := by
  refine ⟨fun ⟨h1, h0⟩ hy ↦ ?_, fun hy ↦ ⟨fun ⟨_, h⟩ ↦ hy h, fun ⟨_, h⟩ ↦ hy h⟩⟩
  rcases twoSquare_cases c with hc | hc <;> [exact h0 ⟨hc, hy⟩; exact h1 ⟨hc, hy⟩]

private lemma branch_eq_finite_iUnion (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (targetSq : twoSquareRegion.squares) :
    ∃ N₀ : ℕ,
      { p : (twoSquareSystem B hB).SystemDomain | 0 < p.1.2.1 ∧ ∃ k : ℕ,
        ((twoSquareSystem B hB).backwardHit α k p.1).1 = targetSq ∧
        ((twoSquareSystem B hB).backwardHit α k p.1).2 ∈ (twoSquareSystem B hB).openBarrierSet ∧
        ∀ j < k, 0 < ((twoSquareSystem B hB).backwardHit α j p.1).2 ∧
          ((twoSquareSystem B hB).backwardHit α j p.1).2 ∉ closure B } =
      ⋃ (k ∈ Finset.range (N₀ + 1))
        (c ∈ (Finset.univ : Finset twoSquareRegion.squares)),
        if (((twoSquareSystem B hB).origami.σa⁻¹) ^ k) c = targetSq then
          { p | p.1.1 = c ∧ p.1.2.1 ∈ Ioo 0 1 ∧
            Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ interior B ∧
            ∀ j < k, Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∈ Ioo 0 1 \ closure B }
        else ∅ := by
  let P := twoSquareSystem B hB
  obtain ⟨N₀, _, hN₀_back, _⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
  refine ⟨N₀, ?_⟩; ext p
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop, Finset.mem_range, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hx_pos, k, hc_k, hy_k, hj_all⟩ ↦ ?_, fun ⟨k, _, c, hp_mem⟩ ↦ ?_⟩
  · have hk_le : k ≤ N₀ := by
      by_contra hgt
      obtain ⟨j₀, hj₀_le, hj₀_int⟩ := hN₀_back (p.1.2.2 - α * p.1.2.1)
      have hbad := (hj_all j₀ (hj₀_le.trans_lt (Nat.lt_of_not_ge hgt))).2
      rw [twoSquare_backwardHit_eq'] at hbad; exact hbad (subset_closure (interior_subset hj₀_int))
    rw [twoSquare_backwardHit_eq'] at hc_k
    refine ⟨k, Nat.lt_succ_of_le hk_le, p.1.1, by
      rw [ite_eq_left hc_k]
      refine ⟨rfl, ⟨hx_pos, (DissipativeSystem.mem_systemDomain_iff.mp p.2).2.1⟩, ?_,
        fun j hjk ↦ ?_⟩
      · rwa [twoSquare_backwardHit_eq', P.openBarrierSet_def] at hy_k
      · have hj := hj_all j hjk; rw [twoSquare_backwardHit_eq'] at hj
        exact ⟨⟨hj.1, Int.fract_lt_one _⟩, hj.2⟩⟩
  · by_cases hc : ((P.origami.σa⁻¹) ^ k) c = targetSq
    · rw [ite_eq_left hc] at hp_mem
      rcases hp_mem with ⟨rfl, hx, hy_k, hj_all⟩
      refine ⟨hx.1, k, by rw [twoSquare_backwardHit_eq']; exact hc,
        by rw [twoSquare_backwardHit_eq', P.openBarrierSet_def]; exact hy_k, fun j hjk ↦ ?_⟩
      rw [twoSquare_backwardHit_eq']; exact ⟨(hj_all j hjk).1.1, (hj_all j hjk).2⟩
    · rw [ite_eq_right hc] at hp_mem; exact hp_mem.elim

private lemma finite_slopeUnion_of_branch (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (N₀ : ℕ) {α : ℝ} (hα : 0 ≤ α) (targetSq : twoSquareRegion.squares) :
    (twoSquareSystem B hB).IsExactSlopePolygonUnion α
      (⋃ (k ∈ Finset.range (N₀ + 1))
        (c₀ ∈ (Finset.univ : Finset twoSquareRegion.squares)),
        if (((twoSquareSystem B hB).origami.σa⁻¹) ^ k) c₀ = targetSq then
          { p | p.1.1 = c₀ ∧ p.1.2.1 ∈ Ioo 0 1 ∧
            Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ interior B ∧
            ∀ j < k, Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∈ Ioo 0 1 \ closure B }
        else ∅) := by
  classical
  obtain ⟨⟨F_int, hF_int, h_int_eq⟩, ⟨F_ext, hF_ext, h_ext_eq⟩⟩ :=
    isFinOrdUnion_interior_and_compl B hB
  have h_layer_ord (k : ℕ) : IsFinOrdUnion
      { z ∈ Icc (-α) 1 | Int.fract (z - (k : ℝ) * α) ∈ interior B ∧
        ∀ j < k, Int.fract (z - (j : ℝ) * α) ∈ Ioo 0 1 \ closure B } := by
    rw [show { z ∈ Icc (-α) 1 | Int.fract (z - (k : ℝ) * α) ∈ interior B ∧
        ∀ j < k, Int.fract (z - (j : ℝ) * α) ∈ Ioo 0 1 \ closure B } =
        { z ∈ Icc (-α) 1 | Int.fract (z - (k : ℝ) * α) ∈ interior B } ∩
        ⋂ j ∈ Finset.range k, { z ∈ Icc (-α) 1 | Int.fract (z - (j : ℝ) * α) ∈
          Ioo 0 1 \ closure B } from by
      ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Finset.mem_range]
      exact ⟨fun ⟨hz, hk, hj⟩ ↦ ⟨⟨hz, hk⟩, fun j hjk ↦ ⟨hz, hj j hjk⟩⟩,
        fun ⟨⟨hz, hk⟩, hj⟩ ↦ ⟨hz, hk, fun j hjk ↦ (hj j hjk).2⟩⟩]
    exact isFinOrdUnion_inter (isFinOrdUnion_preimage_fract_sub k hF_int h_int_eq)
      (isFinOrdUnion_biInter k fun j ↦ isFinOrdUnion_preimage_fract_sub j hF_ext h_ext_eq)
  let pieces (k : ℕ) (c₀ : twoSquareRegion.squares) :
      Set (twoSquareSystem B hB).SystemDomain :=
    if (((twoSquareSystem B hB).origami.σa⁻¹) ^ k) c₀ = targetSq then
      { p | p.1.1 = c₀ ∧ p.1.2.1 ∈ Ioo 0 1 ∧
        Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ interior B ∧
        ∀ j < k, Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∈ Ioo 0 1 \ closure B }
    else ∅
  have hpiece_strips (kc : ℕ × twoSquareRegion.squares) :
      ∃ L : Finset (twoSquareRegion.squares × Set ℝ × Set ℝ),
        (∀ t ∈ L, t.2.1.OrdConnected ∧ t.2.2.OrdConnected) ∧
        pieces kc.1 kc.2 = ⋃ t ∈ L, (twoSquareSystem B hB).slopeStrip α t.1 t.2.1 t.2.2 := by
    by_cases hc : (((twoSquareSystem B hB).origami.σa⁻¹) ^ kc.1) kc.2 = targetSq
    · obtain ⟨F, hF_ord, hF_eq⟩ := h_layer_ord kc.1
      refine ⟨F.image fun K ↦ (kc.2, Ioo 0 1, K), fun t ht ↦ ?_, ?_⟩
      · obtain ⟨K, hKF, rfl⟩ := Finset.mem_image.mp ht; exact ⟨ordConnected_Ioo, hF_ord K hKF⟩
      · ext p
        simp only [pieces, ite_eq_left hc, mem_ofPred_eq, mem_iUnion, exists_prop,
          Finset.mem_image, DissipativeSystem.mem_slopeStrip_iff,
          twoSquare_origamiBackwardStep']
        refine ⟨fun ⟨hpc, hpx, hk_mem, hj_mem⟩ ↦ ?_, fun ⟨_, ⟨K, hKF, rfl⟩, hpx, hpc, hK⟩ ↦ ?_⟩
        · obtain ⟨K, hKF, hK⟩ := mem_iUnion₂.mp (by
            rw [← hF_eq]
            refine ⟨twoSquare_fract_mem_Icc hα (p.1.2.2 - α * p.1.2.1), ?_, fun j hjk ↦ ?_⟩
            · rwa [fract_fract_sub]
            · rw [fract_fract_sub]; exact hj_mem j hjk)
          exact ⟨_, ⟨K, hKF, rfl⟩, hpx, hpc, hK⟩
        · have hz : Int.fract (p.1.2.2 - α * p.1.2.1) ∈ ⋃ K ∈ F, K := mem_biUnion hKF hK
          rw [← hF_eq] at hz
          refine ⟨hpc, hpx, ?_, fun j hjk ↦ ?_⟩
          · have h := hz.2.1; rwa [fract_fract_sub] at h
          · have h := hz.2.2 j hjk; rwa [fract_fract_sub] at h
    · exact ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by
        dsimp only [pieces]; rw [ite_eq_right hc]; ext p
        exact ⟨False.elim, fun h ↦ by
          obtain ⟨_, ht, _⟩ := mem_iUnion₂.mp h; exact Finset.notMem_empty _ ht⟩⟩
  choose L_fn hL_ord hL_eq using hpiece_strips
  let L_all : Finset (twoSquareRegion.squares × Set ℝ × Set ℝ) :=
    (Finset.range (N₀ + 1) ×ˢ (Finset.univ : Finset twoSquareRegion.squares)).biUnion L_fn
  let e := L_all.equivFin
  refine ⟨L_all.card, fun i ↦ (e.symm i).1.1, fun i ↦ (e.symm i).1.2.1,
    fun i ↦ (e.symm i).1.2.2, fun i ↦
      hL_ord _ _ (Finset.mem_biUnion.mp (e.symm i).2).choose_spec.2, ?_⟩
  ext p; simp only [mem_iUnion, exists_prop, Finset.mem_range, Finset.mem_univ, true_and]
  refine ⟨fun ⟨k, hk, c₀, hp⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.mp (by rw [← hL_eq (k, c₀)]; exact hp)
    exact ⟨e ⟨t, Finset.mem_biUnion.mpr ⟨(k, c₀),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_univ _⟩, ht⟩⟩,
      by simpa only [Equiv.symm_apply_apply] using hpt⟩
  · obtain ⟨kc, hkc, ht⟩ := Finset.mem_biUnion.mp (e.symm i).2
    exact ⟨kc.1, Finset.mem_range.mp (Finset.mem_product.mp hkc).1, kc.2,
      by change p ∈ pieces kc.1 kc.2; rw [hL_eq kc]; exact mem_biUnion ht hi⟩

theorem reverseFlowZone_isExactSlopePolygonUnion (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).IsExactSlopePolygonUnion α ((twoSquareSystem B hB).reverseFlowZone α) :=
  by
  let P := twoSquareSystem B hB
  obtain ⟨N₀, h_eq⟩ := branch_eq_finite_iUnion B hB hB_ne hα0 hα twoSq1
  have hrfz : P.reverseFlowZone α =
      { p : P.SystemDomain | 0 < p.1.2.1 ∧ ∃ k : ℕ, (P.backwardHit α k p.1).1 = twoSq1 ∧
        (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
        ∀ j < k, 0 < (P.backwardHit α j p.1).2 ∧ (P.backwardHit α j p.1).2 ∉ closure B } := by
    ext p; rw [P.mem_reverseFlowZone_iff]; simp only [mem_ofPred_eq]
    refine and_congr_right fun _ ↦ exists_congr fun k ↦ ?_
    rw [show P.origami.σa P.barrierSquare = twoSq1 from twoSquare_σa_eq0 B hB]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun _ _ ↦ and_congr_right fun _ ↦ twoSquare_avoid_iff _ _
  rw [hrfz, h_eq]; exact finite_slopeUnion_of_branch B hB N₀ hα0.le twoSq1

theorem openSyncCore_isExactSlopePolygonUnion (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).IsExactSlopePolygonUnion α (openSyncCore B hB α) := by
  obtain ⟨N₀, h_eq⟩ := branch_eq_finite_iUnion B hB hB_ne hα0 hα twoSq0
  exact (show openSyncCore B hB α = _ from h_eq) ▸ finite_slopeUnion_of_branch B hB N₀ hα0.le twoSq0

/-- **Theorem 1 (i)** for `W(P; α)`: the transient set is a finite union of polygons with vertical
or slope-`α` boundaries and total area `1`. -/
theorem transientSet_isSlopePolygonUnion (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).IsSlopePolygonUnion α ((twoSquareSystem B hB).transientSet α) ∧
    (twoSquareSystem B hB).phaseMeasure ((twoSquareSystem B hB).transientSet α) = 1 := by
  obtain ⟨m, c, Ix, Iy, hord, h_eq⟩ :=
    reverseFlowZone_isExactSlopePolygonUnion B hB hB_ne hα0 hα
  exact ⟨⟨m, c, Ix, Iy, hord, (transientSet_ae_eq_reverseFlowZone B hB hB_ne hα0 hα).trans
    (Filter.Eventually.of_forall fun p ↦ by rw [h_eq])⟩,
    phaseMeasure_transientSet B hB hB_ne hα0 hα⟩

/-- **Theorem 1 (i)** for `R(P; α)`: the recurrent set is a finite union of polygons with vertical
or slope-`α` boundaries and total area `1`. -/
theorem recurrentSet_isSlopePolygonUnion (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    (twoSquareSystem B hB).IsSlopePolygonUnion α ((twoSquareSystem B hB).recurrentSet α) ∧
    (twoSquareSystem B hB).phaseMeasure ((twoSquareSystem B hB).recurrentSet α) = 1 := by
  obtain ⟨m, c, Ix, Iy, hord, h_eq⟩ :=
    openSyncCore_isExactSlopePolygonUnion B hB hB_ne hα0 hα
  exact ⟨⟨m, c, Ix, Iy, hord, (openSyncCore_ae_eq_recurrentSet B hB hB_ne hα0 hα).symm.trans
    (Filter.Eventually.of_forall fun p ↦ by rw [h_eq])⟩,
    phaseMeasure_recurrentSet B hB hB_ne hα0 hα⟩

end PolygonalFiniteUnion

/-! ### Part 4: Invariance and Eventual Capture (`thm1 (ii)`–`(iii)`) -/

section InvarianceAndCapture

private lemma twoSquare_local_perturbation_of_avoid (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α : ℝ} (hα : 0 ≤ α) {q : (twoSquareSystem B hB).SystemDomain} (kq : ℕ)
    (hcq : ((twoSquareSystem B hB).backwardHit α kq q.1).1 = twoSq1)
    (hyq : ((twoSquareSystem B hB).backwardHit α kq q.1).2 ∈
      (twoSquareSystem B hB).openBarrierSet)
    (hjq : ∀ j < kq, 0 < ((twoSquareSystem B hB).backwardHit α j q.1).2 ∧
      ((twoSquareSystem B hB).backwardHit α j q.1).2 ∉ closure B) :
    ∃ r > 0, ∀ q' ∈ surfaceBall (twoSquareSystem B hB) q r,
      ∃ k' ≤ kq,
        ((twoSquareSystem B hB).backwardHit α k' q'.1).1 = twoSq1 ∧
        ((twoSquareSystem B hB).backwardHit α k' q'.1).2 ∈
          (twoSquareSystem B hB).openBarrierSet ∧
        ∀ j < k', 0 < ((twoSquareSystem B hB).backwardHit α j q'.1).2 ∧
          ((twoSquareSystem B hB).backwardHit α j q'.1).2 ∉ closure B := by
  let P := twoSquareSystem B hB
  have hj_Ioo : ∀ j ≤ kq, (P.backwardHit α j q.1).2 ∈ Ioo 0 1 := fun j hj ↦ by
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact P.openBarrierSet_subset_Ioo hyq
    · rw [twoSquare_backwardHit_eq' B hB α j q.1]
      exact ⟨(by rw [← twoSquare_backwardHit_eq']; exact (hjq j hlt).1), Int.fract_lt_one _⟩
  have hj_eps : ∀ j : ℕ, ∃ ε > 0, j ≤ kq → ∀ δ : ℝ, |δ| < ε →
      (P.backwardHit α j q.1).2 + δ ∈ Ioo 0 1 ∧
      (j = kq → (P.backwardHit α j q.1).2 + δ ∈ P.openBarrierSet) ∧
      (j < kq → (P.backwardHit α j q.1).2 + δ ∉ closure B) := fun j ↦ by
    by_cases hj : j ≤ kq
    · have hm := hj_Ioo j hj
      let y := (P.backwardHit α j q.1).2
      let e₁ := min y (1 - y); have he₁ : 0 < e₁ := lt_min hm.1 (sub_pos.mpr hm.2)
      have h₁ : ∀ δ : ℝ, |δ| < e₁ → y + δ ∈ Ioo 0 1 := fun δ hδ ↦
        ⟨by linarith [(abs_lt.mp hδ).1, min_le_left y (1 - y)],
         by linarith [(abs_lt.mp hδ).2, min_le_right y (1 - y)]⟩
      rcases eq_or_lt_of_le hj with rfl | hj_lt
      · have hPo : IsOpen P.openBarrierSet := by rw [P.openBarrierSet_def]; exact isOpen_interior
        obtain ⟨e₂, he₂, h₂⟩ := Metric.isOpen_iff.mp hPo _ hyq
        refine ⟨min e₁ e₂, lt_min he₁ he₂, fun _ δ hδ ↦ ⟨h₁ δ (hδ.trans_le (min_le_left _ _)),
          fun _ ↦ h₂ (Metric.mem_ball.mpr ?_), fun hlt ↦ (lt_irrefl _ hlt).elim⟩⟩
        rw [Real.dist_eq, add_sub_cancel_left]; exact hδ.trans_le (min_le_right _ _)
      · obtain ⟨e₂, he₂, h₂⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _
          (hjq j hj_lt).2
        refine ⟨min e₁ e₂, lt_min he₁ he₂, fun _ δ hδ ↦ ⟨h₁ δ (hδ.trans_le (min_le_left _ _)),
          fun heq ↦ (hj_lt.ne heq).elim, fun _ m ↦ h₂ (Metric.mem_ball.mpr ?_) m⟩⟩
        rw [Real.dist_eq, add_sub_cancel_left]; exact hδ.trans_le (min_le_right _ _)
    · exact ⟨1, one_pos, fun h ↦ (hj h).elim⟩
  choose ε_fn hε_pos hε_spec using hj_eps
  let S := Finset.range (kq + 1)
  have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ kq)⟩
  let ε := S.inf' hS ε_fn
  have hε : 0 < ε := (Finset.lt_inf'_iff hS).mpr fun i _ ↦ hε_pos i
  have hε_le {j : ℕ} (hj : j ≤ kq) : ε ≤ ε_fn j :=
    Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let r := ε / (2 * (1 + α))
  have hr_mul : (1 + α) * r < ε := by
    have : (1 + α) * r = ε / 2 := by dsimp only [r]; field_simp [show (1 + α : ℝ) ≠ 0 by positivity]
    linarith
  have h_bd {x₀ y₀ x₁ y₁ : ℝ} (hd : dist (x₁, y₁) (x₀, y₀) < r) :
      |(y₁ - α * x₁) - (y₀ - α * x₀)| < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have h := (abs_sub _ _).trans_lt (by
      rw [abs_mul, abs_of_nonneg hα]
      nlinarith [(le_max_left _ _).trans_lt hd, (le_max_right _ _).trans_lt hd] :
      |y₁ - y₀| + |α * (x₁ - x₀)| < (1 + α) * r)
    rw [show (y₁ - α * x₁) - (y₀ - α * x₀) = (y₁ - y₀) - α * (x₁ - x₀) by ring]
    exact h.trans hr_mul
  have h_shift {j : ℕ} (hj : j ≤ kq) {z δ : ℝ} (hδ : |δ| < ε)
      (hfr : Int.fract z = (P.backwardHit α j q.1).2) :
      Int.fract (z + δ) = (P.backwardHit α j q.1).2 + δ := by
    have hIoo := (hε_spec j hj δ (hδ.trans_le (hε_le hj))).1
    rw [show z + δ = (⌊z⌋ : ℝ) + ((P.backwardHit α j q.1).2 + δ) by rw [← hfr, Int.fract]; ring,
      add_comm, Int.fract_add_intCast, Int.fract_eq_self.mpr (Ioo_subset_Ico_self hIoo)]
  have h_finish (q' : P.SystemDomain) (m₀ : ℕ) (hm₀ : m₀ ≤ kq) (δ : ℝ) (hδ : |δ| < ε)
      (hc : ∀ j ≤ kq - m₀, (((P.origami.σa⁻¹) ^ j) q'.1.1) = (P.backwardHit α (j + m₀) q.1).1)
      (hy : ∀ j ≤ kq - m₀, Int.fract (q'.1.2.2 - α * q'.1.2.1 - (j : ℝ) * α) =
        (P.backwardHit α (j + m₀) q.1).2 + δ) :
      ∃ k' ≤ kq, (P.backwardHit α k' q'.1).1 = twoSq1 ∧
        (P.backwardHit α k' q'.1).2 ∈ P.openBarrierSet ∧
        ∀ j < k', 0 < (P.backwardHit α j q'.1).2 ∧ (P.backwardHit α j q'.1).2 ∉ closure B := by
    refine ⟨kq - m₀, Nat.sub_le kq m₀, ?_, ?_, fun j hj ↦ ?_⟩
    · rw [twoSquare_backwardHit_eq', hc (kq - m₀) le_rfl, Nat.sub_add_cancel hm₀]; exact hcq
    · rw [twoSquare_backwardHit_eq', hy (kq - m₀) le_rfl, Nat.sub_add_cancel hm₀]
      exact (hε_spec kq le_rfl δ (hδ.trans_le (hε_le le_rfl))).2.1 rfl
    · rw [twoSquare_backwardHit_eq', hy j hj.le]
      have hs := hε_spec (j + m₀) (by omega) δ (hδ.trans_le (hε_le (by omega)))
      exact ⟨hs.1.1, hs.2.2 (by omega)⟩
  refine ⟨r, div_pos hε (by positivity), fun q' hq' ↦ ?_⟩
  rcases mem_surfaceBall_iff.mp hq' with
      ⟨hc, hdist⟩ | ⟨_, hy_zero, hc, hdist⟩ | ⟨hx_zero, _, hnot_bar, hc, hdist⟩
  · let δ := (q'.1.2.2 - α * q'.1.2.1) - (q.1.2.2 - α * q.1.2.1)
    have hδ : |δ| < ε := h_bd hdist
    refine h_finish q' 0 (Nat.zero_le _) δ hδ
      (fun j _ ↦ by rw [add_zero, twoSquare_backwardHit_eq', hc]) fun j hj ↦ ?_
    rw [add_zero, show q'.1.2.2 - α * q'.1.2.1 - (j : ℝ) * α =
        (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) + δ by dsimp only [δ]; ring]
    exact h_shift hj hδ (by rw [twoSquare_backwardHit_eq'])
  · let δ := (q'.1.2.2 - α * q'.1.2.1) - (1 - α * q.1.2.1)
    have hδ : |δ| < ε := h_bd hdist
    refine h_finish q' 0 (Nat.zero_le _) δ hδ (fun j _ ↦ by
        rw [add_zero, twoSquare_backwardHit_eq', hc,
          show P.origami.σb⁻¹ q.1.1 = q.1.1 from by
            have h := twoSquare_σb_pow_inv B hB 1 q.1.1; rwa [pow_one] at h])
      fun j hj ↦ ?_
    rw [add_zero, show q'.1.2.2 - α * q'.1.2.1 - (j : ℝ) * α =
        (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α + δ) + (1 : ℤ) by
      dsimp only [δ]; rw [hy_zero]; push_cast; ring, Int.fract_add_intCast]
    exact h_shift hj hδ (by rw [twoSquare_backwardHit_eq'])
  · have hkq_pos : 1 ≤ kq := by
      by_contra! h0; obtain rfl : kq = 0 := Nat.lt_one_iff.mp h0
      rw [twoSquare_backwardHit_eq', pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, zero_mul,
        sub_zero, hx_zero, mul_zero, sub_zero] at hcq hyq
      have hq_dom := DissipativeSystem.mem_systemDomain_iff.mp q.2
      rw [Int.fract_eq_self.mpr ⟨hq_dom.2.2.1, hq_dom.2.2.2⟩, P.openBarrierSet_def] at hyq
      exact hnot_bar ⟨hcq.trans (twoSquare_σa_eq0 B hB).symm, subset_closure (interior_subset hyq)⟩
    let δ := (q'.1.2.2 - α * q'.1.2.1) - (q.1.2.2 - α * 1)
    have hδ : |δ| < ε := h_bd hdist
    refine h_finish q' 1 hkq_pos δ hδ (fun j _ ↦ by
        rw [twoSquare_backwardHit_eq', hc, ← Equiv.Perm.mul_apply, ← pow_succ]) fun j hj ↦ ?_
    rw [show q'.1.2.2 - α * q'.1.2.1 - (j : ℝ) * α =
        (q.1.2.2 - α * q.1.2.1 - ((j + 1 : ℕ) : ℝ) * α) + δ by
      dsimp only [δ]; rw [hx_zero]; push_cast; ring]
    exact h_shift (by omega) hδ (by rw [twoSquare_backwardHit_eq'])

private lemma fullReverseFlowZone_disjoint_flow_of_gt (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (k : ℕ) {α t : ℝ} (ht : 0 ≤ t) (ht_gt : ((k : ℝ) + 1) * √(1 + α ^ 2) < t)
    (D : Set (twoSquareSystem B hB).SystemDomain)
    (hD : ∀ q ∈ D, ∃ kq ≤ k,
      ((twoSquareSystem B hB).backwardHit α kq q.1).1 = twoSq1 ∧
      ((twoSquareSystem B hB).backwardHit α kq q.1).2 ∈ (twoSquareSystem B hB).openBarrierSet ∧
      ∀ j < kq, 0 < ((twoSquareSystem B hB).backwardHit α j q.1).2 ∧
        ((twoSquareSystem B hB).backwardHit α j q.1).2 ∉ closure B) :
    Disjoint D ((fun q ↦ (twoSquareSystem B hB).dissipativeFlowDom α t ht q) '' D) := by
  let P := twoSquareSystem B hB
  refine disjoint_left.mpr fun p hpD ⟨q, _, hqp⟩ ↦ ?_
  obtain ⟨kp, hkp_le, hcp, hyp, hjp⟩ := hD p hpD
  have hh_gt : (k : ℝ) + 1 < t / √(1 + α ^ 2) :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr ht_gt
  have hq_dom := DissipativeSystem.mem_systemDomain_iff.mp q.2
  have hnot_lt : ¬ (q.1.2.1 + t / √(1 + α ^ 2) < 1) := by linarith [hq_dom.1]
  have hp_eq : p.1 = flowWithHoriz P.origami P.edgeTarget α (t / √(1 + α ^ 2)) q.1 := by
    rw [← hqp, P.coe_dissipativeFlowDom]; rfl
  obtain ⟨hstart_Ico, hstart_not, _, _, hbh⟩ :=
    twoSquare_flow_ge_one_backwardHit B hB α (t / √(1 + α ^ 2)) q.1 hnot_lt
  rw [← hp_eq] at hbh
  have hkm : kp ≤ ⌊q.1.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1 := by
    have hfl : ((k + 1 : ℕ) : ℤ) ≤ ⌊q.1.2.1 + t / √(1 + α ^ 2)⌋ :=
      Int.le_floor.mpr (by push_cast; linarith [hq_dom.1])
    omega
  refine twoSquare_iterate_edgeInv_not_rfz B hB α hkm hstart_Ico hstart_not (fun j hjk ↦ ?_) ?_
  · have h2 := (hjp j hjk).2; rw [hbh j] at h2; exact (twoSquare_avoid_iff _ _).mpr h2
  · rw [← hbh kp]; exact ⟨hcp, hyp⟩

/-- Every point of `fullReverseFlowZone B hB α` is wandering, i.e.
`fullReverseFlowZone B hB α ⊆ P.transientSet α`. -/
theorem fullReverseFlowZone_subset_transientSet (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α : ℝ} (hα : 0 ≤ α) :
    fullReverseFlowZone B hB α ⊆ (twoSquareSystem B hB).transientSet α := by
  let P := twoSquareSystem B hB
  intro p ⟨k, hc_k, hy_k, hj_all⟩
  by_cases hx0 : 0 < p.1.2.1
  · exact P.reverseFlowZone_subset_transientSet hα ⟨hx0, k, hc_k, hy_k, hj_all⟩
  · let D : Set P.SystemDomain :=
      { q | ∃ kq ≤ k, (P.backwardHit α kq q.1).1 = twoSq1 ∧
        (P.backwardHit α kq q.1).2 ∈ P.openBarrierSet ∧
        ∀ j < kq, 0 < (P.backwardHit α j q.1).2 ∧ (P.backwardHit α j q.1).2 ∉ closure B }
    have hD_open : IsOpen D := by
      rw [isOpen_systemDomain_iff]
      intro q ⟨kq, hkq_le, hcq, hyq, hjq⟩
      obtain ⟨r, hr, hq'⟩ := twoSquare_local_perturbation_of_avoid B hB hα kq hcq hyq hjq
      exact ⟨r, hr, fun s hs ↦ let ⟨ks, hks, h1, h2, h3⟩ := hq' s hs
        ⟨ks, hks.trans hkq_le, h1, h2, h3⟩⟩
    rw [DissipativeSystem.mem_transientSet_iff, DissipativeSystem.isWanderingPoint_def]
    exact ⟨D, hD_open, ⟨k, le_rfl, hc_k, hy_k, fun j hj ↦
        ⟨(hj_all j hj).1, (twoSquare_avoid_iff _ _).mp (hj_all j hj).2⟩⟩,
      ((k : ℝ) + 1) * √(1 + α ^ 2), by positivity,
      fun t ht ht_gt ↦ fullReverseFlowZone_disjoint_flow_of_gt B hB k ht ht_gt D fun _ h ↦ h⟩

/-- Strict forward invariance of `P.reverseFlowComplement α` starting from any point in
`P.recurrentSet α`. -/
theorem reverseFlowComplement_mapsTo_of_recurrentSet (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : 0 ≤ t) {p : (twoSquareSystem B hB).SystemDomain}
    (hp : p ∈ (twoSquareSystem B hB).recurrentSet α) :
    (twoSquareSystem B hB).dissipativeFlowDom α t ht p ∈
      (twoSquareSystem B hB).reverseFlowComplement α := by
  let P := twoSquareSystem B hB
  have hq_not := fullReverseFlowZone_compl_mapsTo B hB hα ht fun hmem ↦
    hp (fullReverseFlowZone_subset_transientSet B hB hα hmem)
  rw [P.mem_reverseFlowComplement_iff]
  exact fun hrfz ↦ hq_not (reverseFlowZone_subset_fullReverseFlowZone B hB α hrfz)

/-- Forward-clean trajectory predicate: none of the forward vertical-edge crossings hit `0` or
`frontier B`. -/
def IsFwdClean (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    (p : (twoSquareSystem B hB).SystemDomain) : Prop :=
  ∀ j : ℕ, Int.fract (p.1.2.2 + α * (1 - p.1.2.1) + (j : ℝ) * α) ∉ insert (0 : ℝ) (frontier B)

lemma isFwdClean_def (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    (p : (twoSquareSystem B hB).SystemDomain) :
    IsFwdClean B hB α p ↔
      ∀ j : ℕ, Int.fract (p.1.2.2 + α * (1 - p.1.2.1) + (j : ℝ) * α) ∉
        insert (0 : ℝ) (frontier B) := Iff.rfl

theorem twoSquare_phaseMeasure_fwdClean (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    ∀ᵐ p : (twoSquareSystem B hB).SystemDomain ∂(twoSquareSystem B hB).phaseMeasure,
      IsFwdClean B hB α p := by
  have hS_cnt : (insert (0 : ℝ) (frontier B)).Countable := (hB.finite_frontier.insert 0).countable
  have hfr_cnt : (Int.fract ⁻¹' insert (0 : ℝ) (frontier B)).Countable :=
    (hS_cnt.biUnion fun y _ ↦ Set.countable_iUnion fun k : ℤ ↦
      Set.countable_singleton (y + (k : ℝ))).mono fun x hx ↦
        show x ∈ ⋃ y ∈ insert (0 : ℝ) (frontier B), ⋃ k : ℤ, ({y + (k : ℝ)} : Set ℝ) from
          mem_iUnion₂.mpr ⟨Int.fract x, mem_preimage.mp hx,
            mem_iUnion.mpr ⟨⌊x⌋, mem_singleton_iff.mpr (Int.fract_add_floor x).symm⟩⟩
  let bad (j : ℕ) : Set (ℝ × ℝ) :=
    { q | Int.fract (q.2 + α * (1 - q.1) + (j : ℝ) * α) ∈ insert (0 : ℝ) (frontier B) }
  have hbad_m (j : ℕ) : MeasurableSet (bad j) := hS_cnt.measurableSet.preimage
    (measurable_fract.comp
      ((measurable_snd.add ((measurable_const.sub measurable_fst).const_mul α)).add
        measurable_const))
  have hbad_null (j : ℕ) : (volume : Measure (ℝ × ℝ)) (bad j) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (hbad_m j)]
    have hslice (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' bad j) = 0 := by
      rw [show Prod.mk x ⁻¹' bad j = (· + (α * (1 - x) + (j : ℝ) * α)) ⁻¹'
          (Int.fract ⁻¹' insert (0 : ℝ) (frontier B)) from by
        ext y; simp only [bad, mem_preimage, mem_ofPred_eq, add_assoc],
        measure_preimage_add_right, hfr_cnt.measure_zero]
    simp_rw [hslice, lintegral_zero]
  let Good : Set (ℝ × ℝ) := ⋂ j : ℕ, (bad j)ᶜ
  have hGood_m : MeasurableSet Good := MeasurableSet.iInter fun j ↦ (hbad_m j).compl
  have hvol_null : (volume.restrict (Ico 0 1 ×ˢ Ico 0 1)) Goodᶜ = 0 := by
    rw [Measure.restrict_apply hGood_m.compl]
    exact measure_mono_null inter_subset_left
      (by rw [show Goodᶜ = ⋃ j : ℕ, bad j from by simp [Good]]; exact measure_iUnion_null hbad_null)
  have hm_proj : Measurable (fun p : (twoSquareSystem B hB).SystemDomain ↦ p.1.2) :=
    measurable_snd.comp measurable_subtype_coe
  have hpre : (twoSquareSystem B hB).phaseMeasure
      ((fun p : (twoSquareSystem B hB).SystemDomain ↦ p.1.2) ⁻¹' Goodᶜ) = 0 := by
    rw [← Measure.map_apply hm_proj hGood_m.compl, twoSquare_proj_map_phaseMeasure B hB,
      smul_apply, smul_eq_mul, hvol_null, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hpre
  simpa only [IsFwdClean, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_iInter, not_forall,
    not_not, Good, bad] using hp

private lemma mem_recurrentSet_of_forall_surfaceBall_openSyncCore (B : Set ℝ)
    (hB : IsFiniteIntervalUnion B) (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α)
    (hα : Irrational α) {q : (twoSquareSystem B hB).SystemDomain}
    (hq : ∀ r > 0, ∃ q' ∈ surfaceBall (twoSquareSystem B hB) q r, q' ∈ openSyncCore B hB α) :
    q ∈ (twoSquareSystem B hB).recurrentSet α := by
  by_contra hwand
  rw [DissipativeSystem.mem_recurrentSet_iff, not_not,
    DissipativeSystem.isWanderingPoint_def] at hwand
  obtain ⟨D, hD_open, hqD, t₀, ht₀, hdisj⟩ := hwand
  obtain ⟨r, hr, hball⟩ := isOpen_systemDomain_iff.mp hD_open q hqD
  obtain ⟨q', hq'_ball, hq'_sync⟩ := hq r hr
  exact openSyncCore_subset_recurrentSet B hB hB_ne hα0 hα hq'_sync
    ⟨D, hD_open, hball hq'_ball, t₀, ht₀, hdisj⟩

theorem openSyncCore_mapsTo_recurrentSet_of_fwdClean (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    {p : (twoSquareSystem B hB).SystemDomain} (hp : p ∈ openSyncCore B hB α)
    (hclean : IsFwdClean B hB α p) {t : ℝ} (ht : 0 ≤ t) :
    (twoSquareSystem B hB).dissipativeFlowDom α t ht p ∈
      (twoSquareSystem B hB).recurrentSet α := by
  classical
  let P := twoSquareSystem B hB
  have hq_sync_of_pos : ∀ s : ℝ, ∀ hs : 0 ≤ s,
      0 < (P.dissipativeFlowDom α s hs p).1.2.1 →
      P.dissipativeFlowDom α s hs p ∈ openSyncCore B hB α := by
    intro s hs hqx_pos
    let q := P.dissipativeFlowDom α s hs p; let h := s / √(1 + α ^ 2)
    have hq_eq : q.1 = flowWithHoriz P.origami P.edgeTarget α h p.1 :=
      P.coe_dissipativeFlowDom α s hs p
    by_cases hlt : p.1.2.1 + h < 1
    · have hbh := hq_eq ▸ twoSquare_backwardHit_flow_lt B hB p.1 hlt
      rcases hp with ⟨_, kp, hck, hyk, hjk⟩
      exact ⟨hqx_pos, kp, by rwa [hbh kp], by rwa [hbh kp], fun j hj ↦ by
        rw [hbh j]; exact hjk j hj⟩
    · obtain ⟨hstart_Ico, _, _, hy_edge, hbh⟩ :=
        twoSquare_flow_ge_one_backwardHit B hB α h p.1 hlt
      rw [← hq_eq] at hbh
      let y₁ := Int.fract (p.1.2.2 + α * (1 - p.1.2.1))
      let startEdge : twoSquareRegion.squares × ℝ := (P.edgeTarget p.1.1 y₁, y₁)
      let m := ⌊p.1.2.1 + h⌋.toNat - 1
      by_cases hhit : ∃ r ≤ m, ((edgeMapWith P.origami P.edgeTarget α)^[m - r] startEdge).2 ∈ B
      · let r₀ := Nat.find hhit; have hr₀_spec := Nat.find_spec hhit
        have hnot_fr (j : ℕ) : ((edgeMapWith P.origami P.edgeTarget α)^[m - j] startEdge).2 ∉
            insert (0 : ℝ) (frontier B) := by rw [hy_edge]; exact hclean (m - j)
        have hr₀_int : ((edgeMapWith P.origami P.edgeTarget α)^[m - r₀] startEdge).2 ∈
            interior B := by
          by_contra hni; exact hnot_fr r₀ (Or.inr ⟨subset_closure hr₀_spec.2, hni⟩)
        have hr₀_sq : ((edgeMapWith P.origami P.edgeTarget α)^[m - r₀] startEdge).1 = twoSq0 := by
          cases hmr : m - r₀ with
          | zero =>
            have h2 := hr₀_spec.2; rw [hmr, Function.iterate_zero_apply] at h2
            exact twoSquareSystem_edgeTarget_sync B hB p.1.1 h2
          | succ r =>
            rw [Function.iterate_succ_apply']
            have hy' : Int.fract (((edgeMapWith P.origami P.edgeTarget α)^[r] startEdge).2 + α) ∈
                B := by
              have := hr₀_spec.2; rwa [hmr, Function.iterate_succ_apply', edgeMapWith_def] at this
            exact (twoSquare_edgeMapWith_sync_step' B hB α _ _).1.trans (ite_eq_left hy')
        have hstep_eq (j : ℕ) (hj : j ≤ r₀) :
            P.backwardHit α j q.1 = (edgeMapWith P.origami P.edgeTarget α)^[m - j] startEdge := by
          rw [hbh j]
          exact twoSquare_edgeInv_edgeMapWith_cancel B hB α (hj.trans hr₀_spec.1) hstart_Ico
            fun i hij hm_mem ↦ Nat.find_min hhit (hij.trans_le hj)
              ⟨(hij.trans_le hj).le.trans hr₀_spec.1, hm_mem⟩
        refine ⟨hqx_pos, r₀, by rw [hstep_eq r₀ le_rfl]; exact hr₀_sq,
          by rw [hstep_eq r₀ le_rfl, P.openBarrierSet_def]; exact hr₀_int, fun j hjr₀ ↦ ?_⟩
        rw [hstep_eq j hjr₀.le]
        have hnb := hnot_fr j; rw [mem_insert_iff, not_or] at hnb
        exact ⟨lt_of_le_of_ne (by rw [hy_edge]; exact Int.fract_nonneg _) (Ne.symm hnb.1),
          fun hcl ↦ hnb.2 ⟨hcl, fun hi ↦
            Nat.find_min hhit hjr₀ ⟨hjr₀.le.trans hr₀_spec.1, interior_subset hi⟩⟩⟩
      · push Not at hhit
        obtain ⟨hstep_all, hbh_shift⟩ := twoSquare_backwardHit_flow_ge_shift B hB p.1 hlt hhit
        rw [← hq_eq] at hstep_all hbh_shift
        rcases hp with ⟨_, kp, hck, hyk, hjk⟩
        refine ⟨hqx_pos, m + 1 + kp, by rw [hbh_shift kp]; exact hck,
          by rw [hbh_shift kp]; exact hyk, fun j hjl ↦ ?_⟩
        by_cases hjm : j ≤ m
        · rw [hstep_all j hjm]
          have hnb := hclean (m - j); rw [← hy_edge (m - j), mem_insert_iff, not_or] at hnb
          exact ⟨lt_of_le_of_ne (by rw [hy_edge]; exact Int.fract_nonneg _) (Ne.symm hnb.1),
            fun hcl ↦ hnb.2 ⟨hcl, fun hi ↦ hhit j hjm (interior_subset hi)⟩⟩
        · obtain ⟨r, rfl⟩ : ∃ r : ℕ, j = m + 1 + r := ⟨j - (m + 1), by omega⟩
          rw [hbh_shift r]; exact hjk r (by omega)
  let q := P.dissipativeFlowDom α t ht p
  by_cases hqx_pos : 0 < q.1.2.1
  · exact openSyncCore_subset_recurrentSet B hB hB_ne hα0 hα (hq_sync_of_pos t ht hqx_pos)
  · have hq_dom := DissipativeSystem.mem_systemDomain_iff.mp q.2
    have hqx_zero : q.1.2.1 = 0 := le_antisymm (not_lt.mp hqx_pos) hq_dom.1
    refine mem_recurrentSet_of_forall_surfaceBall_openSyncCore B hB hB_ne hα0 hα fun r hr ↦ ?_
    have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
    let δ := min (r / (2 * (1 + α))) (min (1 / 2 : ℝ) (1 - q.1.2.2) / (2 * (1 + α)))
    have hδ_pos : 0 < δ := lt_min (by positivity)
      (div_pos (lt_min (by norm_num) (sub_pos.mpr hq_dom.2.2.2)) (by positivity))
    have hα_div : α / (2 * (1 + α)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hδ_lt1 : δ < 1 := by
      have hle : δ ≤ (1 / 2 : ℝ) / (2 * (1 + α)) :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
      linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 1 ≤ 2 * (1 + α))]
    have hδ_y : α * δ < 1 - q.1.2.2 := by
      have hle : δ ≤ (1 - q.1.2.2) / (2 * (1 + α)) :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
      have h1 := mul_le_mul_of_nonneg_left hle hα0.le
      rw [show α * ((1 - q.1.2.2) / (2 * (1 + α))) = (1 - q.1.2.2) * (α / (2 * (1 + α)))
        by ring] at h1
      nlinarith [sub_pos.mpr hq_dom.2.2.2]
    let dt := δ * √(1 + α ^ 2); have hdt_pos : 0 < dt := mul_pos hδ_pos hden
    let q' := P.dissipativeFlowDom α (t + dt) (by positivity) p
    have hq'_eq : q'.1 = (q.1.1, δ, q.1.2.2 + α * δ) := by
      have hsem : P.dissipativeFlow α (t + dt) p.1 = P.dissipativeFlow α dt q.1 := by
        rw [← P.dissipativeFlow_add hα0.le ht hdt_pos.le p.2]; rfl
      rw [P.coe_dissipativeFlowDom, hsem, P.dissipativeFlow_def, flowWithTime_def,
        show dt / √(1 + α ^ 2) = δ by dsimp only [dt]; exact mul_div_cancel_right₀ _ hden.ne',
        twoSquare_flowWithHoriz_of_lt B hB (by linarith [hqx_zero, hδ_lt1]), hqx_zero, zero_add,
        Int.fract_eq_self.mpr ⟨add_nonneg hq_dom.2.2.1 (mul_nonneg hα0.le hδ_pos.le), by linarith⟩]
    have hq'_ball : q' ∈ surfaceBall P q r := by
      refine Or.inl ⟨by rw [hq'_eq], max_lt ?_ ?_⟩
      · rw [hq'_eq, Real.dist_eq, hqx_zero, sub_zero, abs_of_pos hδ_pos]
        have h1 : δ ≤ r / (2 * (1 + α)) := min_le_left _ _
        have h2 : r / (2 * (1 + α)) < r := by rw [div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      · rw [hq'_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos hα0 hδ_pos)]
        have h1 := mul_le_mul_of_nonneg_left (min_le_left (r / (2 * (1 + α)))
          (min (1 / 2 : ℝ) (1 - q.1.2.2) / (2 * (1 + α)))) hα0.le
        rw [show α * (r / (2 * (1 + α))) = r * (α / (2 * (1 + α))) by ring] at h1; nlinarith
    exact ⟨q', hq'_ball, hq_sync_of_pos (t + dt) (by positivity) (by rw [hq'_eq]; exact hδ_pos)⟩

/-- Almost-everywhere forward invariance of `P.recurrentSet α`. -/
theorem recurrentSet_mapsTo_ae (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    ∀ᵐ p ∂(twoSquareSystem B hB).phaseMeasure,
      p ∈ (twoSquareSystem B hB).recurrentSet α →
        ∀ t : ℝ, ∀ ht : 0 ≤ t,
          (twoSquareSystem B hB).dissipativeFlowDom α t ht p ∈
            (twoSquareSystem B hB).recurrentSet α := by
  filter_upwards [openSyncCore_ae_eq_recurrentSet B hB hB_ne hα0 hα,
    twoSquare_phaseMeasure_fwdClean B hB α] with p hp_ae hp_clean hp_rec t ht
  exact openSyncCore_mapsTo_recurrentSet_of_fwdClean B hB hB_ne hα0 hα (hp_ae.mpr hp_rec)
    hp_clean ht

/-- **Theorem 1 (iii)** eventual capture: every trajectory starting from any point
`p : P.SystemDomain` enters `R(P; α)` in finite time and remains in `R(P; α)` thereafter. -/
theorem eventual_mem_recurrentSet (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (p : (twoSquareSystem B hB).SystemDomain) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ t ≥ t₁, ∀ ht : 0 ≤ t,
      (twoSquareSystem B hB).dissipativeFlowDom α t ht p ∈
        (twoSquareSystem B hB).recurrentSet α := by
  obtain ⟨t₁, ht₁, hsync⟩ := twoSquare_flow_eventual_sync B hB hB_ne hα0 hα p
  refine ⟨t₁, ht₁, fun t ht_ge ht ↦ ?_⟩
  let q := (twoSquareSystem B hB).dissipativeFlowDom α t ht p
  by_cases hqx : 0 < q.1.2.1
  · exact openSyncCore_subset_recurrentSet B hB hB_ne hα0 hα ((hsync t ht_ge ht).1 hqx)
  · have hq0 : q.1.2.1 = 0 :=
      le_antisymm (not_lt.mp hqx) (DissipativeSystem.mem_systemDomain_iff.mp q.2).1
    exact mem_recurrentSet_of_forall_surfaceBall_openSyncCore B hB hB_ne hα0 hα
      ((hsync t ht_ge ht).2 hq0)

end InvarianceAndCapture

end Papers.arxiv_2404_00078
