/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty, Arijit Ghosh, Soumi
   Nandi, "A geometric proof of the infinite $(p, q)$-theorem for hyperplane piercing",
   arXiv:2402.10012, https://arxiv.org/abs/2402.10012, DOI:
   https://doi.org/10.1556/012.2026.04357. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FlatTransversal

import Papers.arxiv_2402_10012.Defs

/-!
# The 1-Dimensional Base Case (`arXiv:2402.10012`)

Formalization of the 1-dimensional base case for hyperplane collections of compact connected sets
in `ℝ^1`, together with its tail-collection generalization used in the inductive construction of
$(d-1)$-independent sequences.

## Main declarations

- `tail_zeroth_case`: tail-collection 1-dimensional base case.
- `zeroth_case`: 1-dimensional base case for hyperplane collections.

## Source correspondence

- `hyperplane_proof.tex` (`\label{cl:0th_case}`, lines 56–81):
  `tail_zeroth_case`, `zeroth_case`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_10012

open EuclideanGeometry
open scoped InnerProductSpace

section ZerothCase

private lemma isBounded_euclideanSpace_one {B : Set (EuclideanSpace ℝ (Fin 1))}
    (hB : IsCompact B) : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ B, |x 0| < R := by
  obtain ⟨R, hR⟩ := hB.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  refine ⟨max R 0 + 1, by positivity, fun x hx ↦ ?_⟩
  have hle : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  linarith [le_max_left R 0, le_max_right R 0]

private lemma exists_mem_disjoint_finset_of_tail_p1 {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin 1)))}
    (p : EuclideanSpace ℝ (Fin 1))
    (hp1 : ∀ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U → p ∈ U → Bornology.IsBounded U →
      IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ U}))
    (I : Finset ℕ) (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin 1)))
    (hB_comp : ∀ k ∈ I, IsCompact (B k)) (hB_not_p : ∀ k ∈ I, p ∉ B k) :
    ∃ n : ℕ, ∃ B' ∈ ℱ n, p ∉ B' ∧ (∀ k ∈ I, Disjoint (B k) B') ∧
      (∀ k ∈ I, idx k < n) := by
  classical
  let N₀ : ℕ := I.sup idx + 1
  have hdist_pos : ∀ k : I, 0 < Metric.infDist p (B k.1) ∨ B k.1 = ∅ := fun k ↦ by
    rcases (B k.1).eq_empty_or_nonempty with hemp | hne
    · exact Or.inr hemp
    · left
      exact ((hB_comp k.1 k.2).isClosed.notMem_iff_infDist_pos hne).mp (hB_not_p k.1 k.2)
  let radFun : I → ℝ := fun k ↦
    if h : B k.1 = ∅ then 1 else Metric.infDist p (B k.1) / 2
  have hrad_pos : ∀ k : I, 0 < radFun k := fun k ↦ by
    by_cases h : B k.1 = ∅
    · simp [radFun, h]
    · simp only [radFun, h, ↓reduceDIte]
      have hpos := (hdist_pos k).resolve_right h
      positivity
  let r : ℝ := if h : (Finset.univ : Finset I).Nonempty then
      (Finset.univ : Finset I).inf' h radFun
    else 1
  have hr_pos : 0 < r := by
    by_cases h : (Finset.univ : Finset I).Nonempty
    · simp only [r, h, ↓reduceDIte]
      rw [Finset.lt_inf'_iff]
      intro k _
      exact hrad_pos k
    · simp only [r, h, ↓reduceDIte]
      norm_num
  let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball p r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hpU : p ∈ U := Metric.mem_ball_self hr_pos
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball
  have htailU := hp1 U hU_open hpU hU_bdd
  have hp_hyp : ({(AffineSubspace.hyperplaneOfNormal
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (p 0) : Set (EuclideanSpace ℝ (Fin 1)))} :
      Set (Set (EuclideanSpace ℝ (Fin 1)))) ⊆ hyperplanes (EuclideanSpace ℝ (Fin 1)) := by
    rw [Set.singleton_subset_iff, mem_hyperplanes_iff]
    have hu : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp at h0
    exact ⟨_, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu _, rfl⟩
  have htail_diff := htailU.diff_pierced (Set.finite_singleton _) hp_hyp
  obtain ⟨n, hn_ge, B', ⟨hBn, hB'sub⟩, hB'disj⟩ := htail_diff.exists_mem_ge N₀
  have hdisj_p := hB'disj _ (Set.mem_singleton _)
  have hp_not_B' : p ∉ B' := fun hpB' ↦ by
    apply hdisj_p
    refine ⟨p, hpB', ?_⟩
    have hu : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp at h0
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal hu, EuclideanSpace.inner_single_left,
      map_one, one_mul]
  refine ⟨n, B', hBn, hp_not_B', fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro x hxBk hxB'
    have hne_Bk : B k ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hxBk⟩
    have hxU : x ∈ U := hB'sub hxB'
    have hdist_lt : dist p x < r := by simpa [U, Metric.mem_ball, dist_comm] using hxU
    have hr_le : r ≤ radFun ⟨k, hk⟩ := by
      have hne_I : (Finset.univ : Finset I).Nonempty := ⟨⟨k, hk⟩, Finset.mem_univ _⟩
      simp only [r, hne_I, ↓reduceDIte]
      exact Finset.inf'_le radFun (Finset.mem_univ ⟨k, hk⟩)
    have hinf_le : Metric.infDist p (B k) ≤ dist p x := Metric.infDist_le_dist_of_mem hxBk
    have hrad_eq : radFun ⟨k, hk⟩ = Metric.infDist p (B k) / 2 := by
      simp [radFun, hne_Bk]
    have hinf_pos : 0 < Metric.infDist p (B k) := (hdist_pos ⟨k, hk⟩).resolve_right hne_Bk
    linarith
  · have hle : idx k ≤ I.sup idx := Finset.le_sup (f := idx) hk
    omega

private lemma exists_mem_disjoint_finset_of_tail_p2 {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin 1)))}
    (p : EuclideanSpace ℝ (Fin 1))
    (hp2 : ∀ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U → p ∈ U →
      Bornology.IsBounded U → IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ Uᶜ}))
    (I : Finset ℕ) (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin 1)))
    (hB_comp : ∀ k ∈ I, IsCompact (B k)) :
    ∃ n : ℕ, ∃ B' ∈ ℱ n, (∀ k ∈ I, Disjoint (B k) B') ∧ (∀ k ∈ I, idx k < n) := by
  classical
  let N₀ : ℕ := I.sup idx + 1
  let radOf : I → ℝ := fun k ↦ (isBounded_euclideanSpace_one (hB_comp k.1 k.2)).choose
  let Rmax : ℝ := if h : (Finset.univ : Finset I).Nonempty then
      (Finset.univ : Finset I).sup' h radOf
    else 0
  have hRmax_nonneg : 0 ≤ Rmax := by
    by_cases h : (Finset.univ : Finset I).Nonempty
    · simp only [Rmax, h, ↓reduceDIte]
      obtain ⟨k, hk⟩ := h
      exact le_trans (isBounded_euclideanSpace_one (hB_comp k.1 k.2)).choose_spec.1.le
        (Finset.le_sup' radOf hk)
    · simp only [Rmax, h, ↓reduceDIte, le_rfl]
  let R : ℝ := Rmax + ‖p‖ + 1
  have hR_pos : 0 < R := by linarith [norm_nonneg p]
  let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball p R
  have htailU := hp2 U Metric.isOpen_ball (Metric.mem_ball_self hR_pos) Metric.isBounded_ball
  obtain ⟨n, hn_ge, B', hBn, hB'sub⟩ := htailU.exists_mem_ge N₀
  refine ⟨n, B', hBn, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro x hxBk hxB'
    have hx_notU : x ∉ U := hB'sub hxB'
    have hlt_rad : |x 0| < radOf ⟨k, hk⟩ :=
      (isBounded_euclideanSpace_one (hB_comp k hk)).choose_spec.2 x hxBk
    have hle_sup : radOf ⟨k, hk⟩ ≤ Rmax := by
      have hne : (Finset.univ : Finset I).Nonempty := ⟨⟨k, hk⟩, Finset.mem_univ _⟩
      simp only [Rmax, hne, ↓reduceDIte]
      exact Finset.le_sup' radOf (Finset.mem_univ (⟨k, hk⟩ : I))
    have hnorm_x : ‖x‖ = |x 0| := by
      have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg x, abs_nonneg (x 0)]
    have hdist_lt : dist x p < R := by
      calc
        dist x p = ‖x - p‖ := dist_eq_norm x p
        _ ≤ ‖x‖ + ‖p‖ := norm_sub_le x p
        _ = |x 0| + ‖p‖ := by rw [hnorm_x]
        _ < radOf ⟨k, hk⟩ + ‖p‖ := by linarith
        _ ≤ Rmax + ‖p‖ := by linarith
        _ < R := by dsimp [R]; linarith
    exact hx_notU (Metric.mem_ball.mpr hdist_lt)
  · have hle : idx k ≤ I.sup idx := Finset.le_sup (f := idx) hk
    omega

private lemma isKIndependentSeq_zero_of_pairwise_disjoint
    {B : ℕ → Set (EuclideanSpace ℝ (Fin 1))}
    (hdisj : ∀ i j : ℕ, i < j → Disjoint (B i) (B j)) :
    IsKIndependentSeq 0 B := by
  rw [isKIndependentSeq_iff]
  intro I hI H hH hpierce
  rw [AffineSubspace.isKFlat_zero_iff] at hH
  obtain ⟨q, hHq⟩ := hH
  obtain ⟨a, b, hab, hIab⟩ := Finset.card_eq_two.mp hI
  have hlt : a < b ∨ b < a := lt_or_gt_of_ne hab
  suffices ∀ {u v : ℕ}, u < v → u ∈ I → v ∈ I → False by
    rcases hlt with huv | hvu
    · exact this huv (by rw [hIab]; simp) (by rw [hIab]; simp)
    · exact this hvu (by rw [hIab]; simp) (by rw [hIab]; simp)
  intro u v huv huI hvI
  obtain ⟨xu, hxuB, hxuH⟩ := hpierce u huI
  obtain ⟨xv, hxvB, hxvH⟩ := hpierce v hvI
  rw [hHq, Set.mem_singleton_iff] at hxuH hxvH
  subst hxuH; subst hxvH
  exact Set.disjoint_left.mp (hdisj u v huv) hxuB hxvB

/-- Helper building a strictly increasing index sequence and pairwise-disjoint sequence of sets
given a step-extension lemma. -/
private lemma seq_of_extend_disjoint {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin 1)))}
    (hext : ∀ (I : Finset ℕ) (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin 1))),
      (∀ k ∈ I, B k ∈ ℱ (idx k)) →
      ∃ n : ℕ, ∃ B' ∈ ℱ n, (∀ k ∈ I, Disjoint (B k) B') ∧ (∀ k ∈ I, idx k < n)) :
    ∃ (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin 1))),
      StrictMono idx ∧ (∀ n, B n ∈ ℱ (idx n)) ∧
        (∀ i j : ℕ, i < j → Disjoint (B i) (B j)) := by
  let StepState (m : ℕ) :=
    {st : (Fin m → ℕ) × (Fin m → Set (EuclideanSpace ℝ (Fin 1))) //
      (∀ i j : Fin m, i < j → st.1 i < st.1 j) ∧
      (∀ i : Fin m, st.2 i ∈ ℱ (st.1 i)) ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (st.2 i) (st.2 j))}
  let step : ∀ m : ℕ, StepState m → StepState (m + 1) := fun m st ↦
    let idxPrev : ℕ → ℕ := fun k ↦ if hk : k < m then st.1.1 ⟨k, hk⟩ else 0
    let BPrev : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun k ↦ if hk : k < m then st.1.2 ⟨k, hk⟩ else ∅
    have hprev : ∀ k ∈ Finset.range m, BPrev k ∈ ℱ (idxPrev k) := fun k hk ↦ by
      have hkm := Finset.mem_range.mp hk
      simpa [idxPrev, BPrev, hkm] using st.2.2.1 ⟨k, hkm⟩
    let hex := hext (Finset.range m) idxPrev BPrev hprev
    ⟨(Fin.snoc st.1.1 hex.choose, Fin.snoc st.1.2 hex.choose_spec.choose),
      (fun i j hij ↦ by
        induction j using Fin.lastCases with
        | last =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (lt_irrefl _)
          | cast i' =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have h := hex.choose_spec.choose_spec.2.2 i'.1 (Finset.mem_range.mpr i'.2)
            simpa [idxPrev, i'.2] using h
        | cast j' =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_lt_of_gt (Fin.castSucc_lt_last j'))
          | cast i' =>
            simp only [Fin.snoc_castSucc]
            exact st.2.1 i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)),
      (fun i ↦ by
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact hex.choose_spec.choose_spec.1
        | cast i' => simp only [Fin.snoc_castSucc]; exact st.2.2.1 i'),
      (fun i j hij ↦ by
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j' =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            have h := hex.choose_spec.choose_spec.2.1 j'.1 (Finset.mem_range.mpr j'.2)
            exact Disjoint.symm (by simpa [BPrev, j'.2] using h)
        | cast i' =>
          induction j using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have h := hex.choose_spec.choose_spec.2.1 i'.1 (Finset.mem_range.mpr i'.2)
            simpa [BPrev, i'.2] using h
          | cast j' =>
            simp only [Fin.snoc_castSucc]
            exact st.2.2.2 i' j' fun h ↦ hij (congrArg Fin.castSucc h))⟩
  let init : StepState 0 :=
    ⟨(Fin.elim0, Fin.elim0), fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  let tower : ∀ m : ℕ, StepState m := Nat.rec init step
  have hcompat : ∀ m : ℕ, ∀ i : Fin m,
      (tower (m + 1)).1.1 i.castSucc = (tower m).1.1 i ∧
      (tower (m + 1)).1.2 i.castSucc = (tower m).1.2 i := fun m i ↦ by
    change ((step m (tower m)).1.1 i.castSucc = (tower m).1.1 i) ∧
      ((step m (tower m)).1.2 i.castSucc = (tower m).1.2 i)
    dsimp [step]
    exact ⟨Fin.snoc_castSucc _ _ i, Fin.snoc_castSucc _ _ i⟩
  have hcompat_le : ∀ m₁ m₂ : ℕ, ∀ (hle : m₁ ≤ m₂) (i : Fin m₁),
      (tower m₂).1.1 (Fin.castLE hle i) = (tower m₁).1.1 i ∧
      (tower m₂).1.2 (Fin.castLE hle i) = (tower m₁).1.2 i := by
    intro m₁ m₂ hle
    induction hle with
    | refl => intro i; exact ⟨rfl, rfl⟩
    | @step k hle ih =>
      intro i
      have h1 := hcompat k (Fin.castLE hle i)
      have h2 := ih i
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  let idx : ℕ → ℕ := fun n ↦ (tower (n + 1)).1.1 ⟨n, Nat.lt_succ_self n⟩
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun n ↦ (tower (n + 1)).1.2 ⟨n, Nat.lt_succ_self n⟩
  refine ⟨idx, B, ?_, fun n ↦ (tower (n + 1)).2.2.1 ⟨n, Nat.lt_succ_self n⟩, fun a b hab ↦ ?_⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have hc := hcompat (n + 1) ⟨n, Nat.lt_succ_self n⟩
    change (tower (n + 1)).1.1 ⟨n, Nat.lt_succ_self n⟩ <
      (tower (n + 2)).1.1 ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    rw [← hc.1]
    exact (tower (n + 2)).2.1 _ _ (Nat.lt_succ_self n)
  · have hca := hcompat_le (a + 1) (b + 1) (by omega) ⟨a, Nat.lt_succ_self a⟩
    have hdisj_ab := (tower (b + 1)).2.2.2
      (Fin.castLE (by omega) ⟨a, Nat.lt_succ_self a⟩)
      ⟨b, Nat.lt_succ_self b⟩
      (by intro hcon; have := congrArg Fin.val hcon; simp at this; omega)
    dsimp [B]
    rw [← hca.2]
    exact hdisj_ab

/-- **Tail 1-dimensional case**: any tail hyperplane collection `ℱ` of compact connected sets in
`ℝ^1` admits an infinite `0`-independent sequence `B n ∈ ℱ (idx n)` with `idx` strictly
increasing. -/
theorem tail_zeroth_case {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin 1)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (hℱ : IsTailHyperplaneCollection ℱ) :
    ∃ (idx : ℕ → ℕ) (B : ℕ → Set (EuclideanSpace ℝ (Fin 1))),
      StrictMono idx ∧ (∀ n, B n ∈ ℱ (idx n)) ∧ IsKIndependentSeq 0 B := by
  classical
  obtain ⟨p, hp1 | hp2⟩ := tail_convergence_point (d := 1) Nat.one_pos hcomp hℱ
  · obtain ⟨idx, B, hidx, hBmem, hdisj⟩ := seq_of_extend_disjoint (ℱ := fun n ↦ {B ∈ ℱ n | p ∉ B})
      fun I idx B hB ↦ by
        obtain ⟨n, B', hBn, hpB', hBD, hlt⟩ := exists_mem_disjoint_finset_of_tail_p1 p hp1 I idx B
          (fun k hk ↦ (hcomp _ _ (hB k hk).1).1) (fun k hk ↦ (hB k hk).2)
        exact ⟨n, B', ⟨hBn, hpB'⟩, hBD, hlt⟩
    exact ⟨idx, B, hidx, fun n ↦ (hBmem n).1, isKIndependentSeq_zero_of_pairwise_disjoint hdisj⟩
  · obtain ⟨idx, B, hidx, hBmem, hdisj⟩ := seq_of_extend_disjoint (ℱ := ℱ)
      fun I idx B hB ↦ exists_mem_disjoint_finset_of_tail_p2 p hp2 I idx B
        (fun k hk ↦ (hcomp _ _ (hB k hk)).1)
    exact ⟨idx, B, hidx, hBmem, isKIndependentSeq_zero_of_pairwise_disjoint hdisj⟩

/-- **1-dimensional case**: any hyperplane collection `ℱ` of compact connected sets in `ℝ^1`
contains an infinite `0`-independent sequence of sets `B n ∈ ℱ`. -/
theorem zeroth_case {ℱ : Set (Set (EuclideanSpace ℝ (Fin 1)))}
    (hcomp : ∀ B ∈ ℱ, IsCompact B ∧ IsConnected B) (hℱ : IsHyperplaneCollection ℱ) :
    ∃ B : ℕ → Set (EuclideanSpace ℝ (Fin 1)), (∀ n, B n ∈ ℱ) ∧ IsKIndependentSeq 0 B := by
  obtain ⟨_, B, _, hB_mem, hB_ind⟩ :=
    tail_zeroth_case (fun _ B hB ↦ hcomp B hB) (isTailHyperplaneCollection_const_iff.mpr hℱ)
  exact ⟨B, hB_mem, hB_ind⟩

end ZerothCase

end Papers.arxiv_2402_10012
