module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.GameDefs
public import Papers.arxiv_2403_00358.JordanSideSeparation

import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.PathConnected

/-!
# Planar Jordan Arc-Trap Construction for Concentric Trajectories

Planar Jordan curve extraction along a minimal chord `[a, b]` and shallow circular-cap / bounded
open domain trap construction (`exists_jordan_arc_trap_for_concentric`) for Case 3 of Theorem 3.2
(`thm:conv_general`, `fig:jordan`, `fig:switch`) of Kuniyasu Misu, *"A game-theoretic approach to
the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow equation"*
(`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `exists_jordan_arc_trap_for_concentric`: given distinct endpoints `a₀, b₀ ∈ ℝ²`, an interior
  point `x ∈ openSegment ℝ a₀ b₀`, a polygonal chain `Γ₀ = ⋃ i, segment ℝ (y i.castSucc) (y i.succ)`
  from `a₀` to `b₀` not containing `x`, and a safety margin `δ > 0`, constructs a circle center `z`,
  radius `R = ‖x - z‖ > 0`, step threshold `0 < ε₀ ≤ δ / √2`, and a bounded open trap domain `Ω`
  that is one-step invariant under Paul's `z`-concentric zero-forcing moves from
  `({x} ∪ Ω) \ Metric.thickening δ Γ₀`.

## Source correspondence

* `0_main.tex`:
  - Section 3 (`\label{thm:conv_general}` Case 3,
    lines 577–606): `exists_jordan_arc_trap_for_concentric`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Section 1: Orthonormal Frame, Segment Diameter, and Polygonal Chain Helpers -/

private lemma ortho_pair_props {u σ : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (hσ : σ = perp2 u ∨ σ = -perp2 u) :
    ‖σ‖ = 1 ∧ ⟪u, σ⟫ = 0 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), v = ⟪v, u⟫ • u + ⟪v, σ⟫ • σ) ∧
      (∀ α β : ℝ, ‖α • u + β • σ‖ ^ 2 = α ^ 2 + β ^ 2) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two] at h
    linarith
  have hdecomp_perp : ∀ v : EuclideanSpace ℝ (Fin 2),
      v = ⟪v, u⟫ • u + ⟪v, perp2 u⟫ • perp2 u := fun v ↦ by
    have h1 : ⟪v, u⟫ = v 0 * u 0 + v 1 * u 1 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two]; ring
    have h2 : ⟪v, perp2 u⟫ = -v 0 * u 1 + v 1 * u 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, perp2_apply_zero, perp2_apply_one]; ring
    ext i; fin_cases i
    · change v 0 = ⟪v, u⟫ * u 0 + ⟪v, perp2 u⟫ * perp2 u 0
      rw [perp2_apply_zero, h1, h2]; linear_combination -v 0 * hu2
    · change v 1 = ⟪v, u⟫ * u 1 + ⟪v, perp2 u⟫ * perp2 u 1
      rw [perp2_apply_one, h1, h2]; linear_combination -v 1 * hu2
  rcases hσ with rfl | rfl
  · refine ⟨by rw [norm_perp2, hu], inner_self_perp2 u, hdecomp_perp, fun α β ↦ ?_⟩
    have h1 : ‖α • u‖ = |α| := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
    have h2 : ‖β • perp2 u‖ = |β| := by rw [norm_smul, norm_perp2, hu, mul_one, Real.norm_eq_abs]
    rw [norm_add_sq_real, h1, h2, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      inner_self_perp2]; ring
  · have hn : ‖-perp2 u‖ = 1 := by rw [norm_neg, norm_perp2, hu]
    have hi : ⟪u, -perp2 u⟫ = 0 := by rw [inner_neg_right, inner_self_perp2, neg_zero]
    refine ⟨hn, hi, fun v ↦ ?_, fun α β ↦ ?_⟩
    · rw [inner_neg_right, neg_smul, smul_neg, neg_neg]; exact hdecomp_perp v
    · have h1 : ‖α • u‖ = |α| := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
      have h2 : ‖β • -perp2 u‖ = |β| := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
      rw [norm_add_sq_real, h1, h2, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hi]
      ring

private lemma segParam_image_Ioo (p q : EuclideanSpace ℝ (Fin 2)) :
    segParam p q '' Set.Ioo 0 1 = openSegment ℝ p q := by
  ext y; simp only [mem_image, mem_Ioo, segParam_def, openSegment_eq_image]

private lemma segParam_comp_affine (p q : EuclideanSpace ℝ (Fin 2)) (a b t : ℝ) :
    segParam (segParam p q a) (segParam p q b) t = segParam p q ((1 - t) * a + t * b) := by
  rw [segParam_def, segParam_def, segParam_def, segParam_def]; module

private lemma norm_segParam_sub (p q : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    ‖segParam p q t - segParam p q s‖ = |t - s| * ‖q - p‖ := by
  have hsub : segParam p q t - segParam p q s = (t - s) • (q - p) := by
    rw [segParam_def, segParam_def]; module
  rw [hsub, norm_smul, Real.norm_eq_abs]

private lemma norm_sub_le_of_mem_segment {p q x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q) : ‖y - x‖ ≤ ‖q - p‖ := by
  rw [← segParam_image_Icc] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx; obtain ⟨t, ht, rfl⟩ := hy
  rw [norm_segParam_sub]
  have habs : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  exact mul_le_of_le_one_left (norm_nonneg _) habs

private lemma norm_eq_of_segment_eq {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (heq : segment ℝ p₁ q₁ = segment ℝ p₂ q₂) : ‖q₁ - p₁‖ = ‖q₂ - p₂‖ :=
  le_antisymm
    (norm_sub_le_of_mem_segment (heq ▸ left_mem_segment ℝ p₁ q₁) (heq ▸ right_mem_segment ℝ p₁ q₁))
    (norm_sub_le_of_mem_segment (heq.symm ▸ left_mem_segment ℝ p₂ q₂)
      (heq.symm ▸ right_mem_segment ℝ p₂ q₂))

/-- Minimal chord extraction along `[a₀, b₀]`: given `x ∈ openSegment ℝ a₀ b₀` and `x ∉ Γ₀` with
`a₀, b₀ ∈ Γ₀` and `Γ₀` closed, extracts `a, b ∈ Γ₀` with `a ≠ b`, `x ∈ openSegment ℝ a b`, and
`Disjoint (openSegment ℝ a b) Γ₀`. -/
private lemma exists_minimal_chord_disjoint {a₀ b₀ x : EuclideanSpace ℝ (Fin 2)}
    {Γ₀ : Set (EuclideanSpace ℝ (Fin 2))} (ha₀b₀ : a₀ ≠ b₀) (hx : x ∈ openSegment ℝ a₀ b₀)
    (hΓ₀_closed : IsClosed Γ₀) (ha₀ : a₀ ∈ Γ₀) (hb₀ : b₀ ∈ Γ₀) (hx_not : x ∉ Γ₀) :
    ∃ a b : EuclideanSpace ℝ (Fin 2),
      a ≠ b ∧ a ∈ Γ₀ ∧ b ∈ Γ₀ ∧ x ∈ openSegment ℝ a b ∧ Disjoint (openSegment ℝ a b) Γ₀ := by
  rw [← segParam_image_Ioo] at hx
  obtain ⟨sx, hsx, hsx_eq⟩ := hx
  let p := segParam a₀ b₀
  let Lset : Set ℝ := Set.Icc 0 sx ∩ p ⁻¹' Γ₀
  let Rset : Set ℝ := Set.Icc sx 1 ∩ p ⁻¹' Γ₀
  have hL_closed : IsClosed Lset :=
    isClosed_Icc.inter (hΓ₀_closed.preimage (continuous_segParam a₀ b₀))
  have hR_closed : IsClosed Rset :=
    isClosed_Icc.inter (hΓ₀_closed.preimage (continuous_segParam a₀ b₀))
  have hL_ne : Lset.Nonempty := ⟨0, ⟨le_rfl, hsx.1.le⟩, by simpa [p] using ha₀⟩
  have hR_ne : Rset.Nonempty := ⟨1, ⟨hsx.2.le, le_rfl⟩, by simpa [p] using hb₀⟩
  have hL_bdd : BddAbove Lset := ⟨sx, fun s hs ↦ hs.1.2⟩
  have hR_bdd : BddBelow Rset := ⟨sx, fun s hs ↦ hs.1.1⟩
  let sa := sSup Lset
  let sb := sInf Rset
  have hsa_mem : sa ∈ Lset := hL_closed.csSup_mem hL_ne hL_bdd
  have hsb_mem : sb ∈ Rset := hR_closed.csInf_mem hR_ne hR_bdd
  have hsa_lt : sa < sx := hsa_mem.1.2.lt_of_ne fun heq ↦ hx_not (hsx_eq ▸ heq ▸ hsa_mem.2)
  have hsb_gt : sx < sb := hsb_mem.1.1.lt_of_ne' fun heq ↦ hx_not (hsx_eq ▸ heq ▸ hsb_mem.2)
  have hsab : sa < sb := hsa_lt.trans hsb_gt
  refine ⟨p sa, p sb, fun heq ↦ hsab.ne (segParam_injective ha₀b₀ heq), hsa_mem.2, hsb_mem.2,
    ?_, Set.disjoint_left.mpr fun y hy hΓ ↦ ?_⟩
  · rw [← segParam_image_Ioo]
    have hden : 0 < sb - sa := sub_pos.mpr hsab
    refine ⟨(sx - sa) / (sb - sa),
      ⟨div_pos (sub_pos.mpr hsa_lt) hden, (div_lt_one hden).mpr (by linarith)⟩, ?_⟩
    dsimp only [p]
    rw [segParam_comp_affine]
    have hpar : (1 - (sx - sa) / (sb - sa)) * sa + (sx - sa) / (sb - sa) * sb = sx := by
      field_simp [hden.ne']; ring
    rw [hpar, hsx_eq]
  · rw [← segParam_image_Ioo] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    dsimp only [p] at hΓ
    rw [segParam_comp_affine] at hΓ
    set s := (1 - t) * sa + t * sb
    have hs_lo : sa < s := by dsimp only [s]; nlinarith [ht.1, ht.2]
    have hs_hi : s < sb := by dsimp only [s]; nlinarith [ht.1, ht.2]
    by_cases hle : s ≤ sx
    · have hsL : s ∈ Lset := ⟨⟨hsa_mem.1.1.trans hs_lo.le, hle⟩, hΓ⟩
      linarith [le_csSup hL_bdd hsL]
    · have hsR : s ∈ Rset := ⟨⟨(not_le.mp hle).le, hs_hi.le.trans hsb_mem.1.2⟩, hΓ⟩
      linarith [csInf_le hR_bdd hsR]

private def SegsIn (S : Set (EuclideanSpace ℝ (Fin 2))) :
    List (EuclideanSpace ℝ (Fin 2)) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => segment ℝ u v ⊆ S ∧ SegsIn S (v :: rest)

private def AdjNe : List (EuclideanSpace ℝ (Fin 2)) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => u ≠ v ∧ AdjNe (v :: rest)

private def PathVia (S : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) (mid : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  SegsIn S (u :: (mid ++ [v]))

private lemma segsIn_append_glue {S : Set (EuclideanSpace ℝ (Fin 2))}
    (xs : List (EuclideanSpace ℝ (Fin 2))) (w : EuclideanSpace ℝ (Fin 2))
    (ys : List (EuclideanSpace ℝ (Fin 2)))
    (h1 : SegsIn S (xs ++ [w])) (h2 : SegsIn S (w :: ys)) : SegsIn S (xs ++ w :: ys) := by
  induction xs with
  | nil => exact h2
  | cons x xs ih =>
      cases xs with
      | nil => exact ⟨h1.1, h2⟩
      | cons x' xs' => exact ⟨h1.1, ih h1.2⟩

private lemma pathVia_trans {S : Set (EuclideanSpace ℝ (Fin 2))}
    {u w v : EuclideanSpace ℝ (Fin 2)} {m₁ m₂ : List (EuclideanSpace ℝ (Fin 2))}
    (h1 : PathVia S u w m₁) (h2 : PathVia S w v m₂) : PathVia S u v (m₁ ++ w :: m₂) := by
  dsimp only [PathVia] at h1 h2 ⊢
  have heq : u :: ((m₁ ++ w :: m₂) ++ [v]) = (u :: m₁) ++ w :: (m₂ ++ [v]) := by simp
  rw [heq]
  exact segsIn_append_glue (u :: m₁) w (m₂ ++ [v]) (by simpa using h1) h2

private lemma pathVia_symm {S : Set (EuclideanSpace ℝ (Fin 2))} :
    ∀ (mid : List (EuclideanSpace ℝ (Fin 2))) {u v : EuclideanSpace ℝ (Fin 2)},
      PathVia S u v mid → PathVia S v u mid.reverse
  | [], u, v, h => by
      dsimp only [PathVia, List.nil_append, List.reverse_nil, SegsIn] at h ⊢
      exact ⟨segment_symm ℝ u v ▸ h.1, trivial⟩
  | w :: rest, u, v, h => by
      dsimp only [PathVia, List.cons_append, SegsIn] at h
      have ih := pathVia_symm rest h.2
      have hsingle : PathVia S w u [] := ⟨segment_symm ℝ u w ▸ h.1, trivial⟩
      simpa [List.reverse_cons] using pathVia_trans ih hsingle

private lemma pathVia_clean {S : Set (EuclideanSpace ℝ (Fin 2))} :
    ∀ (mid : List (EuclideanSpace ℝ (Fin 2))) {u v : EuclideanSpace ℝ (Fin 2)},
      u ≠ v → PathVia S u v mid →
      ∃ mid' : List (EuclideanSpace ℝ (Fin 2)),
        PathVia S u v mid' ∧ AdjNe (u :: (mid' ++ [v]))
  | [], _, _, huv, h => ⟨[], h, ⟨huv, trivial⟩⟩
  | w :: rest, u, v, huv, h => by
      dsimp only [PathVia, List.cons_append, SegsIn] at h
      by_cases hwu : w = u
      · subst hwu; exact pathVia_clean rest huv h.2
      · by_cases hwv : w = v
        · subst hwv
          exact ⟨[], ⟨h.1, trivial⟩, ⟨huv, trivial⟩⟩
        · obtain ⟨rest', hpath', hchain'⟩ := pathVia_clean rest hwv h.2
          exact ⟨w :: rest', ⟨h.1, hpath'⟩, ⟨Ne.symm hwu, hchain'⟩⟩

private lemma exists_pathVia_vertices {m : ℕ} (hm : 0 < m)
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    let Γ₀ := ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ)
    ∀ i j : Fin (m + 1), ∃ mid, PathVia Γ₀ (y i) (y j) mid := by
  intro Γ₀
  let seg_i : Fin m → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun idx ↦ segment ℝ (y idx.castSucc) (y idx.succ)
  have h0 : ∀ k : ℕ, (hk : k ≤ m) → ∃ mid, PathVia Γ₀ (y 0) (y ⟨k, Nat.lt_succ_of_le hk⟩) mid := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨[], ?_⟩
        dsimp only [PathVia, List.nil_append, SegsIn]
        have h0_eq : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
        rw [h0_eq]
        have hmem0 : y 0 ∈ seg_i ⟨0, hm⟩ := by
          dsimp only [seg_i]; simpa using left_mem_segment ℝ (y 0) (y ⟨1, Nat.succ_lt_succ hm⟩)
        exact ⟨((convex_segment _ _).segment_subset hmem0 hmem0).trans
          (subset_iUnion seg_i ⟨0, hm⟩), trivial⟩
    | succ k ih =>
        obtain ⟨mid₀, hmid₀⟩ := ih (Nat.le_of_succ_le hk)
        let idx : Fin m := ⟨k, hk⟩
        have hstep : PathVia Γ₀ (y idx.castSucc) (y idx.succ) [] :=
          ⟨subset_iUnion seg_i idx, trivial⟩
        exact ⟨_, pathVia_trans hmid₀ hstep⟩
  intro i j
  obtain ⟨m_i, hmi⟩ := h0 i.1 (Nat.le_of_lt_succ i.isLt)
  obtain ⟨m_j, hmj⟩ := h0 j.1 (Nat.le_of_lt_succ j.isLt)
  have hi_eq : (⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ i.isLt)⟩ : Fin (m + 1)) = i :=
    Fin.ext rfl
  have hj_eq : (⟨j.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)) = j :=
    Fin.ext rfl
  rw [hi_eq] at hmi; rw [hj_eq] at hmj
  exact ⟨_, pathVia_trans (pathVia_symm m_i hmi) hmj⟩

private lemma exists_clean_path_in_union {m : ℕ} (y : Fin (m + 1) → EuclideanSpace ℝ (Fin 2))
    {b a : EuclideanSpace ℝ (Fin 2)} (hba : b ≠ a)
    (hb : b ∈ ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ))
    (ha : a ∈ ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ)) :
    let Γ₀ := ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ)
    ∃ mid : List (EuclideanSpace ℝ (Fin 2)),
      PathVia Γ₀ b a mid ∧ AdjNe (b :: (mid ++ [a])) := by
  let seg_i : Fin m → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun idx ↦ segment ℝ (y idx.castSucc) (y idx.succ)
  obtain ⟨ib, hib⟩ := mem_iUnion.mp hb
  obtain ⟨ia, hia⟩ := mem_iUnion.mp ha
  have hm : 0 < m := Fin.pos ib
  have h1 : PathVia (⋃ i, seg_i i) b (y ib.succ) [] :=
    ⟨((convex_segment _ _).segment_subset hib (right_mem_segment _ _ _)).trans
      (subset_iUnion seg_i ib), trivial⟩
  obtain ⟨m_mid, hmid⟩ := exists_pathVia_vertices hm y ib.succ ia.castSucc
  have h2 : PathVia (⋃ i, seg_i i) (y ia.castSucc) a [] :=
    ⟨((convex_segment _ _).segment_subset (left_mem_segment _ _ _) hia).trans
      (subset_iUnion seg_i ia), trivial⟩
  exact pathVia_clean _ hba (pathVia_trans (pathVia_trans h1 hmid) h2)

/-! ### Section 2: Subdivided Closed Polygonal Loop and Jordan Curve Extraction -/

private abbrev SegPair :=
  {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) // pq.1 ≠ pq.2}

private def subdivideSeg (u v : EuclideanSpace ℝ (Fin 2)) (huv : u ≠ v) (K : ℕ) (hK : 0 < K) :
    List SegPair :=
  List.ofFn fun k : Fin K ↦
    ⟨(segParam u v ((k.1 : ℝ) / K), segParam u v ((k.1 + 1 : ℝ) / K)), fun heq ↦ by
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have hinj := segParam_injective huv heq
      have hmul := congrArg (· * (K : ℝ)) hinj
      simp only [div_mul_cancel₀ _ hK0] at hmul
      linarith⟩

private lemma subdivideSeg_props (u v : EuclideanSpace ℝ (Fin 2)) (huv : u ≠ v) (K : ℕ)
    (hK : 0 < K) :
    let L := subdivideSeg u v huv K hK
    L.length = K ∧
      (L[0]'(by dsimp only [L, subdivideSeg]; rw [List.length_ofFn]; exact hK)).1.1 = u ∧
      (L[K - 1]'(by dsimp only [L, subdivideSeg]; rw [List.length_ofFn]; omega)).1.2 = v ∧
      (∀ k : ℕ, (hk : k + 1 < L.length) →
        (L[k]'(Nat.lt_of_succ_lt hk)).1.2 = (L[k + 1]'hk).1.1) ∧
      (∀ g ∈ L, segment ℝ g.1.1 g.1.2 ⊆ segment ℝ u v ∧ ‖g.1.2 - g.1.1‖ = ‖v - u‖ / K) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        segment ℝ (L[i]'hi).1.1 (L[i]'hi).1.2 = segment ℝ (L[j]'hj).1.1 (L[j]'hj).1.2 →
          i = j) := by
  let L := subdivideSeg u v huv K hK
  have hlen : L.length = K := by simp [L, subdivideSeg]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨hlen, by simp [subdivideSeg], ?_, ?_, ?_, ?_⟩
  · simp only [subdivideSeg, List.getElem_ofFn]
    have h1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK
    rw [h1, div_self hK_pos.ne', segParam_one]
  · intro k hk; simp only [subdivideSeg, List.getElem_ofFn]; push_cast; rfl
  · intro g hg
    simp only [subdivideSeg, List.mem_ofFn] at hg
    obtain ⟨k, rfl⟩ := hg
    refine ⟨(convex_segment u v).segment_subset ?_ ?_, ?_⟩
    · rw [← segParam_image_Icc]
      exact ⟨(k.1 : ℝ) / K, ⟨by positivity, (div_le_one hK_pos).mpr
        (by exact_mod_cast k.isLt.le)⟩, rfl⟩
    · rw [← segParam_image_Icc]
      exact ⟨(k.1 + 1 : ℝ) / K, ⟨by positivity, (div_le_one hK_pos).mpr
        (by exact_mod_cast k.isLt)⟩, rfl⟩
    · rw [norm_segParam_sub]
      have hdiff : ((k.1 : ℝ) + 1) / K - (k.1 : ℝ) / K = 1 / (K : ℝ) := by
        field_simp [hK_pos.ne']; ring
      rw [hdiff, abs_of_pos (by positivity)]; ring
  · intro i j hi hj hseg
    by_contra hij
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi hseg.symm (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
    have hmem : (L[j]'hj).1.2 ∈ segment ℝ (L[i]'hi).1.1 (L[i]'hi).1.2 :=
      hseg ▸ right_mem_segment ℝ (L[j]'hj).1.1 (L[j]'hj).1.2
    rw [← segParam_image_Icc] at hmem
    obtain ⟨t, ht, hteq⟩ := hmem
    have hLi : (L[i]'hi).1 = (segParam u v ((i : ℝ) / K), segParam u v (((i : ℝ) + 1) / K)) := by
      simp only [L, subdivideSeg, List.getElem_ofFn]
    have hLj : (L[j]'hj).1.2 = segParam u v (((j : ℝ) + 1) / K) := by
      simp only [L, subdivideSeg, List.getElem_ofFn]
    rw [show (L[i]'hi).1.1 = segParam u v ((i : ℝ) / K) from congrArg Prod.fst hLi,
      show (L[i]'hi).1.2 = segParam u v (((i : ℝ) + 1) / K) from congrArg Prod.snd hLi,
      hLj, segParam_comp_affine] at hteq
    have hpar := segParam_injective huv hteq
    have hij_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
    have hcomb_le : (1 - t) * ((i : ℝ) / K) + t * (((i : ℝ) + 1) / K) ≤
        ((i : ℝ) + 1) / K := by
      have h1 : (i : ℝ) / K ≤ ((i : ℝ) + 1) / K :=
        div_le_div_of_nonneg_right (by linarith) hK_pos.le
      nlinarith [ht.1, ht.2]
    linarith [div_lt_div_of_pos_right (show (i : ℝ) + 1 < (j : ℝ) + 1 by linarith) hK_pos]

private structure OpenSegChain (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x b cur : EuclideanSpace ℝ (Fin 2)) where
  segs : List SegPair
  μ : ℝ
  hμ : 0 < μ
  hlen : 0 < segs.length
  hfirst1 : (segs[0]'hlen).1.1 = x
  hfirst2 : (segs[0]'hlen).1.2 = b
  hlast : (segs[segs.length - 1]'(Nat.sub_lt hlen zero_lt_one)).1.2 = cur
  hlink : ∀ k : ℕ, (hk : k + 1 < segs.length) →
    (segs[k]'(Nat.lt_of_succ_lt hk)).1.2 = (segs[k + 1]'hk).1.1
  hmin : ∀ g ∈ segs, μ ≤ ‖g.1.2 - g.1.1‖
  hmid : ∀ r : ℕ, (hr1 : 1 ≤ r) → (hr : r < segs.length) →
    segment ℝ (segs[r]'hr).1.1 (segs[r]'hr).1.2 ⊆ S
  hinj : ∀ (i j : ℕ) (hi : i < segs.length) (hj : j < segs.length),
    segment ℝ (segs[i]'hi).1.1 (segs[i]'hi).1.2 = segment ℝ (segs[j]'hj).1.1 (segs[j]'hj).1.2 →
      i = j

private def OpenSegChain.snocSeg {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x b u v : EuclideanSpace ℝ (Fin 2)} (C : OpenSegChain S x b u)
    (huv : u ≠ v) (hsub : segment ℝ u v ⊆ S) : OpenSegChain S x b v :=
  let K : ℕ := Nat.ceil (‖v - u‖ / (C.μ / 2)) + 1
  have hK : 0 < K := Nat.succ_pos _
  let L₂ := subdivideSeg u v huv K hK
  have hp := subdivideSeg_props u v huv K hK
  have hlen₂ : L₂.length = K := hp.1
  have hvu_pos : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hnew_lt : ‖v - u‖ / K < C.μ := by
    rw [div_lt_iff₀ hK_pos]
    have h2 : ‖v - u‖ / (C.μ / 2) < (K : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    have h3 : ‖v - u‖ < (K : ℝ) * (C.μ / 2) := (div_lt_iff₀ (half_pos C.hμ)).mp h2
    nlinarith [C.hμ, hK_pos]
  { segs := C.segs ++ L₂
    μ := ‖v - u‖ / K
    hμ := div_pos hvu_pos hK_pos
    hlen := by simp [C.hlen]
    hfirst1 := by rw [List.getElem_append_left C.hlen]; exact C.hfirst1
    hfirst2 := by rw [List.getElem_append_left C.hlen]; exact C.hfirst2
    hlast := by
      have hlen_app : (C.segs ++ L₂).length = C.segs.length + K := by
        rw [List.length_append, hlen₂]
      have hge : C.segs.length ≤ (C.segs ++ L₂).length - 1 := by omega
      rw [List.getElem_append_right hge]
      have hsub_idx : (C.segs ++ L₂).length - 1 - C.segs.length = K - 1 := by omega
      simp only [hsub_idx]; exact hp.2.2.1
    hlink := fun k hk ↦ by
      rw [List.length_append, hlen₂] at hk
      rcases lt_trichotomy (k + 1) C.segs.length with hlt | heq | hgt
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
        exact C.hlink k hlt
      · have hk_lt : k < C.segs.length := by omega
        have hk1_ge : C.segs.length ≤ k + 1 := by omega
        rw [List.getElem_append_left hk_lt, List.getElem_append_right hk1_ge]
        have hk_eq : k = C.segs.length - 1 := by omega
        have hk1_sub : k + 1 - C.segs.length = 0 := by omega
        trans u
        · simp only [hk_eq]; exact C.hlast
        · simp only [hk1_sub]; exact hp.2.1.symm
      · have hk_ge : C.segs.length ≤ k := by omega
        have hk1_ge : C.segs.length ≤ k + 1 := by omega
        rw [List.getElem_append_right hk_ge, List.getElem_append_right hk1_ge]
        have hsub1 : k + 1 - C.segs.length = (k - C.segs.length) + 1 := by omega
        have hlt2 : (k - C.segs.length) + 1 < L₂.length := by rw [hlen₂]; omega
        simpa [hsub1] using hp.2.2.2.1 (k - C.segs.length) hlt2
    hmin := fun g hg ↦ by
      rcases List.mem_append.mp hg with hg1 | hg2
      · exact hnew_lt.le.trans (C.hmin g hg1)
      · exact (hp.2.2.2.2.1 g hg2).2.symm.le
    hmid := fun r hr1 hr ↦ by
      by_cases hlt : r < C.segs.length
      · rw [List.getElem_append_left hlt]; exact C.hmid r hr1 hlt
      · have hge : C.segs.length ≤ r := not_lt.mp hlt
        have hr_lt : r - C.segs.length < L₂.length := by rw [List.length_append] at hr; omega
        rw [List.getElem_append_right hge]
        exact ((hp.2.2.2.2.1 _ (List.getElem_mem hr_lt)).1).trans hsub
    hinj := fun i j hi_all hj_all hseg ↦ by
      have hnorm := norm_eq_of_segment_eq hseg
      by_cases hi : i < C.segs.length
      · by_cases hj : j < C.segs.length
        · rw [List.getElem_append_left hi, List.getElem_append_left hj] at hseg
          exact C.hinj i j hi hj hseg
        · have hj_ge : C.segs.length ≤ j := not_lt.mp hj
          have hj_lt : j - C.segs.length < L₂.length := by rw [List.length_append] at hj_all; omega
          rw [List.getElem_append_left hi, List.getElem_append_right hj_ge] at hnorm
          linarith [C.hmin _ (List.getElem_mem hi), (hp.2.2.2.2.1 _ (List.getElem_mem hj_lt)).2]
      · have hi_ge : C.segs.length ≤ i := not_lt.mp hi
        have hi_lt : i - C.segs.length < L₂.length := by rw [List.length_append] at hi_all; omega
        by_cases hj : j < C.segs.length
        · rw [List.getElem_append_right hi_ge, List.getElem_append_left hj] at hnorm
          linarith [C.hmin _ (List.getElem_mem hj), (hp.2.2.2.2.1 _ (List.getElem_mem hi_lt)).2]
        · have hj_ge : C.segs.length ≤ j := not_lt.mp hj
          have hj_lt : j - C.segs.length < L₂.length := by rw [List.length_append] at hj_all; omega
          rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge] at hseg
          have heq_sub := hp.2.2.2.2.2 (i - C.segs.length) (j - C.segs.length) hi_lt hj_lt hseg
          omega }

private def buildChainAlong {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x b : EuclideanSpace ℝ (Fin 2)} :
    ∀ (mid : List (EuclideanSpace ℝ (Fin 2))) {u v : EuclideanSpace ℝ (Fin 2)},
      OpenSegChain S x b u → PathVia S u v mid →
      AdjNe (u :: (mid ++ [v])) → OpenSegChain S x b v
  | [], _, _, C, hpath, hchain => C.snocSeg hchain.1 hpath.1
  | _ :: rest, _, _, C, hpath, hchain =>
      buildChainAlong rest (C.snocSeg hchain.1 hpath.1) hpath.2 hchain.2

/-- Jordan curve extraction along `[a, b] ∪ Γ₀` starting at `x ∈ openSegment ℝ a b`: produces a
planar Jordan curve `J` with `x ∈ J` and `J ⊆ segment ℝ a b ∪ Γ₀`. -/
private lemma exists_jordanCurve_through_chord {m : ℕ}
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) {a b x : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hx : x ∈ openSegment ℝ a b)
    (ha : a ∈ ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ))
    (hb : b ∈ ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ))
    (hdisj : Disjoint (openSegment ℝ a b)
      (⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ))) :
    let Γ₀ := ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ)
    ∃ J : Set (EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsJordanCurve J ∧ x ∈ J ∧ J ⊆ segment ℝ a b ∪ Γ₀ := by
  classical
  let Γ₀ := ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ)
  rw [← segParam_image_Ioo] at hx
  obtain ⟨α, hα, hx_eq⟩ := hx
  have hx_ne_a : x ≠ a := fun h ↦ by
    have : segParam a b α = segParam a b 0 := by simpa [hx_eq] using h
    linarith [segParam_injective hab this, hα.1]
  have hx_ne_b : x ≠ b := fun h ↦ by
    have : segParam a b α = segParam a b 1 := by simpa [hx_eq] using h
    linarith [segParam_injective hab this, hα.2]
  obtain ⟨mid, hpath, hchain⟩ := exists_clean_path_in_union y hab.symm hb ha
  let C₀ : OpenSegChain Γ₀ x b b :=
    { segs := [⟨(x, b), hx_ne_b⟩]
      μ := ‖b - x‖
      hμ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne_b.symm)
      hlen := by simp
      hfirst1 := rfl
      hfirst2 := rfl
      hlast := rfl
      hlink := fun k hk ↦ by simp at hk
      hmin := fun g hg ↦ by simp only [List.mem_singleton] at hg; subst hg; exact le_rfl
      hmid := fun r hr1 hr ↦ by simp at hr; omega
      hinj := fun i j hi hj _ ↦ by simp at hi hj; omega }
  let C_mid : OpenSegChain Γ₀ x b a := buildChainAlong mid C₀ hpath hchain
  let K_ax : ℕ := Nat.ceil (‖x - a‖ / (C_mid.μ / 2)) + 1
  have hK_ax : 0 < K_ax := Nat.succ_pos _
  let L_ax := subdivideSeg a x hx_ne_a.symm K_ax hK_ax
  have hp_ax := subdivideSeg_props a x hx_ne_a.symm K_ax hK_ax
  let segs := C_mid.segs ++ L_ax
  let N := segs.length
  have hN : 0 < N := by dsimp only [N, segs]; simp [C_mid.hlen]
  have hlen_ax : L_ax.length = K_ax := hp_ax.1
  have hnew_lt : ‖x - a‖ / K_ax < C_mid.μ := by
    have hK_pos : (0 : ℝ) < K_ax := Nat.cast_pos.mpr hK_ax
    rw [div_lt_iff₀ hK_pos]
    have h1 := Nat.le_ceil (‖x - a‖ / (C_mid.μ / 2))
    have h2 : ‖x - a‖ / (C_mid.μ / 2) < (K_ax : ℝ) := by
      have : (Nat.ceil (‖x - a‖ / (C_mid.μ / 2)) : ℝ) < K_ax :=
        by exact_mod_cast Nat.lt_succ_self _
      linarith
    have h3 : ‖x - a‖ < (K_ax : ℝ) * (C_mid.μ / 2) := (div_lt_iff₀ (half_pos C_mid.hμ)).mp h2
    nlinarith [C_mid.hμ, hK_pos]
  let f : Fin N → SegOrArc := fun r ↦ .seg (segs[r.1]'r.2).1.1 (segs[r.1]'r.2).1.2 (segs[r.1]'r.2).2
  let CMap : Fin N → Set (EuclideanSpace ℝ (Fin 2)) := fun r ↦ (f r).carrier
  have hCMap_eq : ∀ r : Fin N, CMap r = segment ℝ (segs[r.1]'r.2).1.1 (segs[r.1]'r.2).1.2 :=
    fun r ↦ SegOrArc.carrier_seg _ _ _
  have hCMap_inj : Function.Injective CMap := fun i j hseg ↦ by
    rw [hCMap_eq, hCMap_eq] at hseg
    have hnorm := norm_eq_of_segment_eq hseg
    have hlt_N : N = C_mid.segs.length + L_ax.length := by
      dsimp only [N, segs]; rw [List.length_append]
    by_cases hi : i.1 < C_mid.segs.length
    · by_cases hj : j.1 < C_mid.segs.length
      · dsimp only [segs] at hseg
        rw [List.getElem_append_left hi, List.getElem_append_left hj] at hseg
        exact Fin.ext (C_mid.hinj i.1 j.1 hi hj hseg)
      · have hj_ge : C_mid.segs.length ≤ j.1 := not_lt.mp hj
        have hj_lt : j.1 - C_mid.segs.length < L_ax.length := by have := j.isLt; omega
        dsimp only [segs] at hnorm
        rw [List.getElem_append_left hi, List.getElem_append_right hj_ge] at hnorm
        linarith [C_mid.hmin _ (List.getElem_mem hi),
          (hp_ax.2.2.2.2.1 _ (List.getElem_mem hj_lt)).2]
    · have hi_ge : C_mid.segs.length ≤ i.1 := not_lt.mp hi
      have hi_lt : i.1 - C_mid.segs.length < L_ax.length := by have := i.isLt; omega
      by_cases hj : j.1 < C_mid.segs.length
      · dsimp only [segs] at hnorm
        rw [List.getElem_append_right hi_ge, List.getElem_append_left hj] at hnorm
        linarith [C_mid.hmin _ (List.getElem_mem hj),
          (hp_ax.2.2.2.2.1 _ (List.getElem_mem hi_lt)).2]
      · have hj_ge : C_mid.segs.length ≤ j.1 := not_lt.mp hj
        have hj_lt : j.1 - C_mid.segs.length < L_ax.length := by have := j.isLt; omega
        dsimp only [segs] at hseg
        rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge] at hseg
        have heq_sub := hp_ax.2.2.2.2.2 (i.1 - C_mid.segs.length)
          (j.1 - C_mid.segs.length) hi_lt hj_lt hseg
        exact Fin.ext (by omega)
  obtain ⟨γMap, hA1, hγMap_spec⟩ := exists_curveClass_segments_and_arcs f
  have hγMap_eq : ∀ r : Fin N,
      γMap (CMap r) = segParam (segs[r.1]'r.2).1.1 (segs[r.1]'r.2).1.2 := fun r ↦ by
    obtain ⟨j, hj_car, hj_par⟩ := hγMap_spec r
    have hjr : j = r := hCMap_inj hj_car
    subst hjr
    exact hj_par.trans (SegOrArc.param_seg _ _ _)
  let C_loop : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ r : Fin N, CMap r
  have hA2 : ClosedCurveCondition (Set.range CMap) γMap C_loop N CMap := by
    rw [closedCurveCondition_iff]
    refine ⟨hN, fun r ↦ ⟨r, rfl⟩, rfl, fun i ↦ ?_⟩
    let j : Fin N := ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩
    rw [hγMap_eq i, hγMap_eq j, segParam_one, segParam_zero]
    have hN_eq : N = C_mid.segs.length + K_ax := by
      dsimp only [N, segs]; rw [List.length_append, hlen_ax]
    by_cases hi_end : i.1 + 1 = N
    · have hj0 : j.1 = 0 := by dsimp only [j]; rw [hi_end, Nat.mod_self]
      have hi_ge : C_mid.segs.length ≤ i.1 := by omega
      have hi_sub : i.1 - C_mid.segs.length = K_ax - 1 := by omega
      have hleft : (segs[i.1]'i.2).1.2 = x := by
        dsimp only [segs]; rw [List.getElem_append_right hi_ge]
        simpa [hi_sub] using hp_ax.2.2.1
      have hright : (segs[j.1]'j.2).1.1 = x := by
        dsimp only [segs]
        have hj_lt : j.1 < C_mid.segs.length := hj0 ▸ C_mid.hlen
        rw [List.getElem_append_left hj_lt]
        simpa [hj0] using C_mid.hfirst1
      rw [hleft, hright]
    · have hi1_lt : i.1 + 1 < N := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.isLt) hi_end
      have hj_val : j.1 = i.1 + 1 := Nat.mod_eq_of_lt hi1_lt
      dsimp only [segs]
      rcases lt_trichotomy (i.1 + 1) C_mid.segs.length with hlt | heq | hgt
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt),
          List.getElem_append_left (hj_val ▸ hlt)]
        simpa [hj_val] using C_mid.hlink i.1 hlt
      · have hi_lt : i.1 < C_mid.segs.length := by omega
        have hj_ge : C_mid.segs.length ≤ j.1 := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_right hj_ge]
        have hi_eq : i.1 = C_mid.segs.length - 1 := by omega
        have hj_sub : j.1 - C_mid.segs.length = 0 := by omega
        simpa [hi_eq, hj_sub, C_mid.hlast] using hp_ax.2.1.symm
      · have hi_ge : C_mid.segs.length ≤ i.1 := by omega
        have hj_ge : C_mid.segs.length ≤ j.1 := by omega
        rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge]
        have hj_sub : j.1 - C_mid.segs.length = (i.1 - C_mid.segs.length) + 1 := by omega
        have hlt2 : (i.1 - C_mid.segs.length) + 1 < L_ax.length := by
          rw [hlen_ax]; omega
        simpa [hj_sub] using hp_ax.2.2.2.1 (i.1 - C_mid.segs.length) hlt2
  let γ := concatCurve γMap N CMap
  have hseg0_1 : (segs[0]'hN).1.1 = x := by
    dsimp only [segs]; rw [List.getElem_append_left C_mid.hlen]; exact C_mid.hfirst1
  have hseg0_2 : (segs[0]'hN).1.2 = b := by
    dsimp only [segs]; rw [List.getElem_append_left C_mid.hlen]; exact C_mid.hfirst2
  have hγ_on_0 : ∀ u ∈ Set.Ico (0 : ℝ) 1, γ u = segParam x b u := fun u hu ↦ by
    have h1 := concatCurve_apply_of_mem_Ico γMap CMap ⟨0, hN⟩ (by simpa using hu)
    rw [hγMap_eq ⟨0, hN⟩, hseg0_1, hseg0_2] at h1
    simpa using h1
  have hA3 : LocalInjectiveAtZero γ N := by
    rw [localInjectiveAtZero_iff]
    refine ⟨1, zero_lt_one, fun t ht ↦ (injectiveAtOn_iff _ _ _).mpr fun s hs heq ↦ ?_⟩
    have hγt : γ t = segParam x b t := hγ_on_0 t ht
    have ht_par : segParam x b t = segParam a b ((1 - t) * α + t * 1) := by
      rw [← hx_eq, segParam_def, segParam_def, segParam_def]; module
    have ht_param_ge : α ≤ (1 - t) * α + t * 1 := by nlinarith [ht.1, ht.2, hα.2]
    have ht_open : γ t ∈ openSegment ℝ a b := by
      rw [hγt, ht_par, ← segParam_image_Ioo]
      exact ⟨(1 - t) * α + t * 1, ⟨by nlinarith [ht.1, ht.2, hα.1],
        by nlinarith [ht.1, ht.2, hα.2]⟩, rfl⟩
    let r : Fin N := ⟨Nat.floor s, (Nat.floor_lt hs.1).mpr hs.2⟩
    have hs_ico : s ∈ Set.Ico (r.1 : ℝ) (r.1 + 1) :=
      ⟨Nat.floor_le hs.1, Nat.lt_floor_add_one s⟩
    have hγs : γ s = segParam (segs[r.1]'r.2).1.1 (segs[r.1]'r.2).1.2 (s - r.1) := by
      have h1 := concatCurve_apply_of_mem_Ico γMap CMap r hs_ico
      rwa [hγMap_eq r] at h1
    by_cases hr0 : r.1 = 0
    · have hs01 : s ∈ Set.Ico (0 : ℝ) 1 := by simpa [hr0] using hs_ico
      rw [hγ_on_0 s hs01, hγt] at heq
      exact segParam_injective hx_ne_b heq
    · by_cases hr_mid : r.1 < C_mid.segs.length
      · have hs_mem : γ s ∈ segment ℝ (segs[r.1]'r.2).1.1 (segs[r.1]'r.2).1.2 := by
          rw [hγs, ← segParam_image_Icc]
          exact ⟨s - r.1, ⟨by linarith [hs_ico.1], by linarith [hs_ico.2]⟩, rfl⟩
        have hsub_Γ : segment ℝ (segs[r.1]'r.2).1.1 (segs[r.1]'r.2).1.2 ⊆ Γ₀ := by
          dsimp only [segs]; rw [List.getElem_append_left hr_mid]
          exact C_mid.hmid r.1 (Nat.pos_of_ne_zero hr0) hr_mid
        exact (Set.disjoint_left.mp hdisj ht_open (heq ▸ hsub_Γ hs_mem)).elim
      · have hr_ge : C_mid.segs.length ≤ r.1 := not_lt.mp hr_mid
        let k : ℕ := r.1 - C_mid.segs.length
        have hN_eq : N = C_mid.segs.length + K_ax := by
          dsimp only [N, segs]; rw [List.length_append, hlen_ax]
        have hk_lt : k < K_ax := by have := r.isLt; omega
        have hseg_r : (segs[r.1]'r.2).1 =
            (segParam a x ((k : ℝ) / K_ax), segParam a x (((k : ℝ) + 1) / K_ax)) := by
          dsimp only [segs]; rw [List.getElem_append_right hr_ge]
          simp only [L_ax, subdivideSeg, List.getElem_ofFn, k]
        have hγs_ax : γ s = segParam a x
            ((1 - (s - r.1)) * ((k : ℝ) / K_ax) + (s - r.1) * (((k : ℝ) + 1) / K_ax)) := by
          rw [hγs, show (segs[r.1]'r.2).1.1 = segParam a x ((k : ℝ) / K_ax) from
            congrArg Prod.fst hseg_r, show (segs[r.1]'r.2).1.2 =
            segParam a x (((k : ℝ) + 1) / K_ax) from congrArg Prod.snd hseg_r,
            segParam_comp_affine]
        set u_ax := (1 - (s - r.1)) * ((k : ℝ) / K_ax) + (s - r.1) * (((k : ℝ) + 1) / K_ax)
        have hK_pos : (0 : ℝ) < K_ax := Nat.cast_pos.mpr hK_ax
        have heq_u : u_ax = ((k : ℝ) + (s - r.1)) / K_ax := by
          dsimp only [u_ax]; field_simp [hK_pos.ne']; ring
        have hu_ax_lt1 : u_ax < 1 := by
          rw [heq_u, div_lt_one hK_pos]
          have hk_le : (k : ℝ) + 1 ≤ (K_ax : ℝ) := by exact_mod_cast hk_lt
          linarith [hs_ico.2]
        have hu_ax_nonneg : 0 ≤ u_ax := by
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          rw [heq_u]; exact div_nonneg (by linarith [hs_ico.1]) hK_pos.le
        have hs_par : γ s = segParam a b (u_ax * α) := by
          rw [hγs_ax, ← hx_eq, segParam_def, segParam_def, segParam_def]; module
        rw [hs_par, hγt, ht_par] at heq
        have hpar_eq := segParam_injective hab heq
        nlinarith [hα.1]
  obtain ⟨m_ex, hm_ex⟩ := exists_greedy_exit hA1 hA2 hA3
  obtain ⟨hJC, _, hJ_sub, hxJ⟩ := isJordanCurve_excisedCurve hA1 hA2 hA3 hm_ex
  let J := excisedCurve γ N m_ex '' Set.Icc 0 (excisedLen γ N m_ex)
  have hγ0 : γ 0 = x := by simpa using hγ_on_0 0 ⟨le_rfl, zero_lt_one⟩
  refine ⟨J, hJC, hγ0 ▸ hxJ, hJ_sub.trans ?_⟩
  rintro p hp
  obtain ⟨r, hpr⟩ := mem_iUnion.mp hp
  rw [hCMap_eq r] at hpr
  by_cases hr0 : r.1 = 0
  · refine Or.inl ?_
    have h1 : (segs[r.1]'r.2).1.1 = x := by simp [hr0, hseg0_1]
    have h2 : (segs[r.1]'r.2).1.2 = b := by simp [hr0, hseg0_2]
    rw [h1, h2] at hpr
    exact ((convex_segment a b).segment_subset
      (by rw [← hx_eq, ← segParam_image_Icc]; exact ⟨α, ⟨hα.1.le, hα.2.le⟩, rfl⟩)
      (right_mem_segment ℝ a b)) hpr
  · by_cases hr_mid : r.1 < C_mid.segs.length
    · refine Or.inr ?_
      dsimp only [segs] at hpr; rw [List.getElem_append_left hr_mid] at hpr
      exact C_mid.hmid r.1 (Nat.pos_of_ne_zero hr0) hr_mid hpr
    · refine Or.inl ?_
      have hr_ge : C_mid.segs.length ≤ r.1 := not_lt.mp hr_mid
      have hlt_N : N = C_mid.segs.length + L_ax.length := by
        dsimp only [N, segs]; rw [List.length_append]
      have hr_lt : r.1 - C_mid.segs.length < L_ax.length := by have := r.isLt; omega
      dsimp only [segs] at hpr; rw [List.getElem_append_right hr_ge] at hpr
      have hax := (hp_ax.2.2.2.2.1 _ (List.getElem_mem hr_lt)).1 hpr
      exact ((convex_segment a b).segment_subset (left_mem_segment ℝ a b)
        (by rw [← hx_eq, ← segParam_image_Icc]; exact ⟨α, ⟨hα.1.le, hα.2.le⟩, rfl⟩)) hax

/-! ### Section 3: One-Sided Half-Disk Coherence Along the Minimal Chord -/

/-- Side coherence along `openSegment ℝ a b`: if `halfDisk x σ ρ_x ⊆ jordanInside2 J` at
`x ∈ openSegment ℝ a b`, then at every `q ∈ openSegment ℝ a b` and `r_q > 0` with
`Disjoint (Metric.ball q r_q) Γ₀`, we also have `halfDisk q σ r_q ⊆ jordanInside2 J`. -/
private lemma halfDisk_subset_jordanInside2_along_chord
    {J Γ₀ : Set (EuclideanSpace ℝ (Fin 2))} {a b x q σ : EuclideanSpace ℝ (Fin 2)}
    (hJ : TauCeti.IsJordanCurve J) (hJ_sub : J ⊆ segment ℝ a b ∪ Γ₀)
    (hΓ₀_closed : IsClosed Γ₀) (hdisj : Disjoint (openSegment ℝ a b) Γ₀)
    (hx : x ∈ openSegment ℝ a b) (hq : q ∈ openSegment ℝ a b) (hσ_norm : ‖σ‖ = 1)
    (hσ_perp : ⟪b - a, σ⟫ = 0) {ρ_x r_q : ℝ} (hρ_x : 0 < ρ_x) (hr_q : 0 < r_q)
    (hx_in : halfDisk x σ ρ_x ⊆ jordanInside2 J)
    (hq_disj : Disjoint (Metric.ball q r_q) Γ₀) :
    halfDisk q σ r_q ⊆ jordanInside2 J := by
  have hseg_line : ∀ y ∈ segment ℝ a b, ∀ w ∈ segment ℝ a b, ⟪y - w, σ⟫ = 0 := by
    intro y hy w hw
    rw [← segParam_image_Icc] at hy hw
    obtain ⟨sy, _, rfl⟩ := hy; obtain ⟨sw, _, rfl⟩ := hw
    have hsub : segParam a b sy - segParam a b sw = (sy - sw) • (b - a) := by
      rw [segParam_def, segParam_def]; module
    rw [hsub, real_inner_smul_left, hσ_perp, mul_zero]
  have hK_sub_open : segment ℝ x q ⊆ openSegment ℝ a b :=
    (convex_openSegment a b).segment_subset hx hq
  have hK_compact : IsCompact (segment ℝ x q) :=
    (segParam_image_Icc x q) ▸ isCompact_Icc.image (continuous_segParam x q)
  obtain ⟨ε_K, hε_K, hε_K_sub⟩ := exists_thickening_subset_of_isCompact_isOpen hK_compact
    hΓ₀_closed.isOpen_compl (hK_sub_open.trans hdisj.subset_compl_right)
  let h := min ε_K (min ρ_x r_q)
  have hh : 0 < h := lt_min hε_K (lt_min hρ_x hr_q)
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun st ↦ segParam x q st.1 + st.2 • σ
  have hφ_cont : Continuous φ :=
    ((continuous_segParam x q).comp continuous_fst).add (continuous_snd.smul continuous_const)
  let Box := φ '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) h)
  have hBox_pre : IsPreconnected Box :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) h)).isPreconnected.image φ hφ_cont.continuousOn
  have hBox_disj : Disjoint Box J := Set.disjoint_left.mpr fun z hzBox hzJ ↦ by
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hφz⟩ := hzBox
    have hz_eq : z = segParam x q s + t • σ := hφz.symm
    subst hz_eq
    have hp_s : segParam x q s ∈ segment ℝ x q := (segParam_image_Icc x q) ▸ ⟨s, hs, rfl⟩
    rcases hJ_sub hzJ with hz_seg | hz_Γ
    · have h0 := hseg_line (segParam x q s + t • σ) hz_seg (segParam x q s)
        (hK_sub_open.trans (openSegment_subset_segment ℝ a b) hp_s)
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hσ_norm, one_pow,
        mul_one] at h0
      exact ht.1.ne' h0
    · have hmem_th : segParam x q s + t • σ ∈ Metric.thickening ε_K (segment ℝ x q) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨segParam x q s, hp_s, ?_⟩
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hσ_norm,
          mul_one]
        exact ht.2.trans_le (min_le_left _ _)
      exact hε_K_sub hmem_th hz_Γ
  have hpt0_Box : x + (h / 2) • σ ∈ Box :=
    ⟨(0, h / 2), ⟨⟨le_rfl, zero_le_one⟩, half_pos hh, half_lt_self hh⟩, by simp [φ]⟩
  have hpt0_hx : x + (h / 2) • σ ∈ halfDisk x σ ρ_x := by
    rw [mem_halfDisk_iff]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hh).le, hσ_norm, mul_one]
      exact (half_lt_self hh).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hσ_norm, one_pow,
        mul_one]
      exact half_pos hh
  have hBox_in : Box ⊆ jordanInside2 J :=
    (subset_jordanInside2_or_jordanOutside2 hJ hBox_pre hBox_disj).resolve_right fun hOut ↦
      Set.disjoint_left.mp (disjoint_jordanInside2_jordanOutside2 J)
        (hx_in hpt0_hx) (hOut hpt0_Box)
  have hpt1_Box : q + (h / 2) • σ ∈ Box :=
    ⟨(1, h / 2), ⟨⟨zero_le_one, le_rfl⟩, half_pos hh, half_lt_self hh⟩, by simp [φ]⟩
  have hpt1_hq : q + (h / 2) • σ ∈ halfDisk q σ r_q := by
    rw [mem_halfDisk_iff]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hh).le, hσ_norm, mul_one]
      exact (half_lt_self hh).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hσ_norm, one_pow,
        mul_one]
      exact half_pos hh
  have hdisj_hqJ : Disjoint (halfDisk q σ r_q) J := Set.disjoint_left.mpr fun z hz hzJ ↦ by
    obtain ⟨hz_ball, hz_pos⟩ := mem_halfDisk_iff.mp hz
    rcases hJ_sub hzJ with hz_seg | hz_Γ
    · have h0 := hseg_line z hz_seg q (openSegment_subset_segment ℝ a b hq)
      exact hz_pos.ne' h0
    · exact Set.disjoint_left.mp hq_disj hz_ball hz_Γ
  exact (subset_jordanInside2_or_jordanOutside2 hJ
    (isConnected_halfDisk q hσ_norm hr_q).isPreconnected hdisj_hqJ).resolve_right fun hOut ↦
      Set.disjoint_left.mp (disjoint_jordanInside2_jordanOutside2 J)
        (hBox_in hpt1_Box) (hOut hpt1_hq)

/-! ### Section 4: Bounded Open Concentric Trap Construction -/

private lemma exists_mem_segment_closure_sdiff_of_isOpen {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {y₀ y₁ : EuclideanSpace ℝ (Fin 2)} (hy₀ : y₀ ∈ U) (hy₁ : y₁ ∉ U) :
    ∃ w ∈ segment ℝ y₀ y₁, w ∈ closure U \ U := by
  by_contra hno
  have hcov : segment ℝ y₀ y₁ ⊆ U ∪ (closure U)ᶜ := fun w hw ↦ by
    by_cases hwcl : w ∈ closure U
    · exact Or.inl (by_contra fun hwU ↦ hno ⟨w, hw, hwcl, hwU⟩)
    · exact Or.inr hwcl
  rcases (convex_segment y₀ y₁).isPreconnected.subset_or_subset hU isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hcov with hsub | hsub
  · exact hy₁ (hsub (right_mem_segment ℝ y₀ y₁))
  · exact hsub (left_mem_segment ℝ y₀ y₁) (subset_closure hy₀)

private lemma exists_step_trap_of_fattened_domain {U Γ₀ : Set (EuclideanSpace ℝ (Fin 2))}
    {x z : EuclideanSpace ℝ (Fin 2)} {R δ : ℝ}
    (hU_open : IsOpen U) (hU_bdd : IsBounded U) (hx_U : x ∈ U)
    (hR_pos : 0 < R) (hxz_norm : ‖x - z‖ = R) (hδ : 0 < δ)
    (hbdry_thick : ∀ w ∈ closure U \ U, R ≤ ‖w - z‖ → w ∈ Metric.thickening (δ / 2) Γ₀) :
    ∃ (ε₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 < ε₀ ∧ ε₀ ≤ δ / Real.sqrt 2 ∧ IsOpen Ω ∧ IsBounded Ω ∧
      ∀ ε ∈ Set.Ioo 0 ε₀, ∀ y_cur ∈ ({x} ∪ Ω) \ Metric.thickening δ Γ₀,
        ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
          IsPaulConcentric y_cur z v w → ∀ b : Fin 1 → Bool,
            y_cur + playerStep ε 0 v w b ∈ Ω := by
  let Ω := U \ Metric.closedBall z R
  have hΩ_open : IsOpen Ω := hU_open.sdiff Metric.isClosed_closedBall
  have hΩ_bdd : IsBounded Ω := hU_bdd.subset Set.sdiff_subset
  obtain ⟨ρ_x, hρ_x, hρ_x_sub⟩ := Metric.isOpen_iff.mp hU_open x hx_U
  let ε₀ : ℝ := min (ρ_x / Real.sqrt 2) (δ / (2 * Real.sqrt 2))
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos hρ_x hsqrt2_pos) (div_pos hδ (by positivity))
  have hε₀_le : ε₀ ≤ δ / Real.sqrt 2 := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) hsqrt2_pos]
    nlinarith [hδ, hsqrt2_pos]
  refine ⟨ε₀, Ω, hε₀_pos, hε₀_le, hΩ_open, hΩ_bdd, fun ε hε y_cur hy_cur v w hp b ↦ ?_⟩
  obtain ⟨hp_orth, hp_w, _⟩ := (isPaulConcentric_def y_cur z v w) ▸ hp
  let step := playerStep ε 0 v w b
  let y_next := y_cur + step
  have hstep_norm : ‖step‖ ≤ Real.sqrt 2 * ε := by
    have hle := norm_playerStep_le hε.1.le 0 hp_orth hp_w b
    simpa using hle
  have hstep_lt_ρ : Real.sqrt 2 * ε < ρ_x := by
    have hlt : ε < ρ_x / Real.sqrt 2 := hε.2.trans_le (min_le_left _ _)
    linarith [(lt_div_iff₀ hsqrt2_pos).mp hlt]
  have hstep_lt_δ2 : Real.sqrt 2 * ε < δ / 2 := by
    have hlt : ε < δ / (2 * Real.sqrt 2) := hε.2.trans_le (min_le_right _ _)
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)).mp hlt]
  have hnext_sq : ‖y_next - z‖ ^ 2 = ‖y_cur - z‖ ^ 2 + 2 * ε ^ 2 := by
    have hsq := norm_sq_paulConcentric_step (ε := ε) (ν := 0) hp b
    simpa [y_next, step] using hsq
  have hseg_rad : ∀ q ∈ segment ℝ y_cur y_next, ‖y_cur - z‖ ^ 2 ≤ ‖q - z‖ ^ 2 := by
    rw [← segParam_image_Icc]
    rintro q ⟨s, _, rfl⟩
    have hq_sub : segParam y_cur y_next s - z = (y_cur - z) + s • step := by
      dsimp only [y_next]; rw [segParam_def]; module
    have hstep_eq : step = (Real.sqrt 2 * ε * signReal (b 0)) • v 0 := by
      dsimp only [step]
      rw [playerStep_def, Fin.sum_univ_one, zero_mul, zero_smul, add_zero, smul_smul]
    have horth : ⟪y_cur - z, s • step⟫ = 0 := by
      rw [hstep_eq, smul_smul, real_inner_smul_right, real_inner_comm, hp.inner_sub_eq_zero 0,
        mul_zero]
    rw [hq_sub, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖s • step‖]
  rcases hy_cur.1 with rfl | hy_inΩ
  · refine ⟨hρ_x_sub ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show y_next - y_cur = step by dsimp only [y_next]; abel]
      exact hstep_norm.trans_lt hstep_lt_ρ
    · rw [Metric.mem_closedBall, dist_eq_norm, not_le]
      have hgt : R ^ 2 < ‖y_next - z‖ ^ 2 := by
        rw [hnext_sq, hxz_norm]; linarith [sq_pos_of_pos hε.1]
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hgt
  · have hy_U : y_cur ∈ U := hy_inΩ.1
    have hy_R : R < ‖y_cur - z‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy_inΩ.2
    have hR2 : R ^ 2 < ‖y_cur - z‖ ^ 2 := pow_lt_pow_left₀ hy_R hR_pos.le two_ne_zero
    have hnext_out : y_next ∉ Metric.closedBall z R := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le]
      have hgt : R ^ 2 < ‖y_next - z‖ ^ 2 := by
        rw [hnext_sq]; linarith [sq_pos_of_pos hε.1]
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hgt
    refine ⟨?_, hnext_out⟩
    by_contra hnext_notU
    obtain ⟨w_fr, hw_seg, hw_cl⟩ := exists_mem_segment_closure_sdiff_of_isOpen hU_open hy_U
      hnext_notU
    have hw_R : R ≤ ‖w_fr - z‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (hR2.le.trans (hseg_rad w_fr hw_seg))
    obtain ⟨g, hg, hwg⟩ := Metric.mem_thickening_iff.mp (hbdry_thick w_fr hw_cl hw_R)
    have hdist_yw : dist y_cur w_fr ≤ ‖step‖ := by
      rw [dist_eq_norm, norm_sub_rev]
      have hle := norm_sub_le_of_mem_segment (left_mem_segment ℝ y_cur y_next) hw_seg
      simpa [y_next] using hle
    refine hy_cur.2 (Metric.mem_thickening_iff.mpr ⟨g, hg, ?_⟩)
    calc dist y_cur g ≤ dist y_cur w_fr + dist w_fr g := dist_triangle y_cur w_fr g
      _ < δ / 2 + δ / 2 := add_lt_add ((hdist_yw.trans hstep_norm).trans_lt hstep_lt_δ2) hwg
      _ = δ := add_halves δ

/-- Planar Jordan arc-trap construction (`thm:conv_general` Case 3, `fig:jordan`, `fig:switch`):
given distinct endpoints `a₀, b₀ ∈ ℝ²`, `x ∈ openSegment ℝ a₀ b₀`, a polygonal chain
`Γ₀ = ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ)` from `a₀` to `b₀` with `x ∉ Γ₀`, and a
margin `δ > 0`, constructs a circle center `z`, radius `R = ‖x - z‖ > 0`, step bound
`0 < ε₀ ≤ δ / √2`, and a bounded open trap domain `Ω` such that every single-round Paul
`z`-concentric zero-forcing move from `({x} ∪ Ω) \ Metric.thickening δ Γ₀` lands inside `Ω`. -/
theorem exists_jordan_arc_trap_for_concentric {a₀ b₀ x : EuclideanSpace ℝ (Fin 2)}
    (ha₀b₀ : a₀ ≠ b₀) (hx_seg₀ : x ∈ openSegment ℝ a₀ b₀) {m : ℕ}
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (hy0 : y 0 = a₀)
    (hylast : y (Fin.last m) = b₀)
    (hx_not : x ∉ ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ))
    {δ : ℝ} (hδ : 0 < δ) :
    let Γ₀ := ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ)
    ∃ (z : EuclideanSpace ℝ (Fin 2)) (R ε₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      0 < R ∧ ‖x - z‖ = R ∧ 0 < ε₀ ∧ ε₀ ≤ δ / Real.sqrt 2 ∧
      IsOpen Ω ∧ IsBounded Ω ∧
      ∀ ε ∈ Set.Ioo 0 ε₀, ∀ y_cur ∈ ({x} ∪ Ω) \ Metric.thickening δ Γ₀,
        ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
          IsPaulConcentric y_cur z v w → ∀ b : Fin 1 → Bool,
            y_cur + playerStep ε 0 v w b ∈ Ω := by
  classical
  let Γ₀ := ⋃ i : Fin m, segment ℝ (y i.castSucc) (y i.succ)
  have hm_pos : 0 < m := by
    by_contra hm0
    obtain rfl : m = 0 := Nat.eq_zero_of_not_pos hm0
    exact ha₀b₀ (hy0.symm.trans hylast)
  have hΓ₀_compact : IsCompact Γ₀ := isCompact_iUnion fun i ↦
    (segParam_image_Icc (y i.castSucc) (y i.succ)) ▸
      isCompact_Icc.image (continuous_segParam _ _)
  have hΓ₀_closed : IsClosed Γ₀ := hΓ₀_compact.isClosed
  have ha₀_mem : a₀ ∈ Γ₀ := by
    rw [← hy0]
    exact subset_iUnion (fun i : Fin m ↦ segment ℝ (y i.castSucc) (y i.succ)) ⟨0, hm_pos⟩
      (by simpa using left_mem_segment ℝ (y 0) (y ⟨1, Nat.succ_lt_succ hm_pos⟩))
  have hb₀_mem : b₀ ∈ Γ₀ := by
    rw [← hylast]
    let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
    have hsucc : ilast.succ = Fin.last m := Fin.ext (Nat.sub_add_cancel hm_pos)
    exact subset_iUnion (fun i : Fin m ↦ segment ℝ (y i.castSucc) (y i.succ)) ilast
      (hsucc ▸ right_mem_segment ℝ (y ilast.castSucc) (y ilast.succ))
  obtain ⟨a, b_pt, hab, ha_mem, hb_mem, hx_ab, hdisj_ab⟩ :=
    exists_minimal_chord_disjoint ha₀b₀ hx_seg₀ hΓ₀_closed ha₀_mem hb₀_mem hx_not
  obtain ⟨J, hJ, hxJ, hJ_sub⟩ :=
    exists_jordanCurve_through_chord y hab hx_ab ha_mem hb_mem hdisj_ab
  set L_ab := ‖b_pt - a‖
  have hL_ab : 0 < L_ab := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  set u := L_ab⁻¹ • (b_pt - a)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hL_ab.le, inv_mul_cancel₀ hL_ab.ne']
  have hba_u : b_pt - a = L_ab • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hL_ab.ne', one_smul]
  set n := perp2 u
  have hn : ‖n‖ = 1 := by rw [norm_perp2, hu]
  have hx_not_Γ : x ∉ Γ₀ := Set.disjoint_left.mp hdisj_ab hx_ab
  obtain ⟨ρ₀, hρ₀, hρ₀_ball⟩ := Metric.isOpen_iff.mp hΓ₀_closed.isOpen_compl x hx_not_Γ
  have hloc_x : ∀ z ∈ J ∩ Metric.ball x ρ₀, ⟪z - x, n⟫ = 0 := fun z ⟨hzJ, hzB⟩ ↦ by
    have hz_seg : z ∈ segment ℝ a b_pt := (hJ_sub hzJ).resolve_right fun hΓ ↦ hρ₀_ball hzB hΓ
    rw [← segParam_image_Icc] at hz_seg
    obtain ⟨sz, _, rfl⟩ := hz_seg
    have hx_cc : x ∈ segment ℝ a b_pt := openSegment_subset_segment ℝ a b_pt hx_ab
    rw [← segParam_image_Icc] at hx_cc
    obtain ⟨sx, _, hxeq⟩ := hx_cc
    rw [← hxeq]
    have hsub : segParam a b_pt sz - segParam a b_pt sx = ((sz - sx) * L_ab) • u := by
      rw [segParam_def, segParam_def]; calc
        (1 - sz) • a + sz • b_pt - ((1 - sx) • a + sx • b_pt)
            = (sz - sx) • (b_pt - a) := by module
        _ = ((sz - sx) * L_ab) • u := by rw [hba_u, smul_smul]
    rw [hsub, real_inner_smul_left, inner_self_perp2, mul_zero]
  have hdich := jordan_seg_side_dichotomy hJ hn hxJ hρ₀ hloc_x
  let σ : EuclideanSpace ℝ (Fin 2) :=
    if halfDisk x n ρ₀ ⊆ jordanInside2 J then n else -n
  have hσ_or : σ = perp2 u ∨ σ = -perp2 u := by
    dsimp only [σ, n]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  obtain ⟨hσ_norm, huσ_in, hdecomp_uσ, hnorm_sq_uσ⟩ := ortho_pair_props hu hσ_or
  have hba_σ : ⟪b_pt - a, σ⟫ = 0 := by
    rw [hba_u, real_inner_smul_left, huσ_in, mul_zero]
  have hx_side : halfDisk x σ ρ₀ ⊆ jordanInside2 J := by
    dsimp only [σ]; split_ifs with hpos
    · exact hpos
    · exact (hdich.resolve_left fun h1 ↦ hpos h1.1).2
  rw [← segParam_image_Ioo] at hx_ab
  obtain ⟨α_x, hα_x, hx_eq_ab⟩ := hx_ab
  have hx_open_ab : x ∈ openSegment ℝ a b_pt :=
    (segParam_image_Ioo a b_pt) ▸ ⟨α_x, hα_x, hx_eq_ab⟩
  set d₁ := α_x * L_ab
  set d₂ := (1 - α_x) * L_ab
  have hd₁ : 0 < d₁ := mul_pos hα_x.1 hL_ab
  have hd₂ : 0 < d₂ := mul_pos (sub_pos.mpr hα_x.2) hL_ab
  have ha_eq : a = x - d₁ • u := by
    rw [← hx_eq_ab, segParam_def]
    calc a = ((1 - α_x) • a + α_x • b_pt) - α_x • (b_pt - a) := by module
      _ = ((1 - α_x) • a + α_x • b_pt) - d₁ • u := by rw [hba_u, smul_smul]
  have hb_eq : b_pt = x + d₂ • u := by
    rw [← hx_eq_ab, segParam_def]
    calc b_pt = ((1 - α_x) • a + α_x • b_pt) + (1 - α_x) • (b_pt - a) := by module
      _ = ((1 - α_x) • a + α_x • b_pt) + d₂ • u := by rw [hba_u, smul_smul]
  have hseg_coord : ∀ w : EuclideanSpace ℝ (Fin 2),
      (w ∈ openSegment ℝ a b_pt ↔ ⟪w - x, u⟫ ∈ Set.Ioo (-d₁) d₂ ∧ ⟪w - x, σ⟫ = 0) ∧
      (w ∈ segment ℝ a b_pt ↔ ⟪w - x, u⟫ ∈ Set.Icc (-d₁) d₂ ∧ ⟪w - x, σ⟫ = 0) := fun w ↦ by
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hpar_eq : ∀ s : ℝ, segParam a b_pt s = x + (s * L_ab - d₁) • u := fun s ↦ by
      rw [segParam_def, ha_eq, hb_eq]
      have hd_sum : (1 - s) * (-d₁) + s * d₂ = s * L_ab - d₁ := by dsimp only [d₁, d₂]; ring
      calc (1 - s) • (x - d₁ • u) + s • (x + d₂ • u)
          = ((1 - s) + s) • x + ((1 - s) * (-d₁) + s * d₂) • u := by module
        _ = x + (s * L_ab - d₁) • u := by rw [sub_add_cancel, one_smul, hd_sum]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← segParam_image_Ioo]
      rintro ⟨s, hs, rfl⟩
      rw [hpar_eq s, add_sub_cancel_left, real_inner_smul_left, huu, mul_one,
        real_inner_smul_left, huσ_in, mul_zero]
      exact ⟨⟨by linarith [mul_pos hs.1 hL_ab], by
        dsimp only [d₁, d₂]; nlinarith [hs.2, hL_ab]⟩, rfl⟩
    · rintro ⟨hξ, hτ⟩
      rw [← segParam_image_Ioo]
      refine ⟨(⟪w - x, u⟫ + d₁) / L_ab, ⟨div_pos (by linarith [hξ.1]) hL_ab,
        (div_lt_one hL_ab).mpr (by dsimp only [d₁, d₂] at hξ ⊢; linarith [hξ.2])⟩, ?_⟩
      rw [hpar_eq, div_mul_cancel₀ _ hL_ab.ne', add_sub_cancel_right]
      have hd := hdecomp_uσ (w - x)
      rw [hτ, zero_smul, add_zero] at hd
      exact (eq_add_of_sub_eq' hd).symm
    · rw [← segParam_image_Icc]
      rintro ⟨s, hs, rfl⟩
      rw [hpar_eq s, add_sub_cancel_left, real_inner_smul_left, huu, mul_one,
        real_inner_smul_left, huσ_in, mul_zero]
      exact ⟨⟨by linarith [mul_nonneg hs.1 hL_ab.le], by
        dsimp only [d₁, d₂]; nlinarith [hs.2, hL_ab]⟩, rfl⟩
    · rintro ⟨hξ, hτ⟩
      rw [← segParam_image_Icc]
      refine ⟨(⟪w - x, u⟫ + d₁) / L_ab, ⟨div_nonneg (by linarith [hξ.1]) hL_ab.le,
        (div_le_one hL_ab).mpr (by dsimp only [d₁, d₂] at hξ ⊢; linarith [hξ.2])⟩, ?_⟩
      rw [hpar_eq, div_mul_cancel₀ _ hL_ab.ne', add_sub_cancel_right]
      have hd := hdecomp_uσ (w - x)
      rw [hτ, zero_smul, add_zero] at hd
      exact (eq_add_of_sub_eq' hd).symm
  let η : ℝ := δ / 4
  have hη : 0 < η := by dsimp only [η]; positivity
  let Rect : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | ⟪w - x, u⟫ ∈ Set.Ioo (-d₁) d₂ ∧ ⟪w - x, σ⟫ ∈ Set.Ioo (-η) 0}
  let RectClosed : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | ⟪w - x, u⟫ ∈ Set.Icc (-d₁) d₂ ∧ ⟪w - x, σ⟫ ∈ Set.Icc (-η) 0}
  have hcont_u : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪w - x, u⟫) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hcont_σ : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ ⟪w - x, σ⟫) :=
    (continuous_id.sub continuous_const).inner continuous_const
  have hRect_open : IsOpen Rect :=
    (isOpen_Ioo.preimage hcont_u).inter (isOpen_Ioo.preimage hcont_σ)
  have hRectClosed_closed : IsClosed RectClosed :=
    (isClosed_Icc.preimage hcont_u).inter (isClosed_Icc.preimage hcont_σ)
  have hRect_cl : closure Rect ⊆ RectClosed :=
    hRectClosed_closed.closure_subset_iff.mpr fun w hw ↦
      ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  have hRect_bdd : IsBounded Rect := by
    refine (isBounded_closedBall (x := x) (r := d₁ + d₂ + η)).subset fun w hw ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖w - x‖ ^ 2 = ⟪w - x, u⟫ ^ 2 + ⟪w - x, σ⟫ ^ 2 := by
      conv_lhs => rw [hdecomp_uσ (w - x)]
      exact hnorm_sq_uσ _ _
    have h1 : |⟪w - x, u⟫| ≤ d₁ + d₂ :=
      abs_le.mpr ⟨by linarith [hw.1.1, hd₂], by linarith [hw.1.2, hd₁]⟩
    have h2 : |⟪w - x, σ⟫| ≤ η := abs_le.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2, hη]⟩
    have hsq_le : ‖w - x‖ ^ 2 ≤ (d₁ + d₂ + η) ^ 2 := by
      rw [hsq, ← sq_abs ⟪w - x, u⟫, ← sq_abs ⟪w - x, σ⟫]
      have hp1 : |⟪w - x, u⟫| ^ 2 ≤ (d₁ + d₂) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hp2 : |⟪w - x, σ⟫| ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [hd₁, hd₂, hη]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  let Ω_J := jordanInside2 J
  let U := Ω_J ∪ openSegment ℝ a b_pt ∪ Rect
  have hU_open : IsOpen U := by
    refine Metric.isOpen_iff.mpr fun q hq ↦ ?_
    rcases hq with (hqJ | hq_seg) | hq_rect
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_jordanInside2 hJ) q hqJ
      exact ⟨r, hr, fun w hw ↦ Or.inl (Or.inl (hsub hw))⟩
    · have hq_not_Γ : q ∉ Γ₀ := Set.disjoint_left.mp hdisj_ab hq_seg
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hΓ₀_closed.isOpen_compl q hq_not_Γ
      have hhd_q : halfDisk q σ r₁ ⊆ Ω_J :=
        halfDisk_subset_jordanInside2_along_chord hJ hJ_sub hΓ₀_closed hdisj_ab
          hx_open_ab hq_seg hσ_norm hba_σ hρ₀ hr₁ hx_side
          (Set.disjoint_left.mpr fun w hw hΓ ↦ hr₁_sub hw hΓ)
      obtain ⟨hξ_q, hτ_q⟩ := (hseg_coord q).1.mp hq_seg
      let r := min r₁ (min η (min (⟪q - x, u⟫ + d₁) (d₂ - ⟪q - x, u⟫)))
      have hr : 0 < r := lt_min hr₁ (lt_min hη (lt_min (by linarith [hξ_q.1])
        (by linarith [hξ_q.2])))
      refine ⟨r, hr, fun w hw ↦ ?_⟩
      have hw_norm : ‖w - q‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hwu_abs : |⟪w - q, u⟫| < r := by
        calc |⟪w - q, u⟫| ≤ ‖w - q‖ * ‖u‖ := abs_real_inner_le_norm (w - q) u
          _ = ‖w - q‖ := by rw [hu, mul_one]
          _ < r := hw_norm
      have hwσ_abs : |⟪w - q, σ⟫| < r := by
        calc |⟪w - q, σ⟫| ≤ ‖w - q‖ * ‖σ‖ := abs_real_inner_le_norm (w - q) σ
          _ = ‖w - q‖ := by rw [hσ_norm, mul_one]
          _ < r := hw_norm
      have hw_split : w - x = (w - q) + (q - x) := by abel
      have hwu_oo : ⟪w - x, u⟫ ∈ Set.Ioo (-d₁) d₂ := by
        rw [hw_split, inner_add_left]
        have habs := abs_lt.mp hwu_abs
        have hr_lo : r ≤ ⟪q - x, u⟫ + d₁ :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have hr_hi : r ≤ d₂ - ⟪q - x, u⟫ :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        exact ⟨by linarith, by linarith⟩
      have hwσ_eq : ⟪w - x, σ⟫ = ⟪w - q, σ⟫ := by
        rw [hw_split, inner_add_left, hτ_q, add_zero]
      rcases lt_trichotomy ⟪w - q, σ⟫ 0 with hneg | hzero | hpos
      · refine Or.inr ⟨hwu_oo, ?_⟩
        rw [hwσ_eq]
        have hr_η : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
        exact ⟨by linarith [(abs_lt.mp hwσ_abs).1], hneg⟩
      · exact Or.inl (Or.inr ((hseg_coord w).1.mpr ⟨hwu_oo, hwσ_eq.trans hzero⟩))
      · exact Or.inl (Or.inl (hhd_q (mem_halfDisk_iff.mpr
          ⟨Metric.ball_subset_ball (min_le_left _ _) hw, hpos⟩)))
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hRect_open q hq_rect
      exact ⟨r, hr, fun w hw ↦ Or.inr (hsub hw)⟩
  have hseg_ab_compact : IsCompact (segment ℝ a b_pt) :=
    (segParam_image_Icc a b_pt) ▸ isCompact_Icc.image (continuous_segParam a b_pt)
  have hU_bdd : IsBounded U :=
    ((isBounded_jordanInside2 hJ).union
      (hseg_ab_compact.isBounded.subset (openSegment_subset_segment ℝ a b_pt))).union hRect_bdd
  let R : ℝ := (d₁ ^ 2 + d₂ ^ 2) / η + η + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let z : EuclideanSpace ℝ (Fin 2) := x - R • σ
  have hxz_norm : ‖x - z‖ = R := by
    rw [show x - z = R • σ by dsimp only [z]; abel, norm_smul, Real.norm_of_nonneg hR_pos.le,
      hσ_norm, mul_one]
  have hbdry_thick : ∀ w ∈ closure U \ U, R ≤ ‖w - z‖ →
      w ∈ Metric.thickening (δ / 2) Γ₀ := fun w ⟨hw_cl, hw_notU⟩ hw_R ↦ by
    have hcl_eq : closure U = closure Ω_J ∪ closure (openSegment ℝ a b_pt) ∪ closure Rect := by
      rw [closure_union, closure_union]
    rw [hcl_eq] at hw_cl
    have hΓ_sub : Γ₀ ⊆ Metric.thickening (δ / 2) Γ₀ :=
      Metric.self_subset_thickening (half_pos hδ) Γ₀
    have hab_endpoints : ∀ p ∈ segment ℝ a b_pt, p ∉ openSegment ℝ a b_pt → p ∈ Γ₀ :=
      fun p hp hno ↦ by
      obtain ⟨hξ, hτ⟩ := (hseg_coord p).2.mp hp
      rcases eq_or_lt_of_le hξ.1 with hleft | hgt1
      · have hp_eq : p = a := by
          have hd := hdecomp_uσ (p - x)
          rw [← hleft, hτ, zero_smul, add_zero] at hd
          calc p = x + (p - x) := by abel
            _ = x - d₁ • u := by rw [hd]; module
            _ = a := ha_eq.symm
        exact hp_eq ▸ ha_mem
      · rcases eq_or_lt_of_le hξ.2 with hright | hlt2
        · have hp_eq : p = b_pt := by
            have hd := hdecomp_uσ (p - x)
            rw [hright, hτ, zero_smul, add_zero] at hd
            rw [hb_eq]; exact eq_add_of_sub_eq' hd
          exact hp_eq ▸ hb_mem
        · exact (hno ((hseg_coord p).1.mpr ⟨⟨hgt1, hlt2⟩, hτ⟩)).elim
    rcases hw_cl with (hw_J | hw_seg_cl) | hw_rect_cl
    · rw [closure_eq_interior_union_frontier, (isOpen_jordanInside2 hJ).interior_eq,
        frontier_jordanInside2 hJ] at hw_J
      rcases hw_J with hw_in | hw_onJ
      · exact (hw_notU (Or.inl (Or.inl hw_in))).elim
      · rcases hJ_sub hw_onJ with hw_seg | hw_Γ
        · exact hΓ_sub (hab_endpoints w hw_seg fun ho ↦ hw_notU (Or.inl (Or.inr ho)))
        · exact hΓ_sub hw_Γ
    · have hw_seg : w ∈ segment ℝ a b_pt :=
        (hseg_ab_compact.isClosed.closure_subset_iff.mpr
          (openSegment_subset_segment ℝ a b_pt)) hw_seg_cl
      exact hΓ_sub (hab_endpoints w hw_seg fun ho ↦ hw_notU (Or.inl (Or.inr ho)))
    · obtain ⟨hξ, hτ⟩ := hRect_cl hw_rect_cl
      set ξ := ⟪w - x, u⟫
      set τ := ⟪w - x, σ⟫
      have hdecomp_w : w - x = ξ • u + τ • σ := hdecomp_uσ (w - x)
      rcases eq_or_lt_of_le hξ.1 with hleft | hgt1
      · rw [Metric.mem_thickening_iff]
        refine ⟨a, ha_mem, ?_⟩
        have hwa : w - a = τ • σ := by
          rw [ha_eq, show w - (x - d₁ • u) = (w - x) + d₁ • u by abel, hdecomp_w, ← hleft]
          module
        rw [dist_eq_norm, hwa, norm_smul, Real.norm_eq_abs, hσ_norm, mul_one]
        have habs : |τ| ≤ η := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2, hη]⟩
        dsimp only [η] at habs; linarith
      · rcases eq_or_lt_of_le hξ.2 with hright | hlt2
        · rw [Metric.mem_thickening_iff]
          refine ⟨b_pt, hb_mem, ?_⟩
          have hwb : w - b_pt = τ • σ := by
            rw [hb_eq, show w - (x + d₂ • u) = (w - x) - d₂ • u by abel, hdecomp_w, hright]
            module
          rw [dist_eq_norm, hwb, norm_smul, Real.norm_eq_abs, hσ_norm, mul_one]
          have habs : |τ| ≤ η := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2, hη]⟩
          dsimp only [η] at habs; linarith
        · rcases eq_or_lt_of_le hτ.2 with hτ0 | hτ_neg
          · exact (hw_notU (Or.inl (Or.inr ((hseg_coord w).1.mpr ⟨⟨hgt1, hlt2⟩, hτ0⟩)))).elim
          · rcases eq_or_lt_of_le hτ.1 with hτ_bot | hτ_gt
            · have hwz : w - z = ξ • u + (R - η) • σ := by
                dsimp only [z]
                calc w - (x - R • σ) = (w - x) + R • σ := by abel
                  _ = ξ • u + (τ + R) • σ := by rw [hdecomp_w]; module
                  _ = ξ • u + (R - η) • σ := by rw [← hτ_bot]; ring_nf
              have hnsq : ‖w - z‖ ^ 2 = ξ ^ 2 + (R - η) ^ 2 := by
                rw [hwz]; exact hnorm_sq_uσ ξ (R - η)
              have hξ_sq : ξ ^ 2 ≤ d₁ ^ 2 + d₂ ^ 2 := by
                rcases le_or_gt 0 ξ with h0 | h0
                · have : ξ ^ 2 ≤ d₂ ^ 2 := pow_le_pow_left₀ h0 hlt2.le 2
                  linarith [sq_nonneg d₁]
                · have : (-ξ) ^ 2 ≤ d₁ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
                  linarith [sq_nonneg d₂]
              have h2Rη : 2 * R * η = 2 * (d₁ ^ 2 + d₂ ^ 2) + 2 * η ^ 2 + 2 * η := by
                dsimp only [R]; field_simp [hη.ne']
              have hlt_R2 : ‖w - z‖ ^ 2 < R ^ 2 := by
                rw [hnsq]; nlinarith [hd₁, hd₂, hη, hξ_sq, h2Rη]
              have hge_R2 : R ^ 2 ≤ ‖w - z‖ ^ 2 := pow_le_pow_left₀ hR_pos.le hw_R 2
              linarith
            · exact (hw_notU (Or.inr ⟨⟨hgt1, hlt2⟩, ⟨hτ_gt, hτ_neg⟩⟩)).elim
  obtain ⟨ε₀, Ω, hε₀_pos, hε₀_le, hΩ_open, hΩ_bdd, hstep_trap⟩ :=
    exists_step_trap_of_fattened_domain hU_open hU_bdd (Or.inl (Or.inr hx_open_ab))
      hR_pos hxz_norm hδ hbdry_thick
  exact ⟨z, R, ε₀, Ω, hR_pos, hxz_norm, hε₀_pos, hε₀_le, hΩ_open, hΩ_bdd, hstep_trap⟩

end Papers.arxiv_2403_00358
