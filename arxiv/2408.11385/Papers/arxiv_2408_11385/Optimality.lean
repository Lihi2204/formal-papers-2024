module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2408_11385.ConvexRelaxation
public import Papers.arxiv_2408_11385.StationaryPoints

import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Optimality and Uniqueness of Stationary Points

Optimality and uniqueness of stationary points (`arXiv:2408.11385v1`,
`\label{secOptimalityOfStationaryPoints}`) under standard Lean axioms: properly forked stationary
points (`\label{propOptimalConvex}`, `\label{eqLinCombY}`, `\label{eqLinCombRootY}`,
`\label{eqNablaLambda0}`, `\label{eqSpeedqHP-r}`, `\label{eqYwu}`, `\label{eqCosPhi}`), general
stationary points without `IsProperlyForked`, and uniqueness (`stationaryPoint_unique`).

## Main declarations

- `Papers.«arxiv-2408.11385».eqKTy_ne_zero_of_isProperlyForked`,
  `Papers.«arxiv-2408.11385».exists_unique_eqKTy_of_isProperlyForked`,
  `Papers.«arxiv-2408.11385».eqY_of_eqKTy_of_isProperlyForked`,
  `Papers.«arxiv-2408.11385».properlyForked_cos_angle_eq`,
  `Papers.«arxiv-2408.11385».properlyForked_angle_lt`,
  `Papers.«arxiv-2408.11385».propOptimalConvex`.
- `Papers.«arxiv-2408.11385».exists_unique_isPaperKKT_of_isStationaryPoint`,
  `Papers.«arxiv-2408.11385».stationaryX`, `Papers.«arxiv-2408.11385».stationaryY`,
  `Papers.«arxiv-2408.11385».stationaryX_eq_zero_of_not_isStationaryPoint`,
  `Papers.«arxiv-2408.11385».stationaryY_eq_zero_of_not_isStationaryPoint`,
  `Papers.«arxiv-2408.11385».stationaryXY_isPaperKKT`,
  `Papers.«arxiv-2408.11385».stationaryXY_unique`, `Papers.«arxiv-2408.11385».stationaryY_pos`,
  `Papers.«arxiv-2408.11385».isLengthMinimizer_of_isStationaryPoint`,
  `Papers.«arxiv-2408.11385».degenerate_vertex_iff_of_isStationaryPoint`,
  `Papers.«arxiv-2408.11385».exists_child_eq_parent_ne_of_ne`,
  `Papers.«arxiv-2408.11385».eq_of_isStationaryPoint_of_isRegular_isLengthMinimizer`,
  `Papers.«arxiv-2408.11385».stationaryPoint_unique`,
  `Papers.«arxiv-2408.11385».subsingleton_setOf_isStationaryPoint`.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{secOptimalityOfStationaryPoints}`, `\label{propOptimalConvex}`,
`\label{eqLinCombY}`, `\label{eqLinCombRootY}`, `\label{eqNablaLambda0}`, `\label{eqSpeedqHP-r}`,
`\label{eqYwu}`, `\label{eqCosPhi}`).
-/

public section

namespace Papers.arxiv_2408_11385

open Finset Set
open scoped BigOperators RealInnerProductSpace

section ProperlyForkedOptimality

variable {t : BinaryTree Unit} {n : ℕ}

private lemma innerVertex_topDown_rec {P : InnerVertex t → Prop}
    (hroot : ∀ r : InnerVertex t, parentInner r = none → P r)
    (hstep : ∀ p i bp, child p bp = Sum.inl i → P p → P i) (i : InnerVertex t) : P i := by
  suffices h : ∀ d j, innerDepth j = d → P j from h _ i rfl
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
    intro j hjd; rcases hp : parentInner j with _ | p
    · exact hroot j hp
    · obtain ⟨bp, _, hch⟩ := (parentEdge_eq_parentInner j).2 p hp
      exact hstep p j bp hch (ih _ (hjd ▸ innerDepth_lt_of_child_eq_inl p bp j hch) p rfl)

private lemma pair_linIndep_elim {a b : ℝ} {u v : EuclideanSpace ℝ (Fin n)}
    (hli : LinearIndependent ℝ ![u, v]) (h0 : a • u + b • v = 0) : a = 0 ∧ b = 0 :=
  have h := Fintype.linearIndependent_iff.1 hli ![a, b] (by rw [Fin.sum_univ_two]; simpa using h0)
  ⟨h 0, h 1⟩

private lemma exists_eqKTy_of_isProperlyForked
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) : ∃ y : TreeEdge t → ℝ, EqKTy leaves β y ∧
      (∀ r : InnerVertex t, parentInner r = none → y (r, false) = 1 ∧ y (r, true) = 1) := by
  have hcoords : ∀ i : InnerVertex t, parentInner i ≠ none → ∃ r : ℝ × ℝ,
      r.1 • uLeft leaves β i + r.2 • uRight leaves β i + uUp β i = 0 := fun i hi ↦ by
    obtain ⟨g, hg_sum, j, hgj⟩ := Fintype.not_linearIndependent_iff.1
      (lemma4 ((isProperlyForked_iff leaves β).1 hpf).1 hi)
    rw [Fin.sum_univ_three] at hg_sum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hg_sum
    have hg2 : g 2 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, add_zero] at hg_sum
      obtain ⟨_, _⟩ := pair_linIndep_elim (pairwise_not_collinear_of_isProperlyForked hpf hi).1
        hg_sum
      fin_cases j <;> exact hgj ‹_›
    refine ⟨(g 0 / g 2, g 1 / g 2), smul_right_injective (M := EuclideanSpace ℝ (Fin n)) hg2 ?_⟩
    dsimp only; simp only [smul_add, smul_smul, mul_div_cancel₀ _ hg2]; rw [hg_sum, smul_zero]
  have hdepth : ∀ d : ℕ, ∃ y : TreeEdge t → ℝ,
      (∀ r, parentInner r = none → y (r, false) = 1 ∧ y (r, true) = 1) ∧
      (∀ p i bp, innerDepth i ≤ d → child p bp = Sum.inl i →
        y (i, false) • uLeft leaves β i + y (i, true) • uRight leaves β i +
          y (p, bp) • uUp β i = 0) := by
    intro d; induction d with
    | zero => exact ⟨fun _ ↦ 1, fun _ _ ↦ ⟨rfl, rfl⟩, fun p i bp hi hch ↦
        absurd (innerDepth_lt_of_child_eq_inl p bp i hch) (by omega)⟩
    | succ d ih =>
      obtain ⟨y, hy_root, hy_step⟩ := ih; classical
      let ratio (i : InnerVertex t) : ℝ × ℝ :=
        if hi : parentInner i ≠ none then Classical.choose (hcoords i hi) else (1, 1)
      let y' : TreeEdge t → ℝ := fun e ↦ if innerDepth e.1 = d + 1 then
        match parentEdge (Sum.inl e.1) with
        | some (p, bp) => y (p, bp) * (if e.2 then (ratio e.1).2 else (ratio e.1).1)
        | none => 1 else y e
      refine ⟨y', fun r hr ↦ ?_, fun p i bp hi hch ↦ ?_⟩
      · have hd0 : innerDepth r ≠ d + 1 := by cases t with | nil => exact nomatch r | node u _ _ =>
          cases u; rw [innerVertex_eq_root_of_parentInner_none hr]; simp
        simpa [y', hd0] using hy_root r hr
      · have hlt := innerDepth_lt_of_child_eq_inl p bp i hch
        have hyp : y' (p, bp) = y (p, bp) := by simp [y', show innerDepth p ≠ d + 1 by omega]
        by_cases hid : innerDepth i = d + 1
        · have hpar : parentInner i ≠ none := by rw [parentInner_child_eq_inl hch]; simp
          have hpe : parentEdge (Sum.inl i) = some (p, bp) := by rw [← hch, parentEdge_child]
          set c := Classical.choose (hcoords i hpar)
          rw [show y' (i, false) = y (p, bp) * c.1 by simp [y', hid, hpe, ratio, hpar, c],
            show y' (i, true) = y (p, bp) * c.2 by simp [y', hid, hpe, ratio, hpar, c], hyp]
          calc _ = y (p, bp) • (c.1 • uLeft leaves β i + c.2 • uRight leaves β i + uUp β i) := by
                module
            _ = 0 := by rw [Classical.choose_spec (hcoords i hpar), smul_zero]
        · rw [show y' (i, false) = y (i, false) by simp [y', hid],
            show y' (i, true) = y (i, true) by simp [y', hid], hyp]
          exact hy_step p i bp (by omega) hch
  obtain ⟨y, hy_root, hy_step⟩ := hdepth (Finset.univ.sup innerDepth)
  refine ⟨y, (eqKTy_iff leaves β y).2 ⟨fun r hr ↦ ?_, fun p i bp hch ↦
    hy_step p i bp (Finset.le_sup (Finset.mem_univ i)) hch⟩, hy_root⟩
  obtain ⟨hL, hR⟩ := hy_root r hr; cases t with | nil => exact nomatch r | node u _ _ =>
    cases u; rw [innerVertex_eq_root_of_parentInner_none hr] at hL hR ⊢
    rw [hL, hR, one_smul, one_smul, lemma1 ((isProperlyForked_iff leaves β).1 hpf).1,
      neg_add_cancel]

/-- On a properly forked stationary point, any solution `y` to `EqKTy` normalized to `1` on the
root edges is nonzero on every tree edge. -/
theorem eqKTy_ne_zero_of_isProperlyForked
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) {y : TreeEdge t → ℝ} (hKTy : EqKTy leaves β y)
    (hroot : ∀ r : InnerVertex t, parentInner r = none → y (r, false) = 1 ∧ y (r, true) = 1)
    (e : TreeEdge t) : y e ≠ 0 := by
  have h : ∀ i, y (i, false) ≠ 0 ∧ y (i, true) ≠ 0 :=
    innerVertex_topDown_rec (fun r hr ↦ by obtain ⟨hL, hR⟩ := hroot r hr; simp [hL, hR])
      fun p i bp hch hp ↦ by
        have hyp : y (p, bp) ≠ 0 := by cases bp <;> [exact hp.1; exact hp.2]
        obtain ⟨_, hLU, hRU⟩ := pairwise_not_collinear_of_isProperlyForked hpf
          (by rw [parentInner_child_eq_inl hch]; simp)
        have hbal := (eqKTy_iff leaves β y).1 hKTy |>.2 p i bp hch
        refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
        · rw [h0, zero_smul, zero_add] at hbal; exact hyp (pair_linIndep_elim hRU hbal).2
        · rw [h0, zero_smul, add_zero] at hbal; exact hyp (pair_linIndep_elim hLU hbal).2
  rcases e with ⟨i, b⟩; cases b <;> [exact (h i).1; exact (h i).2]

/-- At any properly forked stationary point `β`, there exists a unique `y : TreeEdge t → ℝ`
satisfying `EqKTy leaves β y` and normalized to `1` on the root edges. -/
theorem exists_unique_eqKTy_of_isProperlyForked
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) : ∃! y : TreeEdge t → ℝ, EqKTy leaves β y ∧
      (∀ r : InnerVertex t, parentInner r = none → y (r, false) = 1 ∧ y (r, true) = 1) := by
  obtain ⟨y₀, hKTy₀, hroot₀⟩ := exists_eqKTy_of_isProperlyForked hpf
  refine ⟨y₀, ⟨hKTy₀, hroot₀⟩, fun y ⟨hKTy, hroot⟩ ↦ funext fun ⟨i, b⟩ ↦ ?_⟩
  have h : ∀ j, y (j, false) = y₀ (j, false) ∧ y (j, true) = y₀ (j, true) :=
    innerVertex_topDown_rec (fun r hr ↦ by
      obtain ⟨hL, hR⟩ := hroot r hr; obtain ⟨hL₀, hR₀⟩ := hroot₀ r hr
      exact ⟨hL.trans hL₀.symm, hR.trans hR₀.symm⟩) fun p j bp hch hp ↦ by
        have hyp : y (p, bp) = y₀ (p, bp) := by cases bp <;> [exact hp.1; exact hp.2]
        have hy1 := (eqKTy_iff leaves β y).1 hKTy |>.2 p j bp hch
        have hy0 := (eqKTy_iff leaves β y₀).1 hKTy₀ |>.2 p j bp hch
        rw [hyp] at hy1
        have hdiff : (y (j, false) - y₀ (j, false)) • uLeft leaves β j +
            (y (j, true) - y₀ (j, true)) • uRight leaves β j = 0 := by
          calc _ = (y (j, false) • uLeft leaves β j + y (j, true) • uRight leaves β j +
                    y₀ (p, bp) • uUp β j) - (y₀ (j, false) • uLeft leaves β j +
                    y₀ (j, true) • uRight leaves β j + y₀ (p, bp) • uUp β j) := by module
            _ = 0 := by rw [hy1, hy0, sub_self]
        obtain ⟨hL, hR⟩ := pair_linIndep_elim (pairwise_not_collinear_of_isProperlyForked hpf
          (by rw [parentInner_child_eq_inl hch]; simp)).1 hdiff
        exact ⟨sub_eq_zero.1 hL, sub_eq_zero.1 hR⟩
  cases b <;> [exact (h i).1; exact (h i).2]

private lemma sum_u_inner_eq {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e) (i : InnerVertex t) :
    ⟪uLeft leaves β i - uRight leaves β i, uLeft leaves β i + uRight leaves β i⟫ = 0 ∧
      ⟪uLeft leaves β i, uLeft leaves β i + uRight leaves β i⟫ =
        ⟪uRight leaves β i, uLeft leaves β i + uRight leaves β i⟫ ∧
      ⟪uRight leaves β i, uLeft leaves β i + uRight leaves β i⟫ =
        ‖uLeft leaves β i + uRight leaves β i‖ ^ 2 / 2 := by
  have h1 : ⟪uLeft leaves β i - uRight leaves β i,
      uLeft leaves β i + uRight leaves β i⟫ = 0 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_uLeft (hpos (i, false)), norm_uRight (hpos (i, true)),
      real_inner_comm (uRight leaves β i)]; ring
  have h2 : ⟪uLeft leaves β i, uLeft leaves β i + uRight leaves β i⟫ =
      ⟪uRight leaves β i, uLeft leaves β i + uRight leaves β i⟫ :=
    sub_eq_zero.1 (by rwa [← inner_sub_left])
  have h3 : ‖uLeft leaves β i + uRight leaves β i‖ ^ 2 =
      2 * ⟪uRight leaves β i, uLeft leaves β i + uRight leaves β i⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, h2]; ring
  exact ⟨h1, h2, by linarith⟩

private lemma fderiv_lambda0_tauH_eq {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hstat : IsStationaryPoint leaves β)
    {i c_r : InnerVertex (.node () l r)} {b_r : Bool}
    (hstep_r : rootPathStep .root i = some (b_r, c_r)) (w₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (lambda0 leaves) β (tauH leaves β i w₀) = ⟪uUp β c_r, tauH leaves β i w₀ c_r⟫ := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  have hroot := lemma1 hstat; have hdL := hpos (.root, false); have hdR := hpos (.root, true)
  obtain ⟨_, hdist_sum⟩ := root_mem_openSegment_children hstat
  have hlam_pos : 0 < lambda0 leaves β := by rw [lambda0_def, ← hdist_sum]; exact add_pos hdL hdR
  have hunit_pq : unitDir (fullPos leaves β (leftChild .root))
      (fullPos leaves β (rightChild .root)) = -uLeft leaves β .root := by
    have huL : β .root - fullPos leaves β (leftChild .root) =
        edgeLen leaves β (.root, false) • uLeft leaves β .root := by
      rw [uLeft_def, unitDir_def, smul_smul, ← dist_eq_norm, ← edgeLen_left,
        mul_inv_cancel₀ hdL.ne', one_smul]
    have huR : β .root - fullPos leaves β (rightChild .root) =
        edgeLen leaves β (.root, true) • (-uLeft leaves β .root) := by
      rw [← show uRight leaves β .root = -uLeft leaves β .root by rw [hroot, neg_neg],
        uRight_def, unitDir_def, smul_smul, ← dist_eq_norm, ← edgeLen_right,
        mul_inv_cancel₀ hdR.ne', one_smul]
    have hpq : fullPos leaves β (leftChild .root) - fullPos leaves β (rightChild .root) =
        (edgeLen leaves β (.root, false) + edgeLen leaves β (.root, true)) •
          (-uLeft leaves β .root) := by
      calc _ = (β .root - fullPos leaves β (rightChild .root)) -
                (β .root - fullPos leaves β (leftChild .root)) := by abel
        _ = _ := by rw [huL, huR]; module
    rw [unitDir_def, ← dist_eq_norm, ← hdist_sum, hpq, smul_smul,
      inv_mul_cancel₀ (add_pos hdL hdR).ne', one_smul]
  rw [(hasFDerivAt_lambda0 hlam_pos).fderiv]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, innerSL_apply_apply, dFullPos_apply,
    hunit_pq]
  have hch_r := child_eq_of_rootPathStep hstep_r
  have hoff : ∀ j, child .root (!b_r) = Sum.inl j → tauH leaves β i w₀ j = 0 := fun j hc ↦ by
    rw [tauH_def]
    refine rootPathTangent_of_not_anc leaves β w₀ _ (fun hji ↦ by
      subst hji; have hst' := (rootPathStep_eq_some_iff .root j (!b_r) j).2 ⟨hc, Or.inl rfl⟩
      rw [hstep_r] at hst'; cases b_r <;> simp at hst') ?_
    cases hst : rootPathStep j i with
    | none => rfl
    | some _ =>
      exfalso
      have hst' := (rootPathStep_eq_some_iff .root i (!b_r) j).2 ⟨hc, Or.inr (by rw [hst]; rfl)⟩
      rw [hstep_r] at hst'; cases b_r <;> simp at hst'
  cases b_r
  · rw [hch_r, uUp_eq_neg_uLeft_of_leftChild (leaves := leaves) (child_false .root ▸ hch_r)]
    cases hch_t : child .root true with
    | inr _ => simp [sub_sub_cancel] | inl j => simp [hoff j hch_t, sub_sub_cancel]
  · rw [hch_r, uUp_eq_neg_uRight_of_rightChild (leaves := leaves) (child_true .root ▸ hch_r),
      hroot, neg_neg]
    cases hch_f : child .root false with
    | inr _ => simp [inner_neg_right] | inl j => simp [hoff j hch_f, inner_neg_right]

private lemma tauH_orth_and_step {l r : BinaryTree Unit}
    {leaves : LeafVertex (.node () l r) → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace (.node () l r) n} (hreg : IsRegular leaves β)
    {i k c : InnerVertex (.node () l r)} {b : Bool} {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : ⟪uLeft leaves β i - uRight leaves β i, w₀⟫ = 0)
    (hstep : rootPathStep k i = some (b, c)) (hne : uPlus leaves β k b ≠ -uMinus leaves β k b) :
    ⟪uMinus leaves β k b, tauH leaves β i w₀ k⟫ = 0 ∧
      ⟪uPlus leaves β k b, tauH leaves β i w₀ k⟫ +
        ⟪uChildMinus leaves β i c + uUp β c, tauH leaves β i w₀ c⟫ = 0 := by
  have horth : ⟪uMinus leaves β k b, tauH leaves β i w₀ k⟫ = 0 := by
    have hvh := fderiv_vertexHeight_tauH_eq_zero hreg hw₀ hstep hne
    rw [tauH_def, show tauHDir leaves β i = hpDir leaves β i from funext (tauHDir_def leaves β i)]
      at hvh ⊢
    rwa [fderiv_vertexHeight_rootPathTangent ((isRegular_iff leaves β).1 hreg).2.1 hw₀
      (hpDir leaves β i) (fun k' _ _ _ ↦ inner_uMinus_sub_uPlus_hpDir_ne_zero hreg i k' ‹_›)
      hstep] at hvh
  have hadm : ⟪uMinus leaves β k b - uPlus leaves β k b, tauHDir leaves β i k⟫ ≠ 0 := by
    rw [tauHDir_def]; exact inner_uMinus_sub_uPlus_hpDir_ne_zero hreg i k hstep
  have hdot : ⟪uMinus leaves β k b - uPlus leaves β k b, tauH leaves β i w₀ k⟫ =
      ⟪uChildMinus leaves β i c + uUp β c, tauH leaves β i w₀ c⟫ := by
    rw [tauH_def, rootPathTangent_of_step leaves β w₀ (tauHDir leaves β i) hstep,
      real_inner_smul_right, div_mul_cancel₀ _ hadm]
  rw [inner_sub_left, horth, zero_sub] at hdot; exact ⟨horth, by linarith⟩

/-- At any properly forked stationary point `β`, a force-balance vector `y` normalized to `1` on
the root edges satisfies `EqY (fun i ↦ 1 - y (i, true)) y` via the telescopic `tauH` identity. -/
theorem eqY_of_eqKTy_of_isProperlyForked
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) {y : TreeEdge t → ℝ} (hKTy : EqKTy leaves β y)
    (hroot : ∀ r : InnerVertex t, parentInner r = none → y (r, false) = 1 ∧ y (r, true) = 1) :
    EqY (fun i ↦ 1 - y (i, true)) y := by
  refine eqY_of_root_and_child (fun r hr ↦ by obtain ⟨hL, hR⟩ := hroot r hr; linarith)
    fun p c b hch ↦ ?_
  cases t with | nil => exact nomatch p | node u l r =>
    cases u; obtain ⟨hstat, _⟩ := (isProperlyForked_iff leaves β).1 hpf
    obtain ⟨hreg, hzero⟩ := (isStationaryPoint_iff leaves β).1 hstat
    have hc_par : parentInner c ≠ none := by rw [parentInner_child_eq_inl hch]; simp
    set w₀ := uLeft leaves β c + uRight leaves β c
    obtain ⟨hw₀, hw_eq, hw_sq⟩ := sum_u_inner_eq ((isRegular_iff leaves β).1 hreg).2.1 c
    change ⟪uLeft leaves β c - uRight leaves β c, w₀⟫ = 0 at hw₀
    change ⟪uLeft leaves β c, w₀⟫ = ⟪uRight leaves β c, w₀⟫ at hw_eq
    change ⟪uRight leaves β c, w₀⟫ = ‖w₀‖ ^ 2 / 2 at hw_sq
    have hwR_ne : ⟪uRight leaves β c, w₀⟫ ≠ 0 := fun h0 ↦ lemma3 hpf hc_par
      (eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith))))
    have hinter : ∀ k b' c', k ≠ .root → rootPathStep k c = some (b', c') →
        uPlus leaves β k b' ≠ -uMinus leaves β k b' := fun k b' _ hkr _ ↦ by
      have hk3 := lemma3 hpf fun hn ↦ hkr (innerVertex_eq_root_of_parentInner_none hn)
      cases b'
      · simpa using hk3
      · intro h; simp only [uPlus_true, uMinus_true] at h
        have h' := congrArg Neg.neg h; rw [neg_neg] at h'; exact hk3 h'.symm
    obtain ⟨b_r, c_r, hstep_r⟩ : ∃ b_r c_r, rootPathStep .root c = some (b_r, c_r) := by
      have hrec : ∀ j : InnerVertex (.node () l r),
          (j = c ∨ (rootPathStep j c).isSome) → j ≠ .root →
          ∃ b_r c_r, rootPathStep .root c = some (b_r, c_r) :=
        innerVertex_topDown_rec
          (fun j hj _ hj_ne ↦ absurd (innerVertex_eq_root_of_parentInner_none hj) hj_ne)
          fun q j bq hchq ih hj_anc _ ↦ by
            have hst := (rootPathStep_eq_some_iff q c bq j).2 ⟨hchq, hj_anc⟩
            by_cases hqr : q = .root
            · subst hqr; exact ⟨bq, j, hst⟩
            · exact ih (Or.inr (by rw [hst]; rfl)) hqr
      exact hrec c (Or.inl rfl) fun hr ↦ hc_par (by subst hr; simp)
    have htot := fderiv_totalLen_tauH hreg (lemma1 hstat) hstep_r hinter hw₀
    rw [hzero (tauH leaves β c w₀) (tauH_mem_tangentSpace hreg hw₀),
      fderiv_lambda0_tauH_eq hstat hstep_r w₀] at htot
    have hbal_c : (y (c, false) + y (c, true)) * ⟪uRight leaves β c, w₀⟫ +
        y (p, b) * ⟪uUp β c, w₀⟫ = 0 := by
      have hdot := congrArg (fun v ↦ ⟪v, w₀⟫) ((eqKTy_iff leaves β y).1 hKTy |>.2 p c b hch)
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hdot
      rw [hw_eq] at hdot; linarith
    by_cases hcr : c_r = c
    · subst hcr
      obtain ⟨rfl, rfl⟩ := child_eq_iff.1 (hch.trans (child_eq_of_rootPathStep hstep_r).symm)
      obtain ⟨hL, hR⟩ := hroot .root (parentInner_root l r)
      have hyp1 : y (.root, b) = 1 := by cases b <;> [exact hL; exact hR]
      simp only [↓reduceIte, tauH_self] at htot
      exact mul_right_cancel₀ hwR_ne (by rw [hyp1] at hbal_c ⊢; linarith)
    · have htelescope : ∀ (d : ℕ) (k pk : InnerVertex (.node () l r)) (b_pk : Bool),
          innerDepth c - innerDepth k = d → k ≠ .root → child pk b_pk = Sum.inl k →
          (rootPathStep k c).isSome → y (pk, b_pk) * ⟪uUp β k, tauH leaves β c w₀ k⟫ =
            y (p, b) * ⟪uRight leaves β c + uUp β c, w₀⟫ := by
        intro d; induction d using Nat.strong_induction_on with | ind d ih =>
          intro k pk b_pk hkd hkr hch_k hsome
          rcases Option.isSome_iff_exists.1 hsome with ⟨⟨bk, ck⟩, hstk⟩
          obtain ⟨horth_k, hstep_k⟩ := tauH_orth_and_step hreg hw₀ hstk (hinter k bk ck hkr hstk)
          have hbal_k : y (pk, b_pk) * ⟪uUp β k, tauH leaves β c w₀ k⟫ =
              -(y (k, bk) * ⟪uPlus leaves β k bk, tauH leaves β c w₀ k⟫) := by
            have hdot := congrArg (fun v ↦ ⟪v, tauH leaves β c w₀ k⟫)
              ((eqKTy_iff leaves β y).1 hKTy |>.2 pk k b_pk hch_k)
            simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hdot
            cases bk
            · simp only [uPlus_false, uMinus_false] at horth_k ⊢
              rw [horth_k, mul_zero, add_zero] at hdot; linarith
            · simp only [uPlus_true, uMinus_true] at horth_k ⊢
              rw [horth_k, mul_zero, zero_add] at hdot; linarith
          by_cases hckc : ck = c
          · subst hckc
            obtain ⟨hkp, hbb⟩ := child_eq_iff.1 ((child_eq_of_rootPathStep hstk).trans hch.symm)
            subst hkp hbb; simp only [uChildMinus_self, tauH_self] at hstep_k
            rw [inner_add_left, hw_eq] at hstep_k
            rw [hbal_k, ← mul_neg, show -⟪uPlus leaves β k bk, tauH leaves β ck w₀ k⟫ =
              ⟪uRight leaves β ck + uUp β ck, w₀⟫ by rw [inner_add_left]; linarith]
          · have hck_some : (rootPathStep ck c).isSome :=
              ((rootPathStep_eq_some_iff k c bk ck).1 hstk).2.resolve_left hckc
            rcases Option.isSome_iff_exists.1 hck_some with ⟨⟨bck, cck⟩, hst_ck⟩
            have hlt_kck := innerDepth_child_of_rootPathStep hstk
            have hlt_ckc := innerDepth_lt_of_rootPathStep hst_ck
            have hck_ne_r : ck ≠ .root := fun hr ↦ by subst hr; simp at hlt_kck
            have hih := ih (innerDepth c - innerDepth ck) (by omega) ck k bk rfl hck_ne_r
              (child_eq_of_rootPathStep hstk) hck_some
            have horth_ck := (tauH_orth_and_step hreg hw₀ hst_ck
              (hinter ck bck cck hck_ne_r hst_ck)).1
            rw [uChildMinus_of_step leaves β hst_ck, inner_add_left, horth_ck, zero_add]
              at hstep_k
            rw [hbal_k, ← mul_neg, show -⟪uPlus leaves β k bk, tauH leaves β c w₀ k⟫ =
              ⟪uUp β ck, tauH leaves β c w₀ ck⟫ by linarith, hih]
      have hcr_some : (rootPathStep c_r c).isSome :=
        ((rootPathStep_eq_some_iff .root c b_r c_r).1 hstep_r).2.resolve_left hcr
      have hcr_ne_r : c_r ≠ .root := fun hr ↦ by
        have hlt := innerDepth_child_of_rootPathStep hstep_r; subst hr; simp at hlt
      have htele := htelescope (innerDepth c - innerDepth c_r) c_r .root b_r rfl hcr_ne_r
        (child_eq_of_rootPathStep hstep_r) hcr_some
      obtain ⟨hL, hR⟩ := hroot .root (parentInner_root l r)
      have hyp1 : y (.root, b_r) = 1 := by cases b_r <;> [exact hL; exact hR]
      rw [hyp1, one_mul, inner_add_left, mul_add] at htele; simp only [hcr, ↓reduceIte] at htot
      refine mul_right_cancel₀ hwR_ne ?_; rw [add_mul]; linarith

/-- Angle-cosine identity `cos ϱ = (y_{i_U} / (1 + y_{i_U})) cos ϑ` at a non-root vertex `i` of a
properly forked stationary point when `0 < y (p, b)`. -/
theorem properlyForked_cos_angle_eq
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) {y : TreeEdge t → ℝ} {x : InnerVertex t → ℝ}
    (hKTy : EqKTy leaves β y) (hY : EqY x y)
    {p i : InnerVertex t} {b : Bool} (hch : child p b = Sum.inl i) (hy_pos : 0 < y (p, b)) :
    let w := uLeft leaves β i + uRight leaves β i
    let ϱ := InnerProductGeometry.angle w (uRight leaves β i)
    let ϑ := InnerProductGeometry.angle w (-uUp β i)
    Real.cos ϱ = (y (p, b) / (1 + y (p, b))) * Real.cos ϑ := by
  dsimp only
  have hpos := ((isRegular_iff leaves β).1
    ((isStationaryPoint_iff leaves β).1 ((isProperlyForked_iff leaves β).1 hpf).1).1).2.1
  set w := uLeft leaves β i + uRight leaves β i
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦ lemma3 hpf
    (by rw [parentInner_child_eq_inl hch]; simp) (eq_neg_of_add_eq_zero_left h0)
  have hnormU : ‖-uUp β i‖ = 1 := by rw [norm_neg]; exact norm_uUp hch (hpos (p, b))
  have hw_eq : ⟪w, uLeft leaves β i⟫ = ⟪w, uRight leaves β i⟫ := by
    dsimp only [w]; rw [real_inner_comm]; conv_rhs => rw [real_inner_comm]
    exact (sum_u_inner_eq hpos i).2.1
  have hdot : (1 + y (p, b)) * ⟪w, uRight leaves β i⟫ = y (p, b) * ⟪w, -uUp β i⟫ := by
    have h0 := congrArg (fun v ↦ ⟪w, v⟫) ((eqKTy_iff leaves β y).1 hKTy |>.2 p i b hch)
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hw_eq] at h0
    rw [← add_mul, (eqY_iff x y).1 hY |>.2.2 p i b hch] at h0; rw [inner_neg_right]; linarith
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
    norm_uRight (hpos (i, true)), hnormU, mul_one]
  field_simp [hwn, show 1 + y (p, b) ≠ 0 by linarith]; dsimp only [w] at hdot; linarith

/-- Strict angle comparison `0 < cos ϱ < cos ϑ` and `ϑ < ϱ` at a non-root vertex `i` of a
properly forked stationary point when `0 < y (p, b)`. -/
theorem properlyForked_angle_lt
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpf : IsProperlyForked leaves β) {y : TreeEdge t → ℝ} {x : InnerVertex t → ℝ}
    (hKTy : EqKTy leaves β y) (hY : EqY x y)
    {p i : InnerVertex t} {b : Bool} (hch : child p b = Sum.inl i) (hy_pos : 0 < y (p, b)) :
    let w := uLeft leaves β i + uRight leaves β i
    let ϱ := InnerProductGeometry.angle w (uRight leaves β i)
    let ϑ := InnerProductGeometry.angle w (-uUp β i)
    0 < Real.cos ϱ ∧ 0 < Real.cos ϑ ∧ Real.cos ϱ < Real.cos ϑ ∧ ϑ < ϱ := by
  dsimp only
  have hpos := ((isRegular_iff leaves β).1
    ((isStationaryPoint_iff leaves β).1 ((isProperlyForked_iff leaves β).1 hpf).1).1).2.1
  set w := uLeft leaves β i + uRight leaves β i
  let ϱ := InnerProductGeometry.angle w (uRight leaves β i)
  let ϑ := InnerProductGeometry.angle w (-uUp β i)
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.2 fun h0 ↦ lemma3 hpf
    (by rw [parentInner_child_eq_inl hch]; simp) (eq_neg_of_add_eq_zero_left h0)
  have hcosϱ_pos : 0 < Real.cos ϱ := by
    dsimp [ϱ]; rw [InnerProductGeometry.cos_angle, norm_uRight (hpos (i, true)), mul_one,
      real_inner_comm, show ⟪uRight leaves β i, w⟫ = ‖w‖ ^ 2 / 2 from (sum_u_inner_eq hpos i).2.2]
    positivity
  have hcos_eq := properlyForked_cos_angle_eq hpf hKTy hY hch hy_pos
  have hfrac_pos : 0 < y (p, b) / (1 + y (p, b)) := by positivity
  have hfrac_lt : y (p, b) / (1 + y (p, b)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hcosϑ_pos : 0 < Real.cos ϑ := by
    by_contra hle
    have : Real.cos ϱ ≤ 0 := by
      rw [hcos_eq]; exact mul_nonpos_of_nonneg_of_nonpos hfrac_pos.le (not_lt.1 hle)
    linarith
  have hcos_lt : Real.cos ϱ < Real.cos ϑ := by
    rw [hcos_eq]; exact mul_lt_of_lt_one_left hcosϑ_pos hfrac_lt
  exact ⟨hcosϱ_pos, hcosϑ_pos, hcos_lt, (Real.strictAntiOn_cos.lt_iff_gt
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩).1 hcos_lt⟩

private lemma pos_of_eqKTy_of_eqY_of_isStationaryPoint
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {x : InnerVertex t → ℝ} {y : TreeEdge t → ℝ}
    (hKTy : EqKTy leaves β y) (hY : EqY x y) (e : TreeEdge t) : 0 < y e := by
  obtain ⟨_, hpos, hdir⟩ := (isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1
  have h : ∀ i : InnerVertex t, 0 < y (i, false) ∧ 0 < y (i, true) :=
    innerVertex_topDown_rec (fun r hr ↦ by
      cases t with | nil => exact nomatch r | node u l r₀ =>
        cases u; rw [innerVertex_eq_root_of_parentInner_none hr]
        have hbal := (eqKTy_iff leaves β y).1 hKTy |>.1 .root (parentInner_root l r₀)
        have hsum := (eqY_iff x y).1 hY |>.1 .root (parentInner_root l r₀)
        rw [lemma1 hstat, smul_neg, ← neg_smul, ← add_smul] at hbal
        have hne_uR : uRight leaves β .root ≠ 0 :=
          norm_ne_zero_iff.1 (by rw [norm_uRight (hpos (.root, true))]; exact one_ne_zero)
        have := (smul_eq_zero.1 hbal).resolve_right hne_uR
        rw [show y (.root, false) = 1 by linarith, show y (.root, true) = 1 by linarith]
        exact ⟨one_pos, one_pos⟩) fun p i bp hch hp ↦ by
      have hyU : 0 < y (p, bp) := by cases bp <;> [exact hp.1; exact hp.2]
      have hbal := (eqKTy_iff leaves β y).1 hKTy |>.2 p i bp hch
      have hsum := (eqY_iff x y).1 hY |>.2.2 p i bp hch
      have hL := norm_uLeft (hpos (i, false)); have hR := norm_uRight (hpos (i, true))
      have hsq := congrArg (fun v ↦ ‖v‖ ^ 2) (show y (i, false) • uLeft leaves β i +
          y (i, true) • uRight leaves β i = (-y (p, bp)) • uUp β i by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hbal)
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul, hL, hR, norm_uUp hch (hpos (p, bp)),
        mul_one, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, neg_sq] at hsq
      have hnd : ‖uLeft leaves β i - uRight leaves β i‖ ^ 2 =
          2 * (1 - ⟪uLeft leaves β i, uRight leaves β i⟫) := by rw [norm_sub_sq_real, hL, hR]; ring
      have hdp : 0 < 1 - ⟪uLeft leaves β i, uRight leaves β i⟫ := by
        have := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (hdir i))) 2; linarith
      have hprod : 0 < y (i, false) * y (i, true) := by nlinarith [hsum]
      rcases le_or_gt (y (i, false)) 0 with hyL | hyL <;>
          rcases le_or_gt (y (i, true)) 0 with hyR | hyR
      · linarith
      · exact absurd (mul_nonpos_of_nonpos_of_nonneg hyL hyR.le) (not_le.2 hprod)
      · exact absurd (mul_nonpos_of_nonneg_of_nonpos hyL.le hyR) (not_le.2 hprod)
      · exact ⟨hyL, hyR⟩
  rcases e with ⟨i, b⟩; cases b <;> [exact (h i).1; exact (h i).2]

/-- **Global optimality of properly forked stationary points**: every properly forked stationary
point `β` globally minimizes both `convexRelaxationNLP leaves` (at `(β, edgeLen leaves β)`) and
`totalLen leaves` on `feasibleSet leaves`. -/
theorem propOptimalConvex {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpf : IsProperlyForked leaves β) :
    IsMinOn (convexRelaxationNLP leaves).obj (convexRelaxationNLP leaves).feasibleSet
      (β, edgeLen leaves β) ∧ IsLengthMinimizer leaves β := by
  have hstat := ((isProperlyForked_iff leaves β).1 hpf).1
  obtain ⟨hfeas, hpos, _⟩ := (isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1
  obtain ⟨y, ⟨hKTy, hroot⟩, _⟩ := exists_unique_eqKTy_of_isProperlyForked hpf
  have hY := eqY_of_eqKTy_of_isProperlyForked hpf hKTy hroot
  have hy_pos := pos_of_eqKTy_of_eqY_of_isStationaryPoint hstat hKTy hY
  have hkkt := isPaperKKT_edgeLen_of_eqKTy_of_eqY hfeas hpos hKTy hY fun e ↦ (hy_pos e).le
  exact ⟨isMinOn_convexRelaxation_of_isPaperKKT hpos hkkt,
    isLengthMinimizer_of_isPaperKKT_pos hpos hkkt hy_pos⟩

end ProperlyForkedOptimality

section GeneralStationaryOptimality

variable {t : BinaryTree Unit} {n : ℕ}

private lemma sum_y_edgeGrad_single_eq {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (y : TreeEdge t → ℝ) (i : InnerVertex t) (v : EuclideanSpace ℝ (Fin n)) :
    (∑ e : TreeEdge t, y e * edgeGrad leaves β e (Function.update (0 : ConfigSpace t n) i v)) =
      ⟪betaGradVec leaves β y i, v⟫ := by
  let S : EuclideanSpace ℝ (Fin n) →L[ℝ] ConfigSpace t n := ContinuousLinearMap.pi fun j ↦
    if j = i then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) else 0
  have hS : ∀ w, S w = Function.update (0 : ConfigSpace t n) i w := fun w ↦ by
    funext j; by_cases hj : j = i
    · subst hj; simp [S]
    · simp [S, hj]
  have hf1 : HasFDerivAt (fun w ↦ paperLagrangian leaves (Function.update β i w) 0 0 y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (betaGradVec leaves β y i)) (β i) :=
    hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_paperLagrangian_beta_i (z := 0) 0 y hpos i)
  have hup : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ Function.update β i w) S (β i) := by
    rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ Function.update β i w) =
        fun w ↦ Function.update β i (0 : EuclideanSpace ℝ (Fin n)) + S w by
      funext w j; by_cases hj : j = i
      · subst hj; simp [S]
      · simp [S, hj]]
    simpa using S.hasFDerivAt.const_add (Function.update β i (0 : EuclideanSpace ℝ (Fin n)))
  have hf2 : HasFDerivAt (fun w ↦ paperLagrangian leaves (Function.update β i w) 0 0 y)
      (∑ e : TreeEdge t, y e • ((edgeGrad leaves β e).comp S)) (β i) := by
    rw [show (fun w ↦ paperLagrangian leaves (Function.update β i w) 0 0 y) =
      ∑ e : TreeEdge t, fun w ↦ y e * edgeLen leaves (Function.update β i w) e by
      funext w; simp [paperLagrangian_def, phiCon_def, fRelax_def]]
    exact HasFDerivAt.sum fun e _ ↦ ((show HasFDerivAt (fun β' ↦ edgeLen leaves β' e)
      (edgeGrad leaves β e) (Function.update β i (β i)) by
        simpa [Function.update_eq_self] using hasFDerivAt_edgeLen (hpos e)).comp (β i)
      hup).const_smul (y e)
  have huniq := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L v) (hf1.unique hf2)
  simpa [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, hS, InnerProductSpace.toDual_apply_apply] using huniq.symm

private lemma sum_y_edgeGrad_eq_total_add_constraint
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hpos : ∀ e : TreeEdge t, 0 < edgeLen leaves β e)
    (x : InnerVertex t → ℝ) (y : TreeEdge t → ℝ) (hKT12 : EqKT12 x y) (τ : ConfigSpace t n) :
    ∑ e : TreeEdge t, y e * edgeGrad leaves β e τ =
      fderiv ℝ (totalLen leaves) β τ +
        ∑ i : InnerVertex t, x i * fderiv ℝ (constraintMap leaves) β τ i := by
  have hswap : (∑ i : InnerVertex t, x i * ∑ e : TreeEdge t, phiCoef i e * edgeGrad leaves β e τ) =
      ∑ e : TreeEdge t, (∑ i : InnerVertex t, x i * phiCoef i e) * edgeGrad leaves β e τ := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  rw [(hasFDerivAt_totalLen hpos).fderiv]; simp only [FunLike.coe_sum, Finset.sum_apply]
  simp_rw [fderiv_constraintMap_apply hpos, fderiv_constraintComponent_apply hpos]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [(eqKT12_iff x y).1 hKT12 e]; ring

/-- Existence and uniqueness of KKT multipliers `(x, y)` for `(β, edgeLen leaves β)` at any
stationary point `β` (including non-properly-forked stationary points). -/
theorem exists_unique_isPaperKKT_of_isStationaryPoint
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) : ∃! xy : (InnerVertex t → ℝ) × (TreeEdge t → ℝ),
      IsPaperKKT leaves β (edgeLen leaves β) xy.1 xy.2 := by
  obtain ⟨hreg, hzero⟩ := (isStationaryPoint_iff leaves β).1 hstat
  obtain ⟨hfeas, hpos, _⟩ := (isRegular_iff leaves β).1 hreg
  let DF := (fderiv ℝ (constraintMap leaves) β).toLinearMap
  have hsurj : Function.Surjective DF := surjective_fderiv_constraintMap_of_isRegular hreg
  obtain ⟨R, hR⟩ := DF.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  let x₀ : InnerVertex t → ℝ := fun i ↦ -(fderiv ℝ (totalLen leaves) β (R (Pi.single i (1 : ℝ))))
  let y₀ : TreeEdge t → ℝ := fun e ↦ 1 + ∑ i : InnerVertex t, x₀ i * phiCoef i e
  have hker : ∀ τ : ConfigSpace t n, fderiv ℝ (totalLen leaves) β τ +
      ∑ i : InnerVertex t, x₀ i * fderiv ℝ (constraintMap leaves) β τ i = 0 := fun τ ↦ by
    have hmem : τ - R (DF τ) ∈ tangentSpace leaves β := by
      rw [mem_tangentSpace_iff]; change DF (τ - R (DF τ)) = 0
      rw [map_sub, ← LinearMap.comp_apply DF R, hR, LinearMap.id_apply, sub_self]
    have hd_eq : fderiv ℝ (totalLen leaves) β τ = fderiv ℝ (totalLen leaves) β (R (DF τ)) :=
      sub_eq_zero.1 (by rw [← map_sub]; exact hzero _ hmem)
    have hdecomp : DF τ = ∑ i : InnerVertex t, (DF τ i) • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have hsum_R : fderiv ℝ (totalLen leaves) β (R (DF τ)) =
        ∑ i : InnerVertex t, DF τ i * fderiv ℝ (totalLen leaves) β (R (Pi.single i (1 : ℝ))) := by
      conv_lhs => rw [hdecomp]; simp only [map_sum, map_smul, smul_eq_mul]
    rw [hd_eq, hsum_R]; simp only [x₀, neg_mul, Finset.sum_neg_distrib]
    change _ + -∑ i, fderiv ℝ (totalLen leaves) β (R (Pi.single i 1)) * DF τ i = 0
    simp_rw [mul_comm (DF τ _)]; ring
  have hKT12₀ : EqKT12 x₀ y₀ := (eqKT12_iff x₀ y₀).2 fun _ ↦ rfl
  have hKTy₀ : EqKTy leaves β y₀ := by
    rw [← forall_gradient_paperLagrangian_eq_zero_iff_eqKTy (z := edgeLen leaves β) x₀ y₀ hpos]
    intro i; rw [gradient_paperLagrangian_beta_i x₀ y₀ hpos i]
    apply ext_inner_right ℝ; intro v
    rw [inner_zero_left, ← sum_y_edgeGrad_single_eq hpos y₀ i v,
      sum_y_edgeGrad_eq_total_add_constraint hpos x₀ y₀ hKT12₀]
    exact hker _
  have hY₀ : EqY x₀ y₀ := (eqKT12_iff_eqY x₀ y₀).1 hKT12₀
  refine ⟨(x₀, y₀), isPaperKKT_edgeLen_of_eqKTy_of_eqY hfeas hpos hKTy₀ hY₀
    (fun e ↦ (pos_of_eqKTy_of_eqY_of_isStationaryPoint hstat hKTy₀ hY₀ e).le), fun ⟨x, y⟩ hkkt ↦ ?_⟩
  obtain ⟨hKTy, hY, _⟩ := (isPaperKKT_iff_reduced x y hpos).1 hkkt
  have hKT12 : EqKT12 x y := (eqKT12_iff_eqY x y).2 hY
  have hgrad : ∀ i : InnerVertex t, betaGradVec leaves β y i = 0 := fun i ↦ by
    rw [← gradient_paperLagrangian_beta_i (z := edgeLen leaves β) x y hpos i]
    exact (forall_gradient_paperLagrangian_eq_zero_iff_eqKTy x y hpos).2 hKTy i
  have hsum_y' : ∀ τ : ConfigSpace t n, ∑ e : TreeEdge t, y e * edgeGrad leaves β e τ = 0 := by
    intro τ
    have hτ : τ = ∑ i : InnerVertex t, Function.update (0 : ConfigSpace t n) i (τ i) := by
      ext j; simp [Function.update_apply]
    conv_lhs => rw [hτ]
    have hswap : (∑ e : TreeEdge t, y e * edgeGrad leaves β e
          (∑ i : InnerVertex t, Function.update (0 : ConfigSpace t n) i (τ i))) =
        ∑ i : InnerVertex t, ∑ e : TreeEdge t,
          y e * edgeGrad leaves β e (Function.update (0 : ConfigSpace t n) i (τ i)) := by
      simp_rw [map_sum, Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [sum_y_edgeGrad_single_eq hpos y i (τ i), hgrad i, inner_zero_left]
  have hx_eq : x = x₀ := by
    funext k; obtain ⟨τ, hτ⟩ := hsurj (Pi.single k (1 : ℝ))
    have h1 := (sum_y_edgeGrad_eq_total_add_constraint hpos x y hKT12 τ).symm.trans (hsum_y' τ)
    have h2 := hker τ
    change fderiv ℝ (totalLen leaves) β τ + ∑ i, x i * DF τ i = 0 at h1
    change fderiv ℝ (totalLen leaves) β τ + ∑ i, x₀ i * DF τ i = 0 at h2
    have hdiff : ∑ i : InnerVertex t, (x i - x₀ i) * DF τ i = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
    rw [hτ] at hdiff; simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdiff
    exact sub_eq_zero.1 hdiff
  exact Prod.ext hx_eq (funext fun e ↦ by dsimp; rw [(eqKT12_iff x y).1 hKT12 e, hx_eq])

/-- Canonical KKT dual multiplier `x` at a stationary point `β` (defaults to `0` otherwise). -/
noncomputable def stationaryX (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) : InnerVertex t → ℝ := by
  classical
  exact if h : IsStationaryPoint leaves β then
    (Classical.choose (exists_unique_isPaperKKT_of_isStationaryPoint h).exists).1 else 0

/-- Canonical KKT edge multiplier `y` at a stationary point `β` (defaults to `0` otherwise). -/
noncomputable def stationaryY (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
    (β : ConfigSpace t n) : TreeEdge t → ℝ := by
  classical
  exact if h : IsStationaryPoint leaves β then
    (Classical.choose (exists_unique_isPaperKKT_of_isStationaryPoint h).exists).2 else 0

/-- Outside stationary points, `stationaryX leaves β` vanishes identically. -/
theorem stationaryX_eq_zero_of_not_isStationaryPoint
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (h : ¬ IsStationaryPoint leaves β) : stationaryX leaves β = 0 := by
  unfold stationaryX; split_ifs; rfl

/-- Outside stationary points, `stationaryY leaves β` vanishes identically. -/
theorem stationaryY_eq_zero_of_not_isStationaryPoint
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (h : ¬ IsStationaryPoint leaves β) : stationaryY leaves β = 0 := by
  unfold stationaryY; split_ifs; rfl

/-- At any stationary point `β`, `(stationaryX leaves β, stationaryY leaves β)` satisfies
`IsPaperKKT leaves β (edgeLen leaves β)`. -/
theorem stationaryXY_isPaperKKT {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsStationaryPoint leaves β) :
    IsPaperKKT leaves β (edgeLen leaves β) (stationaryX leaves β) (stationaryY leaves β) := by
  unfold stationaryX stationaryY; split_ifs
  exact Classical.choose_spec (exists_unique_isPaperKKT_of_isStationaryPoint hstat).exists

/-- Uniqueness of `(stationaryX leaves β, stationaryY leaves β)` among KKT multiplier pairs at
a stationary point `β`. -/
theorem stationaryXY_unique {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsStationaryPoint leaves β)
    {x : InnerVertex t → ℝ} {y : TreeEdge t → ℝ}
    (hkkt : IsPaperKKT leaves β (edgeLen leaves β) x y) :
    x = stationaryX leaves β ∧ y = stationaryY leaves β :=
  Prod.ext_iff.1 ((exists_unique_isPaperKKT_of_isStationaryPoint hstat).unique
    (y₁ := (x, y)) (y₂ := (stationaryX leaves β, stationaryY leaves β))
    hkkt (stationaryXY_isPaperKKT hstat))

/-- Every edge multiplier `stationaryY leaves β e` is strictly positive at any stationary point
`β`. -/
theorem stationaryY_pos {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)}
    {β : ConfigSpace t n} (hstat : IsStationaryPoint leaves β) :
    ∀ e : TreeEdge t, 0 < stationaryY leaves β e := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  obtain ⟨hKTy, hY, _⟩ := (isPaperKKT_iff_reduced _ _ hpos).1 (stationaryXY_isPaperKKT hstat)
  exact pos_of_eqKTy_of_eqY_of_isStationaryPoint hstat hKTy hY

/-- **Global optimality of any stationary point**: without requiring `IsProperlyForked`, every
stationary point `β` globally minimizes both `convexRelaxationNLP leaves` and `totalLen leaves` on
`feasibleSet leaves`. -/
theorem isLengthMinimizer_of_isStationaryPoint
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) :
    IsMinOn (convexRelaxationNLP leaves).obj (convexRelaxationNLP leaves).feasibleSet
      (β, edgeLen leaves β) ∧ IsLengthMinimizer leaves β := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  have hkkt := stationaryXY_isPaperKKT hstat
  exact ⟨isMinOn_convexRelaxation_of_isPaperKKT hpos hkkt,
    isLengthMinimizer_of_isPaperKKT_pos hpos hkkt (stationaryY_pos hstat)⟩

private lemma opp_of_pos_unit_comb {a b : ℝ} {u v : EuclideanSpace ℝ (Fin n)}
    (ha : 0 < a) (hb : 0 < b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : a • u + b • v = 0) :
    u = -v := by
  have h' : a • u = (-b) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
  have hn := congrArg norm h'
  simp only [norm_smul, hu, hv, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ha,
    abs_of_pos hb] at hn
  rw [hn, neg_smul, ← smul_neg] at h'; exact smul_right_injective _ hb.ne' h'

/-- At any non-root inner vertex `i` of a stationary point `β`, `uLeft leaves β i = uUp β i` or
`uRight leaves β i = uUp β i` holds if and only if `uLeft leaves β i = -uRight leaves β i`. -/
theorem degenerate_vertex_iff_of_isStationaryPoint
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) {i : InnerVertex t} (hi : parentInner i ≠ none) :
    (uLeft leaves β i = uUp β i ∨ uRight leaves β i = uUp β i) ↔
      uLeft leaves β i = -uRight leaves β i := by
  have hpos := ((isRegular_iff leaves β).1 ((isStationaryPoint_iff leaves β).1 hstat).1).2.1
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨b, _, hch⟩ := (parentEdge_eq_parentInner i).2 p hp
  obtain ⟨hKTy, _⟩ := (isPaperKKT_iff_reduced _ _ hpos).1 (stationaryXY_isPaperKKT hstat)
  have hbal := (eqKTy_iff leaves β (stationaryY leaves β)).1 hKTy |>.2 p i b hch
  set yL := stationaryY leaves β (i, false); set yR := stationaryY leaves β (i, true)
  set yU := stationaryY leaves β (p, b)
  have hyL : 0 < yL := stationaryY_pos hstat (i, false)
  have hyR : 0 < yR := stationaryY_pos hstat (i, true)
  have hyU : 0 < yU := stationaryY_pos hstat (p, b)
  have hnormL := norm_uLeft (hpos (i, false)); have hnormR := norm_uRight (hpos (i, true))
  constructor
  · rintro (hLU | hRU)
    · refine opp_of_pos_unit_comb (add_pos hyL hyU) hyR hnormL hnormR ?_
      calc _ = yL • uLeft leaves β i + yR • uRight leaves β i + yU • uUp β i := by rw [hLU]; module
        _ = 0 := hbal
    · refine opp_of_pos_unit_comb hyL (add_pos hyR hyU) hnormL hnormR ?_
      calc _ = yL • uLeft leaves β i + yR • uRight leaves β i + yU • uUp β i := by rw [hRU]; module
        _ = 0 := hbal
  · intro hopp
    have hcomb : yU • uUp β i = (yR - yL) • uLeft leaves β i := by
      rw [show uRight leaves β i = -uLeft leaves β i by rw [hopp, neg_neg], smul_neg] at hbal
      calc _ = -(yL • uLeft leaves β i + -(yR • uLeft leaves β i)) :=
            eq_neg_of_add_eq_zero_right hbal
        _ = (yR - yL) • uLeft leaves β i := by module
    have hnorm := congrArg norm hcomb
    simp only [norm_smul, norm_uUp hch (hpos (p, b)), hnormL, mul_one, Real.norm_eq_abs,
      abs_of_pos hyU] at hnorm
    rcases abs_eq hyU.le |>.1 hnorm.symm with hdiff | hdiff
    · left; rw [hdiff] at hcomb
      exact (smul_right_injective (EuclideanSpace ℝ (Fin n)) hyU.ne' hcomb).symm
    · right; rw [hdiff, neg_smul, ← smul_neg,
        show -uLeft leaves β i = uRight leaves β i by rw [hopp, neg_neg]] at hcomb
      exact (smul_right_injective (EuclideanSpace ℝ (Fin n)) hyU.ne' hcomb).symm

end GeneralStationaryOptimality

section StationaryUniqueness

variable {t : BinaryTree Unit} {n : ℕ}

/-- Whenever two inner configurations `A ≠ B` disagree, there exists a tree edge `e` whose child
position coincides (`fullPos leaves A (child e.1 e.2) = fullPos leaves B (child e.1 e.2)`) while
the parent vertex positions differ (`A e.1 ≠ B e.1`). -/
theorem exists_child_eq_parent_ne_of_ne :
    ∀ {t : BinaryTree Unit} (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n))
      {A B : ConfigSpace t n}, A ≠ B → ∃ e : TreeEdge t,
        fullPos leaves A (child e.1 e.2) = fullPos leaves B (child e.1 e.2) ∧ A e.1 ≠ B e.1
  | .nil, _, A, B, hne => absurd (funext fun i ↦ nomatch i) hne
  | .node u l r, leaves, A, B, hne => by
    cases u
    let leavesL : LeafVertex l → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.left x)
    let leavesR : LeafVertex r → EuclideanSpace ℝ (Fin n) := fun x ↦ leaves (.right x)
    let AL : ConfigSpace l n := fun x ↦ A (.left x)
    let BL : ConfigSpace l n := fun x ↦ B (.left x)
    let AR : ConfigSpace r n := fun x ↦ A (.right x)
    let BR : ConfigSpace r n := fun x ↦ B (.right x)
    by_cases hL : AL = BL
    · by_cases hR : AR = BR
      · have hroot : A .root ≠ B .root := fun hr ↦ hne (funext fun i ↦ by
          cases i with
          | root => exact hr
          | left x => exact congrFun hL x
          | right x => exact congrFun hR x)
        refine ⟨(.root, false), ?_, hroot⟩
        rw [child_false, leftChild_root, ← fullPos_left_map, ← fullPos_left_map]
        exact congrArg (fun β' ↦ fullPos leavesL β' (rootVertex l)) hL
      · obtain ⟨eR, heR, hpR⟩ := exists_child_eq_parent_ne_of_ne leavesR hR
        refine ⟨(.right eR.1, eR.2), ?_, hpR⟩
        rw [child_right, ← fullPos_right_map, ← fullPos_right_map]; exact heR
    · obtain ⟨eL, heL, hpL⟩ := exists_child_eq_parent_ne_of_ne leavesL hL
      refine ⟨(.left eL.1, eL.2), ?_, hpL⟩
      rw [child_left, ← fullPos_left_map, ← fullPos_left_map]; exact heL

/-- If `β` is a stationary point and `β'` is any regular configuration with
`totalLen leaves β' ≤ totalLen leaves β`, then `β' = β`. -/
theorem eq_of_isStationaryPoint_of_isRegular_isLengthMinimizer
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β β' : ConfigSpace t n}
    (hstat : IsStationaryPoint leaves β) (hreg' : IsRegular leaves β')
    (hle : totalLen leaves β' ≤ totalLen leaves β) : β' = β :=
  eq_of_isPaperKKT_pos_of_isRegular ((isStationaryPoint_iff leaves β).1 hstat).1
    (stationaryXY_isPaperKKT hstat) (stationaryY_pos hstat) hreg' hle

/-- Uniqueness of stationary points: any two stationary points of `totalLen leaves` on
`feasibleSet leaves` coincide (`β₁ = β₂`). -/
theorem stationaryPoint_unique
    {leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)} {β₁ β₂ : ConfigSpace t n}
    (h₁ : IsStationaryPoint leaves β₁) (h₂ : IsStationaryPoint leaves β₂) : β₁ = β₂ := by
  have hmin₂ := (isLengthMinimizer_of_isStationaryPoint h₂).2
  have hreg₂ := ((isStationaryPoint_iff leaves β₂).1 h₂).1
  have hfeas₁ := ((isRegular_iff leaves β₁).1 ((isStationaryPoint_iff leaves β₁).1 h₁).1).1
  exact (eq_of_isStationaryPoint_of_isRegular_isLengthMinimizer h₁ hreg₂ (hmin₂.2 β₁ hfeas₁)).symm

/-- The set of stationary points `{β | IsStationaryPoint leaves β}` is a subsingleton. -/
theorem subsingleton_setOf_isStationaryPoint
    (leaves : LeafVertex t → EuclideanSpace ℝ (Fin n)) :
    {β : ConfigSpace t n | IsStationaryPoint leaves β}.Subsingleton :=
  fun _ h₁ _ h₂ ↦ stationaryPoint_unique h₁ h₂

end StationaryUniqueness

end Papers.arxiv_2408_11385
