module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Ruijun Wang, and Tianhao Wang, "Continuous Edge Chromatic Numbers of Abelian Group
Actions", arXiv:2406.02825v1 (2024-06-04), https://arxiv.org/abs/2406.02825v1. Original paper
copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2406_02825.RectColoringDefs

/-!
# Proper Edge Colorings of Integer Rectangles

This module formalizes the four main rectangle edge-coloring existence lemmas of Section 4.1 of
Gao--Wang--Wang (`arXiv:2406.02825v1`), together with non-vacuity and sharpness witnesses, using
the definitions and API in `Papers.arxiv_2406_02825.RectColoringDefs`.

## Main declarations

- `Papers.arxiv_2406_02825.exists_rect_coloring_boundary`: every nondegenerate $n$-dimensional
  integer rectangle ($n \ge 1$) admits a proper $(2n+1)$-edge-coloring satisfying the boundary
  condition.
- `Papers.arxiv_2406_02825.exists_rect_coloring_boundary_of_odd`: every nondegenerate rectangle
  with an odd side length admits a proper $2n$-edge-coloring (avoiding `coreSpecialColor`)
  satisfying the boundary condition.
- `Papers.arxiv_2406_02825.exists_rect_coloring_core`: rectangles of side length $4k+2$ admit a
  $(2n+1)$-edge-coloring satisfying both the boundary and core conditions.
- `Papers.arxiv_2406_02825.exists_rect_coloring_shifted_core`: rectangles of side length $4k+2$
  admit a $(2n+1)$-edge-coloring satisfying both the boundary and $t$-shifted core conditions for
  any even shift $t \in [-2k+2, 2k-2]^n$.
- `Papers.arxiv_2406_02825.exists_two_dim_core_coloring`,
  `Papers.arxiv_2406_02825.exists_two_dim_odd_noncore_coloring`,
  `Papers.arxiv_2406_02825.exists_two_dim_shifted_core_coloring`,
  `Papers.arxiv_2406_02825.not_satisfiesBoundaryCondition_degen`: non-vacuity and sharpness
  witnesses.

## Source correspondence

- `main.tex` (Section 4.1, lines 465--615), `arXiv:2406.02825v1`:
  - `\label{lem:bc1}` (lines 465--467): `exists_rect_coloring_boundary`.
  - `\label{lem:bc2}` (lines 512--514): `exists_rect_coloring_boundary_of_odd`.
  - `\label{middle}` (lines 532--534): `exists_rect_coloring_core`.
  - `\label{lem:shiftedcore}` (lines 607--609): `exists_rect_coloring_shifted_core`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_02825

open SimpleGraph Combinatorics.Grid

section RectColoringConstructions

private lemma exists_free_color {n : ℕ} (c : (intLatticeGraph n).EdgeLabeling (RectColor n))
    (x : Fin n → ℤ) :
    ∃ col : RectColor n, ∀ y (hy : (intLatticeGraph n).Adj x y), c.get x y hy ≠ col := by
  let used : Finset (RectColor n) :=
    (intLatticeNeighbors x).attach.image fun y ↦ c.get x y.1 (mem_intLatticeNeighbors.mp y.2)
  have hcard : used.card < (Finset.univ : Finset (RectColor n)).card := by
    calc used.card ≤ (intLatticeNeighbors x).attach.card := Finset.card_image_le
      _ = (intLatticeNeighbors x).card := Finset.card_attach
      _ = 2 * n := card_intLatticeNeighbors x
      _ < 2 * n + 1 := Nat.lt_succ_self _
      _ = (Finset.univ : Finset (RectColor n)).card := by rw [Finset.card_univ, card_rectColor]
  obtain ⟨col, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨col, fun y hy heq ↦ hnot
    (Finset.mem_image.mpr ⟨⟨y, mem_intLatticeNeighbors.mpr hy⟩, Finset.mem_attach _ _, heq⟩)⟩

private lemma succAbove_last (n : ℕ) (j : Fin n) : (Fin.last n).succAbove j = j.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last j)

private lemma dropCoord_adj_of_last_eq {n : ℕ} {u v : Fin (n + 1) → ℤ}
    (hadj : (intLatticeGraph (n + 1)).Adj u v) (heq : u (Fin.last n) = v (Fin.last n)) :
    (intLatticeGraph n).Adj (dropCoord (Fin.last n) u) (dropCoord (Fin.last n) v) := by
  rw [intLatticeGraph_adj] at hadj ⊢
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ |u k - v k|) (Finset.mem_univ (Fin.last n))]
    at hadj
  have himg : (Finset.univ : Finset (Fin n)).image Fin.castSucc =
      Finset.univ.erase (Fin.last n) := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨hj ▸ Fin.castSucc_ne_last j, trivial⟩, fun ⟨hk, _⟩ ↦
      ⟨⟨k.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun h ↦ hk (Fin.ext h)⟩,
        Fin.ext rfl⟩⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h), heq, sub_self, abs_zero,
    zero_add] at hadj
  simpa [dropCoord_apply, succAbove_last] using hadj

private lemma dropCoord_eq_of_last_ne {n : ℕ} {u v : Fin (n + 1) → ℤ}
    (hadj : (intLatticeGraph (n + 1)).Adj u v) (hne : u (Fin.last n) ≠ v (Fin.last n)) :
    dropCoord (Fin.last n) u = dropCoord (Fin.last n) v ∧
      |u (Fin.last n) - v (Fin.last n)| = 1 := by
  obtain ⟨i, hi_eq, hi_abs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
  have hi : i = Fin.last n := by by_contra h; exact hne (hi_eq (Fin.last n) fun h' ↦ h h'.symm)
  subst hi
  exact ⟨funext fun j ↦ by
    simpa [dropCoord_apply, succAbove_last] using hi_eq j.castSucc (Fin.castSucc_ne_last j),
    hi_abs⟩

private lemma mem_toSet_dropCoord_iff {n : ℕ} {R : GenIntRect (n + 1)} {x : Fin (n + 1) → ℤ} :
    x ∈ R.toSet ↔ dropCoord (Fin.last n) x ∈ (R.dropCoord (Fin.last n)).toSet ∧
      R.lower (Fin.last n) ≤ x (Fin.last n) ∧ x (Fin.last n) ≤ R.upper (Fin.last n) :=
  ⟨fun hx ↦ ⟨fun j ↦ by simpa [succAbove_last] using hx j.castSucc, hx (Fin.last n)⟩,
    fun ⟨hd, hl⟩ k ↦ Fin.lastCases hl (fun j ↦ by simpa [succAbove_last] using hd j) k⟩

private noncomputable def layerPathCol {n : ℕ} (R : GenIntRect (n + 1))
    (oddCol : RectColor (n + 1)) (cStar : (Fin n → ℤ) → RectColor n)
    (u v : Fin (n + 1) → ℤ) : RectColor (n + 1) := by
  classical
  exact if u ∈ R.toSet ∧ v ∈ R.toSet then
    if Even (min (u (Fin.last n)) (v (Fin.last n)) - R.lower (Fin.last n)) then
      liftRectColor (cStar (dropCoord (Fin.last n) u)) else oddCol
  else boundaryColor (Fin.last n)

private lemma path_pair_color_ne {n : ℕ} {R : GenIntRect (n + 1)} (hR : R.IsNondegen)
    {oddCol : RectColor (n + 1)} (hodd_ne : ∀ a : RectColor n, liftRectColor a ≠ oddCol)
    (h_upper : Even (R.upper (Fin.last n) - 1 - R.lower (Fin.last n)) ∨
      oddCol ≠ boundaryColor (Fin.last n))
    (cStar : (Fin n → ℤ) → RectColor n) {v a b : Fin (n + 1) → ℤ} (hv : v ∈ R.toSet)
    (hda : dropCoord (Fin.last n) v = dropCoord (Fin.last n) a)
    (hdb : dropCoord (Fin.last n) v = dropCoord (Fin.last n) b)
    (ha_eq : a (Fin.last n) = v (Fin.last n) - 1) (hb_eq : b (Fin.last n) = v (Fin.last n) + 1) :
    layerPathCol R oddCol cStar v a ≠ layerPathCol R oddCol cStar v b := by
  classical
  unfold layerPathCol
  have hv' : dropCoord (Fin.last n) v ∈ (R.dropCoord (Fin.last n)).toSet :=
    (mem_toSet_dropCoord_iff.mp hv).1
  have h_in : ∀ (w : Fin (n + 1) → ℤ), dropCoord (Fin.last n) v = dropCoord (Fin.last n) w →
      R.lower (Fin.last n) ≤ w (Fin.last n) → w (Fin.last n) ≤ R.upper (Fin.last n) →
      v ∈ R.toSet ∧ w ∈ R.toSet := fun w hdw hlo hhi ↦
    ⟨hv, mem_toSet_dropCoord_iff.mpr ⟨hdw ▸ hv', hlo, hhi⟩⟩
  have hvi := hv (Fin.last n); have hRi := hR (Fin.last n)
  rcases eq_or_lt_of_le hvi.1 with hlow | hlow_lt
  · have ha_not : ¬ (v ∈ R.toSet ∧ a ∈ R.toSet) := fun ⟨_, haR⟩ ↦ by
      have := haR (Fin.last n); omega
    have hb_in := h_in b hdb (by omega) (by omega)
    have hev : Even (min (v (Fin.last n)) (b (Fin.last n)) - R.lower (Fin.last n)) := by
      rw [min_eq_left (by omega), hlow, sub_self]; exact Even.zero
    split_ifs; exact (liftRectColor_ne_boundaryColor_last _).symm
  · rcases eq_or_lt_of_le hvi.2 with hhigh | hhigh_lt
    · have hb_not : ¬ (v ∈ R.toSet ∧ b ∈ R.toSet) := fun ⟨_, hbR⟩ ↦ by
        have := hbR (Fin.last n); omega
      have ha_in := h_in a hda (by omega) (by omega)
      have hmin_a : min (v (Fin.last n)) (a (Fin.last n)) = R.upper (Fin.last n) - 1 := by omega
      rw [hmin_a]; split_ifs with heva
      · exact liftRectColor_ne_boundaryColor_last _
      · exact h_upper.elim (fun hev_u ↦ absurd hev_u heva) id
    · have ha_in := h_in a hda (by omega) (by omega)
      have hb_in := h_in b hdb (by omega) (by omega)
      have hmin_a : min (v (Fin.last n)) (a (Fin.last n)) - R.lower (Fin.last n) =
          v (Fin.last n) - 1 - R.lower (Fin.last n) := by omega
      have hmin_b : min (v (Fin.last n)) (b (Fin.last n)) - R.lower (Fin.last n) =
          (v (Fin.last n) - 1 - R.lower (Fin.last n)) + 1 := by omega
      rw [hmin_a, hmin_b]
      by_cases hev : Even (v (Fin.last n) - 1 - R.lower (Fin.last n))
      · have : ¬ Even (v (Fin.last n) - 1 - R.lower (Fin.last n) + 1) :=
          Int.even_add_one.not.mpr (not_not.mpr hev)
        split_ifs; exact hodd_ne _
      · have : Even (v (Fin.last n) - 1 - R.lower (Fin.last n) + 1) := Int.even_add_one.mpr hev
        split_ifs; exact (hodd_ne _).symm

private lemma extend_layer_coloring {n : ℕ} (R : GenIntRect (n + 1)) (hR : R.IsNondegen)
    (c' : (intLatticeGraph n).EdgeLabeling (RectColor n))
    (hc' : SatisfiesBoundaryCondition (R.dropCoord (Fin.last n)) c')
    (oddCol : RectColor (n + 1)) (hodd_ne : ∀ a : RectColor n, liftRectColor a ≠ oddCol)
    (h_upper : Even (R.upper (Fin.last n) - 1 - R.lower (Fin.last n)) ∨
      oddCol ≠ boundaryColor (Fin.last n)) :
    ∃ c : (intLatticeGraph (n + 1)).EdgeLabeling (RectColor (n + 1)),
      SatisfiesBoundaryCondition R c ∧
      ∀ e, (∃ a : RectColor n, c e = liftRectColor a) ∨
        c e = oddCol ∨ c e = boundaryColor (Fin.last n) := by
  classical
  let R' := R.dropCoord (Fin.last n)
  have hR' : R'.IsNondegen := fun j ↦ hR ((Fin.last n).succAbove j)
  let cStar : (Fin n → ℤ) → RectColor n := fun x' ↦ (exists_free_color c' x').choose
  have hcStar := fun x' ↦ (exists_free_color c' x').choose_spec
  let f : ∀ u v : Fin (n + 1) → ℤ, (intLatticeGraph (n + 1)).Adj u v → RectColor (n + 1) :=
    fun u v h ↦ if hEq : u (Fin.last n) = v (Fin.last n) then
        liftRectColor (c'.get (dropCoord (Fin.last n) u) (dropCoord (Fin.last n) v)
          (dropCoord_adj_of_last_eq h hEq))
      else layerPathCol R oddCol cStar u v
  have f_eq : ∀ u v h (heq : u (Fin.last n) = v (Fin.last n)),
      f u v h = liftRectColor (c'.get (dropCoord (Fin.last n) u) (dropCoord (Fin.last n) v)
        (dropCoord_adj_of_last_eq h heq)) := fun u v h heq ↦ by dsimp only [f]; split_ifs; rfl
  have f_ne : ∀ u v h (hne : u (Fin.last n) ≠ v (Fin.last n)),
      f u v h = layerPathCol R oddCol cStar u v :=
    fun u v h hne ↦ by dsimp only [f]; split_ifs <;> first | rfl | contradiction
  have fsymm : ∀ u v h, f v u h.symm = f u v h := by
    intro u v h; by_cases hEq : v (Fin.last n) = u (Fin.last n)
    · rw [f_eq v u h.symm hEq, f_eq u v h hEq.symm, EdgeLabeling.get_comm]
    · have hEq' : u (Fin.last n) ≠ v (Fin.last n) := fun e ↦ hEq e.symm
      rw [f_ne v u h.symm hEq, f_ne u v h hEq']; unfold layerPathCol
      by_cases hin : u ∈ R.toSet ∧ v ∈ R.toSet
      · have hin' : v ∈ R.toSet ∧ u ∈ R.toSet := ⟨hin.2, hin.1⟩
        rw [min_comm, (dropCoord_eq_of_last_ne h.symm hEq).1]; split_ifs <;> rfl
      · have hin' : ¬ (v ∈ R.toSet ∧ u ∈ R.toSet) := fun h0 ↦ hin ⟨h0.2, h0.1⟩
        split_ifs; rfl
  let c : (intLatticeGraph (n + 1)).EdgeLabeling (RectColor (n + 1)) := EdgeLabeling.mk f fsymm
  refine ⟨c, satisfiesBoundaryCondition_iff.mpr
    ⟨isProperOnRectAndAdj_of_mem fun v hv w₁ w₂ h₁ h₂ _ _ hcol ↦ ?_,
      fun i u v h hadj hpar ↦ ?_⟩, fun ⟨e, he⟩ ↦ ?_⟩
  · have hv' : dropCoord (Fin.last n) v ∈ R'.toSet := (mem_toSet_dropCoord_iff.mp hv).1
    change f v w₁ h₁ = f v w₂ h₂ at hcol
    have h_mix : ∀ a b (ha : (intLatticeGraph (n + 1)).Adj v a)
        (hb : (intLatticeGraph (n + 1)).Adj v b),
        v (Fin.last n) = a (Fin.last n) → v (Fin.last n) ≠ b (Fin.last n) →
        f v a ha ≠ f v b hb := by
      intro a b ha hb ha_eq hb_ne heq_ab
      rw [f_eq v a ha ha_eq, f_ne v b hb hb_ne] at heq_ab; unfold layerPathCol at heq_ab
      split_ifs at heq_ab
      · rw [liftRectColor_inj] at heq_ab
        exact hcStar (dropCoord (Fin.last n) v) _ (dropCoord_adj_of_last_eq ha ha_eq) heq_ab
      · exact hodd_ne _ heq_ab
      · exact liftRectColor_ne_boundaryColor_last _ heq_ab
    by_cases h1 : v (Fin.last n) = w₁ (Fin.last n) <;>
        by_cases h2 : v (Fin.last n) = w₂ (Fin.last n)
    · rw [f_eq v w₁ h₁ h1, f_eq v w₂ h₂ h2, liftRectColor_inj] at hcol
      have hr₁' := (inOrAdjRectEdge_iff_of_isNondegen hR').mpr
        ⟨dropCoord_adj_of_last_eq h₁ h1, Or.inl hv'⟩
      have hr₂' := (inOrAdjRectEdge_iff_of_isNondegen hR').mpr
        ⟨dropCoord_adj_of_last_eq h₂ h2, Or.inl hv'⟩
      have hdw := hc'.isProper.eq_of_eq _ _ hr₁' hr₂' hcol
      ext k; refine Fin.lastCases (by omega) (fun j ↦ ?_) k
      simpa [dropCoord_apply, succAbove_last] using congr_fun hdw j
    · exact absurd hcol (h_mix w₁ w₂ h₁ h₂ h1 h2)
    · exact absurd hcol.symm (h_mix w₂ w₁ h₂ h₁ h2 h1)
    · obtain ⟨hd₁, ha₁⟩ := dropCoord_eq_of_last_ne h₁ h1
      obtain ⟨hd₂, ha₂⟩ := dropCoord_eq_of_last_ne h₂ h2
      by_cases hw : w₁ (Fin.last n) = w₂ (Fin.last n)
      · ext k; refine Fin.lastCases hw (fun j ↦ ?_) k
        simpa [dropCoord_apply, succAbove_last] using congr_fun (hd₁.symm.trans hd₂) j
      · exfalso; rw [f_ne v w₁ h₁ h1, f_ne v w₂ h₂ h2] at hcol
        have hw_cases : ∀ (w : Fin (n + 1) → ℤ), |v (Fin.last n) - w (Fin.last n)| = 1 →
            w (Fin.last n) = v (Fin.last n) - 1 ∨ w (Fin.last n) = v (Fin.last n) + 1 :=
          fun w h_abs ↦ by
            rcases le_or_gt 0 (v (Fin.last n) - w (Fin.last n)) with hnn | hneg
            · rw [abs_of_nonneg hnn] at h_abs; left; omega
            · rw [abs_of_neg hneg] at h_abs; right; omega
        rcases hw_cases w₁ ha₁ with h1m | h1p <;> rcases hw_cases w₂ ha₂ with h2m | h2p
        · exact hw (by omega)
        · exact path_pair_color_ne hR hodd_ne h_upper cStar hv hd₁ hd₂ h1m h2p hcol
        · exact path_pair_color_ne hR hodd_ne h_upper cStar hv hd₂ hd₁ h2m h1p hcol.symm
        · exact hw (by omega)
  · rw [EdgeLabeling.get_mk]; revert hadj hpar
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> intro hadj hpar
    · have hne : u (Fin.last n) ≠ v (Fin.last n) := by
        have := (isParallelEdge_iff_coords.mp hpar).2; intro h0
        rw [h0, sub_self, abs_zero] at this; omega
      rw [f_ne u v h hne]; unfold layerPathCol; have := (adjToRectEdge_iff.mp hadj).2.1
      split_ifs; rfl
    · have heq : u (Fin.last n) = v (Fin.last n) :=
        (isParallelEdge_iff_coords.mp hpar).1 (Fin.last n) (Fin.castSucc_ne_last j).symm
      rw [f_eq u v h heq]
      have hadj' : AdjToRectEdge R' (dropCoord (Fin.last n) u) (dropCoord (Fin.last n) v) := by
        rw [adjToRectEdge_iff_of_isNondegen hR] at hadj
        rw [adjToRectEdge_iff_of_isNondegen hR']
        refine ⟨dropCoord_adj_of_last_eq h heq, ?_⟩
        rcases hadj.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · have hiu := mem_toSet_dropCoord_iff.mp hu
          exact Or.inl ⟨hiu.1, fun hv' ↦ hv (mem_toSet_dropCoord_iff.mpr ⟨hv', heq ▸ hiu.2⟩)⟩
        · have hiv := mem_toSet_dropCoord_iff.mp hv
          exact Or.inr ⟨hiv.1, fun hu' ↦ hu (mem_toSet_dropCoord_iff.mpr ⟨hu', heq ▸ hiv.2⟩)⟩
      have hpar' : IsParallelEdge j (dropCoord (Fin.last n) u) (dropCoord (Fin.last n) v) := by
        rw [isParallelEdge_iff_coords] at hpar ⊢
        refine ⟨fun k hk ↦ ?_, ?_⟩
        · simpa [dropCoord_apply, succAbove_last] using
            hpar.1 k.castSucc (fun h0 ↦ hk (Fin.castSucc_inj.mp h0))
        · simpa [dropCoord_apply, succAbove_last] using hpar.2
      rw [hc'.adj_eq (dropCoord_adj_of_last_eq h heq) hadj' hpar', liftRectColor_boundaryColor]
  · induction e using Sym2.ind with
    | _ u v =>
      change (∃ a, f u v he = liftRectColor a) ∨
        f u v he = oddCol ∨ f u v he = boundaryColor (Fin.last n)
      dsimp only [f]; unfold layerPathCol; split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

private lemma exists_rect_coloring_boundary_all :
    ∀ (n : ℕ) (R : GenIntRect n), R.IsNondegen →
      ∃ c : (intLatticeGraph n).EdgeLabeling (RectColor n), SatisfiesBoundaryCondition R c
  | 0, R, _ => ⟨fun _ ↦ interiorColor 0, satisfiesBoundaryCondition_iff.mpr
      ⟨isProperOnRectAndAdj_iff.mpr fun _ _ _ h₁ _ _ _ _ ↦ by
        simp [intLatticeGraph_adj] at h₁, fun i ↦ Fin.elim0 i⟩⟩
  | n + 1, R, hR => by
    obtain ⟨c', hc'⟩ := exists_rect_coloring_boundary_all n (R.dropCoord (Fin.last n))
      fun j ↦ hR ((Fin.last n).succAbove j)
    obtain ⟨c, hc, _⟩ := extend_layer_coloring R hR c' hc' (coreSpecialColor (n + 1))
      (fun a ↦ liftRectColor_ne_coreSpecialColor a) (Or.inr (coreSpecialColor_ne_boundaryColor _))
    exact ⟨c, hc⟩

/-- Every nondegenerate $n$-dimensional integer rectangle ($n \ge 1$) admits a proper
$(2n+1)$-edge-coloring satisfying the boundary condition. -/
theorem exists_rect_coloring_boundary {n : ℕ} (hn : 1 ≤ n) (R : GenIntRect n)
    (hR : R.IsNondegen) :
    ∃ c : (intLatticeGraph n).EdgeLabeling (RectColor n), SatisfiesBoundaryCondition R c := by
  cases n with | zero => omega | succ m => exact exists_rect_coloring_boundary_all (m + 1) R hR

/-- Every nondegenerate rectangle with an odd side length admits a proper $2n$-edge-coloring
(avoiding `coreSpecialColor`) satisfying the boundary condition. -/
theorem exists_rect_coloring_boundary_of_odd {n : ℕ} (hn : 1 ≤ n) (R : GenIntRect n)
    (hR : R.IsNondegen) {i₀ : Fin n} (hodd : Odd (R.sideLen i₀)) :
    ∃ c : (intLatticeGraph n).EdgeLabeling (RectColor n),
      SatisfiesBoundaryCondition R c ∧ ∀ e, IsNonCoreColor (c e) := by
  cases n with
  | zero => omega
  | succ m =>
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₀ (Fin.last m)
    let Rswap := swapCoordRect σ R
    have hRswap : Rswap.IsNondegen := isNondegen_swapCoordRect hR
    have hodd_last : Odd (Rswap.sideLen (Fin.last m)) := by
      simpa [Rswap, swapCoordRect_sideLen, σ, Equiv.swap_apply_right] using hodd
    have hev_upper : Even (Rswap.upper (Fin.last m) - 1 - Rswap.lower (Fin.last m)) := by
      have := Rswap.natCast_sideLen (Fin.last m); obtain ⟨k, _⟩ := hodd_last
      exact ⟨(k : ℤ), by omega⟩
    obtain ⟨c', hc'⟩ := exists_rect_coloring_boundary_all m (Rswap.dropCoord (Fin.last m))
      fun j ↦ hRswap ((Fin.last m).succAbove j)
    obtain ⟨c₀, hc₀, hrange⟩ := extend_layer_coloring Rswap hRswap c' hc'
      (boundaryColor (Fin.last m)) (fun a ↦ liftRectColor_ne_boundaryColor_last a)
      (Or.inl hev_upper)
    refine ⟨(c₀.pullback (intLatticeSwapCoordIso σ).toHom).compRight (swapBoundaryColor σ.symm),
      satisfiesBoundaryCondition_swapCoord σ hc₀, fun e ↦ ?_⟩
    simp only [EdgeLabeling.compRight_apply, EdgeLabeling.pullback_apply,
      isNonCoreColor_swapBoundaryColor]
    rcases hrange ((intLatticeSwapCoordIso σ).toHom.mapEdgeSet e) with ⟨a, ha⟩ | ha | ha <;>
      rw [ha] <;> simp [isNonCoreColor_iff]

private lemma glue_partition_colorings {n : ℕ} {ι : Type*} (R : GenIntRect n) (hR : R.IsNondegen)
    (t : Fin n → ℤ) (coreIdx : ι) (boxOf : ι → GenIntRect n)
    (boxOf_nd : ∀ idx, (boxOf idx).IsNondegen)
    (boxOf_sub : ∀ idx, (boxOf idx).toSet ⊆ R.toSet)
    (boxOf_disj : ∀ {idx₁ idx₂}, idx₁ ≠ idx₂ → Disjoint (boxOf idx₁).toSet (boxOf idx₂).toSet)
    (exists_box : ∀ {x}, x ∈ R.toSet → ∃ idx, x ∈ (boxOf idx).toSet)
    (colOf : ι → (intLatticeGraph n).EdgeLabeling (RectColor n))
    (hcol_bc : ∀ idx, SatisfiesBoundaryCondition (boxOf idx) (colOf idx))
    (hcol_nc : ∀ idx, idx ≠ coreIdx → ∀ e, IsNonCoreColor (colOf idx e))
    (hcore_eq : (boxOf coreIdx).toSet = rectCoreOpt R t) :
    ∃ c : (intLatticeGraph n).EdgeLabeling (RectColor n),
      SatisfiesBoundaryCondition R c ∧ SatisfiesShiftedCoreCondition R t c := by
  classical
  have hcoh : ∀ idx₁ idx₂ (u v : Fin n → ℤ) (h : (intLatticeGraph n).Adj u v),
      idx₁ ≠ idx₂ → InOrAdjRectEdge (boxOf idx₁) u v → InOrAdjRectEdge (boxOf idx₂) u v →
      (colOf idx₁).get u v h = (colOf idx₂).get u v h := by
    intro idx₁ idx₂ u v h hne hr₁ hr₂; have hdisj := boxOf_disj hne
    have hadj₁ : AdjToRectEdge (boxOf idx₁) u v := (inOrAdjRectEdge_iff.mp hr₁).elim
      (fun hin ↦ False.elim <| hr₂.mem_left_or_right.elim
        (Set.disjoint_left.mp hdisj (inRectEdge_iff.mp hin).2.1)
        (Set.disjoint_left.mp hdisj (inRectEdge_iff.mp hin).2.2)) id
    have hadj₂ : AdjToRectEdge (boxOf idx₂) u v := (inOrAdjRectEdge_iff.mp hr₂).elim
      (fun hin ↦ False.elim <| hr₁.mem_left_or_right.elim
        (fun hu ↦ Set.disjoint_left.mp hdisj hu (inRectEdge_iff.mp hin).2.1)
        (fun hv ↦ Set.disjoint_left.mp hdisj hv (inRectEdge_iff.mp hin).2.2)) id
    obtain ⟨m, hm⟩ := intLatticeGraph_adj_iff_exists_isParallelEdge.mp h
    rw [(hcol_bc idx₁).adj_eq h hadj₁ hm, (hcol_bc idx₂).adj_eq h hadj₂ hm]
  let c : (intLatticeGraph n).EdgeLabeling (RectColor n) := fun e ↦
    if hex : ∃ idx : ι, InOrAdjRectSym2Edge (boxOf idx) e.1 then colOf hex.choose e
    else colOf coreIdx e
  have heval : ∀ idx u v (h : (intLatticeGraph n).Adj u v),
      InOrAdjRectEdge (boxOf idx) u v → c.get u v h = (colOf idx).get u v h := by
    intro idx u v h hr; change c ⟨s(u, v), h⟩ = (colOf idx).get u v h; dsimp only [c]
    have hex : ∃ i, InOrAdjRectSym2Edge (boxOf i) s(u, v) := ⟨idx, inOrAdjRectSym2Edge_mk.mpr hr⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    by_cases heq : hex.choose = idx
    · rw [heq]; rfl
    · exact hcoh hex.choose idx u v h heq (inOrAdjRectSym2Edge_mk.mp hex.choose_spec) hr
  have hprop : IsProperOnRectAndAdj R c :=
    isProperOnRectAndAdj_of_mem fun v hv w₁ w₂ h₁ h₂ _ _ hcol ↦ by
      obtain ⟨idx, hidx⟩ := exists_box hv
      have hr₁ := (inOrAdjRectEdge_iff_of_isNondegen (boxOf_nd idx)).mpr ⟨h₁, Or.inl hidx⟩
      have hr₂ := (inOrAdjRectEdge_iff_of_isNondegen (boxOf_nd idx)).mpr ⟨h₂, Or.inl hidx⟩
      rw [heval idx v w₁ h₁ hr₁, heval idx v w₂ h₂ hr₂] at hcol
      exact (hcol_bc idx).isProper.eq_of_eq h₁ h₂ hr₁ hr₂ hcol
  refine ⟨c, satisfiesBoundaryCondition_iff.mpr ⟨hprop, fun i u v h hadj hpar ↦ ?_⟩,
    satisfiesShiftedCoreCondition_iff.mpr ⟨hprop, fun u v h hr hcol ↦ ?_⟩⟩
  · have h_out : ∀ a b (hab : (intLatticeGraph n).Adj a b), a ∈ R.toSet → b ∉ R.toSet →
        IsParallelEdge i a b → c.get a b hab = boundaryColor i := fun a b hab ha hb hp ↦ by
      obtain ⟨idx, hidx⟩ := exists_box ha
      have hadj' := (adjToRectEdge_iff_of_isNondegen (boxOf_nd idx)).mpr
        ⟨hab, Or.inl ⟨hidx, fun hb' ↦ hb (boxOf_sub idx hb')⟩⟩
      rw [heval idx a b hab (InOrAdjRectEdge.of_adj hadj')]
      exact (hcol_bc idx).adj_eq hab hadj' hp
    rcases ((adjToRectEdge_iff_of_isNondegen hR).mp hadj).2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact h_out u v h hu hv hpar
    · rw [EdgeLabeling.get_comm]; exact h_out v u h.symm hv hu (isParallelEdge_symm hpar)
  · obtain ⟨idx', hr'⟩ : ∃ idx', InOrAdjRectEdge (boxOf idx') u v := by
      rcases hr.mem_left_or_right with hu | hv
      · obtain ⟨idx', hidx'⟩ := exists_box hu
        exact ⟨idx', (inOrAdjRectEdge_iff_of_isNondegen (boxOf_nd idx')).mpr ⟨h, Or.inl hidx'⟩⟩
      · obtain ⟨idx', hidx'⟩ := exists_box hv
        exact ⟨idx', (inOrAdjRectEdge_iff_of_isNondegen (boxOf_nd idx')).mpr ⟨h, Or.inr hidx'⟩⟩
    rw [heval idx' u v h hr'] at hcol
    have hidx_eq : idx' = coreIdx := by
      by_contra hne
      exact isNonCoreColor_iff.mp (hcol_nc idx' hne ⟨s(u, v), h⟩)
        (by simpa [EdgeLabeling.get_eq] using hcol)
    rw [hidx_eq] at hr' hcol
    rcases inOrAdjRectEdge_iff.mp hr' with hin_c | hadj_c
    · have ⟨_, hu, hv⟩ := inRectEdge_iff.mp hin_c
      exact ⟨hcore_eq ▸ hu, hcore_eq ▸ hv⟩
    · obtain ⟨m, hm⟩ := intLatticeGraph_adj_iff_exists_isParallelEdge.mp h
      exact False.elim (boundaryColor_ne_coreSpecialColor m
        (((hcol_bc coreIdx).adj_eq h hadj_c hm).symm.trans hcol))

private def shiftedSideBox {n : ℕ} (R : GenIntRect n) (p q : Fin n → ℤ)
    (hle : ∀ j, p j + 1 ≤ q j - 1 ∧ R.lower j ≤ p j ∧ q j ≤ R.upper j)
    (i : Fin n) (b : Bool) : GenIntRect n where
  lower j :=
    if j < i then p j + 1 else if j = i then (if b then q i else R.lower i) else R.lower j
  upper j :=
    if j < i then q j - 1 else if j = i then (if b then R.upper i else p i) else R.upper j
  le j := by
    by_cases hlt : j < i
    · simp only [hlt, ↓reduceIte]; exact (hle j).1
    · by_cases heq : j = i
      · subst heq; simp only [hlt, ↓reduceIte]; cases b <;> simp [hle j]
      · simp only [hlt, heq, ↓reduceIte]; exact R.le j

/-- Rectangles of side length $4k + 2$ admit a $(2n+1)$-edge-coloring satisfying both the
boundary condition and the $t$-shifted core condition for any even $t \in [-2k+2, 2k-2]^n$. -/
theorem exists_rect_coloring_shifted_core {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (R : GenIntRect n)
    (hside : ∀ i, R.sideLen i = 4 * k + 2) (t : Fin n → ℤ)
    (ht_bd : ∀ i, -(2 * (k : ℤ) - 2) ≤ t i ∧ t i ≤ 2 * (k : ℤ) - 2)
    (ht_even : ∀ i, Even (t i)) :
    ∃ c : (intLatticeGraph n).EdgeLabeling (RectColor n),
      SatisfiesBoundaryCondition R c ∧ SatisfiesShiftedCoreCondition R t c := by
  classical
  cases k with
  | zero => exfalso; have := ht_bd ⟨0, hn⟩; omega
  | succ k' =>
    let K := k' + 1
    have hRu : ∀ i,
        (R.sideLen i : ℤ) = 4 * (K : ℤ) + 2 ∧ R.upper i = R.lower i + 4 * (K : ℤ) + 2 :=
      fun i ↦ by have := R.natCast_sideLen i; have := hside i; omega
    have hR : R.IsNondegen := GenIntRect.isNondegen_iff_one_le_sideLen.mpr fun i ↦ by
      rw [hside i]; omega
    let p : Fin n → ℤ := fun i ↦ R.lower i + (2 * (K : ℤ) - 1 + t i)
    let q : Fin n → ℤ := fun i ↦ p i + 4
    have hle : ∀ j, p j + 1 ≤ q j - 1 ∧ R.lower j ≤ p j ∧ q j ≤ R.upper j := fun j ↦ by
      have := ht_bd j; have := (hRu j).2; dsimp [p, q]; omega
    let coreRect : GenIntRect n :=
      { lower := fun i ↦ p i + 1, upper := fun i ↦ q i - 1, le := fun i ↦ (hle i).1 }
    let boxOf : Option (Fin n × Bool) → GenIntRect n
      | none => coreRect | some (i, b) => shiftedSideBox R p q hle i b
    have boxOf_nd : ∀ idx, (boxOf idx).IsNondegen := fun idx j ↦ by
      rcases idx with _ | ⟨i, b⟩
      · dsimp [boxOf, coreRect, q]; omega
      · dsimp [boxOf, shiftedSideBox]; split_ifs with hlt heq hb
        · dsimp [q]; omega
        · have := ht_bd i; have := (hRu i).2; dsimp [p, q]; omega
        · have := ht_bd i; have := (hRu i).2; dsimp [p, q]; omega
        · exact hR j
    have boxOf_sub : ∀ idx, (boxOf idx).toSet ⊆ R.toSet := fun idx x hx j ↦ by
      have hx' := hx j; have := hle j
      rcases idx with _ | ⟨i, b⟩
      · dsimp [boxOf, coreRect] at hx' ⊢; omega
      · dsimp [boxOf, shiftedSideBox] at hx'; split_ifs at hx' with hlt heq hb
        · omega
        · subst heq; omega
        · subst heq; omega
        · exact hx'
    have hdisj_core : ∀ i b, Disjoint coreRect.toSet (shiftedSideBox R p q hle i b).toSet :=
      fun i b ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ by
        have hx1 := h1 i; have hx2 := h2 i; dsimp [coreRect, shiftedSideBox] at hx1 hx2
        simp only [lt_self_iff_false, ↓reduceIte] at hx2
        cases b <;> simp at hx2 <;> dsimp [q] at hx1 hx2 <;> omega
    have hdisj_lt : ∀ i₁ i₂ b₁ b₂, i₁ < i₂ → Disjoint (shiftedSideBox R p q hle i₁ b₁).toSet
        (shiftedSideBox R p q hle i₂ b₂).toSet := fun i₁ i₂ b₁ b₂ hlt ↦
      Set.disjoint_left.mpr fun x h1 h2 ↦ by
        have hx1 := h1 i₁; have hx2 := h2 i₁; dsimp [shiftedSideBox] at hx1 hx2
        simp only [lt_self_iff_false, hlt, ↓reduceIte] at hx1 hx2
        cases b₁ <;> simp at hx1 <;> dsimp [q] at hx1 hx2 <;> omega
    have boxOf_disj : ∀ {idx₁ idx₂}, idx₁ ≠ idx₂ →
        Disjoint (boxOf idx₁).toSet (boxOf idx₂).toSet := by
      rintro (_ | ⟨i₁, b₁⟩) (_ | ⟨i₂, b₂⟩) hne
      · exact (hne rfl).elim
      · exact hdisj_core i₂ b₂
      · exact (hdisj_core i₁ b₁).symm
      · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · exact hdisj_lt i₁ i₂ b₁ b₂ hlt
        · refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
          have hb : b₁ ≠ b₂ := fun e ↦ hne (congrArg (fun b ↦ some (i₁, b)) e)
          have hx1 := h1 i₁; have hx2 := h2 i₁; dsimp [boxOf, shiftedSideBox] at hx1 hx2
          simp only [lt_self_iff_false, ↓reduceIte] at hx1 hx2
          cases b₁ <;> cases b₂
          · exact absurd rfl hb
          · simp at hx1 hx2; dsimp [q] at hx1 hx2; omega
          · simp at hx1 hx2; dsimp [q] at hx1 hx2; omega
          · exact absurd rfl hb
        · exact (hdisj_lt i₂ i₁ b₂ b₁ hgt).symm
    have exists_box : ∀ {x}, x ∈ R.toSet → ∃ idx, x ∈ (boxOf idx).toSet := by
      intro x hx; by_cases hall : ∀ i : Fin n, p i + 1 ≤ x i ∧ x i ≤ q i - 1
      · exact ⟨none, fun i ↦ hall i⟩
      · push Not at hall
        let S : Finset (Fin n) := Finset.univ.filter fun i ↦ ¬ (p i + 1 ≤ x i ∧ x i ≤ q i - 1)
        have hS : S.Nonempty := by
          obtain ⟨i₀, hi₀⟩ := hall
          exact ⟨i₀, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h ↦ not_lt_of_ge h.2 (hi₀ h.1)⟩⟩
        let i := S.min' hS
        have hi_not : ¬ (p i + 1 ≤ x i ∧ x i ≤ q i - 1) :=
          (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have hj_lt : ∀ j, j < i → p j + 1 ≤ x j ∧ x j ≤ q j - 1 := fun j hji ↦ by
          by_contra hnot
          exact absurd (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))
            (not_le_of_gt hji)
        refine ⟨some (i, decide (q i ≤ x i)), fun j ↦ ?_⟩
        dsimp [boxOf, shiftedSideBox]; split_ifs with hlt heq hge
        · exact hj_lt j hlt
        · subst heq; exact ⟨of_decide_eq_true hge, (hx i).2⟩
        · subst heq; have hge' : ¬ q i ≤ x i := of_decide_eq_false (Bool.eq_false_iff.mpr hge)
          have := (hx i).1; dsimp [q] at hi_not hge'; omega
        · exact hx j
    have hodd : ∀ i b, Odd ((shiftedSideBox R p q hle i b).sideLen i) := fun i b ↦ by
      obtain ⟨m, _⟩ := ht_even i; have := ht_bd i; have := (hRu i).2
      rw [Nat.odd_iff, GenIntRect.sideLen_def]; dsimp [shiftedSideBox]
      simp only [lt_self_iff_false, ↓reduceIte]; cases b <;> dsimp [p, q] <;> omega
    have hcore_spec := exists_rect_coloring_boundary hn coreRect (boxOf_nd none)
    have hside_spec : ∀ i b, ∃ cb : (intLatticeGraph n).EdgeLabeling (RectColor n),
        SatisfiesBoundaryCondition (shiftedSideBox R p q hle i b) cb ∧
          ∀ e, IsNonCoreColor (cb e) :=
      fun i b ↦ exists_rect_coloring_boundary_of_odd hn _ (boxOf_nd (some (i, b))) (hodd i b)
    let colOf : Option (Fin n × Bool) → (intLatticeGraph n).EdgeLabeling (RectColor n)
      | none => hcore_spec.choose | some (i, b) => (hside_spec i b).choose
    refine glue_partition_colorings R hR t none boxOf boxOf_nd boxOf_sub boxOf_disj exists_box
      colOf (fun idx ↦ ?_) (fun idx hne e ↦ ?_) ?_
    · rcases idx with _ | ⟨i, b⟩
      · exact hcore_spec.choose_spec
      · exact (hside_spec i b).choose_spec.1
    · rcases idx with _ | ⟨i, b⟩
      · exact (hne rfl).elim
      · exact (hside_spec i b).choose_spec.2 e
    · ext x; simp only [boxOf, GenIntRect.mem_toSet, mem_rectCoreOpt, coreRect, p, q]
      refine forall_congr' fun i ↦ ?_; have := (hRu i).1
      have hdvd : 2 ∣ R.sideLen i := by rw [hside i]; exact ⟨2 * K + 1, by omega⟩
      have h1 : 1 ≤ R.sideLen i := by rw [hside i]; omega
      exact ⟨fun _ ↦ ⟨hdvd, h1, by omega, by omega⟩, fun ⟨_, _, _, _⟩ ↦ ⟨by omega, by omega⟩⟩

/-- Rectangles of side length $4k + 2$ ($k \ge 0$) admit a $(2n+1)$-edge-coloring satisfying
both the boundary condition and the core condition. -/
theorem exists_rect_coloring_core {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (R : GenIntRect n)
    (hside : ∀ i, R.sideLen i = 4 * k + 2) :
    ∃ c : (intLatticeGraph n).EdgeLabeling (RectColor n),
      SatisfiesBoundaryCondition R c ∧ SatisfiesCoreCondition R c := by
  cases k with
  | zero =>
    have hR : R.IsNondegen := GenIntRect.isNondegen_iff_one_le_sideLen.mpr fun i ↦ by
      rw [hside i]; omega
    obtain ⟨c, hc⟩ := exists_rect_coloring_boundary hn R hR
    refine ⟨c, hc, satisfiesCoreCondition_iff.mpr (satisfiesShiftedCoreCondition_iff.mpr
      ⟨hc.isProper, fun u v h hr hcol ↦ ?_⟩)⟩
    have hin : InRectEdge R u v := (inOrAdjRectEdge_iff.mp hr).elim id fun hadj ↦ False.elim <| by
      obtain ⟨m, hm⟩ := intLatticeGraph_adj_iff_exists_isParallelEdge.mp h
      exact boundaryColor_ne_coreSpecialColor m ((hc.adj_eq h hadj hm).symm.trans hcol)
    have hsub : R.toSet ⊆ rectCoreOpt R 0 := fun x hx ↦ mem_rectCoreOpt.mpr fun i ↦ by
      have := R.natCast_sideLen i; have : R.sideLen i = 2 := hside i; have := hx i
      simp only [Pi.zero_apply]
      exact ⟨⟨1, by omega⟩, by omega, by omega, by omega⟩
    exact ⟨hsub (inRectEdge_iff.mp hin).2.1, hsub (inRectEdge_iff.mp hin).2.2⟩
  | succ k' =>
    obtain ⟨c, hbc, hsc⟩ := exists_rect_coloring_shifted_core hn (k' + 1) R hside 0
      (fun _ ↦ by simp only [Pi.zero_apply]; constructor <;> omega) (fun _ ↦ Even.zero)
    exact ⟨c, hbc, satisfiesCoreCondition_iff.mpr hsc⟩

end RectColoringConstructions

section Witnesses

/-- Non-vacuity witness: $[0, 2] \times [0, 2]$ admits a $5$-coloring satisfying both the
boundary condition and the core condition. -/
lemma exists_two_dim_core_coloring :
    ∃ (R : GenIntRect 2) (c : (intLatticeGraph 2).EdgeLabeling (RectColor 2)),
      R.IsNondegen ∧ SatisfiesBoundaryCondition R c ∧ SatisfiesCoreCondition R c := by
  let R : GenIntRect 2 := ⟨fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ by omega⟩
  obtain ⟨c, hbc, hcc⟩ := exists_rect_coloring_core (n := 2) (by omega) 0 R fun _ ↦ by
    simp [R, GenIntRect.sideLen_def]
  exact ⟨R, c, fun _ ↦ by simp [R], hbc, hcc⟩

/-- Non-vacuity witness: $[0, 1] \times [0, 3]$ admits a $4$-coloring (using only non-core
colors) satisfying the boundary condition. -/
lemma exists_two_dim_odd_noncore_coloring :
    ∃ (R : GenIntRect 2) (c : (intLatticeGraph 2).EdgeLabeling (RectColor 2)),
      R.IsNondegen ∧ SatisfiesBoundaryCondition R c ∧ ∀ e, IsNonCoreColor (c e) := by
  let R : GenIntRect 2 := ⟨fun _ ↦ 0, fun i ↦ if i = 0 then 1 else 3, fun i ↦ by
    split_ifs <;> omega⟩
  have hR : R.IsNondegen := fun i ↦ by dsimp [R]; split_ifs <;> omega
  obtain ⟨c, hbc, hnc⟩ := exists_rect_coloring_boundary_of_odd (by omega) R hR (i₀ := 0)
    (by simp [R, GenIntRect.sideLen_def])
  exact ⟨R, c, hR, hbc, hnc⟩

/-- Non-vacuity witness: $[0, 10] \times [0, 10]$ admits a shifted core coloring with nonzero even
shift $t = (2, 2)$. -/
lemma exists_two_dim_shifted_core_coloring :
    ∃ (R : GenIntRect 2) (c : (intLatticeGraph 2).EdgeLabeling (RectColor 2)),
      R.IsNondegen ∧ SatisfiesBoundaryCondition R c ∧
        SatisfiesShiftedCoreCondition R (fun _ ↦ 2) c := by
  let R : GenIntRect 2 := ⟨fun _ ↦ 0, fun _ ↦ 10, fun _ ↦ by omega⟩
  obtain ⟨c, hbc, hsc⟩ := exists_rect_coloring_shifted_core (by omega) 2 R
    (fun _ ↦ by simp [R, GenIntRect.sideLen_def]) (fun _ ↦ 2)
    (fun _ ↦ by omega) (fun _ ↦ ⟨1, rfl⟩)
  exact ⟨R, c, fun _ ↦ by simp [R], hbc, hsc⟩

/-- Sharpness witness: $[0, 0] \times [0, 1]$ admits no coloring satisfying the boundary
condition (showing nondegeneracy is required). -/
lemma not_satisfiesBoundaryCondition_degen :
    ∃ R : GenIntRect 2, ¬ R.IsNondegen ∧
      ∀ c : (intLatticeGraph 2).EdgeLabeling (RectColor 2), ¬ SatisfiesBoundaryCondition R c := by
  let R : GenIntRect 2 :=
    ⟨0, stdBasisVec 2 1, fun i ↦ by fin_cases i <;> simp [stdBasisVec_apply]⟩
  refine ⟨R, fun h ↦ by have := h 0; simp [R, stdBasisVec_apply] at this, fun c hc ↦ ?_⟩
  have hvx : InRectEdge R 0 (stdBasisVec 2 1) :=
    inRectEdge_iff.mpr ⟨IsParallelEdge.adj (i := 1) (isParallelEdge_iff.mpr (Or.inl (by simp))),
      fun i ↦ by fin_cases i <;> simp [R, stdBasisVec_apply],
      fun i ↦ by fin_cases i <;> simp [R, stdBasisVec_apply]⟩
  have hpar₁ : IsParallelEdge 0 0 (-stdBasisVec 2 0) := isParallelEdge_iff.mpr (Or.inr (by simp))
  have hpar₂ : IsParallelEdge 0 0 (stdBasisVec 2 0) := isParallelEdge_iff.mpr (Or.inl (by simp))
  have hadj₁ : AdjToRectEdge R 0 (-stdBasisVec 2 0) := adjToRectEdge_iff.mpr
    ⟨hpar₁.adj, fun ⟨_, hw⟩ ↦ by have := hw 0; simp [R, stdBasisVec_apply] at this,
      0, stdBasisVec 2 1, hvx, Or.inl rfl⟩
  have hadj₂ : AdjToRectEdge R 0 (stdBasisVec 2 0) := adjToRectEdge_iff.mpr
    ⟨hpar₂.adj, fun ⟨_, hw⟩ ↦ by have := hw 0; simp [R, stdBasisVec_apply] at this,
      0, stdBasisVec 2 1, hvx, Or.inl rfl⟩
  have hcol : c.get 0 (-stdBasisVec 2 0) hpar₁.adj = c.get 0 (stdBasisVec 2 0) hpar₂.adj := by
    rw [hc.adj_eq hpar₁.adj hadj₁ hpar₁, hc.adj_eq hpar₂.adj hadj₂ hpar₂]
  have h0 := congr_fun (hc.isProper.eq_of_eq hpar₁.adj hpar₂.adj
    (InOrAdjRectEdge.of_adj hadj₁) (InOrAdjRectEdge.of_adj hadj₂) hcol) 0
  simp [stdBasisVec_self] at h0

end Witnesses

end Papers.arxiv_2406_02825
