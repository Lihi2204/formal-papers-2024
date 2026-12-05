module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial
public import Papers.arxiv_2406_18932.RLabeling

import PaperLib.Order.SpecialMatching.Basic
import Mathlib.Data.Finset.Max

/-!
# Stanley's Positive $R$-Labeling and Characteristic Polynomial Bridge on `M.Flat`

This module formalizes Stanley's positive $R$-labeling on the lattice of flats `M.Flat` of any
finite matroid `M` (`MR0354473`), together with the bridge identifying the poset invariants
`relRank`, `totalRank`, `posetMu`, `chiPoly`, and `reducedChiPoly` on `M.Flat` with the matroid
invariants `M.rk`, `M.rank`, `M.flatMobius`, `M.charPoly`, and `M.reducedCharPoly`.

## Main declarations

- `Papers.«arxiv-2406.18932».stanleyMatroidLabeling`,
  `Papers.«arxiv-2406.18932».stanleyMatroidLabeling_pos`,
  `Papers.«arxiv-2406.18932».stanleyMatroidLabeling_isPosRLabeling`,
  `Papers.«arxiv-2406.18932».stanleyMatroidLabeling_isRLabeling`: Stanley's positive
  $R$-labeling on `M.Flat`.
- `Papers.«arxiv-2406.18932».relRank_matroidFlat`,
  `Papers.«arxiv-2406.18932».totalRank_matroidFlat`,
  `Papers.«arxiv-2406.18932».posetMu_matroidFlat_eq`,
  `Papers.«arxiv-2406.18932».chiPoly_matroidFlat_eq`,
  `Papers.«arxiv-2406.18932».reducedChiPoly_matroidFlat_eq`: identification of poset-level and
  matroid-level invariants on `M.Flat`.

## Source correspondence

In `24-06_Stu.tex`:

- Lines 193--194 (existence of an $R$-labeling on `M.Flat`, citing `\cite{MR0354473}`):
  `stanleyMatroidLabeling`, `stanleyMatroidLabeling_pos`, `stanleyMatroidLabeling_isPosRLabeling`,
  `stanleyMatroidLabeling_isRLabeling`.
- Line 321 (characteristic and reduced characteristic polynomials of `M.Flat`):
  `relRank_matroidFlat`, `totalRank_matroidFlat`, `posetMu_matroidFlat_eq`,
  `chiPoly_matroidFlat_eq`, `reducedChiPoly_matroidFlat_eq`.

-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. Stanley's Positive $R$-Labeling on `Matroid.Flat` -/

section MatroidFlatRLabeling

private lemma eq_of_le_of_grade_eq {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {x y : P}
    (hxy : x ≤ y) (hg : grade ℕ x = grade ℕ y) : x = y :=
  hxy.eq_or_lt.elim id fun hlt ↦ absurd hg (grade_strictMono hlt).ne

private noncomputable def elemLabel {α : Type*} (M : Matroid α) [M.Finite] (e : α) : ℕ :=
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : DecidablePred (· ∈ M.E) := Classical.decPred _
  if he : e ∈ M.E then (Fintype.equivFin M.E ⟨e, he⟩).1 + 1 else 0

private lemma elemLabel_pos {α : Type*} (M : Matroid α) [M.Finite] {e : α} (he : e ∈ M.E) :
    0 < elemLabel M e := by
  dsimp only [elemLabel]
  rw [dite_eq_left he]
  exact Nat.succ_pos _

private lemma elemLabel_injOn {α : Type*} (M : Matroid α) [M.Finite] :
    Set.InjOn (elemLabel M) M.E := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : DecidablePred (· ∈ M.E) := Classical.decPred _
  intro e₁ he₁ e₂ he₂ heq
  dsimp only [elemLabel] at heq
  rw [dite_eq_left he₁, dite_eq_left he₂, Nat.add_right_cancel_iff] at heq
  exact congrArg Subtype.val ((Fintype.equivFin M.E).injective (Fin.ext heq))

private noncomputable def diffFinset {α : Type*} (M : Matroid α) [M.Finite]
    (F₁ F₂ : M.Flat) : Finset α :=
  (M.set_finite ((F₂ : Set α) \ F₁) (Set.sdiff_subset.trans F₂.subset_ground)).toFinset

private lemma mem_diffFinset_iff {α : Type*} (M : Matroid α) [M.Finite]
    {F₁ F₂ : M.Flat} {e : α} :
    e ∈ diffFinset M F₁ F₂ ↔ e ∈ (F₂ : Set α) \ F₁ :=
  Set.Finite.mem_toFinset _

private lemma diffFinset_nonempty_of_lt {α : Type*} (M : Matroid α) [M.Finite]
    {F₁ F₂ : M.Flat} (hlt : F₁ < F₂) : (diffFinset M F₁ F₂).Nonempty := by
  obtain ⟨e, he₂, he₁⟩ := Set.exists_of_ssubset hlt
  exact ⟨e, (mem_diffFinset_iff M).mpr ⟨he₂, he₁⟩⟩

/-- **Stanley's edge labeling on `M.Flat`**: for a finite matroid `M`, assign to each cover
`F₁ ⋖ F₂` the minimum `1`-based ground-element index of `e ∈ F₂ \ F₁`. -/
noncomputable def stanleyMatroidLabeling {α : Type*} (M : Matroid α) [M.Finite] :
    EdgeLabeling M.Flat :=
  fun F₁ F₂ h ↦
    let _ : DecidableEq ℕ := inferInstance
    ((diffFinset M F₁ F₂).image (elemLabel M)).min'
      ((diffFinset_nonempty_of_lt M h.lt).image _)

/-- `stanleyMatroidLabeling` takes strictly positive values on every covering relation. -/
theorem stanleyMatroidLabeling_pos {α : Type*} (M : Matroid α) [M.Finite]
    {F₁ F₂ : M.Flat} (h : F₁ ⋖ F₂) : 0 < stanleyMatroidLabeling M h := by
  dsimp only [stanleyMatroidLabeling]
  have hmem := Finset.min'_mem ((diffFinset M F₁ F₂).image (elemLabel M))
    ((diffFinset_nonempty_of_lt M h.lt).image _)
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
  rw [← heq]
  exact elemLabel_pos M (F₂.subset_ground ((mem_diffFinset_iff M).mp he).1)

private lemma stanleyMatroidLabeling_le {α : Type*} (M : Matroid α) [M.Finite]
    {F₁ F₂ : M.Flat} (h : F₁ ⋖ F₂) {e : α} (he : e ∈ (F₂ : Set α) \ F₁) :
    stanleyMatroidLabeling M h ≤ elemLabel M e := by
  dsimp only [stanleyMatroidLabeling]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ((mem_diffFinset_iff M).mpr he))

private lemma exists_mem_covBy_eq_stanleyMatroidLabeling {α : Type*} (M : Matroid α) [M.Finite]
    {F₁ F₂ : M.Flat} (h : F₁ ⋖ F₂) :
    ∃ e ∈ (F₂ : Set α) \ F₁, stanleyMatroidLabeling M h = elemLabel M e := by
  dsimp only [stanleyMatroidLabeling]
  have hmem := Finset.min'_mem ((diffFinset M F₁ F₂).image (elemLabel M))
    ((diffFinset_nonempty_of_lt M h.lt).image _)
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨e, (mem_diffFinset_iff M).mp he, heq.symm⟩

private noncomputable def minDiffElem {α : Type*} (M : Matroid α) [M.Finite]
    (H G : M.Flat) (hHG : H < G) : α :=
  (Finset.exists_min_image (diffFinset M H G) (elemLabel M)
    (diffFinset_nonempty_of_lt M hHG)).choose

private lemma minDiffElem_mem {α : Type*} (M : Matroid α) [M.Finite]
    (H G : M.Flat) (hHG : H < G) : minDiffElem M H G hHG ∈ (G : Set α) \ H :=
  (mem_diffFinset_iff M).mp (Finset.exists_min_image (diffFinset M H G) (elemLabel M)
    (diffFinset_nonempty_of_lt M hHG)).choose_spec.1

private lemma minDiffElem_le {α : Type*} (M : Matroid α) [M.Finite]
    (H G : M.Flat) (hHG : H < G) {x : α} (hx : x ∈ (G : Set α) \ H) :
    elemLabel M (minDiffElem M H G hHG) ≤ elemLabel M x :=
  (Finset.exists_min_image (diffFinset M H G) (elemLabel M)
    (diffFinset_nonempty_of_lt M hHG)).choose_spec.2 x ((mem_diffFinset_iff M).mpr hx)

private noncomputable def greedyFlat {α : Type*} (M : Matroid α) [M.Finite]
    (F G : M.Flat) : ℕ → M.Flat
  | 0 => F
  | i + 1 =>
    let H := greedyFlat M F G i
    let _ : Decidable (H < G) := Classical.dec _
    if hHG : H < G then Matroid.Flat.ofClosure M (insert (minDiffElem M H G hHG) H)
    else G

private lemma greedyFlat_covBy {α : Type*} (M : Matroid α) [M.Finite] {H G : M.Flat}
    (hHG : H < G) : H ⋖ Matroid.Flat.ofClosure M (insert (minDiffElem M H G hHG) H) := by
  have hmin := minDiffElem_mem M H G hHG
  rw [Matroid.Flat.covBy_iff_exists]
  refine ⟨minDiffElem M H G hHG, ?_, rfl⟩
  rw [Matroid.Flat.coe_ofClosure]
  exact ⟨M.mem_closure_of_mem' (Set.mem_insert _ _) (G.subset_ground hmin.1), hmin.2⟩

private lemma greedyFlat_le_and_grade {α : Type*} (M : Matroid α) [M.Finite]
    {F G : M.Flat} (hFG : F ≤ G) :
    ∀ i : ℕ, i ≤ grade ℕ G - grade ℕ F →
      greedyFlat M F G i ≤ G ∧ grade ℕ (greedyFlat M F G i) = grade ℕ F + i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨hFG, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨hm_le, hm_gr⟩ := ih (by omega)
    have hm_lt : greedyFlat M F G m < G :=
      hm_le.eq_or_lt.elim (fun heq ↦ by exfalso; rw [heq] at hm_gr; omega) id
    have hstep : greedyFlat M F G (m + 1) =
        Matroid.Flat.ofClosure M (insert (minDiffElem M _ G hm_lt) (greedyFlat M F G m)) :=
      dite_eq_left hm_lt
    have hcov : greedyFlat M F G m ⋖ greedyFlat M F G (m + 1) :=
      hstep ▸ greedyFlat_covBy M hm_lt
    have hmin := minDiffElem_mem M (greedyFlat M F G m) G hm_lt
    have hle' : greedyFlat M F G (m + 1) ≤ G := by
      rw [hstep, Matroid.Flat.ofClosure_le_iff]
      exact Set.inter_subset_left.trans (Set.insert_subset hmin.1 hm_le)
    have hg := Nat.covBy_iff_add_one_eq.mp (CovBy.grade (𝕆 := ℕ) hcov)
    exact ⟨hle', by omega⟩

private noncomputable def greedyChain {α : Type*} (M : Matroid α) [M.Finite]
    {F G : M.Flat} (hFG : F ≤ G) : IntervalMaxChain M.Flat F G :=
  ⟨fun i ↦ greedyFlat M F G i.1,
   rfl,
   by
     obtain ⟨hle, hgr⟩ := greedyFlat_le_and_grade M hFG (grade ℕ G - grade ℕ F) le_rfl
     have := grade_mono (𝕆 := ℕ) hFG
     dsimp only
     exact eq_of_le_of_grade_eq hle (by omega),
   fun i ↦ by
     obtain ⟨hm_le, hm_gr⟩ := greedyFlat_le_and_grade M hFG i.1 (by omega)
     have hm_lt : greedyFlat M F G i.1 < G :=
       hm_le.eq_or_lt.elim (fun heq ↦ by exfalso; rw [heq] at hm_gr; omega) id
     change greedyFlat M F G i.1 ⋖ greedyFlat M F G (i.1 + 1)
     have hstep : greedyFlat M F G (i.1 + 1) =
         Matroid.Flat.ofClosure M (insert (minDiffElem M _ G hm_lt) (greedyFlat M F G i.1)) :=
       dite_eq_left hm_lt
     exact hstep ▸ greedyFlat_covBy M hm_lt⟩

private lemma greedyChain_edgeLabel {α : Type*} (M : Matroid α) [M.Finite]
    {F G : M.Flat} (hFG : F ≤ G) (i : Fin (grade ℕ G - grade ℕ F))
    (hlt : greedyFlat M F G i.1 < G) :
    (greedyChain M hFG).edgeLabel (stanleyMatroidLabeling M) i =
      elemLabel M (minDiffElem M (greedyFlat M F G i.1) G hlt) := by
  rw [IntervalMaxChain.edgeLabel_def]
  have hcov := (greedyChain M hFG).2.2.2 i
  have hmem := minDiffElem_mem M (greedyFlat M F G i.1) G hlt
  have hstep : greedyFlat M F G (i.1 + 1) =
      Matroid.Flat.ofClosure M (insert (minDiffElem M _ G hlt) (greedyFlat M F G i.1)) :=
    dite_eq_left hlt
  have hmem' : minDiffElem M (greedyFlat M F G i.1) G hlt ∈
      ((greedyChain M hFG).1 i.succ : Set α) \ (greedyChain M hFG).1 i.castSucc := by
    change minDiffElem M (greedyFlat M F G i.1) G hlt ∈
      (greedyFlat M F G (i.1 + 1) : Set α) \ greedyFlat M F G i.1
    rw [hstep, Matroid.Flat.coe_ofClosure]
    exact ⟨M.mem_closure_of_mem' (Set.mem_insert _ _) (G.subset_ground hmem.1), hmem.2⟩
  refine le_antisymm (stanleyMatroidLabeling_le M hcov hmem') ?_
  obtain ⟨e, he, heq⟩ := exists_mem_covBy_eq_stanleyMatroidLabeling M hcov
  rw [heq]
  have hle' : (greedyChain M hFG).1 i.succ ≤ G := (greedyChain M hFG).mem_Icc i.succ |>.2
  exact minDiffElem_le M _ G hlt ⟨hle' he.1, he.2⟩

private lemma greedyChain_isWeaklyInc {α : Type*} (M : Matroid α) [M.Finite]
    {F G : M.Flat} (hFG : F ≤ G) :
    (greedyChain M hFG).IsWeaklyInc (stanleyMatroidLabeling M) := by
  rw [IntervalMaxChain.isWeaklyInc_iff_adj]
  rintro ⟨i, hi⟩
  have hlt1 : greedyFlat M F G i < G := by
    obtain ⟨hle1, hgr1⟩ := greedyFlat_le_and_grade M hFG i (by omega)
    exact hle1.eq_or_lt.elim (fun heq ↦ by exfalso; rw [heq] at hgr1; omega) id
  have hlt2 : greedyFlat M F G (i + 1) < G := by
    obtain ⟨hle2, hgr2⟩ := greedyFlat_le_and_grade M hFG (i + 1) (by omega)
    exact hle2.eq_or_lt.elim (fun heq ↦ by exfalso; rw [heq] at hgr2; omega) id
  rw [greedyChain_edgeLabel M hFG ⟨i, Nat.lt_of_lt_pred hi⟩ hlt1,
    greedyChain_edgeLabel M hFG ⟨i + 1, Nat.add_lt_of_lt_sub hi⟩ hlt2]
  have hcov : greedyFlat M F G i ≤ greedyFlat M F G (i + 1) :=
    ((greedyChain M hFG).2.2.2 ⟨i, Nat.lt_of_lt_pred hi⟩).le
  have hmem2 := minDiffElem_mem M (greedyFlat M F G (i + 1)) G hlt2
  exact minDiffElem_le M _ G hlt1 ⟨hmem2.1, fun h ↦ hmem2.2 (hcov h)⟩

private lemma exists_mem_diff_covBy_of_mem_sdiff {α : Type*} {M : Matroid α} [M.Finite]
    {F G : M.Flat} (c : IntervalMaxChain M.Flat F G) (j : Fin (grade ℕ G - grade ℕ F))
    {x : α} (hxG : x ∈ (G : Set α)) (hxj : x ∉ (c.1 j.castSucc : Set α)) :
    ∃ m : Fin (grade ℕ G - grade ℕ F), j.1 ≤ m.1 ∧
      x ∈ (c.1 m.succ : Set α) \ c.1 m.castSucc := by
  classical
  rcases j with ⟨j, hj⟩
  dsimp only at *
  have hex : ∃ n : ℕ, ∃ hn : n ≤ grade ℕ G - grade ℕ F,
      j ≤ n ∧ x ∈ (c.1 ⟨n, Nat.lt_succ_of_le hn⟩ : Set α) :=
    ⟨grade ℕ G - grade ℕ F, le_rfl, hj.le, c.apply_last.symm ▸ hxG⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀, hj_le, hx_in⟩ := Nat.find_spec hex
  have hn₀_pos : j < n₀ :=
    hj_le.eq_or_lt.elim (fun h ↦ by
      have hcast : (⟨n₀, Nat.lt_succ_of_le hn₀⟩ : Fin (grade ℕ G - grade ℕ F + 1)) =
          (⟨j, hj⟩ : Fin (grade ℕ G - grade ℕ F)).castSucc := Fin.ext h.symm
      exact absurd ((congrArg (fun k ↦ (c.1 k : Set α)) hcast) ▸ hx_in) hxj) id
  have hpred_not : x ∉ (c.1 ⟨n₀ - 1, by omega⟩ : Set α) := fun hx_prev ↦
    Nat.find_min hex (by omega) ⟨by omega, by omega, hx_prev⟩
  refine ⟨⟨n₀ - 1, by omega⟩, by dsimp only; omega, ?_⟩
  have h1 : c.1 (⟨n₀ - 1, by omega⟩ : Fin (grade ℕ G - grade ℕ F)).succ =
      c.1 ⟨n₀, Nat.lt_succ_of_le hn₀⟩ :=
    congrArg c.1 (Fin.ext (by simp only [Fin.val_succ]; omega))
  have h2 : c.1 (⟨n₀ - 1, by omega⟩ : Fin (grade ℕ G - grade ℕ F)).castSucc =
      c.1 ⟨n₀ - 1, by omega⟩ := rfl
  rw [h1, h2]
  exact ⟨hx_in, hpred_not⟩

/-- **Stanley's Theorem for Geometric Lattices**: `stanleyMatroidLabeling M` is a positive
$R$-labeling on the lattice of flats `M.Flat` of any finite matroid `M`. -/
theorem stanleyMatroidLabeling_isPosRLabeling {α : Type*} (M : Matroid α) [M.Finite] :
    IsPosRLabeling M.Flat (stanleyMatroidLabeling M) := by
  rw [isPosRLabeling_def, isRLabeling_def]
  refine ⟨fun F G hFG ↦ ?_, fun _ _ hcov ↦ stanleyMatroidLabeling_pos M hcov⟩
  refine ⟨greedyChain M hFG, greedyChain_isWeaklyInc M hFG, fun c hc ↦ ?_⟩
  have hc_eq : ∀ (k : ℕ) (hk : k ≤ grade ℕ G - grade ℕ F),
      c.1 ⟨k, Nat.lt_succ_of_le hk⟩ = greedyFlat M F G k := by
    intro k
    induction k with
    | zero => intro _; exact c.apply_zero
    | succ m ih =>
      intro hm
      have hm_lt : m < grade ℕ G - grade ℕ F := by omega
      have ih' := ih hm_lt.le
      let j : Fin (grade ℕ G - grade ℕ F) := ⟨m, hm_lt⟩
      have hc_m : c.1 j.castSucc = greedyFlat M F G m := ih'
      have hc_m_coe : (c.1 j.castSucc : Set α) = (greedyFlat M F G m : Set α) :=
        congrArg SetLike.coe hc_m
      have hcov : c.1 j.castSucc ⋖ c.1 j.succ := c.covBy j
      obtain ⟨e, he_diff, he_eq⟩ := exists_mem_covBy_eq_stanleyMatroidLabeling M hcov
      have hle_c : c.1 j.castSucc < G := by
        have hgr := c.grade_apply j.castSucc
        simp only [Fin.val_castSucc] at hgr
        dsimp only [j] at hgr
        have hle := (c.mem_Icc j.castSucc).2
        have := grade_mono (𝕆 := ℕ) hFG
        exact hle.eq_or_lt.elim (fun heq ↦ by exfalso; rw [heq] at hgr; omega) id
      have hlt_greedy : greedyFlat M F G m < G := hc_m ▸ hle_c
      have he_min : ∀ x ∈ (G : Set α) \ c.1 j.castSucc, elemLabel M e ≤ elemLabel M x := by
        intro x ⟨hxG, hxj⟩
        obtain ⟨m', hm'_ge, hxm'⟩ := exists_mem_diff_covBy_of_mem_sdiff c j hxG hxj
        have hlab_le : c.edgeLabel (stanleyMatroidLabeling M) j ≤
            c.edgeLabel (stanleyMatroidLabeling M) m' :=
          (IntervalMaxChain.isWeaklyInc_def.mp hc) hm'_ge
        simp only [IntervalMaxChain.edgeLabel_def] at hlab_le
        exact he_eq ▸ hlab_le.trans (stanleyMatroidLabeling_le M (c.2.2.2 m') hxm')
      have he_mem_G : e ∈ (G : Set α) \ greedyFlat M F G m :=
        hc_m_coe ▸ ⟨(c.mem_Icc j.succ).2 he_diff.1, he_diff.2⟩
      have hmin_mem : minDiffElem M (greedyFlat M F G m) G hlt_greedy ∈
          (G : Set α) \ c.1 j.castSucc :=
        hc_m_coe.symm ▸ minDiffElem_mem M _ G hlt_greedy
      have hlab_eq :
          elemLabel M e = elemLabel M (minDiffElem M (greedyFlat M F G m) G hlt_greedy) :=
        le_antisymm (he_min _ hmin_mem) (minDiffElem_le M _ G hlt_greedy he_mem_G)
      have he_eq_min : e = minDiffElem M (greedyFlat M F G m) G hlt_greedy :=
        elemLabel_injOn M (G.subset_ground he_mem_G.1)
          (G.subset_ground (hc_m_coe ▸ hmin_mem).1) hlab_eq
      have hcl : M.closure (insert e (c.1 j.castSucc : Set α)) = (c.1 j.succ : Set α) :=
        (Matroid.Flat.covBy_iff.mp hcov).2 e he_diff
      have hsucc_eq : c.1 ⟨m + 1, Nat.lt_succ_of_le hm⟩ = c.1 j.succ := rfl
      have hsucc : c.1 ⟨m + 1, Nat.lt_succ_of_le hm⟩ =
          Matroid.Flat.ofClosure M (insert e (c.1 j.castSucc : Set α)) :=
        SetLike.coe_injective (by rw [hsucc_eq, Matroid.Flat.coe_ofClosure, hcl])
      rw [hsucc, he_eq_min, hc_m_coe]
      symm
      dsimp only [greedyFlat]
      exact dite_eq_left hlt_greedy
  exact IntervalMaxChain.ext (funext fun ⟨k, hk⟩ ↦ hc_eq k (Nat.lt_succ_iff.mp hk))

/-- `stanleyMatroidLabeling M` is an $R$-labeling on `M.Flat`. -/
theorem stanleyMatroidLabeling_isRLabeling {α : Type*} (M : Matroid α) [M.Finite] :
    IsRLabeling M.Flat (stanleyMatroidLabeling M) :=
  (stanleyMatroidLabeling_isPosRLabeling M).isRLabeling

end MatroidFlatRLabeling

/-! ### 2. Characteristic Polynomial Bridge on `M.Flat` -/

section MatroidCharPolyBridge

/-- Relative rank of a flat `F : M.Flat` equals its matroid subset rank `M.rk (F : Set α)`. -/
theorem relRank_matroidFlat {α : Type*} (M : Matroid α) [Matroid.RankFinite M] (F : M.Flat) :
    relRank F = M.rk (F : Set α) := by
  have hbot : grade ℕ (⊥ : M.Flat) = 0 := by
    rw [Matroid.Flat.grade_nat_eq_rk, Matroid.Flat.coe_bot, Matroid.loops,
      Matroid.rk_closure_eq, Matroid.rk_empty]
  rw [relRank_eq_grade hbot, Matroid.Flat.grade_nat_eq_rk]

/-- Total rank of `M.Flat` equals `M.rank`. -/
theorem totalRank_matroidFlat {α : Type*} (M : Matroid α) [Matroid.RankFinite M] :
    totalRank M.Flat = M.rank := by
  rw [← relRank_top, relRank_matroidFlat, Matroid.Flat.coe_top, Matroid.rk_ground]

/-- `posetMu` on `M.Flat` agrees with `Matroid.flatMobius`. -/
theorem posetMu_matroidFlat_eq {α : Type*} (M : Matroid α) [M.Finite] (G F : M.Flat) :
    posetMu G F = M.flatMobius G F := by
  classical
  rw [posetMu_eq_mu, Matroid.flatMobius_def]

/-- Bridge identifying the poset characteristic polynomial `chiPoly M.Flat` with `M.charPoly`
for finite loopless matroids. -/
theorem chiPoly_matroidFlat_eq {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] :
    chiPoly M.Flat = M.charPoly := by
  classical
  let instFT : Fintype M.Flat := Fintype.ofFinite M.Flat
  let _ := instFT
  rw [chiPoly_eq_sum, Matroid.charPoly_eq_finsum_flat, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [posetMu_matroidFlat_eq, totalRank_matroidFlat, relRank_matroidFlat]

/-- Bridge identifying the poset reduced characteristic polynomial `reducedChiPoly M.Flat` with
`M.reducedCharPoly` for finite loopless matroids. -/
theorem reducedChiPoly_matroidFlat_eq {α : Type*} (M : Matroid α) [M.Finite] [M.Loopless] :
    reducedChiPoly M.Flat = M.reducedCharPoly := by
  rw [reducedChiPoly_def, chiPoly_matroidFlat_eq, Matroid.reducedCharPoly_def]

end MatroidCharPolyBridge

end Papers.arxiv_2406_18932
