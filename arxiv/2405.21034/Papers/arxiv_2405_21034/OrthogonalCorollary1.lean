module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.OrthogonalCoreClip

import Papers.arxiv_2405_21034.OrthogonalUncross
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm

/-!
# Boundary-Ordered Shortest Watchman Routes (Corollary 1 / `lem:shortest`, Section 3)

This module proves **Corollary 1** (`main.tex:73-76`): for any
subset `C` of essential cuts in a simple orthogonal polygon `P` with anchor `s ∈ ∂P`, any
rectilinear tour visiting `C` is dominated in length by a shortest chained rectilinear tour
visiting the cuts of `C` in the strict cyclic order in which they appear around `∂P \ {s}`.

The proof combines:
1. **Core clipping** (`OrthogonalCoreClip.clip_rectilinearTour_to_core`): eliminating pocket
   excursions while keeping all visited essential cuts and not increasing tour length.
2. **Unit-circle perimeter uncrossing**: minimizing the Euclidean perimeter of the lifted
   `(r + 1)`-gon on `S¹` over all achievable cut-visitation permutations; any crossing pair of
   tour chords triggers `polygonRegion_four_point_crossing` on the closest-point cut tails,
   yielding an intersection point where reversing the subloop preserves rectilinear length while
   strictly decreasing the unit-circle perimeter.

## Main definitions
* `l1GeodesicOpenChainEDist`, `l1GeodesicChainEDist`: sum of consecutive `l1GeodesicEDist`s along
  an ordered contact-point chain `s → p₀ → ⋯ → p_{r-1} → s`.

## Main results
* `exists_ordered_cut_tour_le`: **Corollary 1** (single-tour form) — any rectilinear tour visiting
  `C` has length at least the L1 geodesic chain through contact points on `C` in strict boundary
  order, attained by a rectilinear tour in `polygonRegion P`.
* `exists_ordered_cut_routes_le`: **Corollary 1** (`k`-robot form) — any `k`-robot rectilinear
  watchman routes can be replaced by boundary-ordered chained routes of no greater length covering
  every essential cut.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-! ### Part 1: `RealizesPerm`, Initial Realization, Block Reversal & Uncrossing -/

/-- The `j`-th waypoint of a cyclic tour `(s, w (π 0), ..., w (π (r - 1)), s)`. -/
private def tourVert (s : ℂ) {r : ℕ} (w : Fin r → ℂ) (π : Equiv.Perm (Fin r))
    (j : Fin (r + 2)) : ℂ :=
  if h0 : j.1 = 0 then s
  else if hr : j.1 = r + 1 then s
  else w (π ⟨j.1 - 1, by omega⟩)

/-- A permutation `π : Equiv.Perm (Fin r)` is realizable inside `X` with total length `≤ L` if
there exist `r + 1` rectilinear segments inside `polygonRegion P` joining consecutive waypoints of
`(s, w (π 0), ..., w (π (r - 1)), s)` with images in `X` and total length `≤ L`. -/
private def RealizesPerm (P : SimplePolygon ℝ ℂ) (s : ℂ) {r : ℕ}
    (w : Fin r → ℂ) (X : Set ℂ) (L : ℝ) (π : Equiv.Perm (Fin r)) : Prop :=
  ∃ seg : (j : Fin (r + 1)) →
      RectilinearPath (polygonRegion P) (tourVert s w π j.castSucc) (tourVert s w π j.succ),
    (∀ j, (seg j).image ⊆ X) ∧ (∑ j : Fin (r + 1), (seg j).length) ≤ L

/-- Every `RectilinearPath R a b` visiting `w : Fin r → ℂ` splits into `r + 1` consecutive
rectilinear segments realizing some permutation `π : Equiv.Perm (Fin r)` with exact total length
`γ.length` and all images contained in `γ.image`. -/
private lemma exists_perm_chain_of_rectilinearPath {R : Set ℂ} :
    ∀ (r : ℕ) (a b : ℂ) (γ : RectilinearPath R a b) (w : Fin r → ℂ),
      (∀ k : Fin r, w k ∈ γ.image) →
      ∃ (π : Equiv.Perm (Fin r)),
        let v : Fin (r + 2) → ℂ := fun j ↦
          if h0 : j.1 = 0 then a else if hr : j.1 = r + 1 then b else w (π ⟨j.1 - 1, by omega⟩)
        ∃ seg : (j : Fin (r + 1)) → RectilinearPath R (v j.castSucc) (v j.succ),
          (∀ j, (seg j).image ⊆ γ.image) ∧ (∑ j : Fin (r + 1), (seg j).length) = γ.length := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro a b γ w hw
    cases r with
    | zero =>
      let v0 : Fin 2 → ℂ := fun j ↦
        if h0 : j.1 = 0 then a else if hr : j.1 = 1 then b
        else w (Equiv.refl _ ⟨j.1 - 1, by omega⟩)
      have hcast_img : ∀ {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (p : RectilinearPath R a₁ b₁), (ha ▸ hb ▸ p : RectilinearPath R a₂ b₂).image =
            p.image := by
        rintro _ _ _ _ rfl rfl p; rfl
      have hcast_len : ∀ {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (p : RectilinearPath R a₁ b₁), (ha ▸ hb ▸ p : RectilinearPath R a₂ b₂).length =
            p.length := by
        rintro _ _ _ _ rfl rfl p; rfl
      let seg0 : (j : Fin 1) → RectilinearPath R (v0 j.castSucc) (v0 j.succ) := fun j ↦
        have h1 : a = v0 j.castSucc := by dsimp only [v0]; simp
        have h2 : b = v0 j.succ := by dsimp only [v0]; simp
        h1 ▸ h2 ▸ γ
      refine ⟨Equiv.refl _, seg0, fun j ↦ ?_, ?_⟩
      · dsimp only [seg0]; rw [hcast_img]
      · simp only [seg0, hcast_len]; exact Fin.sum_univ_one _
    | succ m =>
      classical
      obtain ⟨γ₁, γ₂, h12_img, h12_len⟩ := rectilinearPath_split_with_image γ (hw 0)
      let I₁ : Finset (Fin m) := Finset.univ.filter (fun k ↦ w k.succ ∈ γ₁.image)
      let I₂ : Finset (Fin m) := Finset.univ \ I₁
      let r₁ := I₁.card
      let r₂ := I₂.card
      have hr_sum : r₁ + r₂ = m := by
        have hdisj : Disjoint I₁ I₂ := Finset.disjoint_sdiff
        have hun : I₁ ∪ I₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I₁)
        have := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin] at this
        exact this.symm
      let e₁ : Fin r₁ ≃ { k : Fin m // k ∈ I₁ } := (Fintype.equivFinOfCardEq (by simp [r₁])).symm
      let e₂ : Fin r₂ ≃ { k : Fin m // k ∈ I₂ } := (Fintype.equivFinOfCardEq (by simp [r₂])).symm
      let w₁ : Fin r₁ → ℂ := fun i ↦ w (e₁ i).1.succ
      let w₂ : Fin r₂ → ℂ := fun i ↦ w (e₂ i).1.succ
      have hw₁ : ∀ i : Fin r₁, w₁ i ∈ γ₁.image := fun i ↦ (Finset.mem_filter.mp (e₁ i).2).2
      have hw₂ : ∀ i : Fin r₂, w₂ i ∈ γ₂.image := fun i ↦ by
        have hnot1 : w (e₂ i).1.succ ∉ γ₁.image := fun h ↦
          (Finset.mem_sdiff.mp (e₂ i).2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact (h12_img ▸ hw (e₂ i).1.succ).resolve_left hnot1
      obtain ⟨π₁, seg₁, hseg₁_img, hseg₁_len⟩ := ih r₁ (by omega) a (w 0) γ₁ w₁ hw₁
      obtain ⟨π₂, seg₂, hseg₂_img, hseg₂_len⟩ := ih r₂ (by omega) (w 0) b γ₂ w₂ hw₂
      -- Assemble combined permutation `π : Equiv.Perm (Fin (m + 1))` placing `I₁` (`π₁`), then `0`,
      -- then `I₂` (`π₂`)!
      let toF : Fin (m + 1) → Fin (m + 1) := fun k ↦
        if h1 : k.1 < r₁ then (e₁ (π₁ ⟨k.1, h1⟩)).1.succ
        else if h2 : k.1 = r₁ then 0
        else (e₂ (π₂ ⟨k.1 - r₁ - 1, by omega⟩)).1.succ
      have htoF_inj : Function.Injective toF := by
        intro x y hxy
        dsimp only [toF] at hxy
        by_cases hx1 : x.1 < r₁ <;> by_cases hy1 : y.1 < r₁
        · simp only [hx1, hy1, ↓reduceDIte] at hxy
          have hp := π₁.injective (e₁.injective (Subtype.ext (Fin.succ_injective m hxy)))
          have hv := congrArg Fin.val hp
          exact Fin.ext hv
        · by_cases hy2 : y.1 = r₁
          · simp only [hx1, hy2, lt_irrefl, ↓reduceDIte] at hxy
            exact absurd hxy (Fin.succ_ne_zero _)
          · simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
            have hsucc := Fin.succ_injective m hxy
            have hmem1 := (e₁ (π₁ ⟨x.1, hx1⟩)).2
            have hmem2 := (e₂ (π₂ ⟨y.1 - r₁ - 1, by omega⟩)).2
            exact absurd (hsucc ▸ hmem1) (Finset.mem_sdiff.mp hmem2).2
        · by_cases hx2 : x.1 = r₁
          · simp only [hx2, hy1, lt_irrefl, ↓reduceDIte] at hxy
            exact absurd hxy.symm (Fin.succ_ne_zero _)
          · simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
            have hsucc := Fin.succ_injective m hxy
            have hmem1 := (e₁ (π₁ ⟨y.1, hy1⟩)).2
            have hmem2 := (e₂ (π₂ ⟨x.1 - r₁ - 1, by omega⟩)).2
            exact absurd (hsucc.symm ▸ hmem1) (Finset.mem_sdiff.mp hmem2).2
        · by_cases hx2 : x.1 = r₁ <;> by_cases hy2 : y.1 = r₁
          · exact Fin.ext (by omega)
          · simp only [hx2, hy1, hy2, lt_irrefl, ↓reduceDIte] at hxy
            exact absurd hxy.symm (Fin.succ_ne_zero _)
          · simp only [hx1, hx2, hy2, lt_irrefl, ↓reduceDIte] at hxy
            exact absurd hxy (Fin.succ_ne_zero _)
          · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
            have hp := π₂.injective (e₂.injective (Subtype.ext (Fin.succ_injective m hxy)))
            have hv : x.1 - r₁ - 1 = y.1 - r₁ - 1 := congrArg Fin.val hp
            exact Fin.ext (by omega)
      let π : Equiv.Perm (Fin (m + 1)) :=
        Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
      let v : Fin (m + 3) → ℂ := fun j ↦
        if h0 : j.1 = 0 then a else if hr : j.1 = m + 2 then b else w (π ⟨j.1 - 1, by omega⟩)
      let v₁ : Fin (r₁ + 2) → ℂ := fun j ↦
        if h0 : j.1 = 0 then a else if hr : j.1 = r₁ + 1 then w 0 else w₁ (π₁ ⟨j.1 - 1, by omega⟩)
      let v₂ : Fin (r₂ + 2) → ℂ := fun j ↦
        if h0 : j.1 = 0 then w 0 else if hr : j.1 = r₂ + 1 then b else w₂ (π₂ ⟨j.1 - 1, by omega⟩)
      have hv_left : ∀ (k : ℕ) (hk : k ≤ r₁ + 1), v ⟨k, by omega⟩ = v₁ ⟨k, by omega⟩ :=
        fun k hk ↦ by
        dsimp only [v, v₁, π, w₁]
        by_cases h0 : k = 0
        · simp [h0]
        · by_cases h1 : k = r₁ + 1
          · subst h1
            have hne_m : r₁ + 1 ≠ m + 2 := by omega
            simp only [h0, hne_m, ↓reduceDIte, Equiv.ofBijective_apply]
            dsimp only [toF]
            simp only [Nat.add_sub_cancel, lt_irrefl, ↓reduceDIte]
          · have hne_m : k ≠ m + 2 := by omega
            have hlt_r1 : k - 1 < r₁ := by omega
            simp only [h0, h1, hne_m, ↓reduceDIte, Equiv.ofBijective_apply]
            dsimp only [toF]
            simp only [hlt_r1, ↓reduceDIte]
      have hv_right : ∀ (k : ℕ) (hk : k ≤ r₂ + 1), v ⟨r₁ + 1 + k, by omega⟩ = v₂ ⟨k, by omega⟩ :=
        fun k hk ↦ by
        dsimp only [v, v₂, π, w₂]
        by_cases h0 : k = 0
        · subst h0
          have hne0 : r₁ + 1 ≠ 0 := by omega
          have hne_m : r₁ + 1 ≠ m + 2 := by omega
          simp only [add_zero, hne0, hne_m, ↓reduceDIte, Equiv.ofBijective_apply]
          dsimp only [toF]
          simp only [Nat.add_sub_cancel, lt_irrefl, ↓reduceDIte]
        · by_cases h1 : k = r₂ + 1
          · subst h1
            have heq_m : r₁ + 1 + (r₂ + 1) = m + 2 := by omega
            have hne_m0 : m + 2 ≠ 0 := by omega
            simp only [h0, heq_m, hne_m0, ↓reduceDIte]
          · have hne0 : r₁ + 1 + k ≠ 0 := by omega
            have hne_m : r₁ + 1 + k ≠ m + 2 := by omega
            have hlt_r1 : ¬ r₁ + 1 + k - 1 < r₁ := by omega
            have hne_r1 : r₁ + 1 + k - 1 ≠ r₁ := by omega
            have hsub : r₁ + 1 + k - 1 - r₁ - 1 = k - 1 := by omega
            simp only [h0, h1, hne0, hne_m, ↓reduceDIte, Equiv.ofBijective_apply]
            dsimp only [toF]
            simp only [hlt_r1, hne_r1, ↓reduceDIte, hsub]
      let seg : (j : Fin (m + 2)) → RectilinearPath R (v j.castSucc) (v j.succ) := fun j ↦
        if hj : j.1 < r₁ + 1 then
          have ha_eq : v₁ ⟨j.1, by omega⟩ = v j.castSucc := (hv_left j.1 (by omega)).symm
          have hb_eq : v₁ ⟨j.1 + 1, by omega⟩ = v j.succ := (hv_left (j.1 + 1) (by omega)).symm
          ha_eq ▸ hb_eq ▸ seg₁ ⟨j.1, hj⟩
        else
          have ha_eq : v₂ ⟨j.1 - (r₁ + 1), by omega⟩ = v j.castSucc := by
            have := (hv_right (j.1 - (r₁ + 1)) (by omega)).symm
            have hid : (⟨r₁ + 1 + (j.1 - (r₁ + 1)), by omega⟩ : Fin (m + 3)) = j.castSucc :=
              Fin.ext (by simp; omega)
            rwa [hid] at this
          have hb_eq : v₂ ⟨j.1 - (r₁ + 1) + 1, by omega⟩ = v j.succ := by
            have := (hv_right (j.1 - (r₁ + 1) + 1) (by omega)).symm
            have hid : (⟨r₁ + 1 + (j.1 - (r₁ + 1) + 1), by omega⟩ : Fin (m + 3)) = j.succ :=
              Fin.ext (by simp; omega)
            rwa [hid] at this
          ha_eq ▸ hb_eq ▸ seg₂ ⟨j.1 - (r₁ + 1), by omega⟩
      have hseg_cast_img : ∀ {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (p : RectilinearPath R a₁ b₁), (ha ▸ hb ▸ p : RectilinearPath R a₂ b₂).image =
            p.image := by
        rintro _ _ _ _ rfl rfl p; rfl
      have hseg_cast_len : ∀ {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
          (p : RectilinearPath R a₁ b₁), (ha ▸ hb ▸ p : RectilinearPath R a₂ b₂).length =
            p.length := by
        rintro _ _ _ _ rfl rfl p; rfl
      refine ⟨π, seg, fun j ↦ ?_, ?_⟩
      · by_cases hj : j.1 < r₁ + 1
        · simp only [seg, hj, ↓reduceDIte, hseg_cast_img]
          exact (hseg₁_img ⟨j.1, hj⟩).trans (h12_img ▸ subset_union_left)
        · simp only [seg, hj, ↓reduceDIte, hseg_cast_img]
          exact (hseg₂_img ⟨j.1 - (r₁ + 1), by omega⟩).trans (h12_img ▸ subset_union_right)
      · have hsum_split : ∑ j : Fin (m + 2), (seg j).length =
            (∑ j : Fin (r₁ + 1), (seg₁ j).length) + (∑ j : Fin (r₂ + 1), (seg₂ j).length) := by
          let eFin : Fin (r₁ + 1) ⊕ Fin (r₂ + 1) ≃ Fin (m + 2) :=
            (finSumFinEquiv).trans (finCongr (by omega))
          rw [← Equiv.sum_comp eFin, Fintype.sum_sum_type]
          congr 1
          · apply Finset.sum_congr rfl; intro j _
            have hv : (eFin (Sum.inl j)).1 = j.1 := by simp [eFin]
            have hlt : (eFin (Sum.inl j)).1 < r₁ + 1 := by omega
            simp only [seg, hlt, ↓reduceDIte, hseg_cast_len]
            congr 1
          · apply Finset.sum_congr rfl; intro j _
            have hv : (eFin (Sum.inr j)).1 = r₁ + 1 + j.1 := by simp [eFin]
            have hge : ¬ (eFin (Sum.inr j)).1 < r₁ + 1 := by omega
            simp only [seg, hge, ↓reduceDIte, hseg_cast_len]
            have hidx : (⟨(eFin (Sum.inr j)).1 - (r₁ + 1), by omega⟩ : Fin (r₂ + 1)) = j :=
              Fin.ext (by dsimp only; omega)
            exact congrArg (fun idx ↦ (seg₂ idx).length) hidx
        rw [hsum_split, hseg₁_len, hseg₂_len, h12_len]

/-- Involution on `Fin r` reversing the block `[p, q)` (`0 ≤ p < q ≤ r`). -/
private def revBlockIdx {r : ℕ} (p q : Fin (r + 1)) (_hpq : p < q) : Equiv.Perm (Fin r) where
  toFun m := if h : p.1 ≤ m.1 ∧ m.1 < q.1 then ⟨p.1 + q.1 - 1 - m.1, by omega⟩ else m
  invFun m := if h : p.1 ≤ m.1 ∧ m.1 < q.1 then ⟨p.1 + q.1 - 1 - m.1, by omega⟩ else m
  left_inv m := by
    by_cases h : p.1 ≤ m.1 ∧ m.1 < q.1
    · rcases h with ⟨h1, h2⟩
      have h' : p.1 ≤ p.1 + q.1 - 1 - m.1 ∧ p.1 + q.1 - 1 - m.1 < q.1 := by omega
      simp only [h1, h2, and_self, h', ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte]
  right_inv m := by
    by_cases h : p.1 ≤ m.1 ∧ m.1 < q.1
    · rcases h with ⟨h1, h2⟩
      have h' : p.1 ≤ p.1 + q.1 - 1 - m.1 ∧ p.1 + q.1 - 1 - m.1 < q.1 := by omega
      simp only [h1, h2, and_self, h', ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
    · simp only [h, ↓reduceDIte]

/-- Reverse the block of cut indices `[p, q)` in `π : Equiv.Perm (Fin r)`. -/
private def revBlock {r : ℕ} (π : Equiv.Perm (Fin r)) (p q : Fin (r + 1)) (hpq : p < q) :
    Equiv.Perm (Fin r) :=
  (revBlockIdx p q hpq).trans π

/-- Reversing the subloop between intersecting segments `seg p` and `seg q` (`p < q`) yields a
realization of `revBlock π p q hpq` inside the same image set `X` and with the EXACT same length. -/
private lemma realizesPerm_revBlock_of_inter {P : SimplePolygon ℝ ℂ} {s : ℂ} {r : ℕ}
    {w : Fin r → ℂ} {X : Set ℂ} {L : ℝ} {π : Equiv.Perm (Fin r)}
    {p q : Fin (r + 1)} (hpq : p < q)
    (seg : (j : Fin (r + 1)) →
      RectilinearPath (polygonRegion P) (tourVert s w π j.castSucc) (tourVert s w π j.succ))
    (hseg_img : ∀ j, (seg j).image ⊆ X)
    (hseg_len : (∑ j : Fin (r + 1), (seg j).length) ≤ L)
    {x : ℂ} (hxp : x ∈ (seg p).image) (hxq : x ∈ (seg q).image) :
    RealizesPerm P s w X L (revBlock π p q hpq) := by
  obtain ⟨α₁, α₂, hα_img, hα_len⟩ := rectilinearPath_split_with_image (seg p) hxp
  obtain ⟨β₁, β₂, hβ_img, hβ_len⟩ := rectilinearPath_split_with_image (seg q) hxq
  let π' := revBlock π p q hpq
  have hv_out_lo : ∀ (k : ℕ) (hk : k ≤ p.1),
      tourVert s w π' ⟨k, by omega⟩ = tourVert s w π ⟨k, by omega⟩ := fun k hk ↦ by
    unfold tourVert π' revBlock revBlockIdx
    by_cases h0 : k = 0
    · simp [h0]
    · have hne : k ≠ r + 1 := by omega
      have hnot : ¬ (p.1 ≤ k - 1 ∧ k - 1 < q.1) := by omega
      simp [h0, hne, hnot]
  have hv_out_hi : ∀ (k : ℕ) (hk : q.1 < k) (hkn : k < r + 2),
      tourVert s w π' ⟨k, hkn⟩ = tourVert s w π ⟨k, hkn⟩ := fun k hk hkn ↦ by
    unfold tourVert π' revBlock revBlockIdx
    have h0 : k ≠ 0 := by omega
    by_cases hr1 : k = r + 1
    · simp [hr1]
    · have hnot : ¬ (p.1 ≤ k - 1 ∧ k - 1 < q.1) := by omega
      simp [h0, hr1, hnot]
  have hv_in : ∀ (k : ℕ) (h1 : p.1 < k) (h2 : k ≤ q.1),
      tourVert s w π' ⟨k, by omega⟩ = tourVert s w π ⟨p.1 + q.1 + 1 - k, by omega⟩ :=
        fun k h1 h2 ↦ by
    unfold tourVert π' revBlock revBlockIdx
    have h0 : k ≠ 0 := by omega
    have hr1 : k ≠ r + 1 := by omega
    have h0' : p.1 + q.1 + 1 - k ≠ 0 := by omega
    have hr1' : p.1 + q.1 + 1 - k ≠ r + 1 := by omega
    have hin1 : p.1 ≤ k - 1 := by omega
    have hin2 : k - 1 < q.1 := by omega
    simp only [h0, hr1, h0', hr1', hin1, hin2, and_self, ↓reduceDIte, Equiv.trans_apply,
      Equiv.coe_fn_mk]
    congr 2; exact Fin.ext (by dsimp only; omega)
  have hcast_img : ∀ {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (γ : RectilinearPath (polygonRegion P) a₁ b₁),
      (ha ▸ hb ▸ γ : RectilinearPath (polygonRegion P) a₂ b₂).image = γ.image := by
    rintro _ _ _ _ rfl rfl γ; rfl
  have hcast_len : ∀ {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
      (γ : RectilinearPath (polygonRegion P) a₁ b₁),
      (ha ▸ hb ▸ γ : RectilinearPath (polygonRegion P) a₂ b₂).length = γ.length := by
    rintro _ _ _ _ rfl rfl γ; rfl
  let seg' : (j : Fin (r + 1)) →
      RectilinearPath (polygonRegion P) (tourVert s w π' j.castSucc) (tourVert s w π' j.succ) :=
        fun j ↦
    if hlt : j.1 < p.1 then
      have ha : tourVert s w π j.castSucc = tourVert s w π' j.castSucc :=
        (hv_out_lo j.1 (by omega)).symm
      have hb : tourVert s w π j.succ = tourVert s w π' j.succ :=
        (hv_out_lo (j.1 + 1) (by omega)).symm
      ha ▸ hb ▸ seg j
    else if heqp : j.1 = p.1 then
      have ha : tourVert s w π p.castSucc = tourVert s w π' j.castSucc :=
        (hv_out_lo p.1 le_rfl).symm.trans (by congr 1; exact Fin.ext (by simp [heqp]))
      have hb : tourVert s w π q.castSucc = tourVert s w π' j.succ := by
        have h1 := (hv_in (j.1 + 1) (by omega) (by omega)).symm
        have h2 : (⟨p.1 + q.1 + 1 - (j.1 + 1), by omega⟩ : Fin (r + 2)) = q.castSucc :=
          Fin.ext (by simp; omega)
        rwa [h2] at h1
      ha ▸ hb ▸ (α₁.trans β₁.symm)
    else if hmid : j.1 < q.1 then
      let j' : Fin (r + 1) := ⟨p.1 + q.1 - j.1, by omega⟩
      have ha : tourVert s w π j'.succ = tourVert s w π' j.castSucc := by
        have h1 := (hv_in j.1 (by omega) (by omega)).symm
        have h2 : (⟨p.1 + q.1 + 1 - j.1, by omega⟩ : Fin (r + 2)) = j'.succ :=
          Fin.ext (by simp [j']; omega)
        rwa [h2] at h1
      have hb : tourVert s w π j'.castSucc = tourVert s w π' j.succ := by
        have h1 := (hv_in (j.1 + 1) (by omega) (by omega)).symm
        have h2 : (⟨p.1 + q.1 + 1 - (j.1 + 1), by omega⟩ : Fin (r + 2)) = j'.castSucc :=
          Fin.ext (by simp [j'])
        rwa [h2] at h1
      ha ▸ hb ▸ (seg j').symm
    else if heqq : j.1 = q.1 then
      have ha : tourVert s w π p.succ = tourVert s w π' j.castSucc := by
        have h1 := (hv_in j.1 (by omega) (by omega)).symm
        have h2 : (⟨p.1 + q.1 + 1 - j.1, by omega⟩ : Fin (r + 2)) = p.succ :=
          Fin.ext (by simp; omega)
        rwa [h2] at h1
      have hb : tourVert s w π q.succ = tourVert s w π' j.succ :=
        (hv_out_hi (q.1 + 1) (by omega) (by omega)).symm.trans
          (by congr 1; exact Fin.ext (by simp [heqq]))
      ha ▸ hb ▸ (α₂.symm.trans β₂)
    else
      have ha : tourVert s w π j.castSucc = tourVert s w π' j.castSucc :=
        (hv_out_hi j.1 (by omega) (by omega)).symm
      have hb : tourVert s w π j.succ = tourVert s w π' j.succ :=
        (hv_out_hi (j.1 + 1) (by omega) (by omega)).symm
      ha ▸ hb ▸ seg j
  refine ⟨seg', fun j ↦ ?_, ?_⟩
  · by_cases hlt : j.1 < p.1
    · dsimp only [seg']; simp only [hlt, ↓reduceDIte]; rw [hcast_img]; exact hseg_img j
    · by_cases heqp : j.1 = p.1
      · dsimp only [seg']; simp only [heqp, lt_irrefl, ↓reduceDIte]
        rw [hcast_img, RectilinearPath.image_trans, RectilinearPath.image_symm]
        exact union_subset ((hα_img ▸ subset_union_left).trans (hseg_img p))
          ((hβ_img ▸ subset_union_left).trans (hseg_img q))
      · by_cases hmid : j.1 < q.1
        · dsimp only [seg']; simp only [hlt, heqp, hmid, ↓reduceDIte]
          rw [hcast_img, RectilinearPath.image_symm]; exact hseg_img _
        · by_cases heqq : j.1 = q.1
          · have hqp : ¬ q.1 < p.1 := by omega
            have hqne : q.1 ≠ p.1 := by omega
            dsimp only [seg']; simp only [heqq, hqp, hqne, lt_irrefl, ↓reduceDIte]
            rw [hcast_img, RectilinearPath.image_trans, RectilinearPath.image_symm]
            exact union_subset ((hα_img ▸ subset_union_right).trans (hseg_img p))
              ((hβ_img ▸ subset_union_right).trans (hseg_img q))
          · dsimp only [seg']; simp only [hlt, heqp, hmid, heqq, ↓reduceDIte]
            rw [hcast_img]; exact hseg_img j
  · -- Show `∑ j, (seg' j).length = ∑ j, (seg j).length`!
    have hsum_eq : ∑ j : Fin (r + 1), (seg' j).length = ∑ j : Fin (r + 1), (seg j).length := by
      let swapMid : Equiv.Perm (Fin (r + 1)) :=
        { toFun := fun j ↦ if h : p.1 < j.1 ∧ j.1 < q.1 then ⟨p.1 + q.1 - j.1, by omega⟩ else j
          invFun := fun j ↦ if h : p.1 < j.1 ∧ j.1 < q.1 then ⟨p.1 + q.1 - j.1, by omega⟩ else j
          left_inv := fun j ↦ by
            by_cases h : p.1 < j.1 ∧ j.1 < q.1
            · rcases h with ⟨h1, h2⟩
              have h' : p.1 < p.1 + q.1 - j.1 ∧ p.1 + q.1 - j.1 < q.1 := by omega
              simp only [h1, h2, and_self, h', ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
            · simp only [h, ↓reduceDIte]
          right_inv := fun j ↦ by
            by_cases h : p.1 < j.1 ∧ j.1 < q.1
            · rcases h with ⟨h1, h2⟩
              have h' : p.1 < p.1 + q.1 - j.1 ∧ p.1 + q.1 - j.1 < q.1 := by omega
              simp only [h1, h2, and_self, h', ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
            · simp only [h, ↓reduceDIte] }
      have hlen_p : (seg' p).length = α₁.length + β₁.length := by
        dsimp only [seg']
        have h1 : ¬ p.1 < p.1 := lt_irrefl _
        simp only [h1, ↓reduceDIte, hcast_len, RectilinearPath.length_trans,
          RectilinearPath.length_symm]
      have hlen_q : (seg' q).length = α₂.length + β₂.length := by
        dsimp only [seg']
        have h1 : ¬ q.1 < p.1 := by omega
        have h2 : q.1 ≠ p.1 := by omega
        have h3 : ¬ q.1 < q.1 := lt_irrefl _
        simp only [h1, h2, h3, ↓reduceDIte, hcast_len, RectilinearPath.length_trans,
          RectilinearPath.length_symm]
      have hlen_other : ∀ j : Fin (r + 1), j ≠ p → j ≠ q →
        (seg' j).length = (seg (swapMid j)).length := by
        intro j hjp hjq
        have hjpv : j.1 ≠ p.1 := fun h ↦ hjp (Fin.ext h)
        have hjqv : j.1 ≠ q.1 := fun h ↦ hjq (Fin.ext h)
        by_cases h1 : j.1 < p.1
        · have hs : swapMid j = j := by
            dsimp only [swapMid, Equiv.coe_fn_mk]
            simp only [show ¬ (p.1 < j.1 ∧ j.1 < q.1) by omega, ↓reduceDIte]
          rw [hs]; dsimp only [seg']; simp only [h1, ↓reduceDIte]; rw [hcast_len]
        · by_cases h2 : j.1 < q.1
          · have hs : swapMid j = ⟨p.1 + q.1 - j.1, by omega⟩ := by
              dsimp only [swapMid, Equiv.coe_fn_mk]
              simp only [show p.1 < j.1 by omega, show j.1 < q.1 by omega, and_self, ↓reduceDIte]
            rw [hs]; dsimp only [seg']; simp only [h1, hjpv, h2, ↓reduceDIte]
            rw [hcast_len, RectilinearPath.length_symm]
          · have hs : swapMid j = j := by
              dsimp only [swapMid, Equiv.coe_fn_mk]
              simp only [show ¬ (p.1 < j.1 ∧ j.1 < q.1) by omega, ↓reduceDIte]
            rw [hs]; dsimp only [seg']; simp only [h1, hjpv, h2, hjqv, ↓reduceDIte]; rw [hcast_len]
      have hperm_sum : ∑ j : Fin (r + 1), (seg (swapMid j)).length =
        ∑ j : Fin (r + 1), (seg j).length :=
        Equiv.sum_comp swapMid (fun j ↦ (seg j).length)
      rw [← hperm_sum]
      have hpair_eq : ∀ f : Fin (r + 1) → ℝ,
          ∑ j : Fin (r + 1), f j =
            f p + f q + ∑ j ∈ (Finset.univ.erase p).erase q, f j := fun f ↦ by
        have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.ne', Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ p), ← Finset.add_sum_erase _ f hq_mem]; ring
      rw [hpair_eq (fun j ↦ (seg' j).length), hpair_eq (fun j ↦ (seg (swapMid j)).length)]
      have hrest : ∑ j ∈ (Finset.univ.erase p).erase q, (seg' j).length =
          ∑ j ∈ (Finset.univ.erase p).erase q, (seg (swapMid j)).length := by
        apply Finset.sum_congr rfl; intro j hj
        exact hlen_other j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj)
      have hsp : swapMid p = p := by dsimp only [swapMid, Equiv.coe_fn_mk]; simp
      have hsq : swapMid q = q := by dsimp only [swapMid, Equiv.coe_fn_mk]; simp
      rw [hrest, hlen_p, hlen_q, hsp, hsq]; linarith
    exact hsum_eq.le.trans hseg_len

/-- Euclidean perimeter of the lifted unit-circle `(r + 1)`-gon of `π : Equiv.Perm (Fin r)`. -/
private noncomputable def circlePerimeter (r : ℕ) (π : Equiv.Perm (Fin r)) : ℝ :=
  ∑ j : Fin (r + 1), ‖circPt (r + 1) (liftPerm π j) - circPt (r + 1) (liftPerm π (finRotate (r +
    1) j))‖

/-- Reversing the block `[p, q)` strictly decreases `circlePerimeter` whenever edges `p` and `q`
strictly cross on the unit circle. -/
private lemma circlePerimeter_revBlock_lt {r : ℕ} (π : Equiv.Perm (Fin r))
    {p q : Fin (r + 1)} (hpq : p < q)
    (hcross : CycleCrosses (liftPerm π p) (liftPerm π (finRotate (r + 1) p))
        (liftPerm π q) (liftPerm π (finRotate (r + 1) q))) :
    circlePerimeter r (revBlock π p q hpq) < circlePerimeter r π := by
  let fπ := liftPerm π
  let fπ' := liftPerm (revBlock π p q hpq)
  have hrot_val : ∀ j : Fin (r + 1), (finRotate (r + 1) j).1 = (j.1 + 1) % (r + 1) := fun j ↦ by
    rw [coe_finRotate]
    split_ifs with h
    · have hj : j.1 = r := congrArg Fin.val h
      rw [hj, Nat.mod_self]
    · have hj : j.1 ≠ r := fun heq ↦ h (Fin.ext heq)
      exact (Nat.mod_eq_of_lt (by omega)).symm
  have hf'_lo : ∀ j : Fin (r + 1), j.1 ≤ p.1 → fπ' j = fπ j := fun j hj ↦ by
    by_cases h0 : j.1 = 0
    · simp only [fπ', fπ, liftPerm_apply_eq, h0, ↓reduceDIte]
    · have hnot : ¬ (p.1 ≤ j.1 - 1 ∧ j.1 - 1 < q.1) := by omega
      simp only [fπ', fπ, liftPerm_apply_eq, revBlock, revBlockIdx, Equiv.coe_fn_mk,
        Equiv.trans_apply, h0, hnot, ↓reduceDIte]
  have hf'_hi : ∀ j : Fin (r + 1), q.1 < j.1 → fπ' j = fπ j := fun j hj ↦ by
    have h0 : j.1 ≠ 0 := by omega
    have hnot : ¬ (p.1 ≤ j.1 - 1 ∧ j.1 - 1 < q.1) := by omega
    simp only [fπ', fπ, liftPerm_apply_eq, revBlock, revBlockIdx, Equiv.coe_fn_mk,
      Equiv.trans_apply, h0, hnot, ↓reduceDIte]
  have hf'_in : ∀ j : Fin (r + 1), (h1 : p.1 < j.1) → (h2 : j.1 ≤ q.1) →
      fπ' j = fπ ⟨p.1 + q.1 + 1 - j.1, by omega⟩ := by
    intro j h1 h2
    have h0 : j.1 ≠ 0 := by omega
    have h0' : p.1 + q.1 + 1 - j.1 ≠ 0 := by omega
    have hin1 : p.1 ≤ j.1 - 1 := by omega
    have hin2 : j.1 - 1 < q.1 := by omega
    simp only [fπ', fπ, liftPerm_apply_eq, revBlock, revBlockIdx, Equiv.coe_fn_mk,
      Equiv.trans_apply, h0, h0', hin1, hin2, and_self, ↓reduceDIte]
    congr 2; exact Fin.ext (by dsimp only; omega)
  let swapMid : Equiv.Perm (Fin (r + 1)) :=
    { toFun := fun j ↦ if h : p.1 < j.1 ∧ j.1 < q.1 then ⟨p.1 + q.1 - j.1, by omega⟩ else j
      invFun := fun j ↦ if h : p.1 < j.1 ∧ j.1 < q.1 then ⟨p.1 + q.1 - j.1, by omega⟩ else j
      left_inv := fun j ↦ by
        by_cases h : p.1 < j.1 ∧ j.1 < q.1
        · rcases h with ⟨h1, h2⟩
          have h' : p.1 < p.1 + q.1 - j.1 ∧ p.1 + q.1 - j.1 < q.1 := by omega
          simp only [h1, h2, and_self, h', ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
        · simp only [h, ↓reduceDIte]
      right_inv := fun j ↦ by
        by_cases h : p.1 < j.1 ∧ j.1 < q.1
        · rcases h with ⟨h1, h2⟩
          have h' : p.1 < p.1 + q.1 - j.1 ∧ p.1 + q.1 - j.1 < q.1 := by omega
          simp only [h1, h2, and_self, h', ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
        · simp only [h, ↓reduceDIte] }
  let f' : Fin (r + 1) → ℝ := fun j ↦
    ‖circPt (r + 1) (fπ' j) - circPt (r + 1) (fπ' (finRotate (r + 1) j))‖
  let f : Fin (r + 1) → ℝ := fun j ↦
    ‖circPt (r + 1) (fπ j) - circPt (r + 1) (fπ (finRotate (r + 1) j))‖
  have hfp : f' p = ‖circPt (r + 1) (fπ p) - circPt (r + 1) (fπ q)‖ := by
    dsimp only [f']
    rw [hf'_lo p le_rfl]
    have hrotp : finRotate (r + 1) p = ⟨p.1 + 1, by omega⟩ := Fin.ext (by
      rw [hrot_val]; exact Nat.mod_eq_of_lt (by omega))
    rw [hrotp, hf'_in _ (by dsimp only; omega) (by dsimp only; omega)]
    have hidx : (⟨p.1 + q.1 + 1 - (⟨p.1 + 1, by omega⟩ : Fin (r + 1)).1, by dsimp only; omega⟩ :
        Fin (r + 1)) = q :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]
  have hfq : f' q =
      ‖circPt (r + 1) (fπ (finRotate (r + 1) p)) - circPt (r + 1) (fπ (finRotate (r + 1) q))‖ := by
    dsimp only [f']
    rw [hf'_in q hpq le_rfl]
    have hp1 : (⟨p.1 + q.1 + 1 - q.1, by omega⟩ : Fin (r + 1)) = finRotate (r + 1) p := Fin.ext (by
      rw [hrot_val, Nat.mod_eq_of_lt (by omega)]; dsimp only; omega)
    rw [hp1]
    have hq_rot : fπ' (finRotate (r + 1) q) = fπ (finRotate (r + 1) q) := by
      by_cases hlast : q.1 + 1 = r + 1
      · have h0 : finRotate (r + 1) q = 0 := Fin.ext (by rw [hrot_val, hlast, Nat.mod_self]; rfl)
        rw [h0]; exact hf'_lo 0 (Nat.zero_le _)
      · have hgt : q.1 < (finRotate (r + 1) q).1 := by
          rw [hrot_val, Nat.mod_eq_of_lt (by omega)]; omega
        exact hf'_hi _ hgt
    rw [hq_rot]
  have hother : ∀ j : Fin (r + 1), j ≠ p → j ≠ q → f' j = f (swapMid j) := by
    intro j hjp hjq
    have hjpv : j.1 ≠ p.1 := fun h ↦ hjp (Fin.ext h)
    have hjqv : j.1 ≠ q.1 := fun h ↦ hjq (Fin.ext h)
    dsimp only [f', f, swapMid, Equiv.coe_fn_mk]
    by_cases h1 : j.1 < p.1
    · have hnot : ¬ (p.1 < j.1 ∧ j.1 < q.1) := by omega
      simp only [hnot, ↓reduceDIte]
      have hrot_le : (finRotate (r + 1) j).1 ≤ p.1 := by
        rw [hrot_val, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hf'_lo j h1.le, hf'_lo _ hrot_le]
    · by_cases h2 : j.1 < q.1
      · have hin1 : p.1 < j.1 := by omega
        have hin2 : j.1 < q.1 := h2
        simp only [hin1, hin2, and_self, ↓reduceDIte]
        have hrotj : finRotate (r + 1) j = ⟨j.1 + 1, by omega⟩ := Fin.ext (by
          rw [hrot_val, Nat.mod_eq_of_lt (by omega)])
        rw [hf'_in j hin1 hin2.le, hrotj, hf'_in _ (by dsimp only; omega) (by dsimp only; omega),
          norm_sub_rev]
        have hidx1 : (⟨p.1 + q.1 + 1 - (⟨j.1 + 1, by omega⟩ : Fin (r + 1)).1,
            by dsimp only; omega⟩ : Fin (r + 1)) =
            ⟨p.1 + q.1 - j.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hidx2 : (⟨p.1 + q.1 + 1 - j.1, by omega⟩ : Fin (r + 1)) =
            finRotate (r + 1) ⟨p.1 + q.1 - j.1, by omega⟩ := Fin.ext (by
          rw [hrot_val, Nat.mod_eq_of_lt (by dsimp only; omega)]; dsimp only; omega)
        rw [hidx1, hidx2]
      · have hnot : ¬ (p.1 < j.1 ∧ j.1 < q.1) := by omega
        simp only [hnot, ↓reduceDIte]
        have hgt : q.1 < j.1 := by omega
        rw [hf'_hi j hgt]
        by_cases hlast : j.1 + 1 = r + 1
        · have h0 : finRotate (r + 1) j = 0 := Fin.ext (by rw [hrot_val, hlast, Nat.mod_self]; rfl)
          rw [h0, hf'_lo 0 (Nat.zero_le _)]
        · have hgt2 : q.1 < (finRotate (r + 1) j).1 := by
            rw [hrot_val, Nat.mod_eq_of_lt (by omega)]; omega
          rw [hf'_hi _ hgt2]
  have hpair_eq : ∀ g : Fin (r + 1) → ℝ,
      ∑ j : Fin (r + 1), g j = g p + g q + ∑ j ∈ (Finset.univ.erase p).erase q, g j := fun g ↦ by
    have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.ne', Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ g (Finset.mem_univ p), ← Finset.add_sum_erase _ g hq_mem]; ring
  change ∑ j : Fin (r + 1), f' j < ∑ j : Fin (r + 1), f j
  rw [← Equiv.sum_comp swapMid f, hpair_eq f', hpair_eq (fun j ↦ f (swapMid j))]
  have hrest : ∑ j ∈ (Finset.univ.erase p).erase q, f' j =
      ∑ j ∈ (Finset.univ.erase p).erase q, f (swapMid j) := by
    apply Finset.sum_congr rfl; intro j hj
    exact hother j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
      (Finset.ne_of_mem_erase hj)
  have hsp : swapMid p = p := by dsimp only [swapMid, Equiv.coe_fn_mk]; simp
  have hsq : swapMid q = q := by dsimp only [swapMid, Equiv.coe_fn_mk]; simp
  rw [hrest, hfp, hfq, hsp, hsq]
  have hlt := (circPt_norm_lt_of_cycleCrosses hcross).1
  dsimp only [f]
  linarith

/-- **Core-Tour Uncrossing Theorem**: given a core rectilinear tour `γ_core : RectilinearTour P s`
visiting an ordered sequence of `r` distinct essential cuts `c : Fin r → { x // x ∈ essentialCuts P
s }`
sorted strictly by increasing `cutBoundaryStart` (`StrictMono (fun k ↦ cutBoundaryStart ... (c
k).1)`),
there exist contact points `w : Fin r → ℂ` (`w k ∈ cutSegment P (c k).1.1 (c k).1.2`) and `r + 1`
rectilinear segments realizing the **identity** permutation `s → w 0 → w 1 → ⋯ → w (r-1) → s`
with total length `≤ γ_core.length`. -/
private lemma uncross_core_tour_to_boundary_order {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P) {r : ℕ}
    (c : Fin r → { x // x ∈ essentialCuts P s })
    (hc_mono : StrictMono (fun k : Fin r ↦ cutBoundaryStart P s hs_bd (c k).1))
    (γ_core : RectilinearTour P s)
    (hvis : ∀ k : Fin r, (γ_core.image ∩ cutSegment P (c k).1.1 (c k).1.2).Nonempty)
    (hcore : ∀ k : Fin r,
      γ_core.image ⊆ cutReachable P s (cutSegment P (c k).1.1 (c k).1.2) ∪
        cutSegment P (c k).1.1 (c k).1.2) :
    ∃ (w : Fin r → ℂ),
      (∀ k : Fin r, w k ∈ cutSegment P (c k).1.1 (c k).1.2) ∧
      RealizesPerm P s w γ_core.image γ_core.length (Equiv.refl (Fin r)) := by
  classical
  let φ := boundaryArcFrom P s hs_bd
  let aPt : Fin r → ℂ := fun k ↦ φ (cutBoundaryStart P s hs_bd (c k).1)
  have haPt_props : ∀ k : Fin r,
      0 < cutBoundaryStart P s hs_bd (c k).1 ∧
      cutBoundaryStart P s hs_bd (c k).1 < cutBoundaryEnd P s hs_bd (c k).1 ∧
      cutBoundaryEnd P s hs_bd (c k).1 < (P.numVertices : ℝ) ∧
      aPt k ∈ cutSegment P (c k).1.1 (c k).1.2 := fun k ↦ by
    obtain ⟨h1, h2, h3, h4, _⟩ := cutBoundaryStart_lt_end hP hs_bd
      (isEssentialCut_of_mem_essentialCuts (c k).2).1
    exact ⟨h1, h2, h3, h4⟩
  -- For each cut `c k`, pick a closest point `w k ∈ γ_core.image ∩ c k` to `aPt k`!
  have hex_closest : ∀ k : Fin r,
      ∃ wk ∈ γ_core.image ∩ cutSegment P (c k).1.1 (c k).1.2,
        ∀ z ∈ γ_core.image ∩ cutSegment P (c k).1.1 (c k).1.2, dist wk (aPt k) ≤
          dist z (aPt k) := by
    intro k
    have hcomp : IsCompact (γ_core.image ∩ cutSegment P (c k).1.1 (c k).1.2) :=
      γ_core.isCompact_image.inter_right (isClosed_segment_complex _ _)
    exact hcomp.exists_isMinOn (hvis k) (continuous_id.dist continuous_const).continuousOn
  let w : Fin r → ℂ := fun k ↦ Classical.choose (hex_closest k)
  have hw_mem : ∀ k : Fin r, w k ∈ γ_core.image ∧ w k ∈ cutSegment P (c k).1.1 (c k).1.2 :=
    fun k ↦ (Classical.choose_spec (hex_closest k)).1
  have hw_min : ∀ k : Fin r, ∀ z ∈ γ_core.image ∩ cutSegment P (c k).1.1 (c k).1.2,
      dist (w k) (aPt k) ≤ dist z (aPt k) :=
    fun k ↦ (Classical.choose_spec (hex_closest k)).2
  -- Property 1: `segment ℝ (aPt k) (w k) ∩ γ_core.image ⊆ {w k}`!
  have htail_hit_tour : ∀ (k : Fin r) {z : ℂ}, z ∈ segment ℝ (aPt k) (w k) →
      z ∈ γ_core.image → z = w k := by
    intro k z hz_seg hz_img
    have hz_cut : z ∈ cutSegment P (c k).1.1 (c k).1.2 :=
      (convex_segment _ _).segment_subset (haPt_props k).2.2.2 (hw_mem k).2 hz_seg
    have hle : dist (w k) (aPt k) ≤ dist z (aPt k) := hw_min k z ⟨hz_img, hz_cut⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_seg
    have hdist_z : dist (a • aPt k + b • w k) (aPt k) = b * dist (w k) (aPt k) := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : a • aPt k + b • w k - aPt k = b • (w k - aPt k) := by
        simp only [Complex.real_smul]
        linear_combination aPt k * (by exact_mod_cast hab : (a : ℂ) + (b : ℂ) = 1)
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
    rw [hdist_z] at hle
    by_cases hdw : dist (w k) (aPt k) = 0
    · have hwa : w k = aPt k := dist_eq_zero.mp hdw
      rw [hwa, ← add_smul, hab, one_smul]
    · have hdw_pos : 0 < dist (w k) (aPt k) := lt_of_le_of_ne dist_nonneg (Ne.symm hdw)
      have hb1 : b = 1 := le_antisymm (by linarith) (by nlinarith)
      have ha0 : a = 0 := by linarith
      rw [ha0, hb1, zero_smul, one_smul, zero_add]
  -- Property 2: for `i ≠ j`, if `z ∈ segment (aPt i) (w i) ∩ segment (aPt j) (w j)`, then `z = w i
  -- ∧ z = w j`!
  have htail_inter : ∀ {i j : Fin r}, i ≠ j → ∀ {z : ℂ},
      z ∈ segment ℝ (aPt i) (w i) → z ∈ segment ℝ (aPt j) (w j) → z = w i ∧ z = w j := by
    have hord : ∀ {i j : Fin r}, i < j → ∀ {z : ℂ},
        z ∈ segment ℝ (aPt i) (w i) → z ∈ segment ℝ (aPt j) (w j) → z = w i ∧ z = w j := by
      intro i j hij z hzi hzj
      have hne : (c i).1 ≠ (c j).1 := fun h ↦
        (hc_mono hij).ne (congrArg (cutBoundaryStart P s hs_bd) h)
      have ha_lt : cutBoundaryStart P s hs_bd (c i).1 < cutBoundaryStart P s hs_bd (c j).1 :=
        hc_mono hij
      have hai_reach : aPt i ∈ cutReachable P s (cutSegment P (c j).1.1 (c j).1.2) := by
        have hnot_p : aPt i ∉ cutPocket P s (cutSegment P (c j).1.1 (c j).1.2) := by
          rw [mem_cutPocket_boundaryArcFrom_iff hP hs_bd
            (isEssentialCut_of_mem_essentialCuts (c j).2).1
            ⟨(haPt_props i).1.le, (haPt_props i).2.1.le.trans (haPt_props i).2.2.1.le⟩]
          intro hmem; linarith [hmem.1]
        by_contra hnot_r
        exact hnot_p ⟨polygonBoundary_subset_polygonRegion P
          (boundaryArcFrom_mem_boundary P hs_bd _), hnot_r⟩
      have hopen := openSegment_subset_cutReachable_of_essentialCuts hP (c i).2 (c j).2 hne
        (haPt_props i).2.2.2 (hw_mem i).2 hai_reach (hcore j (hw_mem i).1)
      have hzj_c : z ∈ cutSegment P (c j).1.1 (c j).1.2 :=
        (convex_segment _ _).segment_subset (haPt_props j).2.2.2 (hw_mem j).2 hzj
      have hz_wi : z = w i := by
        by_contra hne_w
        by_cases hza : z = aPt i
        · exact hai_reach.1.2 (hza ▸ hzj_c)
        · have hz_open : z ∈ openSegment ℝ (aPt i) (w i) := by
            obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzi
            refine ⟨a, b, lt_of_le_of_ne ha (fun ha0 ↦ hne_w ?_),
              lt_of_le_of_ne hb (fun hb0 ↦ hza ?_), hab, rfl⟩
            · rw [← ha0, zero_smul, zero_add, show b = 1 by linarith, one_smul]
            · rw [← hb0, zero_smul, add_zero, show a = 1 by linarith, one_smul]
          exact (hopen hz_open).1.2 hzj_c
      exact ⟨hz_wi, htail_hit_tour j hzj (hz_wi ▸ (hw_mem i).1)⟩
    intro i j hij z hzi hzj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hord hlt hzi hzj
    · exact (hord hgt hzj hzi).symm
  -- Initial realization via `exists_perm_chain_of_rectilinearPath`!
  have hex_init : ∃ π₀ : Equiv.Perm (Fin r), RealizesPerm P s w γ_core.image γ_core.length π₀ := by
    obtain ⟨π₀, seg₀, himg₀, hlen₀⟩ :=
      exists_perm_chain_of_rectilinearPath r s s γ_core w (fun k ↦ (hw_mem k).1)
    exact ⟨π₀, seg₀, himg₀, hlen₀.le⟩
  let Ach : Finset (Equiv.Perm (Fin r)) :=
    Finset.univ.filter (fun π ↦ RealizesPerm P s w γ_core.image γ_core.length π)
  have hAch_ne : Ach.Nonempty := by
    obtain ⟨π₀, hπ₀⟩ := hex_init
    exact ⟨π₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ₀⟩⟩
  obtain ⟨π_opt, hπ_opt_mem, hπ_opt_min⟩ := Finset.exists_min_image Ach (circlePerimeter r) hAch_ne
  have hπ_opt_real : RealizesPerm P s w γ_core.image γ_core.length π_opt :=
    (Finset.mem_filter.mp hπ_opt_mem).2
  -- Show `π_opt` has ZERO strictly crossing pairs of edges!
  have hno_cross : ∀ p q : Fin (r + 1),
      ¬ CycleCrosses (liftPerm π_opt p) (liftPerm π_opt (finRotate (r + 1) p))
          (liftPerm π_opt q) (liftPerm π_opt (finRotate (r + 1) q)) := by
    -- Helper: prove no crossing for `p < q`, then symmetrize!
    have hlt_no : ∀ {p q : Fin (r + 1)}, p < q →
        ¬ CycleCrosses (liftPerm π_opt p) (liftPerm π_opt (finRotate (r + 1) p))
            (liftPerm π_opt q) (liftPerm π_opt (finRotate (r + 1) q)) := by
      intro p q hpq hcross
      obtain ⟨seg, hseg_img, hseg_len⟩ := hπ_opt_real
      -- Map each vertex `m : Fin (r + 1)` to its boundary parameter `θ m ∈ [0, n)` and tail
      -- `tailPath m`.
      let θ : Fin (r + 1) → ℝ := fun m ↦
        if h0 : m.1 = 0 then 0 else cutBoundaryStart P s hs_bd (c ⟨m.1 - 1, by omega⟩).1
      have hθ_mono : StrictMono θ := by
        intro a b hab
        dsimp only [θ]
        by_cases ha0 : a.1 = 0
        · have hb0 : b.1 ≠ 0 := by omega
          simp only [ha0, hb0, ↓reduceDIte]
          exact (haPt_props ⟨b.1 - 1, by omega⟩).1
        · have hb0 : b.1 ≠ 0 := by omega
          simp only [ha0, hb0, ↓reduceDIte]
          exact hc_mono (Fin.mk_lt_mk.mpr (by omega))
      have hθ_bounds : ∀ m : Fin (r + 1), 0 ≤ θ m ∧ θ m < (P.numVertices : ℝ) := fun m ↦ by
        dsimp only [θ]
        split_ifs with h0
        · exact ⟨le_rfl, Nat.cast_pos.mpr (NeZero.pos P.numVertices)⟩
        · have hp := haPt_props ⟨m.1 - 1, by omega⟩
          exact ⟨hp.1.le, hp.2.1.trans hp.2.2.1⟩
      -- Map `m : Fin (r + 1)` to its tour point `pt m` (`s` if `0`, else `w (m - 1)`).
      let pt : Fin (r + 1) → ℂ := fun m ↦
        if h0 : m.1 = 0 then s else w ⟨m.1 - 1, by omega⟩
      have hvert_eq : ∀ j : Fin (r + 1),
          tourVert s w π_opt j.castSucc = pt (liftPerm π_opt j) ∧
          tourVert s w π_opt j.succ = pt (liftPerm π_opt (finRotate (r + 1) j)) := fun j ↦ by
        constructor
        · rw [liftPerm_apply_eq]
          dsimp only [tourVert, pt]
          by_cases h0 : j.1 = 0
          · simp [h0]
          · have hne : j.1 ≠ r + 1 := by omega
            simp [h0, hne]
        · rw [liftPerm_apply_eq]
          dsimp only [tourVert, pt]
          have hrot : (finRotate (r + 1) j).1 = (j.1 + 1) % (r + 1) := by
            rw [coe_finRotate]
            split_ifs with h
            · have hj : j.1 = r := congrArg Fin.val h
              rw [hj, Nat.mod_self]
            · have hj : j.1 ≠ r := fun heq ↦ h (Fin.ext heq)
              exact (Nat.mod_eq_of_lt (by omega)).symm
          by_cases hlast : j.1 + 1 = r + 1
          · have h0 : (finRotate (r + 1) j).1 = 0 := by rw [hrot, hlast, Nat.mod_self]
            simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, hlast, h0,
              Fin.val_zero, ↓reduceDIte]
          · have h0 : (finRotate (r + 1) j).1 ≠ 0 := by
              rw [hrot, Nat.mod_eq_of_lt (by omega)]; omega
            have hsub : (finRotate (r + 1) j).1 - 1 = j.1 := by
              rw [hrot, Nat.mod_eq_of_lt (by omega)]; omega
            simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, hlast, h0,
              ↓reduceDIte, Nat.add_sub_cancel, hsub]
      -- Build continuous path `chordPath j : Path (φ (θ (fπ j))) (φ (θ (fπ (rot j))))` inside
      -- `polygonRegion P`
      -- as `tail(fπ j) ++ seg j ++ tail(fπ (rot j)).symm`!
      have htail_seg_sub : ∀ m : Fin (r + 1), segment ℝ (φ (θ m)) (pt m) ⊆ polygonRegion P :=
        fun m ↦ by
        dsimp only [θ, pt]
        split_ifs with h0
        · dsimp only [φ]; rw [boundaryArcFrom_zero, segment_same]
          exact singleton_subset_iff.mpr (polygonBoundary_subset_polygonRegion P hs_bd)
        · let k : Fin r := ⟨m.1 - 1, by omega⟩
          have hCsub : cutSegment P (c k).1.1 (c k).1.2 ⊆ polygonRegion P :=
            (cutSegment_properties hP s (c k).1.1 (c k).1.2
              (isEssentialCut_of_mem_essentialCuts (c k).2).1.1).2.2.2.2.2.2.1
          exact ((convex_segment _ _).segment_subset (haPt_props k).2.2.2 (hw_mem k).2).trans hCsub
      have hchord : ∀ j : Fin (r + 1),
          ∃ η : Path (φ (θ (liftPerm π_opt j))) (φ (θ (liftPerm π_opt (finRotate (r + 1) j)))),
            range η ⊆
              segment ℝ (φ (θ (liftPerm π_opt j))) (pt (liftPerm π_opt j)) ∪
              (seg j).image ∪
              segment ℝ (φ (θ (liftPerm π_opt (finRotate (r + 1) j))))
                (pt (liftPerm π_opt (finRotate (r + 1) j))) := by
        intro j
        let m₁ := liftPerm π_opt j
        let m₂ := liftPerm π_opt (finRotate (r + 1) j)
        have hpt1_reg : pt m₁ ∈ polygonRegion P := htail_seg_sub m₁ (right_mem_segment ℝ _ _)
        have hpt2_reg : pt m₂ ∈ polygonRegion P := htail_seg_sub m₂ (right_mem_segment ℝ _ _)
        obtain ⟨α_seg, hα_rng, _⟩ := rectilinearPath_to_path
          ((hvert_eq j).1.symm ▸ hpt1_reg) ((hvert_eq j).2.symm ▸ hpt2_reg) (seg j)
        let α_val : Path (pt m₁) (pt m₂) :=
          { toFun := fun t ↦ (α_seg t : ℂ)
            continuous_toFun := continuous_subtype_val.comp α_seg.continuous
            source' := by
              rw [α_seg.source]; exact (hvert_eq j).1
            target' := by
              rw [α_seg.target]; exact (hvert_eq j).2 }
        let τ₁ : Path (φ (θ m₁)) (pt m₁) :=
          { toFun := fun t ↦ (1 - (t : ℝ)) • φ (θ m₁) + (t : ℝ) • pt m₁
            continuous_toFun := by fun_prop
            source' := by simp
            target' := by simp }
        let τ₂ : Path (pt m₂) (φ (θ m₂)) :=
          { toFun := fun t ↦ (1 - (t : ℝ)) • pt m₂ + (t : ℝ) • φ (θ m₂)
            continuous_toFun := by fun_prop
            source' := by simp
            target' := by simp }
        refine ⟨(τ₁.trans α_val).trans τ₂, ?_⟩
        rintro _ ⟨t, rfl⟩
        have hmem := Path.trans_range (τ₁.trans α_val) τ₂ ▸ mem_range_self t
        rcases hmem with h12 | h3
        · have hmem12 := Path.trans_range τ₁ α_val ▸ h12
          rcases hmem12 with ⟨u, hu⟩ | ⟨u, hu⟩
          · rw [← hu]
            exact Or.inl (Or.inl ⟨1 - (u : ℝ), (u : ℝ), sub_nonneg.mpr u.2.2, u.2.1, by ring, rfl⟩)
          · rw [← hu]
            exact Or.inl (Or.inr (hα_rng ▸ mem_range_self u))
        · rcases h3 with ⟨u, hu⟩
          rw [← hu]
          exact Or.inr (segment_symm ℝ (pt m₂) (φ (θ m₂)) ▸
            ⟨1 - (u : ℝ), (u : ℝ), sub_nonneg.mpr u.2.2, u.2.1, by ring, rfl⟩)
      obtain ⟨ηp, hηp_sub⟩ := hchord p
      obtain ⟨ηq, hηq_sub⟩ := hchord q
      have hηp_reg : range ηp ⊆ polygonRegion P := hηp_sub.trans (union_subset
        (union_subset (htail_seg_sub _) ((seg p).image_subset ((hvert_eq p).1.symm ▸
          htail_seg_sub _ (right_mem_segment ℝ _ _)))) (htail_seg_sub _))
      have hηq_reg : range ηq ⊆ polygonRegion P := hηq_sub.trans (union_subset
        (union_subset (htail_seg_sub _) ((seg q).image_subset ((hvert_eq q).1.symm ▸
          htail_seg_sub _ (right_mem_segment ℝ _ _)))) (htail_seg_sub _))
      -- Apply `polygonRegion_four_point_crossing` to `ηp` and `ηq`!
      have hinter_η : ∃ x : ℂ, x ∈ range ηp ∧ x ∈ range ηq := by
        let a := liftPerm π_opt p
        let b := liftPerm π_opt (finRotate (r + 1) p)
        let d₁ := liftPerm π_opt q
        let d₂ := liftPerm π_opt (finRotate (r + 1) q)
        have hcross' : CycleCrosses a b d₁ d₂ := hcross
        have hcross_call : ∀ {u₁ u₂ v₁ v₂ : Fin (r + 1)}
            (α : Path (φ (θ u₁)) (φ (θ u₂))) (β : Path (φ (θ v₁)) (φ (θ v₂))),
            range α ⊆ polygonRegion P → range β ⊆ polygonRegion P →
            u₁ < v₁ → v₁ < u₂ → u₂ < v₂ →
            ∃ x : ℂ, x ∈ range α ∧ x ∈ range β := by
          intro u₁ u₂ v₁ v₂ α β hαR hβR h1 h2 h3
          obtain ⟨t₁, t₂, ht⟩ := polygonRegion_four_point_crossing hs_bd
            (hθ_bounds u₁).1 (hθ_mono h1) (hθ_mono h2) (hθ_mono h3) (hθ_bounds v₂).2 hαR hβR
          exact ⟨α t₁, mem_range_self t₁, ht ▸ mem_range_self t₂⟩
        rcases hcross' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rcases le_total a b with hab | hba <;> rcases le_total d₁ d₂ with hdd | hdd'
          · simp only [min_eq_left hab, max_eq_right hab, min_eq_left hdd,
            max_eq_right hdd] at h1 h2 h3
            exact hcross_call ηp ηq hηp_reg hηq_reg h1 h2 h3
          · simp only [min_eq_left hab, max_eq_right hab, min_eq_right hdd',
            max_eq_left hdd'] at h1 h2 h3
            obtain ⟨x, hx1, hx2⟩ := hcross_call ηp ηq.symm hηp_reg
              (by simpa [Path.symm_range] using hηq_reg) h1 h2 h3
            exact ⟨x, hx1, by simpa [Path.symm_range] using hx2⟩
          · simp only [min_eq_right hba, max_eq_left hba, min_eq_left hdd,
            max_eq_right hdd] at h1 h2 h3
            obtain ⟨x, hx1, hx2⟩ := hcross_call ηp.symm ηq
              (by simpa [Path.symm_range] using hηp_reg) hηq_reg h1 h2 h3
            exact ⟨x, by simpa [Path.symm_range] using hx1, hx2⟩
          · simp only [min_eq_right hba, max_eq_left hba, min_eq_right hdd',
            max_eq_left hdd'] at h1 h2 h3
            obtain ⟨x, hx1, hx2⟩ := hcross_call ηp.symm ηq.symm
              (by simpa [Path.symm_range] using hηp_reg)
              (by simpa [Path.symm_range] using hηq_reg) h1 h2 h3
            exact ⟨x, by simpa [Path.symm_range] using hx1, by simpa [Path.symm_range] using hx2⟩
        · rcases le_total d₁ d₂ with hdd | hdd' <;> rcases le_total a b with hab | hba
          · simp only [min_eq_left hdd, max_eq_right hdd, min_eq_left hab,
            max_eq_right hab] at h1 h2 h3
            obtain ⟨x, hx1, hx2⟩ := hcross_call ηq ηp hηq_reg hηp_reg h1 h2 h3
            exact ⟨x, hx2, hx1⟩
          · simp only [min_eq_left hdd, max_eq_right hdd, min_eq_right hba,
            max_eq_left hba] at h1 h2 h3
            obtain ⟨x, hx1, hx2⟩ := hcross_call ηq ηp.symm hηq_reg
              (by simpa [Path.symm_range] using hηp_reg) h1 h2 h3
            exact ⟨x, by simpa [Path.symm_range] using hx2, hx1⟩
          · simp only [min_eq_right hdd', max_eq_left hdd', min_eq_left hab,
            max_eq_right hab] at h1 h2 h3
            obtain ⟨x, hx1, hx2⟩ := hcross_call ηq.symm ηp
              (by simpa [Path.symm_range] using hηq_reg) hηp_reg h1 h2 h3
            exact ⟨x, hx2, by simpa [Path.symm_range] using hx1⟩
          · simp only [min_eq_right hdd', max_eq_left hdd', min_eq_right hba,
            max_eq_left hba] at h1 h2 h3
            obtain ⟨x, hx1, hx2⟩ := hcross_call ηq.symm ηp.symm
              (by simpa [Path.symm_range] using hηq_reg)
              (by simpa [Path.symm_range] using hηp_reg) h1 h2 h3
            exact ⟨x, by simpa [Path.symm_range] using hx2, by simpa [Path.symm_range] using hx1⟩
      -- Deduce `x ∈ (seg p).image ∩ (seg q).image` via Properties 1 and 2!
      obtain ⟨x, hxp_η, hxq_η⟩ := hinter_η
      have htail_eq_pt : ∀ (m : Fin (r + 1)), x ∈ segment ℝ (φ (θ m)) (pt m) →
          x ∈ γ_core.image → x = pt m := by
        intro m hxm hximg
        dsimp only [θ, pt] at hxm ⊢
        split_ifs at hxm ⊢ with h0
        · dsimp only [φ] at hxm; rw [boundaryArcFrom_zero, segment_same,
          mem_singleton_iff] at hxm; exact hxm
        · exact htail_hit_tour ⟨m.1 - 1, by omega⟩ hxm hximg
      have htails_eq : ∀ {m₁ m₂ : Fin (r + 1)}, m₁ ≠ m₂ →
          x ∈ segment ℝ (φ (θ m₁)) (pt m₁) → x ∈ segment ℝ (φ (θ m₂)) (pt m₂) →
          x = pt m₁ ∧ x = pt m₂ := by
        intro m₁ m₂ hne hx1 hx2
        dsimp only [θ, pt] at hx1 hx2 ⊢
        split_ifs at hx1 hx2 ⊢ with h1 h2 h2
        · exact absurd (Fin.ext (by omega)) hne
        · dsimp only [φ] at hx1; rw [boundaryArcFrom_zero, segment_same, mem_singleton_iff] at hx1
          let k₂ : Fin r := ⟨m₂.1 - 1, by omega⟩
          have hs_cut : s ∈ cutSegment P (c k₂).1.1 (c k₂).1.2 :=
            hx1 ▸ (convex_segment _ _).segment_subset (haPt_props k₂).2.2.2 (hw_mem k₂).2 hx2
          exact absurd hs_cut (isEssentialCut_of_mem_essentialCuts (c k₂).2).1.2.1
        · dsimp only [φ] at hx2; rw [boundaryArcFrom_zero, segment_same, mem_singleton_iff] at hx2
          let k₁ : Fin r := ⟨m₁.1 - 1, by omega⟩
          have hs_cut : s ∈ cutSegment P (c k₁).1.1 (c k₁).1.2 :=
            hx2 ▸ (convex_segment _ _).segment_subset (haPt_props k₁).2.2.2 (hw_mem k₁).2 hx1
          exact absurd hs_cut (isEssentialCut_of_mem_essentialCuts (c k₁).2).1.2.1
        · refine htail_inter (fun heq ↦ hne (Fin.ext ?_)) hx1 hx2
          have hv : m₁.1 - 1 = m₂.1 - 1 := congrArg Fin.val heq
          omega
      have hdisj_ends : ∀ u ∈ ({liftPerm π_opt p, liftPerm π_opt (finRotate (r +
        1) p)} : Set (Fin (r + 1))),
          ∀ v ∈ ({liftPerm π_opt q, liftPerm π_opt (finRotate (r + 1) q)} : Set (Fin (r + 1))), u ≠
            v := by
        intro u hu v hv heq; subst heq
        let a := liftPerm π_opt p
        let b := liftPerm π_opt (finRotate (r + 1) p)
        let d₁ := liftPerm π_opt q
        let d₂ := liftPerm π_opt (finRotate (r + 1) q)
        have hcross' : CycleCrosses a b d₁ d₂ := hcross
        have hu1 : u = min a b ∨ u = max a b := by
          rcases hu with rfl | rfl <;> rcases le_total a b with h | h
          · exact Or.inl (min_eq_left h).symm
          · exact Or.inr (max_eq_left h).symm
          · exact Or.inr (max_eq_right h).symm
          · exact Or.inl (min_eq_right h).symm
        have hv1 : u = min d₁ d₂ ∨ u = max d₁ d₂ := by
          rcases hv with rfl | rfl <;> rcases le_total d₁ d₂ with h | h
          · exact Or.inl (min_eq_left h).symm
          · exact Or.inr (max_eq_left h).symm
          · exact Or.inr (max_eq_right h).symm
          · exact Or.inl (min_eq_right h).symm
        rcases hcross' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          rcases hu1 with hu1 | hu1 <;> rcases hv1 with hv1 | hv1 <;>
          simp only [← hu1, ← hv1, Fin.lt_def] at h1 h2 h3 <;> omega
      have hxp_seg : x ∈ (seg p).image ∧ x ∈ (seg q).image := by
        have hstart_p : pt (liftPerm π_opt p) ∈ (seg p).image :=
          (hvert_eq p).1 ▸ (seg p).start_mem_image
        have hend_p : pt (liftPerm π_opt (finRotate (r + 1) p)) ∈ (seg p).image :=
          (hvert_eq p).2 ▸ (seg p).end_mem_image
        have hstart_q : pt (liftPerm π_opt q) ∈ (seg q).image :=
          (hvert_eq q).1 ▸ (seg q).start_mem_image
        have hend_q : pt (liftPerm π_opt (finRotate (r + 1) q)) ∈ (seg q).image :=
          (hvert_eq q).2 ▸ (seg q).end_mem_image
        rcases hηp_sub hxp_η with (hp1 | hp2) | hp3 <;> rcases hηq_sub hxq_η with (hq1 | hq2) | hq3
        · obtain ⟨e1, e2⟩ := htails_eq (hdisj_ends _ (Or.inl rfl) _ (Or.inl rfl)) hp1 hq1
          exact ⟨e1 ▸ hstart_p, e2 ▸ hstart_q⟩
        · exact ⟨(htail_eq_pt _ hp1 (hseg_img q hq2)) ▸ hstart_p, hq2⟩
        · obtain ⟨e1, e2⟩ := htails_eq (hdisj_ends _ (Or.inl rfl) _ (Or.inr rfl)) hp1 hq3
          exact ⟨e1 ▸ hstart_p, e2 ▸ hend_q⟩
        · exact ⟨hp2, (htail_eq_pt _ hq1 (hseg_img p hp2)) ▸ hstart_q⟩
        · exact ⟨hp2, hq2⟩
        · exact ⟨hp2, (htail_eq_pt _ hq3 (hseg_img p hp2)) ▸ hend_q⟩
        · obtain ⟨e1, e2⟩ := htails_eq (hdisj_ends _ (Or.inr rfl) _ (Or.inl rfl)) hp3 hq1
          exact ⟨e1 ▸ hend_p, e2 ▸ hstart_q⟩
        · exact ⟨(htail_eq_pt _ hp3 (hseg_img q hq2)) ▸ hend_p, hq2⟩
        · obtain ⟨e1, e2⟩ := htails_eq (hdisj_ends _ (Or.inr rfl) _ (Or.inr rfl)) hp3 hq3
          exact ⟨e1 ▸ hend_p, e2 ▸ hend_q⟩
      -- Reverse the block `[p, q)` — realizable with strictly smaller `circlePerimeter`,
      -- contradicting minimality!
      have hrev_real : RealizesPerm P s w γ_core.image γ_core.length (revBlock π_opt p q hpq) :=
        realizesPerm_revBlock_of_inter hpq seg hseg_img hseg_len hxp_seg.1 hxp_seg.2
      have hrev_mem : revBlock π_opt p q hpq ∈ Ach :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev_real⟩
      exact not_lt.mpr (hπ_opt_min _ hrev_mem) (circlePerimeter_revBlock_lt π_opt hpq hcross)
    intro p q hcross
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact hlt_no hlt hcross
    · rcases hcross with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> exact lt_irrefl _ h1
    · exact hlt_no hgt (cycleCrosses_symm hcross)
  -- By `no_crossing_cycle_is_id_or_rev`, either `π_opt = 1` or `π_opt = Fin.rev`!
  refine ⟨w, fun k ↦ (hw_mem k).2, ?_⟩
  rcases no_crossing_cycle_is_id_or_rev π_opt hno_cross with hid | hrev
  · have hπ_eq : π_opt = Equiv.refl (Fin r) := Equiv.ext hid
    rwa [← hπ_eq]
  · -- Reverse the entire tour chain `seg` (`j ↦ (seg (Fin.rev j)).symm`) to get `Equiv.refl (Fin
    -- r)`!
    obtain ⟨seg, hseg_img, hseg_len⟩ := hπ_opt_real
    have hvert_rev : ∀ j : Fin (r + 2),
        tourVert s w π_opt (Fin.rev j) = tourVert s w (Equiv.refl (Fin r)) j := fun j ↦ by
      unfold tourVert
      by_cases h0 : j.1 = 0
      · simp [h0]
      · by_cases hr1 : j.1 = r + 1
        · simp [hr1]
        · have hrev0 : (Fin.rev j).1 ≠ 0 := by simp [Fin.val_rev]; omega
          have hrevr : (Fin.rev j).1 ≠ r + 1 := by simp [Fin.val_rev]; omega
          simp only [h0, hr1, hrev0, hrevr, ↓reduceDIte, hrev, Equiv.refl_apply]
          congr 1; exact Fin.ext (by simp [Fin.val_rev]; omega)
    have hcast_img : ∀ {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (γ : RectilinearPath (polygonRegion P) a₁ b₁),
        (ha ▸ hb ▸ γ : RectilinearPath (polygonRegion P) a₂ b₂).image = γ.image := by
      rintro _ _ _ _ rfl rfl γ; rfl
    have hcast_len : ∀ {a₁ a₂ b₁ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (γ : RectilinearPath (polygonRegion P) a₁ b₁),
        (ha ▸ hb ▸ γ : RectilinearPath (polygonRegion P) a₂ b₂).length = γ.length := by
      rintro _ _ _ _ rfl rfl γ; rfl
    let seg' : (j : Fin (r + 1)) →
        RectilinearPath (polygonRegion P) (tourVert s w (Equiv.refl (Fin r)) j.castSucc)
          (tourVert s w (Equiv.refl (Fin r)) j.succ) := fun j ↦
      have ha : tourVert s w π_opt (Fin.rev j).succ =
          tourVert s w (Equiv.refl (Fin r)) j.castSucc := by
        have h1 : (Fin.rev j).succ = Fin.rev j.castSucc := Fin.ext (by simp [Fin.val_rev]; omega)
        rw [h1]; exact hvert_rev j.castSucc
      have hb : tourVert s w π_opt (Fin.rev j).castSucc =
          tourVert s w (Equiv.refl (Fin r)) j.succ := by
        have h1 : (Fin.rev j).castSucc = Fin.rev j.succ := Fin.ext (by simp [Fin.val_rev])
        rw [h1]; exact hvert_rev j.succ
      ha ▸ hb ▸ (seg (Fin.rev j)).symm
    refine ⟨seg', fun j ↦ ?_, ?_⟩
    · dsimp only [seg']; rw [hcast_img, RectilinearPath.image_symm]; exact hseg_img _
    · have hsum : ∑ j : Fin (r + 1), (seg' j).length =
          ∑ j : Fin (r + 1), (seg (Fin.revPerm j)).length := by
        apply Finset.sum_congr rfl; intro j _
        dsimp only [seg']; rw [hcast_len, RectilinearPath.length_symm]; rfl
      rw [hsum, Equiv.sum_comp Fin.revPerm (fun j ↦ (seg j).length)]
      exact hseg_len

/-! ### Part 3: L1 Geodesic Chains and Corollary 1 (`lem:shortest`, `main.tex:73-76`) -/

/-- Sum of consecutive `l1GeodesicEDist`s along an open chain `a → ps.0 → ⋯ → ps.last → b`. -/
noncomputable def l1GeodesicOpenChainEDist (P : SimplePolygon ℝ ℂ) (a : ℂ) : List ℂ → ℂ → ℝ≥0∞
  | [], b => l1GeodesicEDist P a b
  | c :: cs, b => l1GeodesicEDist P a c + l1GeodesicOpenChainEDist P c cs b

/-- Open geodesic chain with no intermediate waypoints equals `l1GeodesicEDist P a b`. -/
theorem l1GeodesicOpenChainEDist_nil (P : SimplePolygon ℝ ℂ) (a b : ℂ) :
    l1GeodesicOpenChainEDist P a [] b = l1GeodesicEDist P a b := by rfl

/-- Recursive step of `l1GeodesicOpenChainEDist`. -/
theorem l1GeodesicOpenChainEDist_cons (P : SimplePolygon ℝ ℂ) (a c : ℂ) (cs : List ℂ)
    (b : ℂ) :
    l1GeodesicOpenChainEDist P a (c :: cs) b =
      l1GeodesicEDist P a c + l1GeodesicOpenChainEDist P c cs b := by rfl

/-- Sum of consecutive `l1GeodesicEDist`s along a closed anchored chain `s → p₀ → ⋯ → p_{r-1} → s`
(defined as `0` for the empty list). -/
noncomputable def l1GeodesicChainEDist (P : SimplePolygon ℝ ℂ) (s : ℂ) : List ℂ → ℝ≥0∞
  | [] => 0
  | p :: ps => l1GeodesicEDist P s p + l1GeodesicOpenChainEDist P p ps s

/-- Empty closed geodesic chain has length `0`. -/
theorem l1GeodesicChainEDist_nil (P : SimplePolygon ℝ ℂ) (s : ℂ) :
    l1GeodesicChainEDist P s [] = 0 := by rfl

/-- Nonempty closed geodesic chain equals the corresponding open chain from `s` back to `s`. -/
theorem l1GeodesicChainEDist_cons (P : SimplePolygon ℝ ℂ) (s p : ℂ) (ps : List ℂ) :
    l1GeodesicChainEDist P s (p :: ps) =
      l1GeodesicEDist P s p + l1GeodesicOpenChainEDist P p ps s := by rfl

/-- Realizing a closed Hanan-grid geodesic chain `s → ps → s` by a concrete `RectilinearTour P s`
of exact length `l1GeodesicChainEDist P s ps`, visiting every point in `ps`, whose waypoints all
lie in `hananGridPoints P s`. -/
theorem exists_rectilinearTour_of_l1GeodesicChain {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs : s ∈ polygonRegion P) (ps : List ℂ)
    (hps : ∀ p ∈ ps, p ∈ polygonRegion P) (hpsG : ∀ p ∈ ps, p ∈ hananGridPoints P s) :
    ∃ γ : RectilinearTour P s,
      (∀ p ∈ ps, p ∈ γ.image) ∧
      ENNReal.ofReal γ.length = l1GeodesicChainEDist P s ps ∧
      (∀ z ∈ γ.pts, z ∈ hananGridPoints P s) := by
  have hsG : s ∈ hananGridPoints P s := start_mem_hananGridPoints P s
  have hopen : ∀ (cs : List ℂ) (a b : ℂ), a ∈ polygonRegion P → b ∈ polygonRegion P →
      a ∈ hananGridPoints P s → b ∈ hananGridPoints P s →
      (∀ c ∈ cs, c ∈ polygonRegion P) → (∀ c ∈ cs, c ∈ hananGridPoints P s) →
      ∃ π : RectilinearPath (polygonRegion P) a b,
        (∀ c ∈ cs, c ∈ π.image) ∧
        ENNReal.ofReal π.length = l1GeodesicOpenChainEDist P a cs b ∧
        (∀ z ∈ π.pts, z ∈ hananGridPoints P s) := by
    intro cs
    induction cs with
    | nil =>
      intro a b ha hb haG hbG _ _
      obtain ⟨π, hlen, _, hptsG⟩ := exists_exact_hananGrid_shortest_path hP s ha hb haG hbG
      exact ⟨π, fun _ h ↦ absurd h List.not_mem_nil, hlen, hptsG⟩
    | cons c cs ih =>
      intro a b ha hb haG hbG hcs hcsG
      have hc : c ∈ polygonRegion P := hcs c List.mem_cons_self
      have hcG : c ∈ hananGridPoints P s := hcsG c List.mem_cons_self
      obtain ⟨π₁, hlen₁, _, hpts₁⟩ := exists_exact_hananGrid_shortest_path hP s ha hc haG hcG
      obtain ⟨π₂, hvis₂, hlen₂, hpts₂⟩ := ih c b hc hb hcG hbG
        (fun x hx ↦ hcs x (List.mem_cons_of_mem c hx))
        (fun x hx ↦ hcsG x (List.mem_cons_of_mem c hx))
      refine ⟨π₁.trans π₂, fun x hx ↦ ?_, ?_, fun z hz ↦ ?_⟩
      · rw [RectilinearPath.image_trans]
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl π₁.end_mem_image
        · exact Or.inr (hvis₂ x hx')
      · rw [RectilinearPath.length_trans, ENNReal.ofReal_add π₁.length_nonneg π₂.length_nonneg,
          hlen₁, hlen₂]
        rfl
      · rw [RectilinearPath.pts_trans] at hz
        rcases List.mem_append.mp hz with h1 | h2
        · exact hpts₁ z h1
        · exact hpts₂ z (List.mem_of_mem_tail h2)
  cases ps with
  | nil =>
    refine ⟨RectilinearPath.refl s, fun _ h ↦ absurd h List.not_mem_nil,
      by simp [l1GeodesicChainEDist], fun z hz ↦ ?_⟩
    rw [RectilinearPath.pts_refl, List.mem_singleton] at hz
    exact hz ▸ hsG
  | cons p ps =>
    have hp : p ∈ polygonRegion P := hps p List.mem_cons_self
    have hpG : p ∈ hananGridPoints P s := hpsG p List.mem_cons_self
    obtain ⟨π₁, hlen₁, _, hpts₁⟩ := exists_exact_hananGrid_shortest_path hP s hs hp hsG hpG
    obtain ⟨π₂, hvis₂, hlen₂, hpts₂⟩ := hopen ps p s hp hs hpG hsG
      (fun x hx ↦ hps x (List.mem_cons_of_mem p hx))
      (fun x hx ↦ hpsG x (List.mem_cons_of_mem p hx))
    refine ⟨π₁.trans π₂, fun x hx ↦ ?_, ?_, fun z hz ↦ ?_⟩
    · rw [RectilinearPath.image_trans]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl π₁.end_mem_image
      · exact Or.inr (hvis₂ x hx')
    · rw [RectilinearPath.length_trans, ENNReal.ofReal_add π₁.length_nonneg π₂.length_nonneg,
        hlen₁, hlen₂]
      rfl
    · rw [RectilinearPath.pts_trans] at hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact hpts₁ z h1
      · exact hpts₂ z (List.mem_of_mem_tail h2)

/-- Helper: `l1GeodesicChainEDist P s (List.ofFn w)` is at most the sum of lengths of any
rectilinear chain realizing the identity permutation `s → w 0 → ⋯ → w (r - 1) → s`. -/
private lemma l1GeodesicChainEDist_le_of_realizes_id {P : SimplePolygon ℝ ℂ}
    {s : ℂ} {r : ℕ} {w : Fin r → ℂ} {X : Set ℂ} {L : ℝ}
    (hreal : RealizesPerm P s w X L (Equiv.refl (Fin r))) :
    l1GeodesicChainEDist P s (List.ofFn w) ≤ ENNReal.ofReal L := by
  obtain ⟨seg, _, hsum⟩ := hreal
  have hle_seg : ∀ j : Fin (r + 1),
      l1GeodesicEDist P (tourVert s w (Equiv.refl (Fin r)) j.castSucc)
        (tourVert s w (Equiv.refl (Fin r)) j.succ) ≤ ENNReal.ofReal (seg j).length :=
    fun j ↦ l1GeodesicEDist_le (seg j)
  have hchain_le : l1GeodesicChainEDist P s (List.ofFn w) ≤
      ∑ j : Fin (r + 1), ENNReal.ofReal (seg j).length := by
    cases r with
    | zero => simp [l1GeodesicChainEDist]
    | succ m =>
      have hopen_le : ∀ (k : ℕ) (hk : k ≤ m),
          l1GeodesicOpenChainEDist P (w ⟨k, by omega⟩)
            (List.ofFn fun i : Fin (m - k) ↦ w ⟨k + 1 + i.1, by omega⟩) s ≤
            ∑ i : Fin (m - k + 1), ENNReal.ofReal (seg ⟨k + 1 + i.1, by omega⟩).length := by
        intro k hk
        suffices ∀ d : ℕ, ∀ k' : ℕ, (hk' : k' + d = m) →
            l1GeodesicOpenChainEDist P (w ⟨k', by omega⟩)
              (List.ofFn fun i : Fin d ↦ w ⟨k' + 1 + i.1, by omega⟩) s ≤
              ∑ i : Fin (d + 1), ENNReal.ofReal (seg ⟨k' + 1 + i.1, by omega⟩).length from
          this (m - k) k (by omega)
        intro d
        induction d with
        | zero =>
          intro k' hk'
          simp only [List.ofFn_zero, l1GeodesicOpenChainEDist]
          rw [Fin.sum_univ_one]
          have hsrc : tourVert s w (Equiv.refl (Fin (m + 1))) (⟨k' + 1, by omega⟩ : Fin (m +
            2)).castSucc =
              w ⟨k', by omega⟩ := by
            unfold tourVert
            have hne0 : (⟨k' + 1, by omega⟩ : Fin (m + 2)).castSucc.1 ≠ 0 := by simp
            have hne1 : (⟨k' + 1, by omega⟩ : Fin (m + 2)).castSucc.1 ≠ m + 2 := by simp; omega
            simp only [hne0, hne1, ↓reduceDIte, Equiv.refl_apply]
            congr 1
          have htgt : tourVert s w (Equiv.refl (Fin (m + 1))) (⟨k' + 1, by omega⟩ : Fin (m +
            2)).succ = s := by
            unfold tourVert
            have heq1 : (⟨k' + 1, by omega⟩ : Fin (m + 2)).succ.1 = m + 2 := by
              simp only [Fin.val_succ]; omega
            simp only [heq1, ↓reduceDIte]; split_ifs <;> rfl
          calc l1GeodesicEDist P (w ⟨k', by omega⟩) s
              = l1GeodesicEDist P
                  (tourVert s w (Equiv.refl (Fin (m + 1))) (⟨k' + 1, by omega⟩ : Fin (m +
                    2)).castSucc)
                  (tourVert s w (Equiv.refl (Fin (m + 1))) (⟨k' + 1, by omega⟩ : Fin (m +
                    2)).succ) := by
                rw [hsrc, htgt]
            _ ≤ ENNReal.ofReal (seg ⟨k' + 1, by omega⟩).length := hle_seg ⟨k' + 1, by omega⟩
            _ = ENNReal.ofReal (seg ⟨k' + 1 + (0 : Fin 1).1, by omega⟩).length := by
                simp only [Fin.val_zero]
        | succ d ihd =>
          intro k' hk'
          rw [List.ofFn_succ, l1GeodesicOpenChainEDist, Fin.sum_univ_succ]
          have hhead : l1GeodesicEDist P (w ⟨k', by omega⟩) (w ⟨k' + 1, by omega⟩) ≤
              ENNReal.ofReal (seg ⟨k' + 1, by omega⟩).length := by
            have hsrc : tourVert s w (Equiv.refl (Fin (m + 1))) (⟨k' + 1, by omega⟩ : Fin (m +
              2)).castSucc =
                w ⟨k', by omega⟩ := by
              unfold tourVert
              have hne0 : (⟨k' + 1, by omega⟩ : Fin (m + 2)).castSucc.1 ≠ 0 := by simp
              have hne1 : (⟨k' + 1, by omega⟩ : Fin (m + 2)).castSucc.1 ≠ m + 2 := by simp; omega
              simp only [hne0, hne1, ↓reduceDIte, Equiv.refl_apply]
              congr 1
            have htgt : tourVert s w (Equiv.refl (Fin (m + 1))) (⟨k' + 1, by omega⟩ : Fin (m +
              2)).succ =
                w ⟨k' + 1, by omega⟩ := by
              unfold tourVert
              have hne0 : (⟨k' + 1, by omega⟩ : Fin (m + 2)).succ.1 ≠ 0 := by simp
              have hne1 : (⟨k' + 1, by omega⟩ : Fin (m + 2)).succ.1 ≠ m + 2 := by
                simp only [Fin.val_succ]; omega
              simp only [hne0, hne1, ↓reduceDIte, Equiv.refl_apply]
              congr 1
            calc l1GeodesicEDist P (w ⟨k', by omega⟩) (w ⟨k' + 1, by omega⟩)
                = l1GeodesicEDist P
                    (tourVert s w (Equiv.refl (Fin (m + 1))) (⟨k' + 1, by omega⟩ : Fin (m +
                      2)).castSucc)
                    (tourVert s w (Equiv.refl (Fin (m + 1))) (⟨k' + 1, by omega⟩ : Fin (m +
                      2)).succ) := by
                  rw [hsrc, htgt]
              _ ≤ ENNReal.ofReal (seg ⟨k' + 1, by omega⟩).length := hle_seg ⟨k' + 1, by omega⟩
          have htail := ihd (k' + 1) (by omega)
          have hlist_eq : (List.ofFn fun i : Fin d ↦ w ⟨k' + 1 + i.succ.1, by omega⟩) =
              List.ofFn fun i : Fin d ↦ w ⟨k' + 1 + 1 + i.1, by omega⟩ := by
            congr 1; funext i; congr 1; exact Fin.ext (by simp; omega)
          have hsum_eq : (∑ i : Fin (d + 1), ENNReal.ofReal (seg ⟨k' + 1 +
            i.succ.1, by omega⟩).length) =
              ∑ i : Fin (d + 1), ENNReal.ofReal (seg ⟨k' + 1 + 1 + i.1, by omega⟩).length := by
            apply Finset.sum_congr rfl; intro i _
            have hidx : (⟨k' + 1 + i.succ.1, by omega⟩ : Fin (m + 2)) =
                ⟨k' + 1 + 1 + i.1, by omega⟩ := Fin.ext (by simp; omega)
            rw [hidx]
          rw [hlist_eq, hsum_eq]
          exact add_le_add (by simpa only [Fin.val_zero, add_zero] using hhead) htail
      rw [List.ofFn_succ, l1GeodesicChainEDist, Fin.sum_univ_succ]
      have h0 : l1GeodesicEDist P s (w 0) ≤ ENNReal.ofReal (seg 0).length := by
        have hsrc : tourVert s w (Equiv.refl (Fin (m + 1))) (0 : Fin (m + 2)).castSucc = s := by
          unfold tourVert; simp
        have htgt : tourVert s w (Equiv.refl (Fin (m + 1))) (0 : Fin (m + 2)).succ = w 0 := by
          unfold tourVert; simp
        calc l1GeodesicEDist P s (w 0)
            = l1GeodesicEDist P
                (tourVert s w (Equiv.refl (Fin (m + 1))) (0 : Fin (m + 2)).castSucc)
                (tourVert s w (Equiv.refl (Fin (m + 1))) (0 : Fin (m + 2)).succ) := by
              rw [hsrc, htgt]
          _ ≤ ENNReal.ofReal (seg 0).length := hle_seg 0
      have htail := hopen_le 0 (Nat.zero_le m)
      have hlist_eq : (List.ofFn fun i : Fin m ↦ w i.succ) =
          List.ofFn fun i : Fin (m - 0) ↦ w ⟨0 + 1 + i.1, by omega⟩ := by
        refine List.ext_getElem (by simp) (fun n h1 h2 ↦ ?_)
        simp only [List.getElem_ofFn]; congr 1; exact Fin.ext (by simp; omega)
      have hsum_eq : (∑ i : Fin (m + 1), ENNReal.ofReal (seg i.succ).length) =
          ∑ i : Fin (m - 0 + 1), ENNReal.ofReal (seg ⟨0 + 1 + i.1, by omega⟩).length := by
        refine Finset.sum_equiv (finCongr (by omega : m + 1 =
          m - 0 + 1)) (fun _ ↦ by simp) (fun i _ ↦ ?_)
        have hidx : i.succ = (⟨0 + 1 + (finCongr (by omega : m + 1 =
          m - 0 + 1) i).1, by omega⟩ : Fin (m + 2)) :=
          Fin.ext (by simp; omega)
        rw [hidx]
      rw [hlist_eq, hsum_eq]
      exact add_le_add h0 htail
  have hofReal_sum : ∑ j : Fin (r + 1), ENNReal.ofReal (seg j).length =
      ENNReal.ofReal (∑ j : Fin (r + 1), (seg j).length) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (seg j).length_nonneg)]
  exact hchain_le.trans (hofReal_sum ▸ ENNReal.ofReal_le_ofReal hsum)

/-- **Corollary 1 (`lem:shortest`, `main.tex:73-76`, single-tour form)**: given any subset `C` of
canonical essential-cut indices `Fin (essentialCuts P s).card` and any `RectilinearTour P s` `γ`
visiting every cut in `C`, there exist contact points `w : Fin C.card → ℂ` on the cuts of `C` in
strict boundary order around `∂P \ {s}` whose geodesic chain length satisfies
`l1GeodesicChainEDist P s (List.ofFn w) ≤ ENNReal.ofReal γ.length`. -/
theorem exists_ordered_cut_tour_le {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    (C : Finset (Fin (essentialCuts P s).card))
    (γ : RectilinearTour P s)
    (hvis : ∀ j ∈ C,
      (γ.image ∩ cutSegment P (essentialCutOrd P hP hs_bd j).1.1
        (essentialCutOrd P hP hs_bd j).1.2).Nonempty) :
    let eC := C.orderEmbOfFin rfl
    ∃ w : Fin C.card → ℂ,
      (∀ m : Fin C.card,
        w m ∈ cutSegment P (essentialCutOrd P hP hs_bd (eC m)).1.1
          (essentialCutOrd P hP hs_bd (eC m)).1.2) ∧
      l1GeodesicChainEDist P s (List.ofFn w) ≤ ENNReal.ofReal γ.length := by
  intro eC
  classical
  let C_cuts : Finset (Fin P.numVertices × Bool) :=
    C.image (fun j ↦ (essentialCutOrd P hP hs_bd j).1)
  have hC_ess : ∀ c ∈ C_cuts, c ∈ essentialCuts P s := by
    intro c hc; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc; exact (essentialCutOrd P hP hs_bd j).2
  have hvis_cuts : ∀ c ∈ C_cuts, (γ.image ∩ cutSegment P c.1 c.2).Nonempty := by
    intro c hc; obtain ⟨j, hjC, rfl⟩ := Finset.mem_image.mp hc; exact hvis j hjC
  obtain ⟨γ_core, hcore_len, hcore_vis, hcore_in⟩ :=
    clip_rectilinearTour_to_core hP
      (polygonBoundary_subset_polygonRegion P hs_bd) hC_ess γ hvis_cuts
  let cSeq : Fin C.card → { x // x ∈ essentialCuts P s } :=
    fun m ↦ essentialCutOrd P hP hs_bd (eC m)
  have hc_mono : StrictMono (fun m : Fin C.card ↦ cutBoundaryStart P s hs_bd (cSeq m).1) :=
    (essentialCutOrd_strictMono_start hP hs_bd).comp eC.strictMono
  have hc_vis : ∀ m : Fin C.card,
    (γ_core.image ∩ cutSegment P (cSeq m).1.1 (cSeq m).1.2).Nonempty :=
    fun m ↦ hcore_vis (cSeq m).1 (Finset.mem_image_of_mem _ (C.orderEmbOfFin_mem rfl m))
  have hc_in : ∀ m : Fin C.card,
      γ_core.image ⊆ cutReachable P s (cutSegment P (cSeq m).1.1 (cSeq m).1.2) ∪
        cutSegment P (cSeq m).1.1 (cSeq m).1.2 :=
    fun m ↦ hcore_in (cSeq m).1 (Finset.mem_image_of_mem _ (C.orderEmbOfFin_mem rfl m))
  obtain ⟨w, hw_cut, hreal_id⟩ :=
    uncross_core_tour_to_boundary_order hP hs_bd cSeq hc_mono γ_core hc_vis hc_in
  exact ⟨w, hw_cut,
    (l1GeodesicChainEDist_le_of_realizes_id hreal_id).trans (ENNReal.ofReal_le_ofReal hcore_len)⟩

/-- **Corollary 1 (`lem:shortest`, `main.tex:73-76`, `k`-robot form)**: for any `k`-robot
rectilinear watchman routes `γ : Fin k → RectilinearTour P s` (`k > 0`, `s ∈ ∂P`), there exist
cut assignments `C : Fin k → Finset (Fin (essentialCuts P s).card)` covering all essential cuts and
strictly boundary-ordered contact points `w i : Fin (C i).card → ℂ` on those cuts whose geodesic
chain lengths satisfy `l1GeodesicChainEDist P s (List.ofFn (w i)) ≤ ENNReal.ofReal (γ i).length`
for every robot `i`. -/
theorem exists_ordered_cut_routes_le {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) {s : ℂ} (hs_bd : s ∈ polygonBoundary P)
    {k : ℕ} (hk : 0 < k) (γ : Fin k → RectilinearTour P s)
    (hfeas : IsRectilinearWatchmanRoutes γ) :
    ∃ (C : Fin k → Finset (Fin (essentialCuts P s).card))
      (w : (i : Fin k) → Fin (C i).card → ℂ),
      (∀ j : Fin (essentialCuts P s).card, ∃ i : Fin k, j ∈ C i) ∧
      (∀ (i : Fin k) (m : Fin (C i).card),
        w i m ∈ cutSegment P (essentialCutOrd P hP hs_bd ((C i).orderEmbOfFin rfl m)).1.1
          (essentialCutOrd P hP hs_bd ((C i).orderEmbOfFin rfl m)).1.2) ∧
      (∀ i : Fin k, l1GeodesicChainEDist P s (List.ofFn (w i)) ≤ ENNReal.ofReal (γ i).length) := by
  classical
  have hs := polygonBoundary_subset_polygonRegion P hs_bd
  have hcuts := (isRectilinearWatchmanRoutes_iff_visit_essentialCuts hP hs hk γ).mp hfeas
  let C : Fin k → Finset (Fin (essentialCuts P s).card) := fun i ↦
    Finset.univ.filter (fun j ↦
      ((γ i).image ∩ cutSegment P (essentialCutOrd P hP hs_bd j).1.1
        (essentialCutOrd P hP hs_bd j).1.2).Nonempty)
  have hcov : ∀ j : Fin (essentialCuts P s).card, ∃ i : Fin k, j ∈ C i := fun j ↦ by
    obtain ⟨i, hi⟩ := hcuts (essentialCutOrd P hP hs_bd j).1 (essentialCutOrd P hP hs_bd j).2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hper : ∀ i : Fin k,
      ∃ wi : Fin (C i).card → ℂ,
        (∀ m : Fin (C i).card,
          wi m ∈ cutSegment P (essentialCutOrd P hP hs_bd ((C i).orderEmbOfFin rfl m)).1.1
            (essentialCutOrd P hP hs_bd ((C i).orderEmbOfFin rfl m)).1.2) ∧
        l1GeodesicChainEDist P s (List.ofFn wi) ≤ ENNReal.ofReal (γ i).length := fun i ↦
    exists_ordered_cut_tour_le hP hs_bd (C i) (γ i) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  let w : (i : Fin k) → Fin (C i).card → ℂ := fun i ↦ Classical.choose (hper i)
  have hspec : ∀ i : Fin k,
      (∀ m : Fin (C i).card,
        w i m ∈ cutSegment P (essentialCutOrd P hP hs_bd ((C i).orderEmbOfFin rfl m)).1.1
          (essentialCutOrd P hP hs_bd ((C i).orderEmbOfFin rfl m)).1.2) ∧
      l1GeodesicChainEDist P s (List.ofFn (w i)) ≤ ENNReal.ofReal (γ i).length :=
    fun i ↦ Classical.choose_spec (hper i)
  exact ⟨C, w, hcov, fun i ↦ (hspec i).1, fun i ↦ (hspec i).2⟩

end

end Papers.arxiv_2405_21034
