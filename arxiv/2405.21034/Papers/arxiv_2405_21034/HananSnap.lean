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

public import Papers.arxiv_2405_21034.HananGrid

/-!
# Hanan-Grid Coordinate Snapping and Exact Shortest L1 Paths

This module proves that rectilinear paths between Hanan grid points in a simple orthogonal
polygon can be snapped onto the Hanan grid without increasing length, and that shortest L1
geodesic paths between Hanan grid points are attained by duplicate-free Hanan-grid paths
(`main.tex:81-100`).

## Main results
* `exists_hananGrid_rectilinearPath_le`: any rectilinear path between two points in
  `hananGridPoints P s` can be snapped onto `hananGridPoints P s` without increasing length.
* `exists_nodup_rectilinearPath_le`: any rectilinear path can be shortcut to a duplicate-free
  rectilinear path using a subset of its vertices without increasing length.
* `exists_exact_hananGrid_shortest_path`: between any two points of `hananGridPoints P s` inside
  `polygonRegion P`, the L1 geodesic distance `l1GeodesicEDist P a b` is attained by a rectilinear
  path whose vertices all lie in `hananGridPoints P s`.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped ENNReal unitInterval

public section

/-! ### Part 4: Hanan-Grid Coordinate Snapping and Exact Hanan-Grid Shortest L1 Paths -/

private lemma foldl_add_map {α β : Type*} (g : α → β) (f : β → ℝ) (l : List α) :
    (l.map g).foldl (fun acc e ↦ acc + f e) 0 = l.foldl (fun acc e ↦ acc + f (g e)) 0 := by
  have hgen : ∀ init : ℝ, (l.map g).foldl (fun acc e ↦ acc + f e) init =
      l.foldl (fun acc e ↦ acc + f (g e)) init := by
    induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.map_cons, List.foldl_cons]; exact ih _
  exact hgen 0

private lemma zip_tail_map {α β : Type*} (g : α → β) (l : List α) :
    (l.map g).zip (l.map g).tail = (l.zip l.tail).map (fun p ↦ (g p.1, g p.2)) := by
  cases l with
  | nil => simp
  | cons x xs =>
    simp only [List.map_cons, List.tail_cons]
    induction xs generalizing x with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.zip_cons_cons, ih y]

private lemma isChain_map_of {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (g : α → β)
    (h : ∀ u v, R u v → S (g u) (g v)) :
    ∀ {l : List α}, l.IsChain R → (l.map g).IsChain S
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | x :: y :: rest, hch => by
    rw [List.isChain_cons_cons] at hch
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨h x y hch.1, isChain_map_of g h hch.2⟩

/-- Snapping one off-grid `x`-coordinate of a rectilinear path onto either its left Hanan column
wall or the next larger coordinate in the path/column does not increase length (by affineness). -/
private lemma snap_one_offgrid_x {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) {a b : ℂ} (ha : a ∈ polygonRegion P)
    (haX : a.re ∈ hananX P s) (hbX : b.re ∈ hananX P s)
    (π : RectilinearPath (polygonRegion P) a b)
    (hpos : 0 < ((π.pts.map (·.re)).toFinset.filter (· ∉ hananX P s)).card) :
    ∃ π' : RectilinearPath (polygonRegion P) a b,
      π'.length ≤ π.length ∧
      ((π'.pts.map (·.re)).toFinset.filter (· ∉ hananX P s)).card <
        ((π.pts.map (·.re)).toFinset.filter (· ∉ hananX P s)).card ∧
      (∀ z ∈ π'.pts, z.im ∈ π.pts.map (·.im)) := by
  classical
  let offX := (π.pts.map (·.re)).toFinset.filter (· ∉ hananX P s)
  have hoff_ne : offX.Nonempty := Finset.card_pos.mp hpos
  let ξ : ℝ := offX.min' hoff_ne
  have hξ_mem : ξ ∈ offX := Finset.min'_mem offX hoff_ne
  have hξ_in : ξ ∈ π.pts.map (·.re) := List.mem_toFinset.mp (Finset.mem_filter.mp hξ_mem).1
  have hξ_notX : ξ ∉ hananX P s := (Finset.mem_filter.mp hξ_mem).2
  have hξ_le_off : ∀ x ∈ offX, ξ ≤ x := fun x hx ↦ Finset.min'_le offX x hx
  -- Find the unique open Hanan column `(xL, xR)` containing `ξ`.
  obtain ⟨z0, hz0_mem, hz0_re⟩ := List.mem_map.mp hξ_in
  have hz0_P : z0 ∈ polygonRegion P :=
    π.image_subset ha (RectilinearPath.mem_image_iff.mpr (Or.inl hz0_mem))
  have hbox := polygonRegion_subset_hananBox s hz0_P
  obtain ⟨hx2, _⟩ := two_le_hananX_and_hananY hP s
  have hcol : ∃ col : Fin ((hananX P s).card - 1),
      hananXEmb P s ⟨col.val, by omega⟩ < ξ ∧ ξ < hananXEmb P s ⟨col.val + 1, by omega⟩ := by
    let Sx := Finset.univ.filter fun j : Fin (hananX P s).card ↦ hananXEmb P s j < ξ
    have h0_mem : (⟨0, by omega⟩ : Fin (hananX P s).card) ∈ Sx := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hmin : hananXEmb P s ⟨0, by omega⟩ = (hananX P s).min' (hananX_nonempty P s) := by
        apply le_antisymm
        · obtain ⟨j, hj⟩ : ∃ j, hananXEmb P s j = (hananX P s).min' (hananX_nonempty P s) := by
            have : (hananX P s).min' (hananX_nonempty P s) ∈ range (hananXEmb P s) := by
              rw [range_hananXEmb]; exact Finset.min'_mem _ _
            exact this
          rw [← hj]; exact (hananXEmb P s).monotone (Nat.zero_le _)
        · exact Finset.min'_le _ _ (hananXEmb_mem P s _)
      rw [hmin]
      exact lt_of_le_of_ne (hz0_re ▸ hbox.1) fun h ↦ hξ_notX (h ▸ Finset.min'_mem _ _)
    let jM := Sx.max' ⟨⟨0, by omega⟩, h0_mem⟩
    have hjM_lt : hananXEmb P s jM < ξ := (Finset.mem_filter.mp (Finset.max'_mem Sx _)).2
    have hjM_notlast : jM.val < (hananX P s).card - 1 := by
      by_contra hge
      have hjlast : jM = ⟨(hananX P s).card - 1, by omega⟩ :=
        Fin.ext (by dsimp only; have := jM.isLt; omega)
      have hmax : hananXEmb P s ⟨(hananX P s).card - 1, by omega⟩ =
          (hananX P s).max' (hananX_nonempty P s) := by
        apply le_antisymm
        · exact Finset.le_max' _ _ (hananXEmb_mem P s _)
        · obtain ⟨j, hj⟩ : ∃ j, hananXEmb P s j = (hananX P s).max' (hananX_nonempty P s) := by
            have : (hananX P s).max' (hananX_nonempty P s) ∈ range (hananXEmb P s) := by
              rw [range_hananXEmb]; exact Finset.max'_mem _ _
            exact this
          rw [← hj]; exact (hananXEmb P s).monotone (show j.val ≤ (hananX P s).card - 1 by
            have := j.isLt; omega)
      rw [hjlast, hmax] at hjM_lt
      exact not_le.mpr hjM_lt (hz0_re ▸ hbox.2.1)
    refine ⟨⟨jM.val, hjM_notlast⟩, hjM_lt, ?_⟩
    have hge_next : ξ ≤ hananXEmb P s ⟨jM.val + 1, by omega⟩ := by
      by_contra hlt'; push Not at hlt'
      have hle' := Finset.le_max' Sx ⟨jM.val +
        1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
      have : jM.val + 1 ≤ jM.val := hle'
      omega
    exact lt_of_le_of_ne hge_next fun h ↦ hξ_notX (h ▸ hananXEmb_mem P s _)
  obtain ⟨col, hξ_lo, hξ_hi⟩ := hcol
  let xL : ℝ := hananXEmb P s ⟨col.val, by omega⟩
  let xR : ℝ := hananXEmb P s ⟨col.val + 1, by omega⟩
  have hxL_in : xL ∈ hananX P s := hananXEmb_mem P s _
  have hxR_in : xR ∈ hananX P s := hananXEmb_mem P s _
  -- Next larger coordinate in `(π.pts.map (·.re)) ∪ {xR}` strictly above `ξ`.
  let above : Finset ℝ := insert xR ((π.pts.map (·.re)).toFinset.filter (ξ < ·))
  have habove_ne : above.Nonempty := ⟨xR, Finset.mem_insert_self _ _⟩
  let xN : ℝ := above.min' habove_ne
  have hxN_le_xR : xN ≤ xR := Finset.min'_le above xR (Finset.mem_insert_self _ _)
  have hξ_lt_xN : ξ < xN := by
    have hmem := Finset.min'_mem above habove_ne
    rcases Finset.mem_insert.mp hmem with h | h
    · change ξ < above.min' habove_ne; rw [h]; exact hξ_hi
    · exact (Finset.mem_filter.mp h).2
  -- Every waypoint coordinate `w.re ≠ ξ` satisfies `w.re ≤ xL` or `xN ≤ w.re`!
  have hsep : ∀ z ∈ π.pts, z.re ≠ ξ → z.re ≤ xL ∨ xN ≤ z.re := by
    intro z hz hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      by_contra hgtL; push Not at hgtL
      have hz_notX : z.re ∉ hananX P s := notMem_hananX_between col hgtL (hlt.trans hξ_hi)
      have hz_off : z.re ∈ offX :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hz), hz_notX⟩
      exact not_le.mpr hlt (hξ_le_off z.re hz_off)
    · right
      exact Finset.min'_le above z.re (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hz), hgt⟩))
  -- Replacing every point with `.re = ξ` by `⟨λ, .im⟩` (`λ ∈ [xL, xN]`) stays in `polygonRegion P`.
  let mv (lam : ℝ) (z : ℂ) : ℂ := if z.re = ξ then ⟨lam, z.im⟩ else z
  have hmkPath : ∀ lam : ℝ, xL ≤ lam → lam ≤ xN →
      ∃ π' : RectilinearPath (polygonRegion P) a b, π'.pts = π.pts.map (mv lam) := by
    intro lam hlo hhi
    have hhiR : lam ≤ xR := hhi.trans hxN_le_xR
    have ha_ne : a.re ≠ ξ := fun h ↦ hξ_notX (h ▸ haX)
    have hb_ne : b.re ≠ ξ := fun h ↦ hξ_notX (h ▸ hbX)
    refine ⟨{
      pts := π.pts.map (mv lam)
      nonempty := by simp [π.nonempty]
      head_eq := by
        rw [List.head_map, π.head_eq]; simp only [mv, ha_ne, ↓reduceIte]
      last_eq := by
        rw [List.getLast_map, π.last_eq]; simp only [mv, hb_ne, ↓reduceIte]
      chain_valid := ?_ }, rfl⟩
    -- Use `List.isChain_map` via valid edges of `π`.
    have hchain_mem : ∀ (l : List ℂ),
        (∀ z ∈ l, z ∈ π.pts) →
        l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ polygonRegion P) →
        (l.map (mv lam)).IsChain (fun u v ↦ IsAxisAligned u v ∧
          segment ℝ u v ⊆ polygonRegion P) := by
      intro l
      induction l with
      | nil => intro _ _; exact List.isChain_nil
      | cons u rest ih =>
        intro hmem hch
        cases rest with
        | nil => exact List.isChain_singleton _
        | cons v rest' =>
          rw [List.isChain_cons_cons] at hch
          rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
          refine ⟨?_, ih (fun z hz ↦ hmem z (List.mem_cons_of_mem u hz)) hch.2⟩
          obtain ⟨hax, hseg⟩ := hch.1
          have hu_in : u ∈ π.pts := hmem u List.mem_cons_self
          have hv_in : v ∈ π.pts := hmem v (List.mem_cons_of_mem u List.mem_cons_self)
          by_cases huξ : u.re = ξ <;> by_cases hvξ : v.re = ξ
          · -- Both on `x = ξ`: vertical segment shifted to `x = lam` via `strip_invariance_x`!
            simp only [mv, huξ, hvξ, ↓reduceIte]
            refine ⟨isAxisAligned_iff.mpr (Or.inl rfl), ?_⟩
            rintro w ⟨t1, t2, ht1, ht2, ht12, rfl⟩
            have ht2_eq : t2 = 1 - t1 := by linarith
            subst ht2_eq
            have hw_eq : t1 • (⟨lam, u.im⟩ : ℂ) + (1 - t1) • (⟨lam, v.im⟩ : ℂ) =
                ⟨lam, (t1 • u + (1 - t1) • v).im⟩ := by
              apply Complex.ext <;>
                simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
                  Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                  add_zero]
              ring
            rw [hw_eq]
            have hmid_P : t1 • u + (1 - t1) • v ∈ polygonRegion P :=
              hseg ⟨t1, 1 - t1, ht1, ht2, ht12, rfl⟩
            have hmid_re : (t1 • u + (1 - t1) • v).re = ξ := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, huξ, hvξ]; ring
            exact strip_invariance_x hP s col hmid_P (hmid_re ▸ hξ_lo)
              (hmid_re ▸ hξ_hi) lam hlo hhiR
          · -- `u.re = ξ`, `v.re ≠ ξ`: must be horizontal (`u.im = v.im`)!
            have him : u.im = v.im :=
              (isAxisAligned_iff.mp hax).resolve_left fun h ↦ hvξ (h.symm.trans huξ)
            simp only [mv, huξ, hvξ, ↓reduceIte]
            refine ⟨isAxisAligned_iff.mpr (Or.inr him), ?_⟩
            rintro w ⟨t1, t2, ht1, ht2, ht12, rfl⟩
            have ht2_eq : t2 = 1 - t1 := by linarith
            subst ht2_eq
            have hw_im : (t1 • (⟨lam, u.im⟩ : ℂ) + (1 - t1) • v).im = u.im := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, ← him]; ring
            have hw_re : (t1 • (⟨lam, u.im⟩ : ℂ) + (1 - t1) • v).re =
              t1 * lam + (1 - t1) * v.re := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]
            have huP : u ∈ polygonRegion P := hseg (left_mem_segment ℝ u v)
            by_cases hwin : xL ≤ t1 * lam + (1 - t1) * v.re ∧ t1 * lam + (1 - t1) * v.re ≤ xR
            · have heq : t1 • (⟨lam, u.im⟩ : ℂ) + (1 - t1) • v =
              ⟨t1 * lam + (1 - t1) * v.re, u.im⟩ :=
                Complex.ext hw_re hw_im
              rw [heq]
              exact strip_invariance_x hP s col huP (huξ ▸ hξ_lo) (huξ ▸ hξ_hi) _ hwin.1 hwin.2
            · -- Outside `[xL, xR]`: lies on `segment ℝ u v ⊆ polygonRegion P`!
              apply hseg
              rcases hsep v hv_in hvξ with hvL | hvN
              · have hltL : t1 * lam + (1 - t1) * v.re < xL := by
                  by_contra hge; push Not at hge
                  exact hwin ⟨hge, by nlinarith⟩
                have hden : 0 < ξ - v.re := by linarith
                let α : ℝ := (t1 * lam + (1 - t1) * v.re - v.re) / (ξ - v.re)
                refine ⟨α, 1 - α, div_nonneg (by nlinarith) hden.le,
                  sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)), by ring, ?_⟩
                apply Complex.ext
                · rw [hw_re]
                  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, huξ]
                  dsimp only [α]; field_simp [hden.ne']; ring
                · rw [hw_im]
                  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, add_zero, ← him]; ring
              · have hgtR : xR < t1 * lam + (1 - t1) * v.re := by
                  by_contra hle; push Not at hle
                  exact hwin ⟨by nlinarith, hle⟩
                have hden : 0 < v.re - ξ := by linarith
                let β : ℝ := (t1 * lam + (1 - t1) * v.re - ξ) / (v.re - ξ)
                refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one hden).mpr (by nlinarith)),
                  div_nonneg (by linarith) hden.le, by ring, ?_⟩
                apply Complex.ext
                · rw [hw_re]
                  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, huξ]
                  dsimp only [β]; field_simp [hden.ne']; ring
                · rw [hw_im]
                  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, add_zero, ← him]; ring
          · -- `u.re ≠ ξ`, `v.re = ξ`: symmetric horizontal edge!
            have him : u.im = v.im :=
              (isAxisAligned_iff.mp hax).resolve_left fun h ↦ huξ (h.trans hvξ)
            simp only [mv, huξ, hvξ, ↓reduceIte]
            refine ⟨isAxisAligned_iff.mpr (Or.inr him), ?_⟩
            rintro w ⟨t1, t2, ht1, ht2, ht12, rfl⟩
            have ht2_eq : t2 = 1 - t1 := by linarith
            subst ht2_eq
            have hw_im : (t1 • u + (1 - t1) • (⟨lam, v.im⟩ : ℂ)).im = v.im := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, him]; ring
            have hw_re : (t1 • u + (1 - t1) • (⟨lam, v.im⟩ : ℂ)).re =
              t1 * u.re + (1 - t1) * lam := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]
            have hvP : v ∈ polygonRegion P := hseg (right_mem_segment ℝ u v)
            by_cases hwin : xL ≤ t1 * u.re + (1 - t1) * lam ∧ t1 * u.re + (1 - t1) * lam ≤ xR
            · have heq : t1 • u + (1 - t1) • (⟨lam, v.im⟩ : ℂ) =
              ⟨t1 * u.re + (1 - t1) * lam, v.im⟩ :=
                Complex.ext hw_re hw_im
              rw [heq]
              exact strip_invariance_x hP s col hvP (hvξ ▸ hξ_lo) (hvξ ▸ hξ_hi) _ hwin.1 hwin.2
            · apply hseg
              rcases hsep u hu_in huξ with huL | huN
              · have hltL : t1 * u.re + (1 - t1) * lam < xL := by
                  by_contra hge; push Not at hge; exact hwin ⟨hge, by nlinarith⟩
                have hden : 0 < ξ - u.re := by linarith
                let β : ℝ := (t1 * u.re + (1 - t1) * lam - u.re) / (ξ - u.re)
                refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
                  div_nonneg (by nlinarith) hden.le, by ring, ?_⟩
                apply Complex.ext
                · rw [hw_re]
                  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, hvξ]
                  dsimp only [β]; field_simp [hden.ne']; ring
                · rw [hw_im]
                  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, add_zero, him]; ring
              · have hgtR : xR < t1 * u.re + (1 - t1) * lam := by
                  by_contra hle; push Not at hle; exact hwin ⟨by nlinarith, hle⟩
                have hden : 0 < u.re - ξ := by linarith
                let α : ℝ := (t1 * u.re + (1 - t1) * lam - ξ) / (u.re - ξ)
                refine ⟨α, 1 - α, div_nonneg (by linarith) hden.le,
                  sub_nonneg.mpr ((div_le_one hden).mpr (by nlinarith)), by ring, ?_⟩
                apply Complex.ext
                · rw [hw_re]
                  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, hvξ]
                  dsimp only [α]; field_simp [hden.ne']; ring
                · rw [hw_im]
                  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, add_zero, him]; ring
          · simp only [mv, huξ, hvξ, ↓reduceIte]; exact ⟨hax, hseg⟩
    exact hchain_mem π.pts (fun _ h ↦ h) π.chain_valid
  obtain ⟨πL, hπL_pts⟩ := hmkPath xL le_rfl (hξ_lo.le.trans hξ_lt_xN.le)
  obtain ⟨πN, hπN_pts⟩ := hmkPath xN (hξ_lo.le.trans hξ_lt_xN.le) le_rfl
  -- Convex combination of lengths: `(xN - ξ) * πL.length + (ξ - xL) * πN.length = (xN - xL) *
  -- π.length`!
  have hlen_aff : (xN - ξ) * πL.length + (ξ - xL) * πN.length = (xN - xL) * π.length := by
    rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl,
      RectilinearPath.length_eq_foldl, hπL_pts, hπN_pts,
      zip_tail_map, zip_tail_map, foldl_add_map, foldl_add_map]
    have hzip_mem : ∀ e ∈ π.pts.zip π.pts.tail, e.1 ∈ π.pts ∧ e.2 ∈ π.pts := fun e he ↦
      ⟨List.of_mem_zip he |>.1, List.mem_of_mem_tail (List.of_mem_zip he).2⟩
    suffices h : ∀ (L : List (ℂ × ℂ)), (∀ e ∈ L, e.1 ∈ π.pts ∧ e.2 ∈ π.pts) →
        (xN - ξ) * L.foldl (fun acc e ↦ acc + l1Dist (mv xL e.1) (mv xL e.2)) 0 +
        (ξ - xL) * L.foldl (fun acc e ↦ acc + l1Dist (mv xN e.1) (mv xN e.2)) 0 =
        (xN - xL) * L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 from
      h _ hzip_mem
    have hshift : ∀ (f : ℂ × ℂ → ℝ) (L : List (ℂ × ℂ)) (init : ℝ),
        L.foldl (fun acc e ↦ acc + f e) init = init + L.foldl (fun acc e ↦ acc + f e) 0 := by
      intro f L; induction L with
      | nil => intro init; simp
      | cons e es ih =>
        intro init; simp only [List.foldl_cons, zero_add]
        rw [ih (init + f e), ih (f e), add_assoc]
    intro L
    induction L with
    | nil => intro _; simp
    | cons e es ih =>
      intro hmem
      simp only [List.foldl_cons, zero_add]
      rw [hshift (fun e ↦ l1Dist (mv xL e.1) (mv xL e.2)) es,
        hshift (fun e ↦ l1Dist (mv xN e.1) (mv xN e.2)) es,
        hshift (fun e ↦ l1Dist e.1 e.2) es]
      have hih := ih fun e' he' ↦ hmem e' (List.mem_cons_of_mem e he')
      have he1 := (hmem e List.mem_cons_self).1
      have he2 := (hmem e List.mem_cons_self).2
      have hedge : (xN - ξ) * l1Dist (mv xL e.1) (mv xL e.2) +
          (ξ - xL) * l1Dist (mv xN e.1) (mv xN e.2) = (xN - xL) * l1Dist e.1 e.2 := by
        by_cases h1 : e.1.re = ξ <;> by_cases h2 : e.2.re = ξ
        · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq, sub_self, abs_zero, zero_add]; ring
        · rcases hsep e.2 he2 h2 with h2L | h2N
          · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq,
              abs_of_nonneg (show 0 ≤ xL - e.2.re by linarith),
              abs_of_nonneg (show 0 ≤ xN - e.2.re by linarith),
              abs_of_nonneg (show 0 ≤ ξ - e.2.re by linarith)]
            ring
          · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq,
              abs_of_nonpos (show xL - e.2.re ≤ 0 by linarith),
              abs_of_nonpos (show xN - e.2.re ≤ 0 by linarith),
              abs_of_nonpos (show ξ - e.2.re ≤ 0 by linarith)]
            ring
        · rcases hsep e.1 he1 h1 with h1L | h1N
          · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq,
              abs_of_nonpos (show e.1.re - xL ≤ 0 by linarith),
              abs_of_nonpos (show e.1.re - xN ≤ 0 by linarith),
              abs_of_nonpos (show e.1.re - ξ ≤ 0 by linarith)]
            ring
          · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq,
              abs_of_nonneg (show 0 ≤ e.1.re - xL by linarith),
              abs_of_nonneg (show 0 ≤ e.1.re - xN by linarith),
              abs_of_nonneg (show 0 ≤ e.1.re - ξ by linarith)]
            ring
        · simp only [mv, h1, h2, ↓reduceIte]; ring
      linarith
  have hcard_lt : ∀ (lam : ℝ) (π' : RectilinearPath (polygonRegion P) a b),
      π'.pts = π.pts.map (mv lam) →
      (lam ∈ hananX P s ∨ lam ∈ π.pts.map (·.re)) → lam ≠ ξ →
      ((π'.pts.map (·.re)).toFinset.filter (· ∉ hananX P s)).card < offX.card ∧
      ∀ z ∈ π'.pts, z.im ∈ π.pts.map (·.im) := by
    intro lam π' hpts hlam hne
    constructor
    · refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨hx_in, hx_notX⟩ := Finset.mem_filter.mp hx
        rw [hpts] at hx_in
        obtain ⟨z, hz, hre⟩ := List.mem_map.mp (List.mem_toFinset.mp hx_in)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        by_cases hwξ : w.re = ξ
        · simp only [mv, hwξ, ↓reduceIte] at hre
          rw [← hre] at hx_notX ⊢
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hlam.resolve_left hx_notX), hx_notX⟩
        · simp only [mv, hwξ, ↓reduceIte] at hre
          rw [← hre]
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hw),
            hre ▸ hx_notX⟩
      · have hξ_in' := Finset.mem_filter.mp (hsub hξ_mem)
        rw [hpts] at hξ_in'
        obtain ⟨z, hz, hre⟩ := List.mem_map.mp (List.mem_toFinset.mp hξ_in'.1)
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
        by_cases hwξ : w.re = ξ
        · simp only [mv, hwξ, ↓reduceIte] at hre; exact hne hre
        · simp only [mv, hwξ, ↓reduceIte] at hre
    · intro z hz
      rw [hpts] at hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      by_cases hwξ : w.re = ξ
      · simp only [mv, hwξ, ↓reduceIte]; exact List.mem_map_of_mem hw
      · simp only [mv, hwξ, ↓reduceIte]; exact List.mem_map_of_mem hw
  have hxN_ok : xN ∈ hananX P s ∨ xN ∈ π.pts.map (·.re) := by
    rcases Finset.mem_insert.mp (Finset.min'_mem above habove_ne) with h | h
    · exact Or.inl (by dsimp only [xN]; rw [h]; exact hxR_in)
    · exact Or.inr (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
  rcases le_total πL.length πN.length with hle | hle
  · have hπL_le : πL.length ≤ π.length := by nlinarith
    obtain ⟨hc, him⟩ := hcard_lt xL πL hπL_pts (Or.inl hxL_in) hξ_lo.ne
    exact ⟨πL, hπL_le, hc, him⟩
  · have hπN_le : πN.length ≤ π.length := by nlinarith
    obtain ⟨hc, him⟩ := hcard_lt xN πN hπN_pts hxN_ok hξ_lt_xN.ne'
    exact ⟨πN, hπN_le, hc, him⟩

/-- Snapping one off-grid `y`-coordinate of a rectilinear path onto either its bottom Hanan row
wall or the next larger `y`-coordinate does not increase length (preserving all `x`-coordinates). -/
private lemma snap_one_offgrid_y {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) {a b : ℂ} (ha : a ∈ polygonRegion P)
    (haY : a.im ∈ hananY P s) (hbY : b.im ∈ hananY P s)
    (π : RectilinearPath (polygonRegion P) a b)
    (hpos : 0 < ((π.pts.map (·.im)).toFinset.filter (· ∉ hananY P s)).card) :
    ∃ π' : RectilinearPath (polygonRegion P) a b,
      π'.length ≤ π.length ∧
      ((π'.pts.map (·.im)).toFinset.filter (· ∉ hananY P s)).card <
        ((π.pts.map (·.im)).toFinset.filter (· ∉ hananY P s)).card ∧
      (∀ z ∈ π'.pts, z.re ∈ π.pts.map (·.re)) := by
  classical
  let offY := (π.pts.map (·.im)).toFinset.filter (· ∉ hananY P s)
  have hoff_ne : offY.Nonempty := Finset.card_pos.mp hpos
  let η : ℝ := offY.min' hoff_ne
  have hη_mem : η ∈ offY := Finset.min'_mem offY hoff_ne
  have hη_in : η ∈ π.pts.map (·.im) := List.mem_toFinset.mp (Finset.mem_filter.mp hη_mem).1
  have hη_notY : η ∉ hananY P s := (Finset.mem_filter.mp hη_mem).2
  have hη_le_off : ∀ y ∈ offY, η ≤ y := fun y hy ↦ Finset.min'_le offY y hy
  obtain ⟨z0, hz0_mem, hz0_im⟩ := List.mem_map.mp hη_in
  have hz0_P : z0 ∈ polygonRegion P :=
    π.image_subset ha (RectilinearPath.mem_image_iff.mpr (Or.inl hz0_mem))
  have hbox := polygonRegion_subset_hananBox s hz0_P
  obtain ⟨_, hy2⟩ := two_le_hananX_and_hananY hP s
  have hrow : ∃ row : Fin ((hananY P s).card - 1),
      hananYEmb P s ⟨row.val, by omega⟩ < η ∧ η < hananYEmb P s ⟨row.val + 1, by omega⟩ := by
    let Sy := Finset.univ.filter fun j : Fin (hananY P s).card ↦ hananYEmb P s j < η
    have h0_mem : (⟨0, by omega⟩ : Fin (hananY P s).card) ∈ Sy := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hmin : hananYEmb P s ⟨0, by omega⟩ = (hananY P s).min' (hananY_nonempty P s) := by
        apply le_antisymm
        · obtain ⟨j, hj⟩ : ∃ j, hananYEmb P s j = (hananY P s).min' (hananY_nonempty P s) := by
            have : (hananY P s).min' (hananY_nonempty P s) ∈ range (hananYEmb P s) := by
              rw [range_hananYEmb]; exact Finset.min'_mem _ _
            exact this
          rw [← hj]; exact (hananYEmb P s).monotone (Nat.zero_le _)
        · exact Finset.min'_le _ _ (hananYEmb_mem P s _)
      rw [hmin]
      exact lt_of_le_of_ne (hz0_im ▸ hbox.2.2.1) fun h ↦ hη_notY (h ▸ Finset.min'_mem _ _)
    let jM := Sy.max' ⟨⟨0, by omega⟩, h0_mem⟩
    have hjM_lt : hananYEmb P s jM < η := (Finset.mem_filter.mp (Finset.max'_mem Sy _)).2
    have hjM_notlast : jM.val < (hananY P s).card - 1 := by
      by_contra hge
      have hjlast : jM = ⟨(hananY P s).card - 1, by omega⟩ :=
        Fin.ext (by dsimp only; have := jM.isLt; omega)
      have hmax : hananYEmb P s ⟨(hananY P s).card - 1, by omega⟩ =
          (hananY P s).max' (hananY_nonempty P s) := by
        apply le_antisymm
        · exact Finset.le_max' _ _ (hananYEmb_mem P s _)
        · obtain ⟨j, hj⟩ : ∃ j, hananYEmb P s j = (hananY P s).max' (hananY_nonempty P s) := by
            have : (hananY P s).max' (hananY_nonempty P s) ∈ range (hananYEmb P s) := by
              rw [range_hananYEmb]; exact Finset.max'_mem _ _
            exact this
          rw [← hj]; exact (hananYEmb P s).monotone (show j.val ≤ (hananY P s).card - 1 by
            have := j.isLt; omega)
      rw [hjlast, hmax] at hjM_lt
      exact not_le.mpr hjM_lt (hz0_im ▸ hbox.2.2.2)
    refine ⟨⟨jM.val, hjM_notlast⟩, hjM_lt, ?_⟩
    have hge_next : η ≤ hananYEmb P s ⟨jM.val + 1, by omega⟩ := by
      by_contra hlt'; push Not at hlt'
      have hle' := Finset.le_max' Sy ⟨jM.val +
        1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
      have : jM.val + 1 ≤ jM.val := hle'
      omega
    exact lt_of_le_of_ne hge_next fun h ↦ hη_notY (h ▸ hananYEmb_mem P s _)
  obtain ⟨row, hη_lo, hη_hi⟩ := hrow
  let yB : ℝ := hananYEmb P s ⟨row.val, by omega⟩
  let yT : ℝ := hananYEmb P s ⟨row.val + 1, by omega⟩
  have hyB_in : yB ∈ hananY P s := hananYEmb_mem P s _
  have hyT_in : yT ∈ hananY P s := hananYEmb_mem P s _
  let above : Finset ℝ := insert yT ((π.pts.map (·.im)).toFinset.filter (η < ·))
  have habove_ne : above.Nonempty := ⟨yT, Finset.mem_insert_self _ _⟩
  let yN : ℝ := above.min' habove_ne
  have hyN_le_yT : yN ≤ yT := Finset.min'_le above yT (Finset.mem_insert_self _ _)
  have hη_lt_yN : η < yN := by
    rcases Finset.mem_insert.mp (Finset.min'_mem above habove_ne) with h | h
    · change η < above.min' habove_ne; rw [h]; exact hη_hi
    · exact (Finset.mem_filter.mp h).2
  have hsep : ∀ z ∈ π.pts, z.im ≠ η → z.im ≤ yB ∨ yN ≤ z.im := by
    intro z hz hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      by_contra hgtB; push Not at hgtB
      have hz_notY : z.im ∉ hananY P s := notMem_hananY_between row hgtB (hlt.trans hη_hi)
      have hz_off : z.im ∈ offY :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hz), hz_notY⟩
      exact not_le.mpr hlt (hη_le_off z.im hz_off)
    · right
      exact Finset.min'_le above z.im (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hz), hgt⟩))
  let mv (lam : ℝ) (z : ℂ) : ℂ := if z.im = η then ⟨z.re, lam⟩ else z
  have hmkPath : ∀ lam : ℝ, yB ≤ lam → lam ≤ yN →
      ∃ π' : RectilinearPath (polygonRegion P) a b, π'.pts = π.pts.map (mv lam) := by
    intro lam hlo hhi
    have hhiT : lam ≤ yT := hhi.trans hyN_le_yT
    have ha_ne : a.im ≠ η := fun h ↦ hη_notY (h ▸ haY)
    have hb_ne : b.im ≠ η := fun h ↦ hη_notY (h ▸ hbY)
    refine ⟨{
      pts := π.pts.map (mv lam)
      nonempty := by simp [π.nonempty]
      head_eq := by rw [List.head_map, π.head_eq]; simp only [mv, ha_ne, ↓reduceIte]
      last_eq := by rw [List.getLast_map, π.last_eq]; simp only [mv, hb_ne, ↓reduceIte]
      chain_valid := ?_ }, rfl⟩
    have hchain_mem : ∀ (l : List ℂ),
        (∀ z ∈ l, z ∈ π.pts) →
        l.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ polygonRegion P) →
        (l.map (mv lam)).IsChain (fun u v ↦ IsAxisAligned u v ∧
          segment ℝ u v ⊆ polygonRegion P) := by
      intro l
      induction l with
      | nil => intro _ _; exact List.isChain_nil
      | cons u rest ih =>
        intro hmem hch
        cases rest with
        | nil => exact List.isChain_singleton _
        | cons v rest' =>
          rw [List.isChain_cons_cons] at hch
          rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
          refine ⟨?_, ih (fun z hz ↦ hmem z (List.mem_cons_of_mem u hz)) hch.2⟩
          obtain ⟨hax, hseg⟩ := hch.1
          have hu_in : u ∈ π.pts := hmem u List.mem_cons_self
          have hv_in : v ∈ π.pts := hmem v (List.mem_cons_of_mem u List.mem_cons_self)
          by_cases huη : u.im = η <;> by_cases hvη : v.im = η
          · simp only [mv, huη, hvη, ↓reduceIte]
            refine ⟨isAxisAligned_iff.mpr (Or.inr rfl), ?_⟩
            rintro w ⟨t1, t2, ht1, ht2, ht12, rfl⟩
            have ht2_eq : t2 = 1 - t1 := by linarith
            subst ht2_eq
            have hw_eq : t1 • (⟨u.re, lam⟩ : ℂ) + (1 - t1) • (⟨v.re, lam⟩ : ℂ) =
                ⟨(t1 • u + (1 - t1) • v).re, lam⟩ := by
              apply Complex.ext <;>
                simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
                  Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                  add_zero]
              ring
            rw [hw_eq]
            have hmid_P : t1 • u + (1 - t1) • v ∈ polygonRegion P :=
              hseg ⟨t1, 1 - t1, ht1, ht2, ht12, rfl⟩
            have hmid_im : (t1 • u + (1 - t1) • v).im = η := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero, huη, hvη]; ring
            exact strip_invariance_y hP s row hmid_P (hmid_im ▸ hη_lo)
              (hmid_im ▸ hη_hi) lam hlo hhiT
          · have hre : u.re = v.re :=
            (isAxisAligned_iff.mp hax).resolve_right fun h ↦ hvη (h.symm.trans huη)
            simp only [mv, huη, hvη, ↓reduceIte]
            refine ⟨isAxisAligned_iff.mpr (Or.inl hre), ?_⟩
            rintro w ⟨t1, t2, ht1, ht2, ht12, rfl⟩
            have ht2_eq : t2 = 1 - t1 := by linarith
            subst ht2_eq
            have hw_re : (t1 • (⟨u.re, lam⟩ : ℂ) + (1 - t1) • v).re = u.re := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, ← hre]; ring
            have hw_im : (t1 • (⟨u.re, lam⟩ : ℂ) + (1 - t1) • v).im =
              t1 * lam + (1 - t1) * v.im := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero]
            have huP : u ∈ polygonRegion P := hseg (left_mem_segment ℝ u v)
            by_cases hwin : yB ≤ t1 * lam + (1 - t1) * v.im ∧ t1 * lam + (1 - t1) * v.im ≤ yT
            · have heq : t1 • (⟨u.re, lam⟩ : ℂ) + (1 - t1) • v =
              ⟨u.re, t1 * lam + (1 - t1) * v.im⟩ :=
                Complex.ext hw_re hw_im
              rw [heq]
              exact strip_invariance_y hP s row huP (huη ▸ hη_lo) (huη ▸ hη_hi) _ hwin.1 hwin.2
            · apply hseg
              rcases hsep v hv_in hvη with hvB | hvN
              · have hltB : t1 * lam + (1 - t1) * v.im < yB := by
                  by_contra hge; push Not at hge; exact hwin ⟨hge, by nlinarith⟩
                have hden : 0 < η - v.im := by linarith
                let α : ℝ := (t1 * lam + (1 - t1) * v.im - v.im) / (η - v.im)
                refine ⟨α, 1 - α, div_nonneg (by nlinarith) hden.le,
                  sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)), by ring, ?_⟩
                apply Complex.ext
                · rw [hw_re]
                  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, ← hre]; ring
                · rw [hw_im]
                  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, add_zero, huη]
                  dsimp only [α]; field_simp [hden.ne']; ring
              · have hgtT : yT < t1 * lam + (1 - t1) * v.im := by
                  by_contra hle; push Not at hle; exact hwin ⟨by nlinarith, hle⟩
                have hden : 0 < v.im - η := by linarith
                let β : ℝ := (t1 * lam + (1 - t1) * v.im - η) / (v.im - η)
                refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one hden).mpr (by nlinarith)),
                  div_nonneg (by linarith) hden.le, by ring, ?_⟩
                apply Complex.ext
                · rw [hw_re]
                  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, ← hre]; ring
                · rw [hw_im]
                  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, add_zero, huη]
                  dsimp only [β]; field_simp [hden.ne']; ring
          · have hre : u.re = v.re :=
            (isAxisAligned_iff.mp hax).resolve_right fun h ↦ huη (h.trans hvη)
            simp only [mv, huη, hvη, ↓reduceIte]
            refine ⟨isAxisAligned_iff.mpr (Or.inl hre), ?_⟩
            rintro w ⟨t1, t2, ht1, ht2, ht12, rfl⟩
            have ht2_eq : t2 = 1 - t1 := by linarith
            subst ht2_eq
            have hw_re : (t1 • u + (1 - t1) • (⟨v.re, lam⟩ : ℂ)).re = v.re := by
              simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, hre]; ring
            have hw_im : (t1 • u + (1 - t1) • (⟨v.re, lam⟩ : ℂ)).im =
              t1 * u.im + (1 - t1) * lam := by
              simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero]
            have hvP : v ∈ polygonRegion P := hseg (right_mem_segment ℝ u v)
            by_cases hwin : yB ≤ t1 * u.im + (1 - t1) * lam ∧ t1 * u.im + (1 - t1) * lam ≤ yT
            · have heq : t1 • u + (1 - t1) • (⟨v.re, lam⟩ : ℂ) =
              ⟨v.re, t1 * u.im + (1 - t1) * lam⟩ :=
                Complex.ext hw_re hw_im
              rw [heq]
              exact strip_invariance_y hP s row hvP (hvη ▸ hη_lo) (hvη ▸ hη_hi) _ hwin.1 hwin.2
            · apply hseg
              rcases hsep u hu_in huη with huB | huN
              · have hltB : t1 * u.im + (1 - t1) * lam < yB := by
                  by_contra hge; push Not at hge; exact hwin ⟨hge, by nlinarith⟩
                have hden : 0 < η - u.im := by linarith
                let β : ℝ := (t1 * u.im + (1 - t1) * lam - u.im) / (η - u.im)
                refine ⟨1 - β, β, sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)),
                  div_nonneg (by nlinarith) hden.le, by ring, ?_⟩
                apply Complex.ext
                · rw [hw_re]
                  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, hre]; ring
                · rw [hw_im]
                  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, add_zero, hvη]
                  dsimp only [β]; field_simp [hden.ne']; ring
              · have hgtT : yT < t1 * u.im + (1 - t1) * lam := by
                  by_contra hle; push Not at hle; exact hwin ⟨by nlinarith, hle⟩
                have hden : 0 < u.im - η := by linarith
                let α : ℝ := (t1 * u.im + (1 - t1) * lam - η) / (u.im - η)
                refine ⟨α, 1 - α, div_nonneg (by linarith) hden.le,
                  sub_nonneg.mpr ((div_le_one hden).mpr (by nlinarith)), by ring, ?_⟩
                apply Complex.ext
                · rw [hw_re]
                  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, hre]; ring
                · rw [hw_im]
                  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, add_zero, hvη]
                  dsimp only [α]; field_simp [hden.ne']; ring
          · simp only [mv, huη, hvη, ↓reduceIte]; exact ⟨hax, hseg⟩
    exact hchain_mem π.pts (fun _ h ↦ h) π.chain_valid
  obtain ⟨πB, hπB_pts⟩ := hmkPath yB le_rfl (hη_lo.le.trans hη_lt_yN.le)
  obtain ⟨πN, hπN_pts⟩ := hmkPath yN (hη_lo.le.trans hη_lt_yN.le) le_rfl
  have hlen_aff : (yN - η) * πB.length + (η - yB) * πN.length = (yN - yB) * π.length := by
    rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl,
      RectilinearPath.length_eq_foldl, hπB_pts, hπN_pts,
      zip_tail_map, zip_tail_map, foldl_add_map, foldl_add_map]
    have hzip_mem : ∀ e ∈ π.pts.zip π.pts.tail, e.1 ∈ π.pts ∧ e.2 ∈ π.pts := fun e he ↦
      ⟨(List.of_mem_zip he).1, List.mem_of_mem_tail (List.of_mem_zip he).2⟩
    suffices h : ∀ (L : List (ℂ × ℂ)), (∀ e ∈ L, e.1 ∈ π.pts ∧ e.2 ∈ π.pts) →
        (yN - η) * L.foldl (fun acc e ↦ acc + l1Dist (mv yB e.1) (mv yB e.2)) 0 +
        (η - yB) * L.foldl (fun acc e ↦ acc + l1Dist (mv yN e.1) (mv yN e.2)) 0 =
        (yN - yB) * L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 from
      h _ hzip_mem
    have hshift : ∀ (f : ℂ × ℂ → ℝ) (L : List (ℂ × ℂ)) (init : ℝ),
        L.foldl (fun acc e ↦ acc + f e) init = init + L.foldl (fun acc e ↦ acc + f e) 0 := by
      intro f L; induction L with
      | nil => intro init; simp
      | cons e es ih =>
        intro init; simp only [List.foldl_cons, zero_add]
        rw [ih (init + f e), ih (f e), add_assoc]
    intro L
    induction L with
    | nil => intro _; simp
    | cons e es ih =>
      intro hmem
      simp only [List.foldl_cons, zero_add]
      rw [hshift (fun e ↦ l1Dist (mv yB e.1) (mv yB e.2)) es,
        hshift (fun e ↦ l1Dist (mv yN e.1) (mv yN e.2)) es,
        hshift (fun e ↦ l1Dist e.1 e.2) es]
      have hih := ih fun e' he' ↦ hmem e' (List.mem_cons_of_mem e he')
      have he1 := (hmem e List.mem_cons_self).1
      have he2 := (hmem e List.mem_cons_self).2
      have hedge : (yN - η) * l1Dist (mv yB e.1) (mv yB e.2) +
          (η - yB) * l1Dist (mv yN e.1) (mv yN e.2) = (yN - yB) * l1Dist e.1 e.2 := by
        by_cases h1 : e.1.im = η <;> by_cases h2 : e.2.im = η
        · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq, sub_self, abs_zero, add_zero]; ring
        · rcases hsep e.2 he2 h2 with h2B | h2N
          · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq,
              abs_of_nonneg (show 0 ≤ yB - e.2.im by linarith),
              abs_of_nonneg (show 0 ≤ yN - e.2.im by linarith),
              abs_of_nonneg (show 0 ≤ η - e.2.im by linarith)]
            ring
          · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq,
              abs_of_nonpos (show yB - e.2.im ≤ 0 by linarith),
              abs_of_nonpos (show yN - e.2.im ≤ 0 by linarith),
              abs_of_nonpos (show η - e.2.im ≤ 0 by linarith)]
            ring
        · rcases hsep e.1 he1 h1 with h1B | h1N
          · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq,
              abs_of_nonpos (show e.1.im - yB ≤ 0 by linarith),
              abs_of_nonpos (show e.1.im - yN ≤ 0 by linarith),
              abs_of_nonpos (show e.1.im - η ≤ 0 by linarith)]
            ring
          · simp only [mv, h1, h2, ↓reduceIte, l1Dist_eq,
              abs_of_nonneg (show 0 ≤ e.1.im - yB by linarith),
              abs_of_nonneg (show 0 ≤ e.1.im - yN by linarith),
              abs_of_nonneg (show 0 ≤ e.1.im - η by linarith)]
            ring
        · simp only [mv, h1, h2, ↓reduceIte]; ring
      linarith
  have hcard_lt : ∀ (lam : ℝ) (π' : RectilinearPath (polygonRegion P) a b),
      π'.pts = π.pts.map (mv lam) →
      (lam ∈ hananY P s ∨ lam ∈ π.pts.map (·.im)) → lam ≠ η →
      ((π'.pts.map (·.im)).toFinset.filter (· ∉ hananY P s)).card < offY.card ∧
      ∀ z ∈ π'.pts, z.re ∈ π.pts.map (·.re) := by
    intro lam π' hpts hlam hne
    constructor
    · refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨hy_in, hy_notY⟩ := Finset.mem_filter.mp hy
        rw [hpts] at hy_in
        obtain ⟨z, hz, him⟩ := List.mem_map.mp (List.mem_toFinset.mp hy_in)
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        by_cases hwη : w.im = η
        · simp only [mv, hwη, ↓reduceIte] at him
          rw [← him] at hy_notY ⊢
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hlam.resolve_left hy_notY), hy_notY⟩
        · simp only [mv, hwη, ↓reduceIte] at him
          rw [← him]
          exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hw),
            him ▸ hy_notY⟩
      · have hη_in' := Finset.mem_filter.mp (hsub hη_mem)
        rw [hpts] at hη_in'
        obtain ⟨z, hz, him⟩ := List.mem_map.mp (List.mem_toFinset.mp hη_in'.1)
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
        by_cases hwη : w.im = η
        · simp only [mv, hwη, ↓reduceIte] at him; exact hne him
        · simp only [mv, hwη, ↓reduceIte] at him
    · intro z hz
      rw [hpts] at hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      by_cases hwη : w.im = η
      · simp only [mv, hwη, ↓reduceIte]; exact List.mem_map_of_mem hw
      · simp only [mv, hwη, ↓reduceIte]; exact List.mem_map_of_mem hw
  have hyN_ok : yN ∈ hananY P s ∨ yN ∈ π.pts.map (·.im) := by
    rcases Finset.mem_insert.mp (Finset.min'_mem above habove_ne) with h | h
    · exact Or.inl (by dsimp only [yN]; rw [h]; exact hyT_in)
    · exact Or.inr (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
  rcases le_total πB.length πN.length with hle | hle
  · have hπB_le : πB.length ≤ π.length := by nlinarith
    obtain ⟨hc, hre⟩ := hcard_lt yB πB hπB_pts (Or.inl hyB_in) hη_lo.ne
    exact ⟨πB, hπB_le, hc, hre⟩
  · have hπN_le : πN.length ≤ π.length := by nlinarith
    obtain ⟨hc, hre⟩ := hcard_lt yN πN hπN_pts hyN_ok hη_lt_yN.ne'
    exact ⟨πN, hπN_le, hc, hre⟩

/-- **Hanan-Grid Path Snapping Theorem**: any rectilinear path in `polygonRegion P` joining two
Hanan grid points `a, b ∈ hananGridPoints P s` can be replaced by a rectilinear path from `a` to
`b` whose waypoints all lie in `hananGridPoints P s`, without increasing length. -/
theorem exists_hananGrid_rectilinearPath_le {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) {a b : ℂ} (ha : a ∈ polygonRegion P)
    (haG : a ∈ hananGridPoints P s) (hbG : b ∈ hananGridPoints P s)
    (π : RectilinearPath (polygonRegion P) a b) :
    ∃ π' : RectilinearPath (polygonRegion P) a b,
      π'.length ≤ π.length ∧ ∀ z ∈ π'.pts, z ∈ hananGridPoints P s := by
  classical
  -- Step 1: eliminate all off-grid `x`-coordinates by strong induction.
  have hx_elim : ∀ k : ℕ, ∀ π₀ : RectilinearPath (polygonRegion P) a b,
      ((π₀.pts.map (·.re)).toFinset.filter (· ∉ hananX P s)).card = k →
      ∃ π₁ : RectilinearPath (polygonRegion P) a b,
        π₁.length ≤ π₀.length ∧ ∀ z ∈ π₁.pts, z.re ∈ hananX P s := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro π₀ hk
      by_cases hk0 : k = 0
      · refine ⟨π₀, le_rfl, fun z hz ↦ ?_⟩
        by_contra hnot
        have hmem : z.re ∈ (π₀.pts.map (·.re)).toFinset.filter (· ∉ hananX P s) :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hz), hnot⟩
        have hpos : 0 < ((π₀.pts.map (·.re)).toFinset.filter (· ∉ hananX P s)).card :=
          Finset.card_pos.mpr ⟨z.re, hmem⟩
        omega
      · obtain ⟨π₁, hlen1, hlt1, _⟩ := snap_one_offgrid_x hP s ha
          (mem_hananGridPoints_iff.mp haG).1 (mem_hananGridPoints_iff.mp hbG).1 π₀ (by omega)
        obtain ⟨π₂, hlen2, hx2⟩ := ih _ (hk ▸ hlt1) π₁ rfl
        exact ⟨π₂, hlen2.trans hlen1, hx2⟩
  -- Step 2: eliminate all off-grid `y`-coordinates while preserving `x ∈ hananX P s`.
  have hy_elim : ∀ k : ℕ, ∀ π₀ : RectilinearPath (polygonRegion P) a b,
      (∀ z ∈ π₀.pts, z.re ∈ hananX P s) →
      ((π₀.pts.map (·.im)).toFinset.filter (· ∉ hananY P s)).card = k →
      ∃ π₁ : RectilinearPath (polygonRegion P) a b,
        π₁.length ≤ π₀.length ∧ ∀ z ∈ π₁.pts, z ∈ hananGridPoints P s := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro π₀ hx0 hk
      by_cases hk0 : k = 0
      · refine ⟨π₀, le_rfl, fun z hz ↦ mem_hananGridPoints_iff.mpr ⟨hx0 z hz, ?_⟩⟩
        by_contra hnot
        have hmem : z.im ∈ (π₀.pts.map (·.im)).toFinset.filter (· ∉ hananY P s) :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hz), hnot⟩
        have hpos : 0 < ((π₀.pts.map (·.im)).toFinset.filter (· ∉ hananY P s)).card :=
          Finset.card_pos.mpr ⟨z.im, hmem⟩
        omega
      · obtain ⟨π₁, hlen1, hlt1, hre1⟩ := snap_one_offgrid_y hP s ha
          (mem_hananGridPoints_iff.mp haG).2 (mem_hananGridPoints_iff.mp hbG).2 π₀ (by omega)
        have hx1 : ∀ z ∈ π₁.pts, z.re ∈ hananX P s := fun z hz ↦ by
          obtain ⟨w, hw, hwre⟩ := List.mem_map.mp (hre1 z hz)
          exact hwre ▸ hx0 w hw
        obtain ⟨π₂, hlen2, hgrid2⟩ := ih _ (hk ▸ hlt1) π₁ hx1 rfl
        exact ⟨π₂, hlen2.trans hlen1, hgrid2⟩
  obtain ⟨π₁, hlen1, hx1⟩ := hx_elim _ π rfl
  obtain ⟨π₂, hlen2, hgrid2⟩ := hy_elim _ π₁ hx1 rfl
  exact ⟨π₂, hlen2.trans hlen1, hgrid2⟩

/-- Loop-shortening on a `RectilinearPath`: every rectilinear path can be shortened (without
introducing new waypoints and without increasing length) to a path with `pts.Nodup`. -/
theorem exists_nodup_rectilinearPath_le {R : Set ℂ} {a b : ℂ} (π : RectilinearPath R a b) :
    ∃ π' : RectilinearPath R a b,
      π'.length ≤ π.length ∧ π'.pts.Nodup ∧ ∀ z ∈ π'.pts, z ∈ π.pts := by
  classical
  suffices h : ∀ n : ℕ, ∀ π₀ : RectilinearPath R a b, π₀.pts.length = n →
      ∃ π' : RectilinearPath R a b,
        π'.length ≤ π₀.length ∧ π'.pts.Nodup ∧ ∀ z ∈ π'.pts, z ∈ π₀.pts from
    h π.pts.length π rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro π₀ hn
    by_cases hnd : π₀.pts.Nodup
    · exact ⟨π₀, le_rfl, hnd, fun _ h ↦ h⟩
    · -- Find a duplicate `z` splitting `π₀.pts = l₁ ++ [z] ++ l₂ ++ [z] ++ l₃` and drop `[z] ++
      -- l₂`.
      have hdup : ∃ (l₁ l₂ l₃ : List ℂ) (z : ℂ),
          π₀.pts = l₁ ++ z :: l₂ ++ z :: l₃ := by
        have haux : ∀ l : List ℂ, ¬ l.Nodup →
            ∃ (l₁ l₂ l₃ : List ℂ) (z : ℂ), l = l₁ ++ z :: l₂ ++ z :: l₃ := by
          intro l
          induction l with
          | nil => intro h; exact absurd List.nodup_nil h
          | cons x xs ihL =>
            intro h
            rw [List.nodup_cons] at h
            by_cases hx : x ∈ xs
            · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hx
              exact ⟨[], l₂, l₃, x, by simp⟩
            · obtain ⟨l₁, l₂, l₃, z, rfl⟩ := ihL fun hxs ↦ h ⟨hx, hxs⟩
              exact ⟨x :: l₁, l₂, l₃, z, by simp⟩
        exact haux π₀.pts hnd
      obtain ⟨l₁, l₂, l₃, z, heq⟩ := hdup
      let l' : List ℂ := l₁ ++ z :: l₃
      have hl'_ne : l' ≠ [] := by simp [l']
      have hlen_lt : l'.length < n := by
        rw [← hn, heq]; simp only [l', List.length_append, List.length_cons]; omega
      have hhead : l'.head hl'_ne = a := by
        rw [← π₀.head_eq]
        cases l₁ with
        | nil => simp [l', heq]
        | cons x xs => simp [l', heq]
      have hlast : l'.getLast hl'_ne = b := by
        rw [← π₀.last_eq]
        have hne_rhs : z :: l₃ ≠ [] := List.cons_ne_nil _ _
        simp only [l', heq, List.getLast_append_of_ne_nil _ hne_rhs]
      have hch' : l'.IsChain (fun u v ↦ IsAxisAligned u v ∧ segment ℝ u v ⊆ R) := by
        have hch0 := π₀.chain_valid
        rw [heq, List.isChain_append] at hch0
        have hch_pre := hch0.1
        rw [List.isChain_append] at hch_pre
        rw [List.isChain_append]
        refine ⟨hch_pre.1, hch0.2.1, fun u hu v hv ↦ ?_⟩
        have hvz : z = v := by simpa using hv
        rw [← hvz]
        exact hch_pre.2.2 u hu z (by simp)
      let π₁ : RectilinearPath R a b :=
        { pts := l', nonempty := hl'_ne, head_eq := hhead, last_eq := hlast, chain_valid := hch' }
      have hlen_le : π₁.length ≤ π₀.length := by
        -- Split `zip_tail` at `z` and note the dropped loop has nonnegative length.
        have hshift : ∀ (L : List (ℂ × ℂ)) (init : ℝ),
            L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) init =
              init + L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
          intro L; induction L with
          | nil => intro init; simp
          | cons e es ihL =>
            intro init; simp only [List.foldl_cons, zero_add]
            rw [ihL (init + l1Dist e.1 e.2), ihL (l1Dist e.1 e.2), add_assoc]
        have hnn : ∀ L : List (ℂ × ℂ), 0 ≤ L.foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
          intro L; induction L with
          | nil => simp
          | cons e es ihL =>
            simp only [List.foldl_cons, zero_add]; rw [hshift]
            exact add_nonneg (l1Dist_nonneg e.1 e.2) ihL
        have hzip_split : ∀ (p : List ℂ) (x : ℂ) (q : List ℂ),
            (p ++ x :: q).zip (p ++ x :: q).tail =
              (p ++ [x]).zip (p ++ [x]).tail ++ (x :: q).zip (x :: q).tail := by
          intro p x q
          induction p with
          | nil => simp
          | cons u us ihp =>
            cases us with
            | nil => simp
            | cons v vs =>
              simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at ihp ⊢
              rw [ihp]
        rw [RectilinearPath.length_eq_foldl, RectilinearPath.length_eq_foldl]
        change ((l₁ ++ z :: l₃).zip (l₁ ++ z :: l₃).tail).foldl
            (fun acc e ↦ acc + l1Dist e.1 e.2) 0 ≤ _
        rw [heq, List.append_assoc, List.cons_append, hzip_split l₁ z (l₂ ++ z :: l₃),
          hzip_split l₁ z l₃, List.foldl_append, List.foldl_append,
          hshift ((z :: l₃).zip (z :: l₃).tail),
          hshift ((z :: (l₂ ++ z :: l₃)).zip (z :: (l₂ ++ z :: l₃)).tail)]
        have hloop : ((z :: (l₂ ++ z :: l₃)).zip (z :: (l₂ ++ z :: l₃)).tail).foldl
            (fun acc e ↦ acc + l1Dist e.1 e.2) 0 =
            ((z :: (l₂ ++ [z])).zip (z :: (l₂ ++ [z])).tail).foldl
              (fun acc e ↦ acc + l1Dist e.1 e.2) 0 +
            ((z :: l₃).zip (z :: l₃).tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0 := by
          have := hzip_split (z :: l₂) z l₃
          simp only [List.cons_append] at this
          rw [this, List.foldl_append, hshift ((z :: l₃).zip (z :: l₃).tail)]
        rw [hloop]
        linarith [hnn ((z :: (l₂ ++ [z])).zip (z :: (l₂ ++ [z])).tail)]
      obtain ⟨π', hlen', hnd', hsub'⟩ := ih l'.length hlen_lt π₁ rfl
      refine ⟨π', hlen'.trans hlen_le, hnd', fun w hw ↦ ?_⟩
      have hw1 : w ∈ l₁ ++ z :: l₃ := hsub' w hw
      rw [heq]
      rcases List.mem_append.mp hw1 with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2

/-- **Existence of Exact Hanan-Grid L1 Shortest Paths**: for any two Hanan grid points `a, b` in a
simple orthogonal polygon `P`, the L1 geodesic distance `l1GeodesicEDist P a b` is attained by a
simple (`Nodup`) rectilinear path whose waypoints all lie in `hananGridPoints P s`. -/
theorem exists_exact_hananGrid_shortest_path {P : SimplePolygon ℝ ℂ} [NeZero P.numVertices]
    (hP : IsOrthogonalPolygon P) (s : ℂ) {a b : ℂ} (ha : a ∈ polygonRegion P)
    (hb : b ∈ polygonRegion P) (haG : a ∈ hananGridPoints P s) (hbG : b ∈ hananGridPoints P s) :
    ∃ π : RectilinearPath (polygonRegion P) a b,
      ENNReal.ofReal π.length = l1GeodesicEDist P a b ∧
      π.pts.Nodup ∧
      ∀ z ∈ π.pts, z ∈ hananGridPoints P s := by
  classical
  -- First obtain some rectilinear path from `a` to `b` via `exists_geodesic_path` + staircasing.
  obtain ⟨γ0, _, _⟩ := exists_geodesic_path P ha hb
  obtain ⟨π0_raw, _⟩ := exists_rectilinearPath_of_path_le_sqrt_two hP ha hb γ0
  obtain ⟨π0_grid, _, hgrid0⟩ := exists_hananGrid_rectilinearPath_le hP s ha haG hbG π0_raw
  obtain ⟨π0, _, hnd0, hsub0⟩ := exists_nodup_rectilinearPath_le π0_grid
  -- The set of lengths of `Nodup` Hanan-grid paths from `a` to `b` is finite and nonempty!
  let G := hananGridPoints P s
  let Cand : Set (List ℂ) := { l | l.Nodup ∧ (∀ z ∈ l, z ∈ G) ∧
    ∃ π : RectilinearPath (polygonRegion P) a b, π.pts = l }
  have hCand_fin : Cand.Finite := by
    have hsub : Cand ⊆ { l : List ℂ | l.length ≤ G.card ∧ ∀ z ∈ l, z ∈ G } := by
      intro l ⟨hnd, hmem, _⟩
      refine ⟨?_, hmem⟩
      have hcard : l.toFinset.card ≤ G.card :=
        Finset.card_le_card fun z hz ↦ hmem z (List.mem_toFinset.mp hz)
      rwa [List.toFinset_card_of_nodup hnd] at hcard
    have hfin_len : ∀ m : ℕ, ({ l : List ℂ | l.length = m ∧ ∀ z ∈ l, z ∈ G }).Finite := by
      intro m
      induction m with
      | zero =>
        refine (Set.finite_singleton []).subset fun l ⟨hl, _⟩ ↦ List.eq_nil_of_length_eq_zero hl
      | succ m ih =>
        have hsub' : { l : List ℂ | l.length = m + 1 ∧ ∀ z ∈ l, z ∈ G } ⊆
            (fun p : ℂ × List ℂ ↦ p.1 :: p.2) ''
              ((G : Set ℂ) ×ˢ { l : List ℂ | l.length = m ∧ ∀ z ∈ l, z ∈ G }) := by
          intro l ⟨hl, hm⟩
          cases l with
          | nil => simp at hl
          | cons x xs =>
            exact ⟨(x, xs), ⟨hm x List.mem_cons_self, Nat.succ.inj hl,
              fun z hz ↦ hm z (List.mem_cons_of_mem x hz)⟩, rfl⟩
        exact ((G.finite_toSet.prod ih).image _).subset hsub'
    have hfin_le : ({ l : List ℂ | l.length ≤ G.card ∧ ∀ z ∈ l, z ∈ G }).Finite := by
      have heq : { l : List ℂ | l.length ≤ G.card ∧ ∀ z ∈ l, z ∈ G } =
          ⋃ m ∈ Finset.range (G.card + 1), { l : List ℂ | l.length = m ∧ ∀ z ∈ l, z ∈ G } := by
        ext l; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]; constructor
        · intro ⟨h1, h2⟩; exact ⟨l.length, by omega, rfl, h2⟩
        · rintro ⟨m, hm, rfl, h2⟩; exact ⟨by omega, h2⟩
      rw [heq]
      exact (Finset.finite_toSet _).biUnion fun m _ ↦ hfin_len m
    exact hfin_le.subset hsub
  let lenOf (l : List ℂ) : ℝ := (l.zip l.tail).foldl (fun acc e ↦ acc + l1Dist e.1 e.2) 0
  have hCand_ne : Cand.Nonempty := ⟨π0.pts, hnd0, fun z hz ↦ hgrid0 z (hsub0 z hz), ⟨π0, rfl⟩⟩
  let S : Finset ℝ := hCand_fin.toFinset.image lenOf
  have hS_ne : S.Nonempty := hCand_ne.elim fun l hl ↦
    ⟨lenOf l, Finset.mem_image_of_mem lenOf (hCand_fin.mem_toFinset.mpr hl)⟩
  obtain ⟨lstar, hlstar_mem, hlstar_min⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
  obtain ⟨hnd_s, hmem_s, πstar, hpts_s⟩ := hCand_fin.mem_toFinset.mp hlstar_mem
  refine ⟨πstar, ?_, hpts_s.symm ▸ hnd_s, fun z hz ↦ hmem_s z (hpts_s ▸ hz)⟩
  apply le_antisymm
  · refine le_l1GeodesicEDist fun π ↦ ?_
    obtain ⟨πg, hle1, hgrid1⟩ := exists_hananGrid_rectilinearPath_le hP s ha haG hbG π
    obtain ⟨πn, hle2, hnd2, hsub2⟩ := exists_nodup_rectilinearPath_le πg
    have hn_cand : πn.pts ∈ Cand := ⟨hnd2, fun z hz ↦ hgrid1 z (hsub2 z hz), ⟨πn, rfl⟩⟩
    have hmin_le : lenOf lstar ≤ lenOf πn.pts := by
      rw [hlstar_min]
      exact Finset.min'_le S _ (Finset.mem_image_of_mem lenOf (hCand_fin.mem_toFinset.mpr hn_cand))
    have hlen_star : πstar.length = lenOf lstar := by
      rw [RectilinearPath.length_eq_foldl, hpts_s]
    have hlen_n : πn.length = lenOf πn.pts := RectilinearPath.length_eq_foldl πn
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact l1GeodesicEDist_le πstar

end

end Papers.arxiv_2405_21034

