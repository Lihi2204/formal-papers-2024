module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.RatPolygon
import Mathlib.Tactic

/-!
# Exact Rational Visibility, Boundary Parameterization, and Arc Coverage

This module builds on `RatPolygon` to provide exact computable rational visibility and arc
coverage predicates with 1:1 semantic equivalence to `Sees`, `Polygon.boundaryParam`, and
`coveringRegion (boundaryArc ...)`:

* `ratSees`: decides `Sees (ratPolyToPolygon verts) (ratToComplex p) (ratToComplex q)` via
  endpoint and adjacent-midpoint checks on the finite list of boundary-crossing parameters.
* `ratIntMod`, `ratBoundaryParam`: exact rational boundary parameterization in unary-index form.
* `ratArcCheckpoints`, `ratCoversArc`: exact finite-checkpoint arc coverage equivalence via
  Observation 1 (`edge_covering_endpoints_obs`).

## Main definitions

* `ratSegCriticalParams`, `ratSees`: exact rational visibility decision.
* `ratIntMod`, `ratBoundaryParam`: exact rational boundary parameterization.
* `ratArcCheckpoints`, `ratCoversArc`: exact rational arc-coverage decision.

## Main results

* `ratSees_eq_true_iff`: exact decision equivalence for `Sees`.
* `ratToComplex_boundaryParam`: exact agreement with `Polygon.boundaryParam`.
* `ratCoversArc_eq_true_iff`: exact decision equivalence for `coveringRegion (boundaryArc ...)`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Metric TauCeti

/-! ### Exact Visibility (`ratSees`) via Boundary-Crossing Critical Parameters -/

/-- Critical segment parameters `u ∈ [0, 1]` where `segment p q` meets the polygon boundary. -/
@[expose] def ratSegCriticalParams (verts : List RatPt) (p q : RatPt) : List ℚ :=
  let v := ratSub q p
  let n2 := ratDot v v
  (0 : ℚ) :: (1 : ℚ) :: (ratEdgeList verts).flatMap fun e =>
    let u := ratSub e.2 e.1
    let denom := ratCross u v
    if decide (denom = 0) then
      let p1 := if ratOnSeg p q e.1 then [ratDot (ratSub e.1 p) v / n2] else []
      let p2 := if ratOnSeg p q e.2 then [ratDot (ratSub e.2 p) v / n2] else []
      p1 ++ p2
    else
      let w := ratSub e.1 p
      let t := ratCross u w / denom
      let s := ratCross v w / denom
      if decide (0 ≤ t) && decide (t ≤ 1) && decide (0 ≤ s) && decide (s ≤ 1) then [t]
      else []

/-- Exact computable visibility predicate: `segment p q ⊆ polyRegion poly`. -/
@[expose] def ratSees (verts : List RatPt) (p q : RatPt) : Bool :=
  if !ratPointInPoly verts p || !ratPointInPoly verts q then false
  else if decide (p = q) then true
  else
    let us := ratSegCriticalParams verts p q
    us.all fun u =>
      if decide (1 ≤ u) then true
      else
        let greater := us.filter fun w => decide (u < w)
        let v := greater.foldl (fun acc w => if decide (w < acc) then w else acc) 1
        ratPointInPoly verts (ratLerp p q ((u + v) / 2))

private theorem foldl_min_rat (l : List ℚ) (init : ℚ) :
    let res := l.foldl (fun acc w => if decide (w < acc) then w else acc) init
    (res = init ∨ res ∈ l) ∧ res ≤ init ∧ ∀ w ∈ l, res ≤ w := by
  induction l generalizing init with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hle_a, hle_r⟩ := ih a
      refine ⟨?_, le_trans hle_a (decide_eq_true_eq.mp hlt).le, fun w hw => ?_⟩
      · rcases hmem with heq | hr
        · rw [heq]; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hr)
      · rcases List.mem_cons.mp hw with rfl | hr
        · exact hle_a
        · exact hle_r w hr
    · obtain ⟨hmem, hle_i, hle_r⟩ := ih init
      have hge : init ≤ a := not_lt.mp (by simpa using hlt)
      refine ⟨?_, hle_i, fun w hw => ?_⟩
      · rcases hmem with heq | hr
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem _ hr)
      · rcases List.mem_cons.mp hw with rfl | hr
        · exact le_trans hle_i hge
        · exact hle_r w hr

private theorem ratSegCriticalParams_mem_Icc {verts : List RatPt} {p q : RatPt} (hpq : p ≠ q)
    {u : ℚ} (hu : u ∈ ratSegCriticalParams verts p q) : 0 ≤ u ∧ u ≤ 1 := by
  unfold ratSegCriticalParams at hu; dsimp only at hu
  rcases List.mem_cons.mp hu with rfl | hu1
  · exact ⟨le_rfl, zero_le_one⟩
  rcases List.mem_cons.mp hu1 with rfl | hu2
  · exact ⟨zero_le_one, le_rfl⟩
  rw [List.mem_flatMap] at hu2
  obtain ⟨e, _, he_mem⟩ := hu2
  have hv_ne : ratSub q p ≠ (0, 0) := fun h => hpq ((ratSub_eq_zero_iff q p).mp h).symm
  have hn2_pos : 0 < ratDot (ratSub q p) (ratSub q p) := ratDot_self_pos hv_ne
  by_cases hden : ratCross (ratSub e.2 e.1) (ratSub q p) = 0
  · simp only [hden, decide_true, ↓reduceIte, List.mem_append] at he_mem
    have hproj : ∀ r : RatPt, ratOnSeg p q r = true →
        0 ≤ ratDot (ratSub r p) (ratSub q p) / ratDot (ratSub q p) (ratSub q p) ∧
        ratDot (ratSub r p) (ratSub q p) / ratDot (ratSub q p) (ratSub q p) ≤ 1 := by
      intro r hr
      simp only [ratOnSeg_apply] at hr
      simp only [hpq, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hr
      exact ⟨div_nonneg hr.1.2 hn2_pos.le, (div_le_one hn2_pos).mpr hr.2⟩
    rcases he_mem with h1 | h2
    · by_cases hon : ratOnSeg p q e.1 = true
      · simp only [hon, ↓reduceIte, List.mem_singleton] at h1; subst h1; exact hproj e.1 hon
      · simp [hon] at h1
    · by_cases hon : ratOnSeg p q e.2 = true
      · simp only [hon, ↓reduceIte, List.mem_singleton] at h2; subst h2; exact hproj e.2 hon
      · simp [hon] at h2
  · simp only [hden, decide_false, Bool.false_eq_true, ↓reduceIte] at he_mem
    split_ifs at he_mem with hcond
    · rw [List.mem_singleton] at he_mem; subst he_mem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨hcond.1.1.1, hcond.1.1.2⟩
    · simp at he_mem

theorem ratSees_eq_true_iff {verts : List RatPt} [NeZero verts.length]
    (hs : (ratPolyToPolygon verts).IsSimple ℝ) (hccw : IsCCW (ratPolyToPolygon verts))
    (p q : RatPt) :
    ratSees verts p q = true ↔ Sees (ratPolyToPolygon verts) (ratToComplex p) (ratToComplex q) := by
  set poly := ratPolyToPolygon verts
  unfold ratSees; dsimp only
  by_cases hp : ratPointInPoly verts p = true
  · by_cases hq : ratPointInPoly verts q = true
    · simp only [hp, hq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hpP : ratToComplex p ∈ polyRegion poly := (ratPointInPoly_eq_true_iff hs hccw p).mp hp
      have hqP : ratToComplex q ∈ polyRegion poly := (ratPointInPoly_eq_true_iff hs hccw q).mp hq
      by_cases hpq : p = q
      · subst hpq
        simp only [decide_true, ↓reduceIte, true_iff, sees_iff, segment_same, singleton_subset_iff]
        exact hpP
      · simp only [hpq, decide_false, Bool.false_eq_true, ↓reduceIte]
        set us := ratSegCriticalParams verts p q
        have h0_mem : (0 : ℚ) ∈ us := List.mem_cons_self ..
        have h1_mem : (1 : ℚ) ∈ us := List.mem_cons_of_mem _ (List.mem_cons_self ..)
        constructor
        · intro hall
          rw [List.all_eq_true] at hall
          rw [sees_iff]
          intro z hz
          rw [segment_eq_image'] at hz
          obtain ⟨w, hwI, rfl⟩ := hz; dsimp only
          by_cases hw_in : ∃ u ∈ us, (u : ℝ) = w
          · obtain ⟨u, hu_mem, rfl⟩ := hw_in
            by_cases hu0 : u = 0
            · subst hu0; simpa using hpP
            by_cases hu1 : u = 1
            · subst hu1; simpa using hqP
            have hu_tail : u ∈ (ratEdgeList verts).flatMap fun e =>
                let u_e := ratSub e.2 e.1
                let v := ratSub q p
                let denom := ratCross u_e v
                if decide (denom = 0) then
                  (if ratOnSeg p q e.1 then [ratDot (ratSub e.1 p) v / ratDot v v] else []) ++
                  (if ratOnSeg p q e.2 then [ratDot (ratSub e.2 p) v / ratDot v v] else [])
                else
                  let w_e := ratSub e.1 p
                  let t := ratCross u_e w_e / denom
                  let s := ratCross v w_e / denom
                  if decide (0 ≤ t) && decide (t ≤ 1) && decide (0 ≤ s) && decide (s ≤ 1) then [t]
                  else [] := by
              dsimp only [us, ratSegCriticalParams] at hu_mem
              rcases List.mem_cons.mp hu_mem with rfl | h1
              · exact False.elim (hu0 rfl)
              rcases List.mem_cons.mp h1 with rfl | h2
              · exact False.elim (hu1 rfl)
              exact h2
            rw [List.mem_flatMap] at hu_tail
            obtain ⟨e, he_mem, he_u⟩ := hu_tail
            simp only [ratEdgeList_apply] at he_mem
            rw [List.mem_map] at he_mem
            obtain ⟨k, hk, rfl⟩ := he_mem
            rw [List.mem_range] at hk
            let i : Fin verts.length := ⟨k, hk⟩
            have hni : (if decide (k + 1 < verts.length) then k + 1 else 0) =
                (nextVertex i).val := by simp [i, nextVertex_val_eq i]
            rw [hni, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)] at he_u
            apply boundary_subset_polyRegion poly
            rw [Polygon.boundary, mem_iUnion]
            refine ⟨i, ?_⟩
            rw [edgeSet_eq_segment]
            dsimp only at he_u
            set a := verts[i.val]
            set b := verts[(nextVertex i).val]
            by_cases hden : ratCross (ratSub b a) (ratSub q p) = 0
            · simp only [hden, decide_true, ↓reduceIte, List.mem_append] at he_u
              have hpt_eq : ∀ r : RatPt, ratOnSeg p q r = true →
                  u = ratDot (ratSub r p) (ratSub q p) / ratDot (ratSub q p) (ratSub q p) →
                  ratToComplex p + (u : ℝ) • (ratToComplex q - ratToComplex p) =
                    ratToComplex r := by
                intro r hr hu_eq
                have hr_seg := (ratOnSeg_eq_true_iff p q r).mp hr
                rw [segment_eq_image'] at hr_seg
                obtain ⟨τ, _, hτ_eq⟩ := hr_seg; dsimp only at hτ_eq
                have hdiff : ratToComplex r - ratToComplex p =
                    τ • (ratToComplex q - ratToComplex p) := by rw [← hτ_eq]; abel
                have hv_ne : ratSub q p ≠ (0, 0) :=
                  fun h => hpq ((ratSub_eq_zero_iff q p).mp h).symm
                have hn2 : (0 : ℝ) < (ratDot (ratSub q p) (ratSub q p) : ℝ) := by
                  exact_mod_cast ratDot_self_pos hv_ne
                have hdot_eq : (ratDot (ratSub r p) (ratSub q p) : ℝ) =
                    τ * (ratDot (ratSub q p) (ratSub q p) : ℝ) := by
                  rw [← dot_eq_ratDot, ← dot_eq_ratDot, ratToComplex_sub, ratToComplex_sub, hdiff]
                  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
                  ring
                have huR : (u : ℝ) = τ := by
                  rw [hu_eq, Rat.cast_div, hdot_eq, mul_div_cancel_right₀ _ hn2.ne']
                rw [huR, hτ_eq]
              rcases he_u with h1 | h2
              · by_cases hon : ratOnSeg p q a = true
                · simp only [hon, ↓reduceIte, List.mem_singleton] at h1
                  rw [hpt_eq a hon h1]; exact left_mem_segment ℝ _ _
                · simp [hon] at h1
              · by_cases hon : ratOnSeg p q b = true
                · simp only [hon, ↓reduceIte, List.mem_singleton] at h2
                  rw [hpt_eq b hon h2]; exact right_mem_segment ℝ _ _
                · simp [hon] at h2
            · simp only [hden, decide_false, Bool.false_eq_true, ↓reduceIte] at he_u
              split_ifs at he_u with hcond
              · rw [List.mem_singleton] at he_u
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                set s := ratCross (ratSub q p) (ratSub a p) / ratCross (ratSub b a) (ratSub q p)
                have hdenR : (ratCross (ratSub b a) (ratSub q p) : ℝ) ≠ 0 := by
                  exact_mod_cast hden
                have hpt : ratToComplex p + (u : ℝ) • (ratToComplex q - ratToComplex p) =
                    ratToComplex a + (s : ℝ) • (ratToComplex b - ratToComplex a) := by
                  have hden' :
                      (b.1 - a.1) * (q.2 - p.2) - (b.2 - a.2) * (q.1 - p.1) ≠ 0 := by
                    simpa [ratCross_apply, ratSub_apply] using hden
                  have hrat : ratLerp p q u = ratLerp a b s := by
                    apply Prod.ext
                    · apply mul_right_cancel₀ hden'
                      rw [he_u]; simp only [ratLerp_apply, ratAdd_apply, ratSmul_apply,
                        ratSub_apply, s, ratCross_apply]
                      rw [add_mul, add_mul, mul_right_comm _ (q.1 - p.1), div_mul_cancel₀ _ hden',
                        mul_right_comm _ (b.1 - a.1), div_mul_cancel₀ _ hden']
                      ring
                    · apply mul_right_cancel₀ hden'
                      rw [he_u]; simp only [ratLerp_apply, ratAdd_apply, ratSmul_apply,
                        ratSub_apply, s, ratCross_apply]
                      rw [add_mul, add_mul, mul_right_comm _ (q.2 - p.2), div_mul_cancel₀ _ hden',
                        mul_right_comm _ (b.2 - a.2), div_mul_cancel₀ _ hden']
                      ring
                  have hC := congrArg ratToComplex hrat
                  rwa [ratToComplex_lerp, ratToComplex_lerp] at hC
                rw [hpt, segment_eq_image']
                exact ⟨(s : ℝ), ⟨by exact_mod_cast hcond.1.2, by exact_mod_cast hcond.2⟩, rfl⟩
              · simp at he_u
          · push Not at hw_in
            have hw0 : 0 < w := lt_of_le_of_ne hwI.1 fun h0 => hw_in 0 h0_mem (by simpa using h0)
            have hw1 : w < 1 :=
              lt_of_le_of_ne hwI.2 fun h1 => hw_in 1 h1_mem (by simpa using h1.symm)
            let below : Finset ℚ := (us.toFinset).filter fun x => (x : ℝ) < w
            have hbelow_ne : below.Nonempty :=
              ⟨0, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h0_mem, by simpa using hw0⟩⟩
            set u := below.max' hbelow_ne
            have hu_mem : u ∈ us :=
              List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).1
            have hu_lt_w : (u : ℝ) < w := (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).2
            have hu_lt_1 : u < 1 := Rat.cast_lt (K := ℝ).mp (by simpa using lt_trans hu_lt_w hw1)
            set greater := us.filter fun x => decide (u < x)
            set v := greater.foldl (fun acc x => if decide (x < acc) then x else acc) 1
            obtain ⟨hv_mem', hv_le1, hv_min⟩ := foldl_min_rat greater 1
            change v = 1 ∨ v ∈ greater at hv_mem'
            have hv_gt_u : u < v := by
              rcases hv_mem' with heq | hg
              · rw [heq]; exact hu_lt_1
              · exact decide_eq_true_eq.mp (List.mem_filter.mp hg).2
            have hw_lt_v : w < (v : ℝ) := by
              have hv_in_us : v ∈ us := by
                rcases hv_mem' with heq | hg
                · rw [heq]; exact h1_mem
                · exact (List.mem_filter.mp hg).1
              by_contra hnot; push Not at hnot
              have hv_lt_w : (v : ℝ) < w := lt_of_le_of_ne hnot (hw_in v hv_in_us)
              have hv_le_u : v ≤ u := Finset.le_max' below v
                (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv_in_us, hv_lt_w⟩)
              exact not_lt_of_ge hv_le_u hv_gt_u
            have hno_us_Ioo : ∀ x ∈ us, (x : ℝ) ∉ Ioo (u : ℝ) (v : ℝ) := by
              intro x hx ⟨hux, hxv⟩
              have huxQ : u < x := Rat.cast_lt (K := ℝ).mp hux
              have hxvQ : x < v := Rat.cast_lt (K := ℝ).mp hxv
              have hle := hv_min x (List.mem_filter.mpr ⟨hx, decide_eq_true huxQ⟩)
              exact not_lt_of_ge hle hxvQ
            set L : ℝ → ℂ := fun τ => ratToComplex p + τ • (ratToComplex q - ratToComplex p)
            by_cases hhit_bd : ∃ τ ∈ Ioo (u : ℝ) (v : ℝ), L τ ∈ poly.boundary ℝ
            · obtain ⟨τ₀, hτ₀I, hτ₀_bd⟩ := hhit_bd
              rw [Polygon.boundary, mem_iUnion] at hτ₀_bd
              obtain ⟨i, hi_edge⟩ := hτ₀_bd
              rw [edgeSet_eq_segment] at hi_edge
              set a := verts[i.val]
              set b := verts[(nextVertex i).val]
              have hu_nn : (0 : ℝ) ≤ (u : ℝ) := by
                exact_mod_cast (ratSegCriticalParams_mem_Icc hpq hu_mem).1
              have hv_le1R : (v : ℝ) ≤ 1 := by exact_mod_cast hv_le1
              have hτ₀_Icc : τ₀ ∈ Icc (0 : ℝ) 1 :=
                ⟨le_trans hu_nn hτ₀I.1.le, le_trans hτ₀I.2.le hv_le1R⟩
              by_cases hden : ratCross (ratSub b a) (ratSub q p) = 0
              · have hqp_ne : ratToComplex q - ratToComplex p ≠ 0 :=
                  sub_ne_zero.mpr fun h => hpq (ratToComplex_inj h).symm
                have hpar : cross (ratToComplex q - ratToComplex p)
                    (ratToComplex b - ratToComplex a) = 0 := by
                  rw [cross_antisymm, ← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex,
                    hden, Rat.cast_zero, neg_zero]
                obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero' hqp_ne hpar
                rw [segment_eq_image'] at hi_edge
                obtain ⟨s₀, hs₀I, hs₀_eq⟩ := hi_edge; dsimp only at hs₀_eq
                change ratToComplex a + s₀ • (ratToComplex b - ratToComplex a) = L τ₀ at hs₀_eq
                have ha_diff : ratToComplex a - ratToComplex p =
                    (τ₀ - s₀ * c) • (ratToComplex q - ratToComplex p) := by
                  have h1 : ratToComplex a - ratToComplex p =
                      (L τ₀ - ratToComplex p) - (L τ₀ - ratToComplex a) := by abel
                  have h2 : L τ₀ - ratToComplex p = τ₀ • (ratToComplex q - ratToComplex p) := by
                    dsimp only [L]; abel
                  have h3 : L τ₀ - ratToComplex a = s₀ • (ratToComplex b - ratToComplex a) := by
                    rw [← hs₀_eq]; abel
                  rw [h1, h2, h3, hc]; module
                have hb_diff : ratToComplex b - ratToComplex p =
                    (τ₀ + (1 - s₀) * c) • (ratToComplex q - ratToComplex p) := by
                  have h1 : ratToComplex b - ratToComplex p =
                      (ratToComplex a - ratToComplex p) + (ratToComplex b - ratToComplex a) := by
                    abel
                  rw [h1, ha_diff, hc]; module
                set ta := τ₀ - s₀ * c
                set tb := τ₀ + (1 - s₀) * c
                have hnot_ta : ta ∉ Ioo (u : ℝ) (v : ℝ) := fun hta => by
                  have hta_Icc : ta ∈ Icc (0 : ℝ) 1 :=
                    ⟨le_trans hu_nn hta.1.le, le_trans hta.2.le hv_le1R⟩
                  have ha_seg : ratToComplex a ∈ segment ℝ (ratToComplex p) (ratToComplex q) := by
                    rw [segment_eq_image']
                    exact ⟨ta, hta_Icc, by dsimp only [ta]; rw [← ha_diff]; abel⟩
                  have hon : ratOnSeg p q a = true := (ratOnSeg_eq_true_iff p q a).mpr ha_seg
                  set taQ := ratDot (ratSub a p) (ratSub q p) / ratDot (ratSub q p) (ratSub q p)
                  have hta_eq : (taQ : ℝ) = ta := by
                    have hv_ne : ratSub q p ≠ (0, 0) :=
                      fun h => hpq ((ratSub_eq_zero_iff q p).mp h).symm
                    have hn2 : (0 : ℝ) < (ratDot (ratSub q p) (ratSub q p) : ℝ) := by
                      exact_mod_cast ratDot_self_pos hv_ne
                    have hdot_eq : (ratDot (ratSub a p) (ratSub q p) : ℝ) =
                        ta * (ratDot (ratSub q p) (ratSub q p) : ℝ) := by
                      rw [← dot_eq_ratDot, ← dot_eq_ratDot, ratToComplex_sub, ratToComplex_sub,
                        ha_diff]
                      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
                        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
                      ring
                    dsimp only [taQ]; rw [Rat.cast_div, hdot_eq, mul_div_cancel_right₀ _ hn2.ne']
                  have hta_mem : taQ ∈ us := by
                    dsimp only [us, ratSegCriticalParams]
                    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                    rw [List.mem_flatMap]
                    refine ⟨(a, b), ?_, by simp [hden, hon, taQ]⟩
                    simp only [ratEdgeList_apply]; rw [List.mem_map]
                    refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
                    have hni : (if decide (i.val + 1 < verts.length) then i.val + 1 else 0) =
                        (nextVertex i).val := by simp [nextVertex_val_eq i]
                    rw [hni, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)]
                  exact hno_us_Ioo taQ hta_mem (by rwa [hta_eq])
                have hnot_tb : tb ∉ Ioo (u : ℝ) (v : ℝ) := fun htb => by
                  have htb_Icc : tb ∈ Icc (0 : ℝ) 1 :=
                    ⟨le_trans hu_nn htb.1.le, le_trans htb.2.le hv_le1R⟩
                  have hb_seg : ratToComplex b ∈ segment ℝ (ratToComplex p) (ratToComplex q) := by
                    rw [segment_eq_image']
                    exact ⟨tb, htb_Icc, by dsimp only [tb]; rw [← hb_diff]; abel⟩
                  have hon : ratOnSeg p q b = true := (ratOnSeg_eq_true_iff p q b).mpr hb_seg
                  set tbQ := ratDot (ratSub b p) (ratSub q p) / ratDot (ratSub q p) (ratSub q p)
                  have htb_eq : (tbQ : ℝ) = tb := by
                    have hv_ne : ratSub q p ≠ (0, 0) :=
                      fun h => hpq ((ratSub_eq_zero_iff q p).mp h).symm
                    have hn2 : (0 : ℝ) < (ratDot (ratSub q p) (ratSub q p) : ℝ) := by
                      exact_mod_cast ratDot_self_pos hv_ne
                    have hdot_eq : (ratDot (ratSub b p) (ratSub q p) : ℝ) =
                        tb * (ratDot (ratSub q p) (ratSub q p) : ℝ) := by
                      rw [← dot_eq_ratDot, ← dot_eq_ratDot, ratToComplex_sub, ratToComplex_sub,
                        hb_diff]
                      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im,
                        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
                      ring
                    dsimp only [tbQ]; rw [Rat.cast_div, hdot_eq, mul_div_cancel_right₀ _ hn2.ne']
                  have htb_mem : tbQ ∈ us := by
                    dsimp only [us, ratSegCriticalParams]
                    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                    rw [List.mem_flatMap]
                    refine ⟨(a, b), ?_, by simp [hden, hon, tbQ]⟩
                    simp only [ratEdgeList_apply]; rw [List.mem_map]
                    refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
                    have hni : (if decide (i.val + 1 < verts.length) then i.val + 1 else 0) =
                        (nextVertex i).val := by simp [nextVertex_val_eq i]
                    rw [hni, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)]
                  exact hno_us_Ioo tbQ htb_mem (by rwa [htb_eq])
                have hc_ne : c ≠ 0 := fun h0 => by
                  rw [h0, zero_smul] at hc
                  exact hs.hasNondegenerateEdges i (sub_eq_zero.mp hc).symm
                have hsw : (w - ta) / c ∈ Icc (0 : ℝ) 1 := by
                  have hcomb : (1 - s₀) * ta + s₀ * tb = τ₀ := by dsimp only [ta, tb]; ring
                  have hdiff_c : tb - ta = c := by dsimp only [ta, tb]; ring
                  have hta_out : ta ≤ (u : ℝ) ∨ (v : ℝ) ≤ ta := by
                    by_contra h; push Not at h; exact hnot_ta ⟨h.1, h.2⟩
                  have htb_out : tb ≤ (u : ℝ) ∨ (v : ℝ) ≤ tb := by
                    by_contra h; push Not at h; exact hnot_tb ⟨h.1, h.2⟩
                  rcases hta_out with h1 | h1 <;> rcases htb_out with h2 | h2
                  · exfalso; rcases eq_or_lt_of_le hs₀I.1 with rfl | hs0
                    · linarith [hcomb, hτ₀I.1, h1]
                    · nlinarith only [hcomb, hs0, hs₀I.2, hτ₀I.1, h1, h2]
                  · have hc_pos : 0 < c := by linarith [hτ₀I.1, hτ₀I.2]
                    exact ⟨div_nonneg (by linarith) hc_pos.le,
                      (div_le_one hc_pos).mpr (by linarith)⟩
                  · have hc_neg : c < 0 := by linarith [hτ₀I.1, hτ₀I.2]
                    exact ⟨div_nonneg_of_nonpos (by linarith) hc_neg.le,
                      (div_le_one_of_neg hc_neg).mpr (by linarith)⟩
                  · exfalso; rcases eq_or_lt_of_le hs₀I.1 with rfl | hs0
                    · linarith [hcomb, hτ₀I.2, h1]
                    · nlinarith only [hcomb, hs0, hs₀I.2, hτ₀I.2, h1, h2]
                apply boundary_subset_polyRegion poly
                rw [Polygon.boundary, mem_iUnion]
                refine ⟨i, ?_⟩
                rw [edgeSet_eq_segment, segment_eq_image']
                refine ⟨(w - ta) / c, hsw, ?_⟩
                dsimp only [L]
                have ha_eq : ratToComplex a =
                    ratToComplex p + ta • (ratToComplex q - ratToComplex p) := by
                  dsimp only [ta]; rw [← ha_diff]; abel
                change ratToComplex a + ((w - ta) / c) • (ratToComplex b - ratToComplex a) = _
                rw [hc, ha_eq, smul_smul, div_mul_cancel₀ _ hc_ne]
                module
              · exfalso
                rw [segment_eq_image'] at hi_edge
                obtain ⟨s₀, hs₀I, hs₀_eq⟩ := hi_edge; dsimp only at hs₀_eq
                change ratToComplex a + s₀ • (ratToComplex b - ratToComplex a) =
                  ratToComplex p + τ₀ • (ratToComplex q - ratToComplex p) at hs₀_eq
                set denom := ratCross (ratSub b a) (ratSub q p)
                have hdenR : (denom : ℝ) ≠ 0 := by exact_mod_cast hden
                have hvec : τ₀ • (ratToComplex q - ratToComplex p) -
                    s₀ • (ratToComplex b - ratToComplex a) =
                    ratToComplex a - ratToComplex p := by
                  rw [← sub_eq_zero]
                  have : τ₀ • (ratToComplex q - ratToComplex p) -
                      s₀ • (ratToComplex b - ratToComplex a) -
                      (ratToComplex a - ratToComplex p) =
                      (ratToComplex p + τ₀ • (ratToComplex q - ratToComplex p)) -
                      (ratToComplex a + s₀ • (ratToComplex b - ratToComplex a)) := by abel
                  rw [this, hs₀_eq, sub_self]
                have hτ_val : τ₀ * (denom : ℝ) = (ratCross (ratSub b a) (ratSub a p) : ℝ) := by
                  have := congrArg (fun x => cross (ratToComplex b - ratToComplex a) x) hvec
                  rw [cross_sub_right, cross_smul_right, cross_smul_right, cross_self, mul_zero,
                    sub_zero, ← ratToComplex_sub, ← ratToComplex_sub, ← ratToComplex_sub,
                    cross_ratToComplex, cross_ratToComplex] at this
                  exact this
                have hs_val : s₀ * (denom : ℝ) = (ratCross (ratSub q p) (ratSub a p) : ℝ) := by
                  have := congrArg (fun x => cross (ratToComplex q - ratToComplex p) x) hvec
                  rw [cross_sub_right, cross_smul_right, cross_self, mul_zero, zero_sub,
                    cross_smul_right, cross_antisymm (ratToComplex q - ratToComplex p), mul_neg,
                    neg_neg, ← ratToComplex_sub, ← ratToComplex_sub, ← ratToComplex_sub,
                    cross_ratToComplex, cross_ratToComplex] at this
                  exact this
                set tQ := ratCross (ratSub b a) (ratSub a p) / denom
                set sQ := ratCross (ratSub q p) (ratSub a p) / denom
                have htQ_eq : (tQ : ℝ) = τ₀ := by
                  dsimp only [tQ]; rw [Rat.cast_div, ← hτ_val, mul_div_cancel_right₀ _ hdenR]
                have hsQ_eq : (sQ : ℝ) = s₀ := by
                  dsimp only [sQ]; rw [Rat.cast_div, ← hs_val, mul_div_cancel_right₀ _ hdenR]
                have htQ_mem : tQ ∈ us := by
                  dsimp only [us, ratSegCriticalParams]
                  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                  rw [List.mem_flatMap]
                  refine ⟨(a, b), ?_, ?_⟩
                  · simp only [ratEdgeList_apply]; rw [List.mem_map]
                    refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
                    have hni : (if decide (i.val + 1 < verts.length) then i.val + 1 else 0) =
                        (nextVertex i).val := by simp [nextVertex_val_eq i]
                    rw [hni, getD_eq_getElem_fin i, getD_eq_getElem_fin (nextVertex i)]
                  · dsimp only
                    have ht0 : 0 ≤ tQ :=
                      Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_zero, htQ_eq]; exact hτ₀_Icc.1)
                    have ht1 : tQ ≤ 1 :=
                      Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_one, htQ_eq]; exact hτ₀_Icc.2)
                    have hs0 : 0 ≤ sQ :=
                      Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_zero, hsQ_eq]; exact hs₀I.1)
                    have hs1 : sQ ≤ 1 :=
                      Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_one, hsQ_eq]; exact hs₀I.2)
                    simp [denom, hden, tQ, sQ, ht0, ht1, hs0, hs1]
                exact hno_us_Ioo tQ htQ_mem (by rwa [htQ_eq])
            · push Not at hhit_bd
              have hdisj : Disjoint (L '' Ioo (u : ℝ) (v : ℝ)) (poly.boundary ℝ) :=
                Set.disjoint_left.mpr fun _ ⟨τ, hτ, hEq⟩ => hEq ▸ hhit_bd τ hτ
              have hL_cont : Continuous L := by dsimp only [L]; fun_prop
              have hconn : IsPreconnected (L '' Ioo (u : ℝ) (v : ℝ)) :=
                isPreconnected_Ioo.image L hL_cont.continuousOn
              have hmid_true := hall u hu_mem
              have hnot_1le : ¬ (1 ≤ u) := not_le.mpr hu_lt_1
              simp only [hnot_1le, decide_false, Bool.false_eq_true, ↓reduceIte] at hmid_true
              have hmid_P : L (((u + v) / 2 : ℚ) : ℝ) ∈ polyRegion poly := by
                have := (ratPointInPoly_eq_true_iff hs hccw _).mp hmid_true
                rwa [ratToComplex_lerp] at this
              have hmid_Ioo : (((u + v) / 2 : ℚ) : ℝ) ∈ Ioo (u : ℝ) (v : ℝ) := by
                have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast hv_gt_u
                push_cast; exact ⟨by linarith, by linarith⟩
              rw [polyRegion_eq] at hmid_P ⊢
              exact hconn.subset_filledHull hdisj ⟨_, ⟨_, hmid_Ioo, rfl⟩, hmid_P⟩
                ⟨w, ⟨hu_lt_w, hw_lt_v⟩, rfl⟩
        · intro hsees
          rw [List.all_eq_true]
          intro u hu_mem
          split_ifs with hu1
          · rfl
          · rw [ratPointInPoly_eq_true_iff hs hccw, ratToComplex_lerp]
            set greater := us.filter fun w => decide (u < w)
            set v := greater.foldl (fun acc w => if decide (w < acc) then w else acc) 1
            obtain ⟨hv_mem', hv_le1, _⟩ := foldl_min_rat greater 1
            change v = 1 ∨ v ∈ greater at hv_mem'
            have huI := ratSegCriticalParams_mem_Icc hpq hu_mem
            have hmid_Icc : (((u + v) / 2 : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
              have hu0 : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast huI.1
              have hu1' : (u : ℝ) ≤ 1 := by exact_mod_cast huI.2
              have hv0 : (0 : ℝ) ≤ (v : ℝ) := by
                rcases hv_mem' with heq | hg
                · rw [heq]; norm_num
                · exact_mod_cast (ratSegCriticalParams_mem_Icc hpq
                    (List.mem_filter.mp hg).1).1
              have hv1 : (v : ℝ) ≤ 1 := by exact_mod_cast hv_le1
              push_cast; exact ⟨by linarith, by linarith⟩
            have hmem_seg : ratToComplex p + (((u + v) / 2 : ℚ) : ℝ) •
                (ratToComplex q - ratToComplex p) ∈
                segment ℝ (ratToComplex p) (ratToComplex q) := by
              rw [segment_eq_image']; exact ⟨_, hmid_Icc, rfl⟩
            exact sees_iff.mp hsees hmem_seg
    · have hq_f : ratPointInPoly verts q = false := Bool.eq_false_iff.mpr hq
      simp only [hp, hq_f, Bool.not_true, Bool.not_false, Bool.false_or, ↓reduceIte,
        Bool.false_eq_true, false_iff]
      intro hsees
      exact hq ((ratPointInPoly_eq_true_iff hs hccw q).mpr
        (sees_iff.mp hsees (right_mem_segment ℝ _ _)))
  · have hp_f : ratPointInPoly verts p = false := Bool.eq_false_iff.mpr hp
    simp only [hp_f, Bool.not_false, Bool.true_or, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hsees
    exact hp ((ratPointInPoly_eq_true_iff hs hccw p).mpr
      (sees_iff.mp hsees (left_mem_segment ℝ _ _)))

/-! ### Exact Rational Boundary Parameterization and Arc Coverage -/

/-- Canonical non-negative residue `z mod n ∈ {0, ..., n - 1}` for `z : ℤ`, `n > 0`, written with
`min n (z.natAbs % n)` so its output is directly polynomial-time computable in unary. -/
@[expose] def ratIntMod (z : ℤ) (n : ℕ) : ℕ :=
  let r := min n (z.natAbs % n)
  if decide (z < 0) then (if decide (r = 0) then 0 else n - r) else r

theorem ratIntMod_lt (z : ℤ) {n : ℕ} (hn : 0 < n) : ratIntMod z n < n := by
  unfold ratIntMod; dsimp only
  have hmod : z.natAbs % n < n := Nat.mod_lt _ hn
  have hmin : min n (z.natAbs % n) = z.natAbs % n := min_eq_right hmod.le
  rw [hmin]
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte]
    by_cases hr : z.natAbs % n = 0
    · simp [hr, hn]
    · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hmod

theorem ratIntMod_eq_zmod_val (z : ℤ) {n : ℕ} [NeZero n] :
    ratIntMod z n = ((ZMod.finEquiv n).symm (z : ZMod n)).val := by
  have hn : 0 < n := NeZero.pos n
  have hlt : ratIntMod z n < n := ratIntMod_lt z hn
  have hcast : ((ratIntMod z n : ℕ) : ZMod n) = (z : ZMod n) := by
    rw [← Int.cast_natCast (R := ZMod n)]
    rw [ZMod.intCast_eq_intCast_iff]
    change (ratIntMod z n : ℤ) % (n : ℤ) = z % (n : ℤ)
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)]
    unfold ratIntMod; dsimp only
    have hmod : z.natAbs % n < n := Nat.mod_lt _ hn
    rw [min_eq_right hmod.le]
    by_cases hz : z < 0
    · simp only [hz, decide_true, ↓reduceIte]
      have hzn : z = -((z.natAbs : ℕ) : ℤ) := by omega
      have hdivZ : (n : ℤ) * ((z.natAbs / n : ℕ) : ℤ) + ((z.natAbs % n : ℕ) : ℤ) =
          (z.natAbs : ℤ) := by exact_mod_cast Nat.div_add_mod z.natAbs n
      by_cases hr0 : z.natAbs % n = 0
      · simp only [hr0, decide_true, ↓reduceIte, Nat.cast_zero]
        have hr0Z : ((z.natAbs % n : ℕ) : ℤ) = 0 := by exact_mod_cast hr0
        have hdvd : (n : ℤ) ∣ z := ⟨-((z.natAbs / n : ℕ) : ℤ), by linarith⟩
        exact (Int.emod_eq_zero_of_dvd hdvd).symm
      · simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hsubZ : ((n - z.natAbs % n : ℕ) : ℤ) = (n : ℤ) - ((z.natAbs % n : ℕ) : ℤ) := by
          omega
        have hdecomp : z =
            (n : ℤ) * (-((z.natAbs / n : ℕ) : ℤ) - 1) + ((n - z.natAbs % n : ℕ) : ℤ) := by
          linarith
        conv_rhs => rw [hdecomp]
        rw [Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hzn : z = ((z.natAbs : ℕ) : ℤ) := by omega
      rw [hzn]
      exact_mod_cast (Int.natCast_emod z.natAbs n).symm
  have hfeq : (⟨ratIntMod z n, hlt⟩ : Fin n) = (ZMod.finEquiv n).symm (z : ZMod n) := by
    apply (ZMod.finEquiv n).injective
    rw [RingEquiv.apply_symm_apply]
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      rw [← hcast]
      apply Fin.ext
      change ratIntMod z (m + 1) = ((ratIntMod z (m + 1) : ℕ) : ZMod (m + 1)).val
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact congrArg Fin.val hfeq

/-- Exact rational boundary parameterization matching `(ratPolyToPolygon verts).boundaryParam`. -/
@[expose] def ratBoundaryParam (verts : List RatPt) (t : ℚ) : RatPt :=
  let n := verts.length
  let k := t.floor
  let idx := ratIntMod k n
  let nextIdx := if decide (idx + 1 < n) then idx + 1 else 0
  ratLerp (verts.getD idx (0, 0)) (verts.getD nextIdx (0, 0)) (t - (k : ℚ))

theorem ratToComplex_boundaryParam {verts : List RatPt} [NeZero verts.length] (t : ℚ) :
    ratToComplex (ratBoundaryParam verts t) = (ratPolyToPolygon verts).boundaryParam (t : ℝ) := by
  unfold ratBoundaryParam; dsimp only
  set k : ℤ := t.floor
  have hk_le : (k : ℝ) ≤ (t : ℝ) := by
    have : (k : ℚ) ≤ t := Int.floor_le t
    exact_mod_cast this
  have hlt_k1 : (t : ℝ) < (k : ℝ) + 1 := by
    have : t < (k : ℚ) + 1 := Int.lt_floor_add_one t
    exact_mod_cast this
  rw [(ratPolyToPolygon verts).boundaryParam_eq_edgePath k ⟨hk_le, hlt_k1.le⟩]
  set e : Fin verts.length := (ZMod.finEquiv verts.length).symm (k : ZMod verts.length)
  have hidx : ratIntMod k verts.length = e.val := ratIntMod_eq_zmod_val k
  have hnext : (if decide (e.val + 1 < verts.length) then e.val + 1 else 0) =
      (nextVertex e).val := by
    simp [nextVertex_val_eq e]
  rw [hidx, hnext, getD_eq_getElem_fin e, getD_eq_getElem_fin (nextVertex e), ratToComplex_lerp]
  have hl := AffineMap.lineMap_apply_module ((ratPolyToPolygon verts) e)
    ((ratPolyToPolygon verts) (nextVertex e)) ((t : ℝ) - (k : ℝ))
  change (ratPolyToPolygon verts).edgePath ℝ e ((t : ℝ) - (k : ℝ)) = _ at hl
  rw [hl]
  push_cast
  change ratToComplex verts[e.val] + ((t : ℝ) - (k : ℝ)) •
      (ratToComplex verts[(nextVertex e).val] - ratToComplex verts[e.val]) =
    (1 - ((t : ℝ) - (k : ℝ))) • ratToComplex verts[e.val] +
      ((t : ℝ) - (k : ℝ)) • ratToComplex verts[(nextVertex e).val]
  module

/-- Finite rational checkpoint list covering `a`, `b`, and every integer in `[a, b]` whenever
`b ≤ a + verts.length`. -/
@[expose] def ratArcCheckpoints (verts : List RatPt) (a b : ℚ) : List ℚ :=
  let base : ℤ := a.floor
  a :: b :: ((List.range (verts.length + 2)).map fun k : ℕ => ((base + (k : ℤ) : ℤ) : ℚ)).filter
    fun q => decide (a ≤ q) && decide (q ≤ b)

/-- Exact computable decision for `g ∈ coveringRegion poly (boundaryArc poly a b)` when
`a ≤ b ≤ a + n`. -/
@[expose] def ratCoversArc (verts : List RatPt) (g : RatPt) (a b : ℚ) : Bool :=
  ratPointInPoly verts g &&
    (ratArcCheckpoints verts a b).all fun c => ratSees verts g (ratBoundaryParam verts c)

theorem ratCoversArc_eq_true_iff {verts : List RatPt} [NeZero verts.length]
    (hs : (ratPolyToPolygon verts).IsSimple ℝ) (hccw : IsCCW (ratPolyToPolygon verts))
    (g : RatPt) {a b : ℚ} (hab : a ≤ b) (hspan : b ≤ a + (verts.length : ℚ)) :
    ratCoversArc verts g a b = true ↔
      ratToComplex g ∈ coveringRegion (ratPolyToPolygon verts)
        (boundaryArc (ratPolyToPolygon verts) (a : ℝ) (b : ℝ)) := by
  set poly := ratPolyToPolygon verts
  unfold ratCoversArc
  rw [Bool.and_eq_true, List.all_eq_true, ratPointInPoly_eq_true_iff hs hccw,
    mem_coveringRegion_iff]
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  constructor
  · rintro ⟨hgP, hchk⟩
    have hchk_sees : ∀ c ∈ ratArcCheckpoints verts a b,
        Sees poly (ratToComplex g) (poly.boundaryParam (c : ℝ)) := fun c hc => by
      have := (ratSees_eq_true_iff hs hccw g _).mp (hchk c hc)
      rwa [ratToComplex_boundaryParam] at this
    have hint_mem : ∀ z : ℤ, a ≤ (z : ℚ) → (z : ℚ) ≤ b →
        (z : ℚ) ∈ ratArcCheckpoints verts a b := by
      intro z haz hzb
      unfold ratArcCheckpoints; dsimp only
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨?_, by
        simp [haz, hzb]⟩))
      rw [List.mem_map]
      have hfloor_le : (a.floor : ℚ) ≤ a := Int.floor_le a
      have hlt_floor : a < (a.floor : ℚ) + 1 := Int.lt_floor_add_one a
      have hz_ge : a.floor ≤ z := by exact_mod_cast le_trans hfloor_le haz
      have hz_lt : z < a.floor + (verts.length : ℤ) + 2 := by
        have h1 : (z : ℚ) < (a.floor : ℚ) + (verts.length : ℚ) + 1 := by linarith
        have h2 : (z : ℚ) < ((a.floor + (verts.length : ℤ) + 2 : ℤ) : ℚ) := by
          push_cast; linarith
        exact_mod_cast h2
      refine ⟨(z - a.floor).toNat, List.mem_range.mpr (by omega), ?_⟩
      congr 1; omega
    refine ⟨hgP, fun x hx => ?_⟩
    rw [mem_boundaryArc_iff] at hx
    obtain ⟨t, htI, rfl⟩ := hx
    set k : ℤ := ⌊t⌋
    set uQ : ℚ := max a (k : ℚ)
    set vQ : ℚ := min b ((k : ℚ) + 1)
    have hu_mem : uQ ∈ ratArcCheckpoints verts a b := by
      dsimp only [uQ]
      rcases le_total a (k : ℚ) with h1 | h1
      · rw [max_eq_right h1]
        exact hint_mem k h1 (Rat.cast_le (K := ℝ).mp (by
          rw [Rat.cast_intCast]; exact le_trans (Int.floor_le t) htI.2))
      · rw [max_eq_left h1]; exact List.mem_cons_self ..
    have hv_mem : vQ ∈ ratArcCheckpoints verts a b := by
      dsimp only [vQ]
      rcases le_total ((k : ℚ) + 1) b with h1 | h1
      · rw [min_eq_right h1]
        have hk1_ge : a ≤ ((k + 1 : ℤ) : ℚ) := Rat.cast_le (K := ℝ).mp (by
          push_cast; linarith [htI.1, Int.lt_floor_add_one t])
        have hk1_le : ((k + 1 : ℤ) : ℚ) ≤ b := by push_cast; exact h1
        simpa using hint_mem (k + 1) hk1_ge hk1_le
      · rw [min_eq_left h1]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hu_le_t : (uQ : ℝ) ≤ t := by
      dsimp only [uQ]; rw [Rat.cast_max, Rat.cast_intCast]; exact max_le htI.1 (Int.floor_le t)
    have ht_le_v : t ≤ (vQ : ℝ) := by
      dsimp only [vQ]; rw [Rat.cast_min, Rat.cast_add, Rat.cast_intCast, Rat.cast_one]
      exact le_min htI.2 (Int.lt_floor_add_one t).le
    have hku : (k : ℝ) ≤ (uQ : ℝ) := by
      dsimp only [uQ]; rw [Rat.cast_max, Rat.cast_intCast]; exact le_max_right _ _
    have hvk : (vQ : ℝ) ≤ (k : ℝ) + 1 := by
      dsimp only [vQ]; rw [Rat.cast_min, Rat.cast_add, Rat.cast_intCast, Rat.cast_one]
      exact min_le_right _ _
    set e : Fin verts.length := (ZMod.finEquiv verts.length).symm k
    set ue := poly (nextVertex e) - poly e
    have hedge : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        poly.boundaryParam s = poly e + (s - (k : ℝ)) • ue := fun s hs' => by
      rw [poly.boundaryParam_eq_edgePath k hs']
      have hl := AffineMap.lineMap_apply_module (poly e) (poly (nextVertex e)) (s - (k : ℝ))
      change poly.edgePath ℝ e _ = _ at hl; rw [hl]; dsimp only [ue]; module
    have hpt : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1),
        poly.boundaryParam s ∈ segment ℝ (poly e) (poly (nextVertex e)) := fun s hs' => by
      rw [hedge s hs']
      refine ⟨1 - (s - (k : ℝ)), s - (k : ℝ),
        by linarith [hs'.2], by linarith [hs'.1], by ring, ?_⟩
      dsimp only [ue]; module
    have hseg_sub : segment ℝ (poly.boundaryParam (uQ : ℝ)) (poly.boundaryParam (vQ : ℝ)) ⊆
        polyRegion poly :=
      ((convex_segment (poly e) (poly (nextVertex e))).segment_subset
        (hpt (uQ : ℝ) ⟨hku, le_trans (le_trans hu_le_t ht_le_v) hvk⟩)
        (hpt (vQ : ℝ) ⟨le_trans hku (le_trans hu_le_t ht_le_v), hvk⟩)).trans
        (by rw [← edgeSet_eq_segment]; exact edgeSet_subset_polyRegion poly e)
    have ht_seg : poly.boundaryParam t ∈
        segment ℝ (poly.boundaryParam (uQ : ℝ)) (poly.boundaryParam (vQ : ℝ)) := by
      rcases eq_or_lt_of_le (le_trans hu_le_t ht_le_v) with heq | hlt
      · rw [le_antisymm (by linarith) hu_le_t]; exact left_mem_segment ℝ _ _
      · set lam := (t - (uQ : ℝ)) / ((vQ : ℝ) - (uQ : ℝ))
        refine ⟨1 - lam, lam, sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)),
          div_nonneg (by linarith) (by linarith), by ring, ?_⟩
        rw [hedge (uQ : ℝ) ⟨hku, le_trans (le_trans hu_le_t ht_le_v) hvk⟩,
          hedge (vQ : ℝ) ⟨le_trans hku (le_trans hu_le_t ht_le_v), hvk⟩,
          hedge t ⟨le_trans hku hu_le_t, le_trans ht_le_v hvk⟩]
        have hcalc : (1 - lam) • (poly e + ((uQ : ℝ) - (k : ℝ)) • ue) +
            lam • (poly e + ((vQ : ℝ) - (k : ℝ)) • ue) =
            poly e + ((uQ : ℝ) - (k : ℝ) + lam * ((vQ : ℝ) - (uQ : ℝ))) • ue := by module
        rw [hcalc, div_mul_cancel₀ _ (by linarith)]; congr 1; congr 1; ring
    exact (edge_covering_endpoints_obs hseg_sub).mpr
      ⟨hchk_sees uQ hu_mem, hchk_sees vQ hv_mem⟩ _ ht_seg
  · rintro ⟨hgP, hcov⟩
    refine ⟨hgP, fun c hc => ?_⟩
    rw [ratSees_eq_true_iff hs hccw, ratToComplex_boundaryParam]
    refine hcov _ (mem_boundaryArc_iff.mpr ⟨(c : ℝ), ?_, rfl⟩)
    unfold ratArcCheckpoints at hc; dsimp only at hc
    rcases List.mem_cons.mp hc with rfl | hc1
    · exact ⟨le_rfl, habR⟩
    rcases List.mem_cons.mp hc1 with rfl | hc2
    · exact ⟨habR, le_rfl⟩
    have hcond := (List.mem_filter.mp hc2).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨by exact_mod_cast hcond.1, by exact_mod_cast hcond.2⟩

/-! ### Equational characterization lemmas -/

theorem ratSegCriticalParams_apply (verts : List RatPt) (p q : RatPt) :
    ratSegCriticalParams verts p q =
      (let v := ratSub q p
      let n2 := ratDot v v
      (0 : ℚ) :: (1 : ℚ) :: (ratEdgeList verts).flatMap fun e =>
        let u := ratSub e.2 e.1
        let denom := ratCross u v
        if decide (denom = 0) then
          let p1 := if ratOnSeg p q e.1 then [ratDot (ratSub e.1 p) v / n2] else []
          let p2 := if ratOnSeg p q e.2 then [ratDot (ratSub e.2 p) v / n2] else []
          p1 ++ p2
        else
          let w := ratSub e.1 p
          let t := ratCross u w / denom
          let s := ratCross v w / denom
          if decide (0 ≤ t) && decide (t ≤ 1) && decide (0 ≤ s) && decide (s ≤ 1) then [t]
          else []) := (rfl)

theorem ratSees_apply (verts : List RatPt) (p q : RatPt) :
    ratSees verts p q =
      (if !ratPointInPoly verts p || !ratPointInPoly verts q then false
      else if decide (p = q) then true
      else
        let us := ratSegCriticalParams verts p q
        us.all fun u =>
          if decide (1 ≤ u) then true
          else
            let greater := us.filter fun w => decide (u < w)
            let v := greater.foldl (fun acc w => if decide (w < acc) then w else acc) 1
            ratPointInPoly verts (ratLerp p q ((u + v) / 2))) := (rfl)

theorem ratIntMod_apply (z : ℤ) (n : ℕ) :
    ratIntMod z n =
      (let r := min n (z.natAbs % n)
      if decide (z < 0) then (if decide (r = 0) then 0 else n - r) else r) := (rfl)

theorem ratBoundaryParam_apply (verts : List RatPt) (t : ℚ) :
    ratBoundaryParam verts t =
      (let n := verts.length
      let k := t.floor
      let idx := ratIntMod k n
      let nextIdx := if decide (idx + 1 < n) then idx + 1 else 0
      ratLerp (verts.getD idx (0, 0)) (verts.getD nextIdx (0, 0)) (t - (k : ℚ))) := (rfl)

theorem ratArcCheckpoints_apply (verts : List RatPt) (a b : ℚ) :
    ratArcCheckpoints verts a b =
      (let base : ℤ := a.floor
      a :: b ::
        ((List.range (verts.length + 2)).map fun k : ℕ => ((base + (k : ℤ) : ℤ) : ℚ)).filter
          fun q => decide (a ≤ q) && decide (q ≤ b)) := (rfl)

theorem ratCoversArc_apply (verts : List RatPt) (g : RatPt) (a b : ℚ) :
    ratCoversArc verts g a b =
      (ratPointInPoly verts g &&
        (ratArcCheckpoints verts a b).all fun c =>
          ratSees verts g (ratBoundaryParam verts c)) := (rfl)

end Papers.arxiv_2412_15053
