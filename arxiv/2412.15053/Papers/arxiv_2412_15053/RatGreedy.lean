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

public import Papers.arxiv_2412_15053.RatVisibility
public import Papers.arxiv_2412_15053.FarthestCandidates
public import Papers.arxiv_2412_15053.StartingSet
public import Papers.arxiv_2412_15053.GreedyAlgorithm
import Mathlib.Tactic

/-!
# Exact Rational Greedy Algorithm, Starting Set, and Optimal Guard Number

This module implements the exact computable rational versions of:
* `ratFarthestCCW` and `ratFarthestCW` (Lemma 3),
* `ratGreedyGuardCount` (Theorem 2 & Corollary 1),
* `ratStartingSet` and `ratOptGuardNumber` (Section 5 & Theorem 3), and
* `ratCBGDecide` (exact decision procedure for `optGuardNumber poly ≤ k`).

It proves 1:1 semantic equivalence with the real/complex definitions (`farthestCCWParam`,
`farthestCWParam`, `greedyGuardCount`, `optGuardNumber`). Projective degree-1 denominator
bit-size bounds live in `RatBitSize.lean`.

## Main definitions

* `ratLineInter`, `ratVertexLineInters`, `ratCandGuards`, `ratRayEdgeParam`.
* `ratFarthestCCW`, `ratFarthestCW`, `ratGreedyStep`, `ratGreedyGuardCount`.
* `ratStartingSet`, `ratOptGuardNumber`, `ratCBGDecide`.

## Main results

* `ratFarthestCCW_eq`, `ratFarthestCW_eq`: exact equivalence with `farthestCCWParam`/`CWParam`.
* `ratFarthestCCW_bounds`: unconditional interval bounds `[t, t + n]` for every `verts` and `t`.
* `ratGreedyGuardCount_eq`: exact equivalence with `greedyGuardCount`.
* `ratOptGuardNumber_eq`: exact equivalence with `optGuardNumber`.
* `ratCBGDecide_eq_true_iff`: exact decision equivalence for Contiguous Boundary Guarding.
-/

public section

namespace Papers.arxiv_2412_15053

open Set Metric TauCeti

/-! ### Exact Line Intersections and Candidate Guards -/

/-- Unique transverse intersection of lines `line(a, b)` and `line(c, d)` in `ℚ²`. -/
@[expose] def ratLineInter (a b c d : RatPt) : Option RatPt :=
  let u := ratSub b a
  let v := ratSub d c
  let denom := ratCross u v
  if decide (denom = 0) then none
  else some (ratLerp a b (ratCross (ratSub c a) v / denom))

theorem ratLineInter_spec (a b c d : RatPt) :
    (∀ g, ratLineInter a b c d = some g →
      cross (ratToComplex b - ratToComplex a) (ratToComplex d - ratToComplex c) ≠ 0 ∧
      cross (ratToComplex b - ratToComplex a) (ratToComplex g - ratToComplex a) = 0 ∧
      cross (ratToComplex d - ratToComplex c) (ratToComplex g - ratToComplex c) = 0) ∧
    (∀ z : ℂ,
      cross (ratToComplex b - ratToComplex a) (ratToComplex d - ratToComplex c) ≠ 0 →
      cross (ratToComplex b - ratToComplex a) (z - ratToComplex a) = 0 →
      cross (ratToComplex d - ratToComplex c) (z - ratToComplex c) = 0 →
      ∃ g, ratLineInter a b c d = some g ∧ ratToComplex g = z) := by
  set u := ratSub b a
  set v := ratSub d c
  set denom := ratCross u v
  have hcr_uv : cross (ratToComplex b - ratToComplex a) (ratToComplex d - ratToComplex c) =
      (denom : ℝ) := by
    rw [← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex]
  constructor
  · intro g hsome
    unfold ratLineInter at hsome; dsimp only at hsome
    by_cases hden : denom = 0
    · simp [u, v, denom, hden] at hsome
    · simp only [u, v, denom, hden, decide_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hsome
      subst hsome
      have hdenR : (denom : ℝ) ≠ 0 := by exact_mod_cast hden
      have hden' : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0 := by
        simpa [denom, u, v, ratCross_apply, ratSub_apply] using hden
      refine ⟨by rw [hcr_uv]; exact hdenR, ?_, ?_⟩
      · rw [ratToComplex_lerp, add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]
      · rw [← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex]
        have h0 : ratCross (ratSub d c)
            (ratSub (ratLerp a b (ratCross (ratSub c a) v / denom)) c) = 0 := by
          apply mul_right_cancel₀ hden'
          simp only [ratCross_apply, ratSub_apply, ratLerp_apply, ratAdd_apply, ratSmul_apply, v,
            denom, u]
          rw [zero_mul, sub_mul, mul_assoc, mul_assoc]
          have h1 : (a.2 + ((c.1 - a.1) * (d.2 - c.2) - (c.2 - a.2) * (d.1 - c.1)) /
              ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) * (b.2 - a.2) - c.2) *
              ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) =
              (a.2 - c.2) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) +
              ((c.1 - a.1) * (d.2 - c.2) - (c.2 - a.2) * (d.1 - c.1)) * (b.2 - a.2) := by
            rw [sub_mul, add_mul, mul_right_comm _ (b.2 - a.2), div_mul_cancel₀ _ hden']; ring
          have h2 : (a.1 + ((c.1 - a.1) * (d.2 - c.2) - (c.2 - a.2) * (d.1 - c.1)) /
              ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) * (b.1 - a.1) - c.1) *
              ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) =
              (a.1 - c.1) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) +
              ((c.1 - a.1) * (d.2 - c.2) - (c.2 - a.2) * (d.1 - c.1)) * (b.1 - a.1) := by
            rw [sub_mul, add_mul, mul_right_comm _ (b.1 - a.1), div_mul_cancel₀ _ hden']; ring
          rw [h1, h2]; ring
        rw [h0, Rat.cast_zero]
  · intro z hne h1 h2
    have hden : denom ≠ 0 := fun h0 => hne (by rw [hcr_uv, h0, Rat.cast_zero])
    have hdenR : (denom : ℝ) ≠ 0 := by exact_mod_cast hden
    have hba_ne : ratToComplex b - ratToComplex a ≠ 0 := fun h0 =>
      hne (by rw [h0, cross_zero_left])
    obtain ⟨s, hs⟩ := exists_smul_of_cross_eq_zero' hba_ne h1
    have hs_eq : s = (ratCross (ratSub c a) v / denom : ℚ) := by
      have hcr_z : cross (z - ratToComplex a) (ratToComplex d - ratToComplex c) =
          cross (ratToComplex c - ratToComplex a) (ratToComplex d - ratToComplex c) := by
        have hsub : z - ratToComplex a = (z - ratToComplex c) + (ratToComplex c - ratToComplex a) :=
          by abel
        rw [hsub, cross_add_left, cross_antisymm (z - ratToComplex c), h2, neg_zero, zero_add]
      rw [hs, cross_smul_left, hcr_uv, ← ratToComplex_sub, ← ratToComplex_sub,
        cross_ratToComplex] at hcr_z
      push_cast; exact (eq_div_iff hdenR).mpr hcr_z
    refine ⟨ratLerp a b (ratCross (ratSub c a) v / denom), ?_, ?_⟩
    · unfold ratLineInter; simp [u, v, denom, hden]
    · rw [ratToComplex_lerp, ← hs_eq, ← hs]; abel

/-- All pairwise transverse intersections of lines through pairs of vertices of `verts`. -/
@[expose] def ratVertexLineInters (verts : List RatPt) : List RatPt :=
  verts.flatMap fun v1 =>
    verts.flatMap fun v2 =>
      verts.flatMap fun v3 =>
        verts.flatMap fun v4 =>
          Option.elim (ratLineInter v1 v2 v3 v4) [] fun g => [g]

theorem exists_mem_ratVertexLineInters {verts : List RatPt}
    {i₁ j₁ i₂ j₂ : Fin verts.length} {g : ℂ}
    (hnc : cross ((ratPolyToPolygon verts) j₁ - (ratPolyToPolygon verts) i₁)
      ((ratPolyToPolygon verts) j₂ - (ratPolyToPolygon verts) i₂) ≠ 0)
    (h1 : cross ((ratPolyToPolygon verts) j₁ - (ratPolyToPolygon verts) i₁)
      (g - (ratPolyToPolygon verts) i₁) = 0)
    (h2 : cross ((ratPolyToPolygon verts) j₂ - (ratPolyToPolygon verts) i₂)
      (g - (ratPolyToPolygon verts) i₂) = 0) :
    ∃ gQ ∈ ratVertexLineInters verts, ratToComplex gQ = g := by
  obtain ⟨gQ, hsome, hEq⟩ := (ratLineInter_spec
    verts[i₁.val] verts[j₁.val] verts[i₂.val] verts[j₂.val]).2 g hnc h1 h2
  refine ⟨gQ, ?_, hEq⟩
  unfold ratVertexLineInters
  rw [List.mem_flatMap]; refine ⟨verts[i₁.val], List.getElem_mem i₁.isLt, ?_⟩
  rw [List.mem_flatMap]; refine ⟨verts[j₁.val], List.getElem_mem j₁.isLt, ?_⟩
  rw [List.mem_flatMap]; refine ⟨verts[i₂.val], List.getElem_mem i₂.isLt, ?_⟩
  rw [List.mem_flatMap]; refine ⟨verts[j₂.val], List.getElem_mem j₂.isLt, ?_⟩
  simp [hsome]

/-- The `O(n⁴)` rational candidate guard list covering `candGuardSet poly (bp t)`. -/
@[expose] def ratCandGuards (verts : List RatPt) (t : ℚ) : List RatPt :=
  let p := ratBoundaryParam verts t
  let lpInters := verts.flatMap fun r =>
    verts.flatMap fun v1 =>
      verts.flatMap fun v2 =>
        Option.elim (ratLineInter p r v1 v2) [] fun g => [g]
  p :: (verts ++ (ratVertexLineInters verts ++ lpInters))

theorem exists_mem_ratCandGuards_of_mem_candGuardSet {verts : List RatPt} [NeZero verts.length]
    (t : ℚ) {g : ℂ}
    (hg : g ∈ candGuardSet (ratPolyToPolygon verts)
      ((ratPolyToPolygon verts).boundaryParam (t : ℝ))) :
    ∃ gQ ∈ ratCandGuards verts t, ratToComplex gQ = g := by
  rw [mem_candGuardSet_iff] at hg
  set p := ratBoundaryParam verts t
  have hpC : ratToComplex p = (ratPolyToPolygon verts).boundaryParam (t : ℝ) :=
    ratToComplex_boundaryParam t
  rcases hg with rfl | ⟨i, rfl⟩ | ⟨i₁, j₁, i₂, j₂, _, _, hnc, h1, h2⟩ |
    ⟨r, i₂, j₂, _, _, hnc, h1, h2⟩
  · exact ⟨p, List.mem_cons_self .., hpC⟩
  · exact ⟨verts[i.val],
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.getElem_mem i.isLt)), rfl⟩
  · obtain ⟨gQ, hgQ, hEq⟩ := exists_mem_ratVertexLineInters hnc h1 h2
    exact ⟨gQ, List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_left _ hgQ)), hEq⟩
  · rw [← hpC] at hnc h1
    obtain ⟨gQ, hsome, hEq⟩ :=
      (ratLineInter_spec p verts[r.val] verts[i₂.val] verts[j₂.val]).2 g hnc h1 h2
    refine ⟨gQ, List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_right _ ?_)), hEq⟩
    rw [List.mem_flatMap]; refine ⟨verts[r.val], List.getElem_mem r.isLt, ?_⟩
    rw [List.mem_flatMap]; refine ⟨verts[i₂.val], List.getElem_mem i₂.isLt, ?_⟩
    rw [List.mem_flatMap]; refine ⟨verts[j₂.val], List.getElem_mem j₂.isLt, ?_⟩
    dsimp only [p] at hsome
    rw [hsome]; exact List.mem_singleton_self _

/-! ### Exact Rational `farthestCCWParam` and `farthestCWParam` -/

/-- Exact rational boundary parameter `k + s ∈ (k, k + 1)` where `line(g, r)` transversely meets
edge `[a, b]`. -/
@[expose] def ratRayEdgeParam (g r : RatPt) (k : ℤ) (a b : RatPt) : Option ℚ :=
  let d := ratSub r g
  let e := ratSub b a
  let denom := ratCross d e
  if decide (denom = 0) then none
  else
    let s := ratCross d (ratSub g a) / denom
    if decide (0 < s) && decide (s < 1) then some ((k : ℚ) + s) else none

theorem ratRayEdgeParam_spec {verts : List RatPt} [NeZero verts.length]
    (g r : RatPt) (k : ℤ) :
    let idx := ratIntMod k verts.length
    let nxt := if decide (idx + 1 < verts.length) then idx + 1 else 0
    let a := verts.getD idx (0, 0)
    let b := verts.getD nxt (0, 0)
    let e : Fin verts.length := (ZMod.finEquiv verts.length).symm (k : ZMod verts.length)
    ∀ q : ℝ,
      q ∈ Ioo (k : ℝ) ((k : ℝ) + 1) →
      cross (ratToComplex r - ratToComplex g)
        ((ratPolyToPolygon verts) (nextVertex e) - (ratPolyToPolygon verts) e) ≠ 0 →
      cross (ratToComplex r - ratToComplex g)
        ((ratPolyToPolygon verts).boundaryParam q - ratToComplex g) = 0 →
      ∃ qQ : ℚ, ratRayEdgeParam g r k a b = some qQ ∧ (qQ : ℝ) = q := by
  intro idx nxt a b e q hqI hnc hcol
  have hidx : idx = e.val := ratIntMod_eq_zmod_val k
  have hnxt : nxt = (nextVertex e).val := by
    dsimp only [nxt]; rw [hidx]; simp [nextVertex_val_eq e]
  have ha_eq : a = verts[e.val] := by dsimp only [a]; rw [hidx]; exact getD_eq_getElem_fin e
  have hb_eq : b = verts[(nextVertex e).val] := by
    dsimp only [b]; rw [hnxt]; exact getD_eq_getElem_fin (nextVertex e)
  have hbp : (ratPolyToPolygon verts).boundaryParam q =
      ratToComplex a + (q - (k : ℝ)) • (ratToComplex b - ratToComplex a) := by
    rw [(ratPolyToPolygon verts).boundaryParam_eq_edgePath k ⟨hqI.1.le, hqI.2.le⟩]
    have hl := AffineMap.lineMap_apply_module ((ratPolyToPolygon verts) e)
      ((ratPolyToPolygon verts) (nextVertex e)) (q - (k : ℝ))
    change (ratPolyToPolygon verts).edgePath ℝ e (q - (k : ℝ)) = _ at hl
    rw [hl]; change (1 - (q - (k : ℝ))) • ratToComplex verts[e.val] +
      (q - (k : ℝ)) • ratToComplex verts[(nextVertex e).val] = _
    rw [ha_eq, hb_eq]; module
  set denom := ratCross (ratSub r g) (ratSub b a)
  have hcr_de : cross (ratToComplex r - ratToComplex g) (ratToComplex b - ratToComplex a) =
      (denom : ℝ) := by
    rw [← ratToComplex_sub, ← ratToComplex_sub, cross_ratToComplex]
  have hden_ne : denom ≠ 0 := fun h0 => by
    apply hnc
    change cross (ratToComplex r - ratToComplex g)
      (ratToComplex verts[(nextVertex e).val] - ratToComplex verts[e.val]) = 0
    rw [← ha_eq, ← hb_eq, hcr_de, h0, Rat.cast_zero]
  have hdenR : (denom : ℝ) ≠ 0 := by exact_mod_cast hden_ne
  have hs_val : (q - (k : ℝ)) * (denom : ℝ) = (ratCross (ratSub r g) (ratSub g a) : ℝ) := by
    rw [hbp] at hcol
    have h1 : ratToComplex a + (q - (k : ℝ)) • (ratToComplex b - ratToComplex a) -
        ratToComplex g = (q - (k : ℝ)) • (ratToComplex b - ratToComplex a) -
          (ratToComplex g - ratToComplex a) := by
      abel
    rw [h1, cross_sub_right, cross_smul_right, hcr_de, ← ratToComplex_sub, ← ratToComplex_sub,
      cross_ratToComplex, sub_eq_zero] at hcol
    exact hcol
  set sQ := ratCross (ratSub r g) (ratSub g a) / denom
  have hsQ_eq : (sQ : ℝ) = q - (k : ℝ) := by
    dsimp only [sQ]; rw [Rat.cast_div, ← hs_val, mul_div_cancel_right₀ _ hdenR]
  have hs0 : 0 < sQ := Rat.cast_pos (K := ℝ).mp (by rw [hsQ_eq]; linarith [hqI.1])
  have hs1 : sQ < 1 := Rat.cast_lt (K := ℝ).mp (by rw [Rat.cast_one, hsQ_eq]; linarith [hqI.2])
  refine ⟨(k : ℚ) + sQ, ?_, by push_cast; linarith⟩
  unfold ratRayEdgeParam; simp [denom, sQ, hden_ne, hs0, hs1]

/-- Candidate CCW parameters in `[t, t + n]` generated by guard `g`. -/
@[expose] def ratFarthestCCWCandsForGuard (verts : List RatPt) (t : ℚ) (g : RatPt) : List ℚ :=
  let n := verts.length
  let base : ℤ := t.floor
  let ks := (List.range (n + 2)).map fun j : ℕ => base + (j : ℤ)
  let rayPts := verts.flatMap fun r =>
    ks.flatMap fun k =>
      let idx := ratIntMod k n
      let nxt := if decide (idx + 1 < n) then idx + 1 else 0
      Option.elim (ratRayEdgeParam g r k (verts.getD idx (0, 0)) (verts.getD nxt (0, 0)))
        [] fun q => [q]
  (t + (n : ℚ)) ::
    ((ks.map fun k : ℤ => (k : ℚ)) ++ rayPts).filter
      fun q => decide (t ≤ q) && decide (q ≤ t + (n : ℚ))

/-- Maximum CCW parameter in `[t, t + n]` covered by guard `g`. -/
@[expose] def ratGuardMaxCCW (verts : List RatPt) (t : ℚ) (g : RatPt) : ℚ :=
  let valid := (ratFarthestCCWCandsForGuard verts t g).filter fun q => ratCoversArc verts g t q
  valid.foldl (fun acc q => if decide (acc < q) then q else acc) t

/-- Exact rational `farthestCCWParam` (Lemma 3). -/
@[expose] def ratFarthestCCW (verts : List RatPt) (t : ℚ) : ℚ :=
  ((ratCandGuards verts t).map fun g => ratGuardMaxCCW verts t g).foldl
    (fun acc q => if decide (acc < q) then q else acc) t

/-- Candidate CW parameters in `[t - n, t]` generated by guard `g`. -/
@[expose] def ratFarthestCWCandsForGuard (verts : List RatPt) (t : ℚ) (g : RatPt) : List ℚ :=
  let n := verts.length
  let base : ℤ := t.floor
  let ks := (List.range (n + 2)).map fun j : ℕ => base - (j : ℤ)
  let rayPts := verts.flatMap fun r =>
    ks.flatMap fun k =>
      let idx := ratIntMod k n
      let nxt := if decide (idx + 1 < n) then idx + 1 else 0
      Option.elim (ratRayEdgeParam g r k (verts.getD idx (0, 0)) (verts.getD nxt (0, 0)))
        [] fun q => [q]
  (t - (n : ℚ)) ::
    ((ks.map fun k : ℤ => (k : ℚ)) ++ rayPts).filter
      fun q => decide (t - (n : ℚ) ≤ q) && decide (q ≤ t)

/-- Minimum CW parameter in `[t - n, t]` covered by guard `g`. -/
@[expose] def ratGuardMinCW (verts : List RatPt) (t : ℚ) (g : RatPt) : ℚ :=
  let valid := (ratFarthestCWCandsForGuard verts t g).filter fun q => ratCoversArc verts g q t
  valid.foldl (fun acc q => if decide (q < acc) then q else acc) t

/-- Exact rational `farthestCWParam` (Lemma 3). -/
@[expose] def ratFarthestCW (verts : List RatPt) (t : ℚ) : ℚ :=
  ((ratCandGuards verts t).map fun g => ratGuardMinCW verts t g).foldl
    (fun acc q => if decide (q < acc) then q else acc) t

theorem foldl_max_rat (l : List ℚ) (init : ℚ) :
    let res := l.foldl (fun acc w => if decide (acc < w) then w else acc) init
    (res = init ∨ res ∈ l) ∧ init ≤ res ∧ ∀ w ∈ l, w ≤ res := by
  induction l generalizing init with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hge_a, hge_r⟩ := ih a
      refine ⟨?_, le_trans (decide_eq_true_eq.mp hlt).le hge_a, fun w hw => ?_⟩
      · rcases hmem with heq | hr
        · rw [heq]; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hr)
      · rcases List.mem_cons.mp hw with rfl | hr
        · exact hge_a
        · exact hge_r w hr
    · obtain ⟨hmem, hge_i, hge_r⟩ := ih init
      have hle : a ≤ init := not_lt.mp (by simpa using hlt)
      refine ⟨?_, hge_i, fun w hw => ?_⟩
      · rcases hmem with heq | hr
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem _ hr)
      · rcases List.mem_cons.mp hw with rfl | hr
        · exact le_trans hle hge_i
        · exact hge_r w hr

private theorem foldl_min_rat' (l : List ℚ) (init : ℚ) :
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

private theorem ratFarthestCCWCandsForGuard_bounds (verts : List RatPt) (t : ℚ) (g : RatPt)
    {q : ℚ} (hq : q ∈ ratFarthestCCWCandsForGuard verts t g) :
    t ≤ q ∧ q ≤ t + (verts.length : ℚ) := by
  unfold ratFarthestCCWCandsForGuard at hq; dsimp only at hq
  rcases List.mem_cons.mp hq with rfl | hrest
  · exact ⟨by linarith [Nat.cast_nonneg (α := ℚ) verts.length], le_rfl⟩
  · have hcond := (List.mem_filter.mp hrest).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hcond

private theorem ratFarthestCWCandsForGuard_bounds (verts : List RatPt) (t : ℚ) (g : RatPt)
    {q : ℚ} (hq : q ∈ ratFarthestCWCandsForGuard verts t g) :
    t - (verts.length : ℚ) ≤ q ∧ q ≤ t := by
  unfold ratFarthestCWCandsForGuard at hq; dsimp only at hq
  rcases List.mem_cons.mp hq with rfl | hrest
  · exact ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℚ) verts.length]⟩
  · have hcond := (List.mem_filter.mp hrest).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact hcond

theorem ratFarthestCCW_bounds (verts : List RatPt) (t : ℚ) :
    t ≤ ratFarthestCCW verts t ∧ ratFarthestCCW verts t ≤ t + (verts.length : ℚ) := by
  unfold ratFarthestCCW
  obtain ⟨hmem, _, _⟩ := foldl_max_rat
    ((ratCandGuards verts t).map fun g => ratGuardMaxCCW verts t g) t
  rcases hmem with heq | hmem_g
  · rw [heq]; exact ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℚ) verts.length]⟩
  · rw [List.mem_map] at hmem_g
    obtain ⟨g, _, hgeq⟩ := hmem_g
    rw [← hgeq]; unfold ratGuardMaxCCW
    obtain ⟨hmem2, _, _⟩ := foldl_max_rat
      ((ratFarthestCCWCandsForGuard verts t g).filter fun q => ratCoversArc verts g t q) t
    rcases hmem2 with heq2 | hmem_f
    · rw [heq2]; exact ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℚ) verts.length]⟩
    · exact ratFarthestCCWCandsForGuard_bounds verts t g (List.mem_filter.mp hmem_f).1

theorem ratFarthestCCW_eq {verts : List RatPt} [NeZero verts.length]
    (hs : (ratPolyToPolygon verts).IsSimple ℝ) (hccw : IsCCW (ratPolyToPolygon verts)) (t : ℚ) :
    (ratFarthestCCW verts t : ℝ) = farthestCCWParam (ratPolyToPolygon verts) (t : ℝ) := by
  set poly := ratPolyToPolygon verts
  set qStar := farthestCCWParam poly (t : ℝ)
  have hfar := (farthest_point_exists_and_characterized hs hccw (t : ℝ)).1
  -- Upper bound: `ratFarthestCCW verts t ≤ qStar`.
  have hle : (ratFarthestCCW verts t : ℝ) ≤ qStar := by
    unfold ratFarthestCCW
    obtain ⟨hmem, _, _⟩ := foldl_max_rat
      ((ratCandGuards verts t).map fun g => ratGuardMaxCCW verts t g) t
    rcases hmem with heq | hmem_map
    · rw [heq]; exact hfar.1.le
    · rw [List.mem_map] at hmem_map
      obtain ⟨g, _, hgeq⟩ := hmem_map
      rw [← hgeq]; unfold ratGuardMaxCCW
      obtain ⟨hmem2, _, _⟩ := foldl_max_rat
        ((ratFarthestCCWCandsForGuard verts t g).filter fun q => ratCoversArc verts g t q) t
      rcases hmem2 with heq2 | hmem_f
      · rw [heq2]; exact hfar.1.le
      · obtain ⟨hq_cand, hq_cov⟩ := List.mem_filter.mp hmem_f
        obtain ⟨ht_le, hq_le⟩ := ratFarthestCCWCandsForGuard_bounds verts t g hq_cand
        have hcov := (ratCoversArc_eq_true_iff hs hccw g ht_le hq_le).mp hq_cov
        exact farthestCCWParam_ge_of_nonempty (by exact_mod_cast ht_le) (by exact_mod_cast hq_le)
          ⟨ratToComplex g, hcov⟩
  -- Lower bound: `qStar ≤ ratFarthestCCW verts t`.
  have hge : qStar ≤ (ratFarthestCCW verts t : ℝ) := by
    obtain ⟨g, hg_cov, hg_C⟩ := exists_guard_mem_candGuardSet_of_farthestCCW hs hccw (t : ℝ)
    obtain ⟨gQ, hgQ_mem, rfl⟩ := exists_mem_ratCandGuards_of_mem_candGuardSet t hg_C
    -- Express `qStar` as `(qQ : ℝ)` for some `qQ ∈ ratFarthestCCWCandsForGuard verts t gQ`!
    have hex_qQ : ∃ qQ ∈ ratFarthestCCWCandsForGuard verts t gQ, (qQ : ℝ) = qStar := by
      have hcases := farthestCCWParam_mem_candParams hs hccw (t : ℝ) hg_cov
      dsimp only at hcases
      rcases hcases with hfull | ⟨k, hk⟩ | ⟨r, k, hqI, _, hnc, hcol⟩
      · refine ⟨t + (verts.length : ℚ), List.mem_cons_self .., ?_⟩
        push_cast; exact hfull.symm
      · have hfl_le : (t.floor : ℚ) ≤ t := Int.floor_le t
        have hlt_fl : t < (t.floor : ℚ) + 1 := Int.lt_floor_add_one t
        have hk_ge : t.floor ≤ k := by
          have : (t.floor : ℝ) ≤ (k : ℝ) := by
            have h1 : (t.floor : ℝ) ≤ (t : ℝ) := by exact_mod_cast hfl_le
            linarith [hfar.1]
          exact_mod_cast this
        have hk_lt : k < t.floor + (verts.length : ℤ) + 2 := by
          have : (k : ℝ) < (t.floor : ℝ) + (verts.length : ℝ) + 2 := by
            have h1 : (t : ℝ) < (t.floor : ℝ) + 1 := by exact_mod_cast hlt_fl
            linarith [hfar.2.1]
          exact_mod_cast (show (k : ℝ) < ((t.floor + (verts.length : ℤ) + 2 : ℤ) : ℝ) by
            push_cast; linarith)
        refine ⟨(k : ℚ), List.mem_cons_of_mem _
          (List.mem_filter.mpr ⟨List.mem_append_left _ ?_,
          by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨
            Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_intCast, ← hk]; exact hfar.1.le),
            Rat.cast_le (K := ℝ).mp (by push_cast; linarith [hfar.2.1])⟩⟩),
          by rw [Rat.cast_intCast]; exact hk.symm⟩
        rw [List.mem_map]
        refine ⟨k, List.mem_map.mpr ⟨(k - t.floor).toNat, List.mem_range.mpr (by omega),
          by omega⟩, rfl⟩
      · have hfl_le : (t.floor : ℚ) ≤ t := Int.floor_le t
        have hlt_fl : t < (t.floor : ℚ) + 1 := Int.lt_floor_add_one t
        have hk_ge : t.floor ≤ k := by
          have h1 : (t.floor : ℝ) < (k : ℝ) + 1 := by
            have : (t.floor : ℝ) ≤ (t : ℝ) := by exact_mod_cast hfl_le
            linarith [hfar.1, hqI.2]
          have h2 : (t.floor : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h3 : t.floor < k + 1 := by exact_mod_cast h2
          omega
        have hk_lt : k < t.floor + (verts.length : ℤ) + 2 := by
          have h1 : (t : ℝ) < (t.floor : ℝ) + 1 := by exact_mod_cast hlt_fl
          have h2 : (k : ℝ) < ((t.floor + (verts.length : ℤ) + 2 : ℤ) : ℝ) := by
            push_cast; linarith [hfar.2.1, hqI.1]
          exact_mod_cast h2
        obtain ⟨qQ, hsome, hqQ_eq⟩ :=
          ratRayEdgeParam_spec gQ verts[r.val] k qStar hqI hnc hcol
        refine ⟨qQ, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_append_right _ ?_,
          by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨
            Rat.cast_le (K := ℝ).mp (by rw [hqQ_eq]; exact hfar.1.le),
            Rat.cast_le (K := ℝ).mp (by push_cast; linarith [hfar.2.1])⟩⟩), hqQ_eq⟩
        rw [List.mem_flatMap]; refine ⟨verts[r.val], List.getElem_mem r.isLt, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_map.mpr ⟨(k - t.floor).toNat, List.mem_range.mpr (by omega),
          by omega⟩, by dsimp only; rw [hsome]; exact List.mem_singleton_self _⟩
    obtain ⟨qQ, hqQ_mem, hqQ_eq⟩ := hex_qQ
    obtain ⟨ht_le, hq_le⟩ := ratFarthestCCWCandsForGuard_bounds verts t gQ hqQ_mem
    have hcov_qQ : ratCoversArc verts gQ t qQ = true :=
      (ratCoversArc_eq_true_iff hs hccw gQ ht_le hq_le).mpr (by rwa [hqQ_eq])
    have hqQ_le_g : qQ ≤ ratGuardMaxCCW verts t gQ := by
      unfold ratGuardMaxCCW
      exact (foldl_max_rat _ t).2.2 qQ (List.mem_filter.mpr ⟨hqQ_mem, hcov_qQ⟩)
    have hg_le_far : ratGuardMaxCCW verts t gQ ≤ ratFarthestCCW verts t := by
      unfold ratFarthestCCW
      exact (foldl_max_rat _ t).2.2 _ (List.mem_map_of_mem hgQ_mem)
    rw [← hqQ_eq]; exact_mod_cast le_trans hqQ_le_g hg_le_far
  exact le_antisymm hle hge

theorem ratFarthestCW_eq {verts : List RatPt} [NeZero verts.length]
    (hs : (ratPolyToPolygon verts).IsSimple ℝ) (hccw : IsCCW (ratPolyToPolygon verts)) (t : ℚ) :
    (ratFarthestCW verts t : ℝ) = farthestCWParam (ratPolyToPolygon verts) (t : ℝ) := by
  set poly := ratPolyToPolygon verts
  set qStar := farthestCWParam poly (t : ℝ)
  have hfar := (farthest_point_exists_and_characterized hs hccw (t : ℝ)).2
  have hge : qStar ≤ (ratFarthestCW verts t : ℝ) := by
    unfold ratFarthestCW
    obtain ⟨hmem, _, _⟩ := foldl_min_rat'
      ((ratCandGuards verts t).map fun g => ratGuardMinCW verts t g) t
    rcases hmem with heq | hmem_map
    · rw [heq]; exact hfar.2.1.le
    · rw [List.mem_map] at hmem_map
      obtain ⟨g, _, hgeq⟩ := hmem_map
      rw [← hgeq]; unfold ratGuardMinCW
      obtain ⟨hmem2, _, _⟩ := foldl_min_rat'
        ((ratFarthestCWCandsForGuard verts t g).filter fun q => ratCoversArc verts g q t) t
      rcases hmem2 with heq2 | hmem_f
      · rw [heq2]; exact hfar.2.1.le
      · obtain ⟨hq_cand, hq_cov⟩ := List.mem_filter.mp hmem_f
        obtain ⟨hq_ge, hq_le⟩ := ratFarthestCWCandsForGuard_bounds verts t g hq_cand
        have hcov := (ratCoversArc_eq_true_iff hs hccw g hq_le (by linarith)).mp hq_cov
        exact farthestCWParam_le_of_nonempty (by exact_mod_cast hq_ge) (by exact_mod_cast hq_le)
          ⟨ratToComplex g, hcov⟩
  have hle : (ratFarthestCW verts t : ℝ) ≤ qStar := by
    obtain ⟨g, hg_cov, hg_C⟩ := exists_guard_mem_candGuardSet_of_farthestCW hs hccw (t : ℝ)
    obtain ⟨gQ, hgQ_mem, rfl⟩ := exists_mem_ratCandGuards_of_mem_candGuardSet t hg_C
    have hex_qQ : ∃ qQ ∈ ratFarthestCWCandsForGuard verts t gQ, (qQ : ℝ) = qStar := by
      have hcases := farthestCWParam_mem_candParams hs hccw (t : ℝ) hg_cov
      dsimp only at hcases
      rcases hcases with hfull | ⟨k, hk⟩ | ⟨r, k, hqI, _, hnc, hcol⟩
      · refine ⟨t - (verts.length : ℚ), List.mem_cons_self .., ?_⟩
        push_cast; exact hfull.symm
      · have hfl_le : (t.floor : ℚ) ≤ t := Int.floor_le t
        have hlt_fl : t < (t.floor : ℚ) + 1 := Int.lt_floor_add_one t
        have hk_le : k ≤ t.floor := by
          have h1 : (k : ℝ) < (t.floor : ℝ) + 1 := by
            have : (t : ℝ) < (t.floor : ℝ) + 1 := by exact_mod_cast hlt_fl
            linarith [hfar.2.1]
          have h2 : (k : ℝ) < ((t.floor + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h3 : k < t.floor + 1 := by exact_mod_cast h2
          omega
        have hk_gt : t.floor - (verts.length : ℤ) - 2 < k := by
          have h1 : (t.floor : ℝ) ≤ (t : ℝ) := by exact_mod_cast hfl_le
          have h2 : ((t.floor - (verts.length : ℤ) - 2 : ℤ) : ℝ) < (k : ℝ) := by
            push_cast; linarith [hfar.1]
          exact_mod_cast h2
        refine ⟨(k : ℚ), List.mem_cons_of_mem _
          (List.mem_filter.mpr ⟨List.mem_append_left _ ?_,
          by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨
            Rat.cast_le (K := ℝ).mp (by push_cast; linarith [hfar.1]),
            Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_intCast, ← hk]; exact hfar.2.1.le)⟩⟩),
          by rw [Rat.cast_intCast]; exact hk.symm⟩
        rw [List.mem_map]
        refine ⟨k, List.mem_map.mpr ⟨(t.floor - k).toNat, List.mem_range.mpr (by omega),
          by omega⟩, rfl⟩
      · have hfl_le : (t.floor : ℚ) ≤ t := Int.floor_le t
        have hlt_fl : t < (t.floor : ℚ) + 1 := Int.lt_floor_add_one t
        have hk_le : k ≤ t.floor := by
          have h1 : (t : ℝ) < (t.floor : ℝ) + 1 := by exact_mod_cast hlt_fl
          have h2 : (k : ℝ) < ((t.floor + 1 : ℤ) : ℝ) := by
            push_cast; linarith [hfar.2.1, hqI.1]
          have h3 : k < t.floor + 1 := by exact_mod_cast h2
          omega
        have hk_gt : t.floor - (verts.length : ℤ) - 2 < k := by
          have h1 : (t.floor : ℝ) ≤ (t : ℝ) := by exact_mod_cast hfl_le
          have h2 : ((t.floor - (verts.length : ℤ) - 2 : ℤ) : ℝ) < (k : ℝ) := by
            push_cast; linarith [hfar.1, hqI.2]
          exact_mod_cast h2
        obtain ⟨qQ, hsome, hqQ_eq⟩ :=
          ratRayEdgeParam_spec gQ verts[r.val] k qStar hqI hnc hcol
        refine ⟨qQ, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_append_right _ ?_,
          by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨
            Rat.cast_le (K := ℝ).mp (by push_cast; linarith [hfar.1]),
            Rat.cast_le (K := ℝ).mp (by rw [hqQ_eq]; exact hfar.2.1.le)⟩⟩), hqQ_eq⟩
        rw [List.mem_flatMap]; refine ⟨verts[r.val], List.getElem_mem r.isLt, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨k, List.mem_map.mpr ⟨(t.floor - k).toNat, List.mem_range.mpr (by omega),
          by omega⟩, by dsimp only; rw [hsome]; exact List.mem_singleton_self _⟩
    obtain ⟨qQ, hqQ_mem, hqQ_eq⟩ := hex_qQ
    obtain ⟨hq_ge, hq_le⟩ := ratFarthestCWCandsForGuard_bounds verts t gQ hqQ_mem
    have hcov_qQ : ratCoversArc verts gQ qQ t = true :=
      (ratCoversArc_eq_true_iff hs hccw gQ hq_le (by linarith)).mpr (by rwa [hqQ_eq])
    have hg_le_qQ : ratGuardMinCW verts t gQ ≤ qQ := by
      unfold ratGuardMinCW
      exact (foldl_min_rat' _ t).2.2 qQ (List.mem_filter.mpr ⟨hqQ_mem, hcov_qQ⟩)
    have hfar_le_g : ratFarthestCW verts t ≤ ratGuardMinCW verts t gQ := by
      unfold ratFarthestCW
      exact (foldl_min_rat' _ t).2.2 _ (List.mem_map_of_mem hgQ_mem)
    rw [← hqQ_eq]; exact_mod_cast le_trans hfar_le_g hg_le_qQ
  exact le_antisymm hle hge

/-! ### Exact Rational Greedy Algorithm, Starting Set, and Optimal Guard Number -/

/-- One step of the rational greedy loop: freezes once `target ≤ state.1`. -/
@[expose] def ratGreedyStep (verts : List RatPt) (target : ℚ) (state : ℚ × ℕ) : ℚ × ℕ :=
  if decide (target ≤ state.1) then state else (ratFarthestCCW verts state.1, state.2 + 1)

/-- Exact computable greedy guard count starting from boundary parameter `t`. -/
@[expose] def ratGreedyGuardCount (verts : List RatPt) (t : ℚ) : ℕ :=
  let p2 := ratFarthestCCW verts t
  let p1' := ratFarthestCW verts p2
  let target := p1' + (verts.length : ℚ)
  ((ratGreedyStep verts target)^[verts.length + 1] (p2, 1)).2

theorem ratGreedyGuardCount_eq {verts : List RatPt} [NeZero verts.length]
    (hs : (ratPolyToPolygon verts).IsSimple ℝ) (hccw : IsCCW (ratPolyToPolygon verts)) (t : ℚ) :
    ratGreedyGuardCount verts t = greedyGuardCount (ratPolyToPolygon verts) (t : ℝ) := by
  set poly := ratPolyToPolygon verts
  set gcnt := greedyGuardCount poly (t : ℝ)
  have hgcnt_pos : 1 ≤ gcnt := greedyGuardCount_pos hs (t : ℝ)
  have hgcnt_le : gcnt ≤ verts.length + 1 := greedyGuardCount_le_n_add_one hs (t : ℝ)
  have hgcnt_spec : greedySeq poly (t : ℝ) 0 + (verts.length : ℝ) ≤
      greedySeq poly (t : ℝ) gcnt := greedyGuardCount_spec hs (t : ℝ)
  set p2 := ratFarthestCCW verts t
  set p1' := ratFarthestCW verts p2
  set target := p1' + (verts.length : ℚ)
  have hp2_eq : (p2 : ℝ) = greedySeq poly (t : ℝ) 1 := by
    rw [greedySeq_one]; exact ratFarthestCCW_eq hs hccw t
  have hp1'_eq : (p1' : ℝ) = greedySeq poly (t : ℝ) 0 := by
    rw [greedySeq_zero, ← greedySeq_one, ← hp2_eq]; exact ratFarthestCW_eq hs hccw p2
  have htarg_eq : (target : ℝ) = greedySeq poly (t : ℝ) 0 + (verts.length : ℝ) := by
    dsimp only [target]; push_cast; rw [hp1'_eq]
  -- Track the state `(q_j, j + 1)` for `j < gcnt`:
  have hprefix : ∀ j : ℕ, j < gcnt →
      let st := (ratGreedyStep verts target)^[j] (p2, 1)
      (st.1 : ℝ) = greedySeq poly (t : ℝ) (j + 1) ∧ st.2 = j + 1 := by
    intro j
    induction j with
    | zero => intro _; exact ⟨hp2_eq, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨hqj, hcj⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      set st := (ratGreedyStep verts target)^[j] (p2, 1)
      have hnot_reached : ¬ target ≤ st.1 := by
        intro hle
        have hleR : greedySeq poly (t : ℝ) 0 + (verts.length : ℝ) ≤
            greedySeq poly (t : ℝ) (j + 1) := by
          rw [← htarg_eq, ← hqj]; exact_mod_cast hle
        have := greedyGuardCount_le hs (by omega : 1 ≤ j + 1) hleR
        omega
      unfold ratGreedyStep
      simp only [hnot_reached, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by omega⟩
      rw [greedySeq_add_two, ← hqj]; exact ratFarthestCCW_eq hs hccw st.1
  -- At `j = gcnt - 1`, `target ≤ st.1` and `st.2 = gcnt`, so all subsequent steps freeze!
  have hfreeze : ∀ d : ℕ,
      ((ratGreedyStep verts target)^[gcnt - 1 + d] (p2, 1)).2 = gcnt ∧
      target ≤ ((ratGreedyStep verts target)^[gcnt - 1 + d] (p2, 1)).1 := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero]
      obtain ⟨hq, hc⟩ := hprefix (gcnt - 1) (by omega)
      have hsub1 : gcnt - 1 + 1 = gcnt := by omega
      rw [hsub1] at hq hc
      refine ⟨hc, Rat.cast_le (K := ℝ).mp (by rw [htarg_eq, hq]; exact hgcnt_spec)⟩
    | succ d ih =>
      set st := (ratGreedyStep verts target)^[gcnt - 1 + d] (p2, 1)
      have hst : ratGreedyStep verts target st = st := by
        unfold ratGreedyStep; simp [ih.2]
      rw [← Nat.add_assoc, Function.iterate_succ_apply', hst]
      exact ih
  unfold ratGreedyGuardCount
  have hsplit : verts.length + 1 = gcnt - 1 + (verts.length + 2 - gcnt) := by omega
  change ((ratGreedyStep verts target)^[verts.length + 1] (p2, 1)).2 = gcnt
  rw [hsplit]
  exact (hfreeze (verts.length + 2 - gcnt)).1

/-- Exact rational starting-parameter list in `[0, n)` containing `0` and covering every point of
`startingSetS poly`. -/
@[expose] def ratStartingSet (verts : List RatPt) : List ℚ :=
  let n := verts.length
  let qCands := verts ++ ratVertexLineInters verts
  let vParams := (List.range n).map fun i : ℕ => (i : ℚ)
  let rayParams := qCands.flatMap fun g =>
    verts.flatMap fun r =>
      (List.range n).flatMap fun e =>
        let nxt := if decide (e + 1 < n) then e + 1 else 0
        Option.elim (ratRayEdgeParam g r (e : ℤ) (verts.getD e (0, 0)) (verts.getD nxt (0, 0)))
          [] fun q => [q]
  vParams ++ rayParams

theorem ratStartingSet_mem_Ico {verts : List RatPt} {t : ℚ} (ht : t ∈ ratStartingSet verts) :
    0 ≤ t ∧ t < (verts.length : ℚ) := by
  unfold ratStartingSet at ht; dsimp only at ht
  rcases List.mem_append.mp ht with hv | hr
  · rw [List.mem_map] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [List.mem_range] at hi
    exact ⟨Nat.cast_nonneg i, Nat.cast_lt.mpr hi⟩
  · rw [List.mem_flatMap] at hr; obtain ⟨g, _, hr⟩ := hr
    rw [List.mem_flatMap] at hr; obtain ⟨r, _, hr⟩ := hr
    rw [List.mem_flatMap] at hr; obtain ⟨e, he, hr⟩ := hr
    rw [List.mem_range] at he
    cases hopt : ratRayEdgeParam g r (e : ℤ) (verts.getD e (0, 0))
        (verts.getD (if decide (e + 1 < verts.length) then e + 1 else 0) (0, 0)) with
    | none => rw [hopt] at hr; simp at hr
    | some q =>
      rw [hopt] at hr; simp only [Option.elim_some, List.mem_singleton] at hr
      subst hr
      set a := verts.getD e (0, 0)
      set b := verts.getD (if decide (e + 1 < verts.length) then e + 1 else 0) (0, 0)
      unfold ratRayEdgeParam at hopt; dsimp only at hopt
      by_cases hden0 : ratCross (ratSub r g) (ratSub b a) = 0
      · simp [hden0] at hopt
      simp only [hden0, decide_false, Bool.false_eq_true, ↓reduceIte] at hopt
      by_cases hcond : (decide (0 < ratCross (ratSub r g) (ratSub g a) /
            ratCross (ratSub r g) (ratSub b a)) &&
          decide (ratCross (ratSub r g) (ratSub g a) /
            ratCross (ratSub r g) (ratSub b a) < 1)) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hopt; subst hopt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have he1 : ((e : ℚ) + 1) ≤ (verts.length : ℚ) := by exact_mod_cast he
        push_cast
        exact ⟨by linarith [Nat.cast_nonneg (α := ℚ) e, hcond.1], by linarith [hcond.2]⟩
      · simp [hcond] at hopt

theorem exists_mem_ratStartingSet_of_mem_startingSetS {verts : List RatPt} [NeZero verts.length]
    (hs : (ratPolyToPolygon verts).IsSimple ℝ) {t₀ : ℝ}
    (ht₀I : t₀ ∈ Ico (0 : ℝ) (verts.length : ℝ))
    (hS : (ratPolyToPolygon verts).boundaryParam t₀ ∈ startingSetS (ratPolyToPolygon verts) ∨
      t₀ = 0) :
    ∃ tQ ∈ ratStartingSet verts, (tQ : ℝ) = t₀ := by
  set poly := ratPolyToPolygon verts
  rcases hS with hS | rfl
  · rw [mem_startingSetS_iff] at hS
    obtain ⟨q, hqQ, hx_pot⟩ := hS
    -- Lift `q ∈ candidateSetQ poly` to `gQ ∈ verts ++ ratVertexLineInters verts`.
    have hgQ_ex : ∃ gQ ∈ verts ++ ratVertexLineInters verts, ratToComplex gQ = q := by
      rcases candidateSetQ_subset_vertexLineInters hs hqQ with ⟨k, rfl⟩ |
        ⟨i₁, j₁, i₂, j₂, _, _, hnc, h1, h2⟩
      · exact ⟨verts[k.val], List.mem_append_left _ (List.getElem_mem k.isLt), rfl⟩
      · obtain ⟨gQ, hgQ, hEq⟩ := exists_mem_ratVertexLineInters hnc h1 h2
        exact ⟨gQ, List.mem_append_right _ hgQ, hEq⟩
    obtain ⟨gQ, hgQ_mem, rfl⟩ := hgQ_ex
    -- Lift `poly.boundaryParam t₀ ∈ potentialFirstEndpoints poly (ratToComplex gQ)`!
    have hqP : ratToComplex gQ ∈ polyRegion poly := by
      obtain ⟨_, _, _, hsees, _⟩ := mem_potentialFirstEndpoints_iff.mp hx_pot
      exact sees_iff.mp hsees (left_mem_segment ℝ _ _)
    rcases potentialFirstEndpoints_subset_lineInters hs hqP hx_pot with ⟨k, hk_eq⟩ |
      ⟨r, e, _, hxe, hnc, hcol⟩
    · have ht₀_eq : t₀ = (k.val : ℝ) := by
        have hk_bp : poly.boundaryParam (k.val : ℝ) = poly k := poly.boundaryParam_natCast k
        have := hs.injOn_boundaryParam ht₀I
          ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr k.isLt⟩ (hk_eq.trans hk_bp.symm)
        exact this
      refine ⟨(k.val : ℚ), List.mem_append_left _ (List.mem_map.mpr
        ⟨k.val, List.mem_range.mpr k.isLt, rfl⟩), by exact_mod_cast ht₀_eq.symm⟩
    · -- Either `poly.boundaryParam t₀` is an endpoint of edge `e`, or strictly interior to it.
      rw [edgeSet_eq_segment, segment_eq_image'] at hxe
      obtain ⟨s, hsI, hs_eq⟩ := hxe; dsimp only at hs_eq
      rcases eq_or_lt_of_le hsI.1 with rfl | hs_pos
      · simp only [zero_smul, add_zero] at hs_eq
        have ht₀_eq : t₀ = (e.val : ℝ) :=
          hs.injOn_boundaryParam ht₀I ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr e.isLt⟩
            (hs_eq.symm.trans (poly.boundaryParam_natCast e).symm)
        refine ⟨(e.val : ℚ), List.mem_append_left _ (List.mem_map.mpr
          ⟨e.val, List.mem_range.mpr e.isLt, rfl⟩), by exact_mod_cast ht₀_eq.symm⟩
      rcases eq_or_lt_of_le hsI.2 with rfl | hs_lt1
      · simp only [one_smul, add_sub_cancel] at hs_eq
        have ht₀_eq : t₀ = ((nextVertex e).val : ℝ) :=
          hs.injOn_boundaryParam ht₀I ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (nextVertex e).isLt⟩
            (hs_eq.symm.trans (poly.boundaryParam_natCast (nextVertex e)).symm)
        refine ⟨((nextVertex e).val : ℚ), List.mem_append_left _ (List.mem_map.mpr
          ⟨(nextVertex e).val, List.mem_range.mpr (nextVertex e).isLt, rfl⟩),
          by exact_mod_cast ht₀_eq.symm⟩
      -- Strictly interior to edge `e`: `t₀ = e.val + s ∈ (e.val, e.val + 1)`!
      have ht₀_eq : t₀ = (e.val : ℝ) + s := by
        have hbp_es : poly.boundaryParam ((e.val : ℝ) + s) = poly.boundaryParam t₀ := by
          rw [boundaryParam_eq_of_mem_Icc poly e ⟨by linarith, by linarith⟩,
            add_sub_cancel_left]
          exact hs_eq
        have hes_Ico : (e.val : ℝ) + s ∈ Ico (0 : ℝ) (verts.length : ℝ) := by
          refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) e.val], ?_⟩
          have : (e.val : ℝ) + 1 ≤ (verts.length : ℝ) := by exact_mod_cast e.isLt
          linarith
        exact hs.injOn_boundaryParam ht₀I hes_Ico hbp_es.symm
      have he_zmod : (ZMod.finEquiv verts.length).symm ((e.val : ℤ) : ZMod verts.length) = e := by
        have hv := ratIntMod_eq_zmod_val (e.val : ℤ) (n := verts.length)
        have hmod : ratIntMod (e.val : ℤ) verts.length = e.val := by
          simp only [ratIntMod_apply]
          have hlt : e.val < verts.length := e.isLt
          simp [Nat.mod_eq_of_lt hlt, hlt.le]
        exact Fin.ext (hv.symm.trans hmod)
      have hidx_e : ratIntMod (e.val : ℤ) verts.length = e.val := by
        simp only [ratIntMod_apply]
        simp [Nat.mod_eq_of_lt e.isLt, e.isLt.le]
      have hspec := ratRayEdgeParam_spec (verts := verts) gQ verts[r.val] (e.val : ℤ) t₀
        (by push_cast; exact ⟨by linarith, by linarith⟩)
        (by rwa [he_zmod]) hcol
      rw [hidx_e] at hspec
      obtain ⟨tQ, hsome, htQ_eq⟩ := hspec
      refine ⟨tQ, List.mem_append_right _ ?_, htQ_eq⟩
      rw [List.mem_flatMap]; refine ⟨gQ, hgQ_mem, ?_⟩
      rw [List.mem_flatMap]; refine ⟨verts[r.val], List.getElem_mem r.isLt, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨e.val, List.mem_range.mpr e.isLt,
        by dsimp only; rw [hsome]; exact List.mem_singleton_self _⟩
  · refine ⟨0, List.mem_append_left _ (List.mem_map.mpr
      ⟨0, List.mem_range.mpr (NeZero.pos verts.length), by simp⟩), by simp⟩

/-- Exact computable optimal contiguous boundary guard number `optGuardNumber poly`. -/
@[expose] def ratOptGuardNumber (verts : List RatPt) : ℕ :=
  ((ratStartingSet verts).map fun t => ratGreedyGuardCount verts t).foldl min (verts.length + 1)

private theorem foldl_min_nat (l : List ℕ) (init : ℕ) :
    let res := l.foldl min init
    (res = init ∨ res ∈ l) ∧ res ≤ init ∧ ∀ x ∈ l, res ≤ x := by
  induction l generalizing init with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h => by simp at h⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hmem, hle, hmin⟩ := ih (min init a)
    refine ⟨?_, le_trans hle (min_le_left _ _), fun x hx => ?_⟩
    · rcases hmem with heq | hr
      · rcases min_cases init a with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl (heq.trans hm)
        · exact Or.inr (by rw [heq, hm]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ hr)
    · rcases List.mem_cons.mp hx with rfl | hr
      · exact le_trans hle (min_le_right _ _)
      · exact hmin x hr

theorem ratOptGuardNumber_eq {verts : List RatPt} [NeZero verts.length]
    (hs : (ratPolyToPolygon verts).IsSimple ℝ) (hccw : IsCCW (ratPolyToPolygon verts)) :
    ratOptGuardNumber verts = optGuardNumber (ratPolyToPolygon verts) := by
  set poly := ratPolyToPolygon verts
  obtain ⟨t₀, ht₀I, hS, hopt_eq⟩ := exists_startingSetS_or_zero_optimal_greedy hs hccw
  obtain ⟨tQ, htQ_mem, htQ_eq⟩ := exists_mem_ratStartingSet_of_mem_startingSetS hs ht₀I hS
  unfold ratOptGuardNumber
  obtain ⟨hmem, _, hmin⟩ := foldl_min_nat
    ((ratStartingSet verts).map fun t => ratGreedyGuardCount verts t) (verts.length + 1)
  have hle : ((ratStartingSet verts).map fun t => ratGreedyGuardCount verts t).foldl min
      (verts.length + 1) ≤ optGuardNumber poly := by
    calc _ ≤ ratGreedyGuardCount verts tQ := hmin _ (List.mem_map_of_mem htQ_mem)
      _ = greedyGuardCount poly (tQ : ℝ) := ratGreedyGuardCount_eq hs hccw tQ
      _ = optGuardNumber poly := by rw [htQ_eq, hopt_eq]
  have hge : optGuardNumber poly ≤
      ((ratStartingSet verts).map fun t => ratGreedyGuardCount verts t).foldl min
        (verts.length + 1) := by
    rcases hmem with heq | hmem_map
    · rw [heq]
      calc optGuardNumber poly ≤ greedyGuardCount poly 0 := (greedy_thr hs 0).1
        _ ≤ verts.length + 1 := greedyGuardCount_le_n_add_one hs 0
    · rw [List.mem_map] at hmem_map
      obtain ⟨t, _, ht_eq⟩ := hmem_map
      rw [← ht_eq, ratGreedyGuardCount_eq hs hccw t]
      exact (greedy_thr hs (t : ℝ)).1
  exact le_antisymm hle hge

/-- Exact computable decision procedure for Contiguous Boundary Guarding:
returns `true` iff `verts` defines a simple CCW polygon with `optGuardNumber poly ≤ k`. -/
@[expose] def ratCBGDecide (inst : List RatPt × ℕ) : Bool :=
  ratIsSimpleCCW inst.1 && decide (ratOptGuardNumber inst.1 ≤ inst.2)

theorem ratCBGDecide_eq_true_iff (inst : List RatPt × ℕ) :
    ratCBGDecide inst = true ↔
      ∃ (h3 : 3 ≤ inst.1.length),
        have : NeZero inst.1.length := ⟨by omega⟩
        (ratPolyToPolygon inst.1).IsSimple ℝ ∧
        IsCCW (ratPolyToPolygon inst.1) ∧
        optGuardNumber (ratPolyToPolygon inst.1) ≤ inst.2 := by
  unfold ratCBGDecide
  rw [Bool.and_eq_true, ratIsSimpleCCW_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h3, hs, hccw⟩, hle⟩
    have : NeZero inst.1.length := ⟨by omega⟩
    exact ⟨h3, hs, hccw, by rwa [← ratOptGuardNumber_eq hs hccw]⟩
  · rintro ⟨h3, hs, hccw, hle⟩
    have : NeZero inst.1.length := ⟨by omega⟩
    exact ⟨⟨h3, hs, hccw⟩, by rwa [ratOptGuardNumber_eq hs hccw]⟩

/-! ### Equational characterization lemmas -/

theorem ratLineInter_apply (a b c d : RatPt) :
    ratLineInter a b c d =
      (let u := ratSub b a
      let v := ratSub d c
      let denom := ratCross u v
      if decide (denom = 0) then none
      else some (ratLerp a b (ratCross (ratSub c a) v / denom))) := (rfl)

theorem ratVertexLineInters_apply (verts : List RatPt) :
    ratVertexLineInters verts =
      (verts.flatMap fun v1 =>
        verts.flatMap fun v2 =>
          verts.flatMap fun v3 =>
            verts.flatMap fun v4 =>
              Option.elim (ratLineInter v1 v2 v3 v4) [] fun g => [g]) := (rfl)

theorem ratCandGuards_apply (verts : List RatPt) (t : ℚ) :
    ratCandGuards verts t =
      (let p := ratBoundaryParam verts t
      let lpInters := verts.flatMap fun r =>
        verts.flatMap fun v1 =>
          verts.flatMap fun v2 =>
            Option.elim (ratLineInter p r v1 v2) [] fun g => [g]
      p :: (verts ++ (ratVertexLineInters verts ++ lpInters))) := (rfl)

theorem ratRayEdgeParam_apply (g r : RatPt) (k : ℤ) (a b : RatPt) :
    ratRayEdgeParam g r k a b =
      (let d := ratSub r g
      let e := ratSub b a
      let denom := ratCross d e
      if decide (denom = 0) then none
      else
        let s := ratCross d (ratSub g a) / denom
        if decide (0 < s) && decide (s < 1) then some ((k : ℚ) + s) else none) := (rfl)

theorem ratFarthestCCWCandsForGuard_apply (verts : List RatPt) (t : ℚ) (g : RatPt) :
    ratFarthestCCWCandsForGuard verts t g =
      (let n := verts.length
      let base : ℤ := t.floor
      let ks := (List.range (n + 2)).map fun j : ℕ => base + (j : ℤ)
      let rayPts := verts.flatMap fun r =>
        ks.flatMap fun k =>
          let idx := ratIntMod k n
          let nxt := if decide (idx + 1 < n) then idx + 1 else 0
          Option.elim (ratRayEdgeParam g r k (verts.getD idx (0, 0)) (verts.getD nxt (0, 0)))
            [] fun q => [q]
      (t + (n : ℚ)) ::
        ((ks.map fun k : ℤ => (k : ℚ)) ++ rayPts).filter
          fun q => decide (t ≤ q) && decide (q ≤ t + (n : ℚ))) := (rfl)

theorem ratGuardMaxCCW_apply (verts : List RatPt) (t : ℚ) (g : RatPt) :
    ratGuardMaxCCW verts t g =
      (let valid := (ratFarthestCCWCandsForGuard verts t g).filter
        fun q => ratCoversArc verts g t q
      valid.foldl (fun acc q => if decide (acc < q) then q else acc) t) := (rfl)

theorem ratFarthestCCW_apply (verts : List RatPt) (t : ℚ) :
    ratFarthestCCW verts t =
      ((ratCandGuards verts t).map fun g => ratGuardMaxCCW verts t g).foldl
        (fun acc q => if decide (acc < q) then q else acc) t := (rfl)

theorem ratFarthestCWCandsForGuard_apply (verts : List RatPt) (t : ℚ) (g : RatPt) :
    ratFarthestCWCandsForGuard verts t g =
      (let n := verts.length
      let base : ℤ := t.floor
      let ks := (List.range (n + 2)).map fun j : ℕ => base - (j : ℤ)
      let rayPts := verts.flatMap fun r =>
        ks.flatMap fun k =>
          let idx := ratIntMod k n
          let nxt := if decide (idx + 1 < n) then idx + 1 else 0
          Option.elim (ratRayEdgeParam g r k (verts.getD idx (0, 0)) (verts.getD nxt (0, 0)))
            [] fun q => [q]
      (t - (n : ℚ)) ::
        ((ks.map fun k : ℤ => (k : ℚ)) ++ rayPts).filter
          fun q => decide (t - (n : ℚ) ≤ q) && decide (q ≤ t)) := (rfl)

theorem ratGuardMinCW_apply (verts : List RatPt) (t : ℚ) (g : RatPt) :
    ratGuardMinCW verts t g =
      (let valid := (ratFarthestCWCandsForGuard verts t g).filter
        fun q => ratCoversArc verts g q t
      valid.foldl (fun acc q => if decide (q < acc) then q else acc) t) := (rfl)

theorem ratFarthestCW_apply (verts : List RatPt) (t : ℚ) :
    ratFarthestCW verts t =
      ((ratCandGuards verts t).map fun g => ratGuardMinCW verts t g).foldl
        (fun acc q => if decide (q < acc) then q else acc) t := (rfl)

theorem ratGreedyStep_apply (verts : List RatPt) (target : ℚ) (state : ℚ × ℕ) :
    ratGreedyStep verts target state =
      (if decide (target ≤ state.1) then state
      else (ratFarthestCCW verts state.1, state.2 + 1)) := (rfl)

theorem ratGreedyGuardCount_apply (verts : List RatPt) (t : ℚ) :
    ratGreedyGuardCount verts t =
      (let p2 := ratFarthestCCW verts t
      let p1' := ratFarthestCW verts p2
      let target := p1' + (verts.length : ℚ)
      ((ratGreedyStep verts target)^[verts.length + 1] (p2, 1)).2) := (rfl)

theorem ratStartingSet_apply (verts : List RatPt) :
    ratStartingSet verts =
      (let n := verts.length
      let qCands := verts ++ ratVertexLineInters verts
      let vParams := (List.range n).map fun i : ℕ => (i : ℚ)
      let rayParams := qCands.flatMap fun g =>
        verts.flatMap fun r =>
          (List.range n).flatMap fun e =>
            let nxt := if decide (e + 1 < n) then e + 1 else 0
            Option.elim (ratRayEdgeParam g r (e : ℤ) (verts.getD e (0, 0))
              (verts.getD nxt (0, 0))) [] fun q => [q]
      vParams ++ rayParams) := (rfl)

theorem ratOptGuardNumber_apply (verts : List RatPt) :
    ratOptGuardNumber verts =
      ((ratStartingSet verts).map fun t => ratGreedyGuardCount verts t).foldl min
        (verts.length + 1) := (rfl)

theorem ratCBGDecide_apply (inst : List RatPt × ℕ) :
    ratCBGDecide inst =
      (ratIsSimpleCCW inst.1 && decide (ratOptGuardNumber inst.1 ≤ inst.2)) := (rfl)

end Papers.arxiv_2412_15053
