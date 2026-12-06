module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, Michael T. Goodrich,
   Abraham M. Illickan, "Drawing Planar Graphs and 1-Planar Graphs Using Cubic Bézier Curves
   with Bounded Curvature", arXiv:2410.12083, https://arxiv.org/abs/2410.12083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12083.OnePlanarGeom
public import Papers.arxiv_2410_12083.OnePlanarAugment

/-!
# Collared 1-Planar RAC Cubic Bézier Drawings: Core Invariant, Base Case, and Gluing

Defines `CollaredDrawing` together with monotonicity (`CollaredDrawing.mono`), the 3-vertex base
case (`collaredDrawing_of_card_three`), and collar gluing (`glue_collaredDrawing`).
-/

public section

open SimpleGraph Complex Set EuclideanGeometry
open scoped Real InnerProductSpace EuclideanSpace unitInterval

namespace Papers.arxiv_2410_12083

/-! ### 4. `CollaredDrawing` Invariant, Monotonicity, Base `|V| = 3`, and Gluing -/

section CollaredDrawingCore

universe u

/-- A 1-planar RAC regular cubic Bézier drawing of `K.realGraph` inside a target triangle
`Δ(A, B, C)` with distinguished outer edge `(u_out, v_out)` mapped to `(A, B)`, straight uncrossed
real edges (never crossed), and pairwise-disjoint empty open collar triangles along every uncrossed
real edge. -/
structure CollaredDrawing {V X : Type u} [Finite V] [Finite X]
    (K : OnePlanarMap V X) (u_out v_out : V) (A B C : EuclideanSpace ℝ (Fin 2)) where
  /-- Underlying cubic Bézier drawing of `K.realGraph`. -/
  D : CubicBezierDrawing K.realGraph
  /-- `D` is a 1-planar simple drawing. -/
  onePlanar : D.IsOnePlanar
  /-- Every interior crossing of `D` is a right-angle crossing. -/
  rac : D.IsRAC
  /-- Every edge curve of `D` is regular. -/
  regular : D.IsRegular
  /-- Outer edge endpoints map to `A` and `B`. -/
  pos_u_out : D.pos u_out = A
  /-- Outer edge target maps to `B`. -/
  pos_v_out : D.pos v_out = B
  /-- Every vertex lies in `closedTriangle A B C`. -/
  pos_mem : ∀ v : V, D.pos v ∈ closedTriangle A B C
  /-- Every vertex other than `u_out, v_out` lies off `segment ℝ A B`. -/
  pos_off_outer : ∀ v : V, v ≠ u_out → v ≠ v_out → D.pos v ∉ segment ℝ A B
  /-- Every edge curve stays inside `closedTriangle A B C` on `[0, 1]`. -/
  curve_mem : ∀ ⦃u v : V⦄ (h : K.realGraph.Adj u v),
    ∀ t ∈ Icc (0 : ℝ) 1, (D.edgeCurve h).eval t ∈ closedTriangle A B C
  /-- Every edge curve other than `s(u_out, v_out)` stays off `segment ℝ A B` on `(0, 1)`. -/
  curve_off_outer : ∀ ⦃u v : V⦄ (h : K.realGraph.Adj u v),
    s(u, v) ≠ s(u_out, v_out) →
    ∀ t ∈ Ioo (0 : ℝ) 1, (D.edgeCurve h).eval t ∉ segment ℝ A B
  /-- Every uncrossed real edge is drawn as the straight line segment `CubicBezier.line`. -/
  uncrossed_line : ∀ ⦃u v : V⦄ (h : K.G.Adj (Sum.inl u) (Sum.inl v)),
    D.edgeCurve ((K.realGraph_adj u v).mpr (Or.inl h)) =
      CubicBezier.line (D.pos u) (D.pos v)
  /-- Uncrossed real edges have no interior crossings with any other edge of `K.realGraph`. -/
  uncrossed_no_cross : ∀ ⦃u v a b : V⦄ (h : K.G.Adj (Sum.inl u) (Sum.inl v))
    (h' : K.realGraph.Adj a b), s(u, v) ≠ s(a, b) →
    ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
      (D.edgeCurve ((K.realGraph_adj u v).mpr (Or.inl h))).eval t₁ ≠ (D.edgeCurve h').eval t₂
  /-- Symmetric collar apex function for each uncrossed real edge `s(u, v)`. -/
  collarApex : Sym2 V → EuclideanSpace ℝ (Fin 2)
  /-- Each uncrossed real edge's collar triangle is non-degenerate. -/
  collar_nondeg : ∀ ⦃u v : V⦄, K.G.Adj (Sum.inl u) (Sum.inl v) →
    IsNonDegenerateTriangle (D.pos u) (D.pos v) (collarApex s(u, v))
  /-- Each collar open interior stays inside `closedTriangle A B C`. -/
  collar_sub : ∀ ⦃u v : V⦄, K.G.Adj (Sum.inl u) (Sum.inl v) →
    openTriangle (D.pos u) (D.pos v) (collarApex s(u, v)) ⊆ closedTriangle A B C
  /-- Each collar open interior is disjoint from `segment ℝ A B`. -/
  collar_off_outer : ∀ ⦃u v : V⦄, K.G.Adj (Sum.inl u) (Sum.inl v) →
    Disjoint (openTriangle (D.pos u) (D.pos v) (collarApex s(u, v))) (segment ℝ A B)
  /-- Each collar open interior contains no vertex of `D`. -/
  collar_disj_vert : ∀ ⦃u v : V⦄, K.G.Adj (Sum.inl u) (Sum.inl v) →
    ∀ w : V, D.pos w ∉ openTriangle (D.pos u) (D.pos v) (collarApex s(u, v))
  /-- Each collar open interior is disjoint from every edge curve on `[0, 1]`. -/
  collar_disj_curve : ∀ ⦃u v : V⦄, K.G.Adj (Sum.inl u) (Sum.inl v) →
    ∀ ⦃a b : V⦄ (h : K.realGraph.Adj a b), ∀ t ∈ Icc (0 : ℝ) 1,
      (D.edgeCurve h).eval t ∉ openTriangle (D.pos u) (D.pos v) (collarApex s(u, v))
  /-- Distinct uncrossed real edges have disjoint open collar triangles. -/
  collar_disj_collar : ∀ ⦃u v u' v' : V⦄,
    K.G.Adj (Sum.inl u) (Sum.inl v) → K.G.Adj (Sum.inl u') (Sum.inl v') →
    s(u, v) ≠ s(u', v') →
    Disjoint (openTriangle (D.pos u) (D.pos v) (collarApex s(u, v)))
      (openTriangle (D.pos u') (D.pos v') (collarApex s(u', v')))

/-- Restricting a `CollaredDrawing` from `K'` back to `K` when `K.realGraph ≤ K'.realGraph` and
every uncrossed real edge of `K` stays uncrossed in `K'`. -/
noncomputable def CollaredDrawing.mono {V X X' : Type u} [Finite V] [Finite X] [Finite X']
    {K : OnePlanarMap V X} {K' : OnePlanarMap V X'} {u_out v_out : V}
    {A B C : EuclideanSpace ℝ (Fin 2)}
    (hunc : ∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) → K'.G.Adj (Sum.inl u) (Sum.inl v))
    (hreal : K.realGraph ≤ K'.realGraph)
    (CD : CollaredDrawing K' u_out v_out A B C) :
    CollaredDrawing K u_out v_out A B C where
  D := CD.D.mono hreal
  onePlanar := CD.onePlanar.mono hreal
  rac := CD.rac.mono hreal
  regular := CD.regular.mono hreal
  pos_u_out := CD.pos_u_out
  pos_v_out := CD.pos_v_out
  pos_mem := CD.pos_mem
  pos_off_outer := CD.pos_off_outer
  curve_mem _ _ h := CD.curve_mem (hreal h)
  curve_off_outer _ _ h := CD.curve_off_outer (hreal h)
  uncrossed_line u v h := CD.uncrossed_line (hunc u v h)
  uncrossed_no_cross u v _ _ h h' := CD.uncrossed_no_cross (hunc u v h) (hreal h')
  collarApex := CD.collarApex
  collar_nondeg u v h := CD.collar_nondeg (hunc u v h)
  collar_sub u v h := CD.collar_sub (hunc u v h)
  collar_off_outer u v h := CD.collar_off_outer (hunc u v h)
  collar_disj_vert u v h := CD.collar_disj_vert (hunc u v h)
  collar_disj_curve u v h _ _ h' := CD.collar_disj_curve (hunc u v h) (hreal h')
  collar_disj_collar u v u' v' h h' := CD.collar_disj_collar (hunc u v h) (hunc u' v' h')

/-- **Base Case (`|V| = 3`, `IsEmpty X`)**: draws any 3-vertex `OnePlanarMap` with straight edges
on the target triangle `Δ(A, B, C)` and barycentric subtriangle collars. -/
theorem collaredDrawing_of_card_three {V X : Type u} [Finite V] [Finite X]
    (K : OnePlanarMap V X) (u_out v_out : V) (hout : K.G.Adj (Sum.inl u_out) (Sum.inl v_out))
    (hV3 : Nat.card V = 3)
    {A B C : EuclideanSpace ℝ (Fin 2)} (hpos : 0 < planarCross (B - A) (C - A)) :
    Nonempty (CollaredDrawing K u_out v_out A B C) := by
  classical
  let _ := Fintype.ofFinite V
  have hcardV : Fintype.card V = 3 := by rwa [← Nat.card_eq_fintype_card]
  have huv_ne : u_out ≠ v_out := fun h ↦ hout.ne (congrArg Sum.inl h)
  -- Pick the unique third vertex `w_out : V` distinct from `u_out` and `v_out`.
  have hex_w : ∃ w : V, w ≠ u_out ∧ w ≠ v_out := by
    have hlt : ({u_out, v_out} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_pair huv_ne, Finset.card_univ, hcardV]; omega
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w_out, hwu, hwv⟩ := hex_w
  have hall3 : ∀ v : V, v = u_out ∨ v = v_out ∨ v = w_out := by
    intro v
    have hcard_tri : ({u_out, v_out, w_out} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hwv.symm]
      simp [huv_ne, hwu.symm]
    have huniv : ({u_out, v_out, w_out} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (hcard_tri.trans hcardV.symm)
    have hv : v ∈ ({u_out, v_out, w_out} : Finset V) := by rw [huniv]; exact Finset.mem_univ v
    simpa [Finset.mem_insert, Finset.mem_singleton] using hv
  have hAB : A ≠ B := fun h ↦ by rw [h, sub_self, planarCross_zero_left] at hpos; linarith
  have hAC : A ≠ C := fun h ↦ by rw [h, sub_self, planarCross_zero_right] at hpos; linarith
  have hBC : B ≠ C := fun h ↦ by rw [h, planarCross_self] at hpos; linarith
  let pos : V → EuclideanSpace ℝ (Fin 2) := fun v ↦
    if v = u_out then A else if v = v_out then B else C
  have hpos_u : pos u_out = A := by simp [pos]
  have hpos_v : pos v_out = B := by simp [pos, huv_ne.symm]
  have hpos_w : pos w_out = C := by simp [pos, hwu, hwv]
  have hpos_inj : Function.Injective pos := by
    intro x y hEq
    rcases hall3 x with rfl | rfl | rfl <;> rcases hall3 y with rfl | rfl | rfl
    · rfl
    · rw [hpos_u, hpos_v] at hEq; exact (hAB hEq).elim
    · rw [hpos_u, hpos_w] at hEq; exact (hAC hEq).elim
    · rw [hpos_v, hpos_u] at hEq; exact (hAB hEq.symm).elim
    · rfl
    · rw [hpos_v, hpos_w] at hEq; exact (hBC hEq).elim
    · rw [hpos_w, hpos_u] at hEq; exact (hAC hEq.symm).elim
    · rw [hpos_w, hpos_v] at hEq; exact (hBC hEq.symm).elim
    · rfl
  let D : CubicBezierDrawing K.realGraph :=
    { pos := pos
      edgeCurve := fun u v _ ↦ CubicBezier.line (pos u) (pos v)
      p0_eq := fun _ _ _ ↦ rfl
      p3_eq := fun _ _ _ ↦ rfl
      symm_curve := fun u v _ ↦ by
        exact (CubicBezier.line_reverse _ _).symm }
  let M : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
  have hbar := triangle_barycentric_collars hpos
  -- Non-collinearity of `A, B, C` gives disjointness of triangle edges and vertices!
  have hC_off_AB : C ∉ segment ℝ A B := by
    rintro ⟨r, s, hr, hs, hrs, hEq⟩
    have hsub : C - A = s • (B - A) := by
      have : A = (r + s) • A := by rw [hrs, one_smul]
      rw [add_smul] at this
      calc C - A = r • A + s • B - (r • A + s • A) := by rw [← hEq, ← this]
        _ = _ := by module
    rw [hsub, planarCross_smul_right, planarCross_self, mul_zero] at hpos; linarith
  have hB_off_AC : B ∉ segment ℝ A C := by
    rintro ⟨r, s, hr, hs, hrs, hEq⟩
    have hsub : B - A = s • (C - A) := by
      have : A = (r + s) • A := by rw [hrs, one_smul]
      rw [add_smul] at this
      calc B - A = r • A + s • C - (r • A + s • A) := by rw [← hEq, ← this]
        _ = _ := by module
    rw [hsub, planarCross_smul_left, planarCross_self, mul_zero] at hpos; linarith
  have hA_off_BC : A ∉ segment ℝ B C := by
    rintro ⟨r, s, hr, hs, hrs, hEq⟩
    have hsub : A - B = s • (C - B) := by
      have : B = (r + s) • B := by rw [hrs, one_smul]
      rw [add_smul] at this
      calc A - B = r • B + s • C - (r • B + s • B) := by rw [← hEq, ← this]
        _ = _ := by module
    have h1 : planarCross (B - A) (C - A) = planarCross (C - B) (A - B) := by
      simp only [planarCross_def, PiLp.sub_apply]; ring
    rw [h1, hsub, planarCross_smul_right, planarCross_self, mul_zero] at hpos; linarith
  have hseg_disj : ∀ (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)),
      planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0 →
      ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        (CubicBezier.line p₁ p₂).eval t₁ ≠ (CubicBezier.line p₁ p₃).eval t₂ := by
    intro p₁ p₂ p₃ hcr t₁ ht₁ t₂ ht₂ hEq
    rw [CubicBezier.eval_line, CubicBezier.eval_line] at hEq
    have hsub : t₁ • (p₂ - p₁) = t₂ • (p₃ - p₁) := by
      calc t₁ • (p₂ - p₁) = ((1 - t₁) • p₁ + t₁ • p₂) - p₁ := by module
        _ = ((1 - t₂) • p₁ + t₂ • p₃) - p₁ := by rw [hEq]
        _ = t₂ • (p₃ - p₁) := by module
    have h0 : planarCross (t₁ • (p₂ - p₁)) (p₃ - p₁) = 0 := by
      rw [hsub, planarCross_smul_left, planarCross_self, mul_zero]
    rw [planarCross_smul_left] at h0
    exact (mul_eq_zero.mp h0).elim (fun h ↦ ht₁.1.ne' h) hcr
  have hpair_disj : ∀ ⦃u v u' v' : V⦄ (h : K.realGraph.Adj u v) (h' : K.realGraph.Adj u' v'),
      s(u, v) ≠ s(u', v') → ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        (D.edgeCurve h).eval t₁ ≠ (D.edgeCurve h').eval t₂ := by
    intro u v u' v' h h' hne t₁ ht₁ t₂ ht₂ hEq
    -- On 3 vertices, any two distinct edges share a unique common vertex!
    have hne1 : u ≠ v := h.ne
    have hne2 : u' ≠ v' := h'.ne
    -- Use `openSegment` uniqueness on the 3 edges of `Δ(A, B, C)`!
    have hline_pt : ∀ (x y : V) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
        (CubicBezier.line (pos x) (pos y)).eval t ∈ openSegment ℝ (pos x) (pos y) := fun x y t ht ↦
      ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, by ring, (CubicBezier.eval_line _ _ _).symm⟩
    have h1 := hline_pt u v t₁ ht₁
    have h2 := hline_pt u' v' t₂ ht₂
    rw [hEq] at h1
    -- Express both edges by their 3 possible unordered pairs on `{u_out, v_out, w_out}`!
    have hcr_all : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
        planarCross (pos y - pos x) (pos z - pos x) ≠ 0 := by
      intro x y z hxy hxz hyz
      rcases hall3 x with hx | hx | hx <;> rcases hall3 y with hy | hy | hy <;>
        rcases hall3 z with hz | hz | hz <;>
        simp only [hx, hy, hz, ne_eq, not_true_eq_false] at hxy hxz hyz ⊢
      all_goals
        rw [hpos_u, hpos_v, hpos_w]
        intro h0
        have hrel : planarCross (B - A) (C - A) = 0 := by
          simp only [planarCross_def, PiLp.sub_apply] at h0 ⊢; linarith
        linarith
    have hsh : ∃ w x y : V, s(u, v) = s(w, x) ∧ s(u', v') = s(w, y) ∧ w ≠ x ∧ w ≠ y ∧ x ≠ y := by
      by_cases h1u : u = u'
      · exact ⟨u, v, v', rfl, by rw [h1u], hne1, h1u ▸ hne2,
          fun hv ↦ hne (by rw [h1u, hv])⟩
      · by_cases h2u : u = v'
        · exact ⟨u, v, u', rfl, by rw [h2u, Sym2.eq_swap], hne1, h2u ▸ hne2.symm,
            fun hv ↦ hne (by rw [h2u, hv, Sym2.eq_swap])⟩
        · by_cases h1v : v = u'
          · exact ⟨v, u, v', Sym2.eq_swap, by rw [h1v], hne1.symm, h1v ▸ hne2,
              fun hu ↦ hne (by rw [h1v, hu, Sym2.eq_swap])⟩
          · by_cases h2v : v = v'
            · exact ⟨v, u, u', Sym2.eq_swap, by rw [h2v, Sym2.eq_swap], hne1.symm,
                h2v ▸ hne2.symm, fun hu ↦ hne (by rw [h2v, hu])⟩
            · exfalso
              have heq_uv : u = v := by
                rcases hall3 u with hu | hu | hu <;> rcases hall3 v with hv | hv | hv <;>
                  rcases hall3 u' with hu' | hu' | hu' <;> rcases hall3 v' with hv' | hv' | hv' <;>
                  simp only [hu, hv, hu', hv', ne_eq, not_true_eq_false] at h1u h2u h1v h2v hne2 ⊢
              exact hne1 heq_uv
    obtain ⟨w, x, y, h1s, h2s, hwx, hwy, hxy⟩ := hsh
    have hop_symm : ∀ a b : EuclideanSpace ℝ (Fin 2), openSegment ℝ a b = openSegment ℝ b a :=
      openSegment_symm ℝ
    have h1' : (CubicBezier.line (pos u') (pos v')).eval t₂ ∈ openSegment ℝ (pos w) (pos x) := by
      rcases Sym2.eq_iff.mp h1s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1
      · rwa [hop_symm]
    have h2' : (CubicBezier.line (pos u') (pos v')).eval t₂ ∈ openSegment ℝ (pos w) (pos y) := by
      rcases Sym2.eq_iff.mp h2s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2
      · rwa [hop_symm]
    rcases h1' with ⟨a1, b1, ha1, hb1, hab1, hEq1'⟩
    rcases h2' with ⟨a2, b2, ha2, hb2, hab2, hEq2'⟩
    exact hseg_disj (pos w) (pos x) (pos y) (hcr_all w x y hwx hwy hxy)
      b1 ⟨hb1, by linarith⟩ b2 ⟨hb2, by linarith⟩ (by
        rw [CubicBezier.eval_line, CubicBezier.eval_line, show 1 - b1 = a1 by linarith,
          show 1 - b2 = a2 by linarith, hEq1', hEq2'])
  have h1p : D.IsOnePlanar := isOnePlanar_of_at_most_one_crossing D hpos_inj
    (fun u v h ↦ CubicBezier.isSimple_line (hpos_inj.ne h.ne))
    (fun u v h z t ht hEq ↦ by
      have hmem : pos z ∈ openSegment ℝ (pos u) (pos v) :=
        ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, by ring, (CubicBezier.eval_line _ _ _).symm.trans hEq⟩
      have hzu : z ≠ u := fun h0 ↦ by
        subst h0; rw [CubicBezier.eval_line] at hEq
        have : t • (pos v - pos z) = 0 := by
          calc t • (pos v - pos z) = ((1 - t) • pos z + t • pos v) - pos z := by module
            _ = 0 := by rw [hEq, sub_self]
        exact hpos_inj.ne h.ne.symm (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left ht.1.ne'))
      have hzv : z ≠ v := fun h0 ↦ by
        subst h0; rw [CubicBezier.eval_line] at hEq
        have : (1 - t) • (pos u - pos z) = 0 := by
          calc (1 - t) • (pos u - pos z) = ((1 - t) • pos u + t • pos z) - pos z := by module
            _ = 0 := by rw [hEq, sub_self]
        exact hpos_inj.ne h.ne
          (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (sub_pos.mpr ht.2).ne'))
      have hseg := openSegment_subset_segment ℝ (pos u) (pos v) hmem
      have huv' : u ≠ v := h.ne
      rcases hall3 z with hz | hz | hz <;> rcases hall3 u with hu | hu | hu <;>
        rcases hall3 v with hv | hv | hv <;>
        simp only [hz, hu, hv, ne_eq, not_true_eq_false] at hzu hzv huv' hseg
      all_goals
        simp only [hpos_u, hpos_v, hpos_w] at hseg
        first
          | exact hA_off_BC hseg
          | (rw [segment_symm] at hseg; exact hA_off_BC hseg)
          | exact hB_off_AC hseg
          | (rw [segment_symm] at hseg; exact hB_off_AC hseg)
          | exact hC_off_AB hseg
          | (rw [segment_symm] at hseg; exact hC_off_AB hseg))
    (fun u v u' v' h h' hne _ t₁ ht₁ t₂ ht₂ ↦ hpair_disj h h' hne t₁ ht₁ t₂ ht₂)
    (fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ _ _ _ _ hEq _ ↦
      (hpair_disj h h' hne t₁ ht₁ t₂ ht₂ hEq).elim)
    (fun u v u₁ v₁ _ _ h h₁ _ hne _ ⟨t, ht, t₁, ht₁, hEq⟩ _ ↦
      (hpair_disj h h₁ hne t ht t₁ ht₁ hEq).elim)
  have hopen_off_bd : ∀ p ∈ openTriangle A B C,
      p ∉ segment ℝ A B ∧ p ∉ segment ℝ B C ∧ p ∉ segment ℝ C A := by
    rintro p ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r, s, _, _, hrs, hEq⟩
      have hsub : γ • (C - A) = (s - β) • (B - A) := by
        have h1 : A = (r + s) • A := by rw [hrs, one_smul]
        have h2 : A = (α + β + γ) • A := by rw [hsum, one_smul]
        rw [add_smul] at h1; rw [add_smul, add_smul] at h2
        calc γ • (C - A) = (α • A + β • B + γ • C) - (α • A + β • A + γ • A) - β • (B - A) := by
              module
          _ = (r • A + s • B) - (r • A + s • A) - β • (B - A) := by
              rw [← hEq, show α • A + β • A + γ • A = r • A + s • A from h2.symm.trans h1]
          _ = (s - β) • (B - A) := by module
      have h0 : planarCross (B - A) (γ • (C - A)) = 0 := by
        rw [hsub, planarCross_smul_right, planarCross_self, mul_zero]
      rw [planarCross_smul_right] at h0; nlinarith
    · rintro ⟨r, s, _, _, hrs, hEq⟩
      have hsub : α • (A - B) = (s - γ) • (C - B) := by
        have h1 : B = (r + s) • B := by rw [hrs, one_smul]
        have h2 : B = (α + β + γ) • B := by rw [hsum, one_smul]
        rw [add_smul] at h1; rw [add_smul, add_smul] at h2
        calc α • (A - B) = (α • A + β • B + γ • C) - (α • B + β • B + γ • B) - γ • (C - B) := by
              module
          _ = (r • B + s • C) - (r • B + s • B) - γ • (C - B) := by
              rw [← hEq, show α • B + β • B + γ • B = r • B + s • B from h2.symm.trans h1]
          _ = (s - γ) • (C - B) := by module
      have h0 : planarCross (C - B) (α • (A - B)) = 0 := by
        rw [hsub, planarCross_smul_right, planarCross_self, mul_zero]
      have hcyc : planarCross (C - B) (A - B) = planarCross (B - A) (C - A) := by
        simp only [planarCross_def, PiLp.sub_apply]; ring
      rw [planarCross_smul_right, hcyc] at h0; nlinarith
    · rintro ⟨r, s, _, _, hrs, hEq⟩
      have hsub : β • (B - C) = (s - α) • (A - C) := by
        have h1 : C = (r + s) • C := by rw [hrs, one_smul]
        have h2 : C = (α + β + γ) • C := by rw [hsum, one_smul]
        rw [add_smul] at h1; rw [add_smul, add_smul] at h2
        calc β • (B - C) = (α • A + β • B + γ • C) - (α • C + β • C + γ • C) - α • (A - C) := by
              module
          _ = (r • C + s • A) - (r • C + s • C) - α • (A - C) := by
              rw [← hEq, show α • C + β • C + γ • C = r • C + s • C from h2.symm.trans h1]
          _ = (s - α) • (A - C) := by module
      have h0 : planarCross (A - C) (β • (B - C)) = 0 := by
        rw [hsub, planarCross_smul_right, planarCross_self, mul_zero]
      have hcyc : planarCross (A - C) (B - C) = planarCross (B - A) (C - A) := by
        simp only [planarCross_def, PiLp.sub_apply]; ring
      rw [planarCross_smul_right, hcyc] at h0; nlinarith
  have hcol_sub_open : ∀ ⦃u v : V⦄, u ≠ v →
      openTriangle (pos u) (pos v) M ⊆ openTriangle A B C := by
    intro u v hne
    rcases hall3 u with hu | hu | hu <;> rcases hall3 v with hv | hv | hv <;>
      simp only [hu, hv, ne_eq, not_true_eq_false] at hne ⊢
    all_goals first
      | (rw [hpos_u, hpos_v]; exact hbar.2.1.1)
      | (rw [hpos_u, hpos_w, openTriangle_swap]; exact hbar.2.1.2.2)
      | (rw [hpos_v, hpos_u, openTriangle_swap]; exact hbar.2.1.1)
      | (rw [hpos_v, hpos_w]; exact hbar.2.1.2.1)
      | (rw [hpos_w, hpos_u]; exact hbar.2.1.2.2)
      | (rw [hpos_w, hpos_v, openTriangle_swap]; exact hbar.2.1.2.1)
  have hpos_mem : ∀ v : V, pos v ∈ closedTriangle A B C := fun v ↦ by
    rcases hall3 v with rfl | rfl | rfl
    · rw [hpos_u]; exact subset_convexHull ℝ _ (by simp)
    · rw [hpos_v]; exact subset_convexHull ℝ _ (by simp)
    · rw [hpos_w]; exact subset_convexHull ℝ _ (by simp)
  exact ⟨{
    D := D
    onePlanar := h1p
    rac := fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ hEq ↦
      (hpair_disj h h' hne t₁ ht₁ t₂ ht₂ hEq).elim
    regular := fun u v h ↦ CubicBezier.isRegular_line (hpos_inj.ne h.ne)
    pos_u_out := hpos_u
    pos_v_out := hpos_v
    pos_mem := hpos_mem
    pos_off_outer := fun v h1 h2 ↦ by
      change pos v ∉ segment ℝ A B
      rcases hall3 v with hv | hv | hv
      · exact (h1 hv).elim
      · exact (h2 hv).elim
      · rw [hv, hpos_w]; exact hC_off_AB
    curve_mem := fun u v _ t ht ↦ by
      rw [show D.edgeCurve _ = CubicBezier.line (pos u) (pos v) from rfl, CubicBezier.eval_line]
      exact (convex_convexHull ℝ _) (hpos_mem u) (hpos_mem v) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    curve_off_outer := fun u v h hne t ht hmem ↦ by
      have hline : (D.edgeCurve h).eval t = (CubicBezier.line (pos u) (pos v)).eval t := rfl
      rw [hline] at hmem
      have hnot_A : (CubicBezier.line (pos u) (pos v)).eval t ≠ A := fun hEq ↦ by
        rw [← hpos_u] at hEq
        have := (isGoodDrawing_iff.mp ((isKPlanarDrawing_iff.mp h1p).1.isGoodDrawing)).2.2.2.1
          h u_out
        apply this; rw [toPath_image_Ioo]
        exact ⟨_, ⟨t, ht, rfl⟩, congrArg planarToComplex hEq⟩
      have hnot_B : (CubicBezier.line (pos u) (pos v)).eval t ≠ B := fun hEq ↦ by
        rw [← hpos_v] at hEq
        have := (isGoodDrawing_iff.mp ((isKPlanarDrawing_iff.mp h1p).1.isGoodDrawing)).2.2.2.1
          h v_out
        apply this; rw [toPath_image_Ioo]
        exact ⟨_, ⟨t, ht, rfl⟩, congrArg planarToComplex hEq⟩
      rcases hmem with ⟨r, s, hr, hs, hrs, hEq⟩
      have hr_pos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ hnot_B (by
        have hs1 : s = 1 := by linarith
        rw [← hEq, ← h0, hs1, zero_smul, one_smul, zero_add])
      have hs_pos : 0 < s := lt_of_le_of_ne hs fun h0 ↦ hnot_A (by
        have hr1 : r = 1 := by linarith
        rw [← hEq, hr1, ← h0, zero_smul, one_smul, add_zero])
      have hs_lt : s < 1 := by linarith
      have hout_real : K.realGraph.Adj u_out v_out := (K.realGraph_adj _ _).mpr (Or.inl hout)
      exact hpair_disj h hout_real hne t ht s ⟨hs_pos, hs_lt⟩ (by
        change (CubicBezier.line (pos u) (pos v)).eval t =
          (CubicBezier.line (pos u_out) (pos v_out)).eval s
        rw [hpos_u, hpos_v, CubicBezier.eval_line A B s, show 1 - s = r by linarith, hEq])
    uncrossed_line := fun _ _ _ ↦ rfl
    uncrossed_no_cross := fun u v a b h h' hne t₁ ht₁ t₂ ht₂ ↦
      hpair_disj ((K.realGraph_adj _ _).mpr (Or.inl h)) h' hne t₁ ht₁ t₂ ht₂
    collarApex := fun _ ↦ M
    collar_nondeg := fun u v h ↦ by
      change IsNonDegenerateTriangle (pos u) (pos v) M
      have hne : u ≠ v := fun h0 ↦ h.ne (congrArg Sum.inl h0)
      rcases hall3 u with hu | hu | hu <;> rcases hall3 v with hv | hv | hv <;>
        simp only [hu, hv, ne_eq, not_true_eq_false] at hne ⊢
      · rw [hpos_u, hpos_v]; exact hbar.1.1.ne'
      · rw [hpos_u, hpos_w]
        intro h0
        have : planarCross (C - A) (M - A) = -planarCross (A - C) (M - C) := by
          simp only [planarCross_def, PiLp.sub_apply]; ring
        linarith [hbar.1.2.2]
      · rw [hpos_v, hpos_u]
        intro h0
        have : planarCross (A - B) (M - B) = -planarCross (B - A) (M - A) := by
          simp only [planarCross_def, PiLp.sub_apply]; ring
        linarith [hbar.1.1]
      · rw [hpos_v, hpos_w]; exact hbar.1.2.1.ne'
      · rw [hpos_w, hpos_u]; exact hbar.1.2.2.ne'
      · rw [hpos_w, hpos_v]
        intro h0
        have : planarCross (B - C) (M - C) = -planarCross (C - B) (M - B) := by
          simp only [planarCross_def, PiLp.sub_apply]; ring
        linarith [hbar.1.2.1]
    collar_sub := fun u v h ↦ (hcol_sub_open (fun h0 ↦ h.ne (congrArg Sum.inl h0))).trans
      (openTriangle_subset_closedTriangle A B C)
    collar_off_outer := fun u v h ↦ Set.disjoint_left.mpr fun p hp ↦
      (hopen_off_bd p (hcol_sub_open (fun h0 ↦ h.ne (congrArg Sum.inl h0)) hp)).1
    collar_disj_vert := fun u v h z hz ↦ by
      have ho := hopen_off_bd (pos z) (hcol_sub_open (fun h0 ↦ h.ne (congrArg Sum.inl h0)) hz)
      rcases hall3 z with hz' | hz' | hz'
      · rw [hz', hpos_u] at ho; exact ho.1 (left_mem_segment ℝ A B)
      · rw [hz', hpos_v] at ho; exact ho.1 (right_mem_segment ℝ A B)
      · rw [hz', hpos_w] at ho; exact ho.2.1 (right_mem_segment ℝ B C)
    collar_disj_curve := fun u v h a b h' t ht hmem ↦ by
      let p := (D.edgeCurve h').eval t
      have ho := hopen_off_bd p (hcol_sub_open (fun h0 ↦ h.ne (congrArg Sum.inl h0)) hmem)
      have hseg : p ∈ segment ℝ (pos a) (pos b) :=
        ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, (CubicBezier.eval_line _ _ _).symm⟩
      have hne' : a ≠ b := h'.ne
      rcases hall3 a with ha | ha | ha <;> rcases hall3 b with hb | hb | hb <;>
        simp only [ha, hb, ne_eq, not_true_eq_false] at hne' hseg
      all_goals
        simp only [hpos_u, hpos_v, hpos_w] at hseg
        first
          | exact ho.1 hseg
          | (rw [segment_symm] at hseg; exact ho.1 hseg)
          | exact ho.2.1 hseg
          | (rw [segment_symm] at hseg; exact ho.2.1 hseg)
          | exact ho.2.2 hseg
          | (rw [segment_symm] at hseg; exact ho.2.2 hseg)
    collar_disj_collar := fun u v u' v' h h' hne ↦ by
      have hclass : ∀ x y : V, x ≠ y →
          (s(x, y) = s(u_out, v_out) ∧ openTriangle (pos x) (pos y) M = openTriangle A B M) ∨
          (s(x, y) = s(v_out, w_out) ∧ openTriangle (pos x) (pos y) M = openTriangle B C M) ∨
          (s(x, y) = s(w_out, u_out) ∧ openTriangle (pos x) (pos y) M = openTriangle C A M) := by
        intro x y hxy
        rcases hall3 x with hx | hx | hx <;> rcases hall3 y with hy | hy | hy <;>
          simp only [hx, hy, ne_eq, not_true_eq_false] at hxy ⊢
        · exact Or.inl ⟨trivial, by rw [hpos_u, hpos_v]⟩
        · exact Or.inr (Or.inr ⟨Sym2.eq_swap, by rw [hpos_u, hpos_w, openTriangle_swap]⟩)
        · exact Or.inl ⟨Sym2.eq_swap, by rw [hpos_v, hpos_u, openTriangle_swap]⟩
        · exact Or.inr (Or.inl ⟨trivial, by rw [hpos_v, hpos_w]⟩)
        · exact Or.inr (Or.inr ⟨trivial, by rw [hpos_w, hpos_u]⟩)
        · exact Or.inr (Or.inl ⟨Sym2.eq_swap, by rw [hpos_w, hpos_v, openTriangle_swap]⟩)
      have h1 := hclass u v (fun h0 ↦ h.ne (congrArg Sum.inl h0))
      have h2 := hclass u' v' (fun h0 ↦ h'.ne (congrArg Sum.inl h0))
      rcases h1 with ⟨he1, ht1⟩ | ⟨he1, ht1⟩ | ⟨he1, ht1⟩ <;>
        rcases h2 with ⟨he2, ht2⟩ | ⟨he2, ht2⟩ | ⟨he2, ht2⟩
      · exact (hne (he1.trans he2.symm)).elim
      · rw [ht1, ht2]; exact hbar.2.2.1
      · rw [ht1, ht2]; exact hbar.2.2.2.2.symm
      · rw [ht1, ht2]; exact hbar.2.2.1.symm
      · exact (hne (he1.trans he2.symm)).elim
      · rw [ht1, ht2]; exact hbar.2.2.2.1
      · rw [ht1, ht2]; exact hbar.2.2.2.2
      · rw [ht1, ht2]; exact hbar.2.2.2.1.symm
      · exact (hne (he1.trans he2.symm)).elim }⟩

/-- **Collar Gluing Lemma**: given a chord-split decomposition of `K` into `K₁` (containing
`(u_out, v_out)` and uncrossed `(a, b)`) and `K₂` (containing uncrossed `(a, b)`), a
`CollaredDrawing` `CD₁` of `K₁` inside `Δ(A, B, C)`, and a `CollaredDrawing` `CD₂` of `K₂` inside
the shrunk collar triangle `Δ(P_a, P_b, Q')` (oriented CCW, swapping `a ↔ b` if needed), glues
`CD₁` and `CD₂` into a `CollaredDrawing` of `K` inside `Δ(A, B, C)`. -/
theorem glue_collaredDrawing {V X V₁ X₁ V₂ X₂ : Type u}
    [Finite V] [Finite X] [Finite V₁] [Finite X₁] [Finite V₂] [Finite X₂]
    {K : OnePlanarMap V X} {K₁ : OnePlanarMap V₁ X₁} {K₂ : OnePlanarMap V₂ X₂}
    {ι₁ : V₁ → V} {ι₂ : V₂ → V} {u_out v_out a b : V}
    {u₁ v₁ a₁ b₁ : V₁} {a₂ b₂ : V₂}
    {A B C : EuclideanSpace ℝ (Fin 2)}
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂)
    (hunion : Set.range ι₁ ∪ Set.range ι₂ = Set.univ)
    (hinter : Set.range ι₁ ∩ Set.range ι₂ = {a, b})
    (hu1 : ι₁ u₁ = u_out) (hv1 : ι₁ v₁ = v_out)
    (ha1 : ι₁ a₁ = a) (hb1 : ι₁ b₁ = b) (hab1 : K₁.G.Adj (Sum.inl a₁) (Sum.inl b₁))
    (ha2 : ι₂ a₂ = a) (hb2 : ι₂ b₂ = b) (hab2 : K₂.G.Adj (Sum.inl a₂) (Sum.inl b₂))
    (hcov_unc : ∀ u v : V, K.G.Adj (Sum.inl u) (Sum.inl v) →
      (∃ u' v' : V₁, ι₁ u' = u ∧ ι₁ v' = v ∧ K₁.G.Adj (Sum.inl u') (Sum.inl v')) ∨
      (∃ u' v' : V₂, ι₂ u' = u ∧ ι₂ v' = v ∧ K₂.G.Adj (Sum.inl u') (Sum.inl v')))
    (hcov_real : ∀ u v : V, K.realGraph.Adj u v →
      (∃ u' v' : V₁, ι₁ u' = u ∧ ι₁ v' = v ∧ K₁.realGraph.Adj u' v') ∨
      (∃ u' v' : V₂, ι₂ u' = u ∧ ι₂ v' = v ∧ K₂.realGraph.Adj u' v'))
    (CD₁ : CollaredDrawing K₁ u₁ v₁ A B C)
    (Q' : EuclideanSpace ℝ (Fin 2))
    (hQ'_sub : closedTriangle (CD₁.D.pos a₁) (CD₁.D.pos b₁) Q' ⊆
      closedTriangle (CD₁.D.pos a₁) (CD₁.D.pos b₁) (CD₁.collarApex s(a₁, b₁)))
    (hQ'_open : ∀ p ∈ closedTriangle (CD₁.D.pos a₁) (CD₁.D.pos b₁) Q',
      p ∉ segment ℝ (CD₁.D.pos a₁) (CD₁.D.pos b₁) →
      p ∈ openTriangle (CD₁.D.pos a₁) (CD₁.D.pos b₁) (CD₁.collarApex s(a₁, b₁)))
    (hCD₂ : Nonempty (CollaredDrawing K₂ a₂ b₂ (CD₁.D.pos a₁) (CD₁.D.pos b₁) Q') ∨
      Nonempty (CollaredDrawing K₂ b₂ a₂ (CD₁.D.pos b₁) (CD₁.D.pos a₁) Q')) :
    Nonempty (CollaredDrawing K u_out v_out A B C) := by
  classical
  -- Unify the two orientations of `CD₂` into uniform geometric properties of `D₂`!
  let P_a := CD₁.D.pos a₁
  let P_b := CD₁.D.pos b₁
  let T_col := openTriangle P_a P_b (CD₁.collarApex s(a₁, b₁))
  let T_shrunk := closedTriangle P_a P_b Q'
  have hT_sub_ABC : T_shrunk ⊆ closedTriangle A B C := by
    intro p hp
    by_cases hseg : p ∈ segment ℝ P_a P_b
    · exact (convex_convexHull ℝ _).segment_subset (CD₁.pos_mem a₁) (CD₁.pos_mem b₁) hseg
    · exact CD₁.collar_sub hab1 (hQ'_open p hp hseg)
  have hex_D2 : ∃ (D₂ : CubicBezierDrawing K₂.realGraph)
      (apex₂ : Sym2 V₂ → EuclideanSpace ℝ (Fin 2)),
      D₂.IsOnePlanar ∧ D₂.IsRAC ∧ D₂.IsRegular ∧
      D₂.pos a₂ = P_a ∧ D₂.pos b₂ = P_b ∧
      (∀ v : V₂, D₂.pos v ∈ T_shrunk) ∧
      (∀ v : V₂, v ≠ a₂ → v ≠ b₂ → D₂.pos v ∈ T_col) ∧
      (∀ ⦃u v : V₂⦄ (h : K₂.realGraph.Adj u v),
        ∀ t ∈ Icc (0 : ℝ) 1, (D₂.edgeCurve h).eval t ∈ T_shrunk) ∧
      (∀ ⦃u v : V₂⦄ (h : K₂.realGraph.Adj u v), s(u, v) ≠ s(a₂, b₂) →
        ∀ t ∈ Ioo (0 : ℝ) 1, (D₂.edgeCurve h).eval t ∈ T_col) ∧
      (∀ ⦃u v : V₂⦄ (h : K₂.G.Adj (Sum.inl u) (Sum.inl v)),
        D₂.edgeCurve ((K₂.realGraph_adj u v).mpr (Or.inl h)) =
          CubicBezier.line (D₂.pos u) (D₂.pos v)) ∧
      (∀ ⦃u v c d : V₂⦄ (h : K₂.G.Adj (Sum.inl u) (Sum.inl v)) (h' : K₂.realGraph.Adj c d),
        s(u, v) ≠ s(c, d) → ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
          (D₂.edgeCurve ((K₂.realGraph_adj u v).mpr (Or.inl h))).eval t₁ ≠
            (D₂.edgeCurve h').eval t₂) ∧
      (∀ ⦃u v : V₂⦄, K₂.G.Adj (Sum.inl u) (Sum.inl v) →
        IsNonDegenerateTriangle (D₂.pos u) (D₂.pos v) (apex₂ s(u, v))) ∧
      (∀ ⦃u v : V₂⦄, K₂.G.Adj (Sum.inl u) (Sum.inl v) →
        openTriangle (D₂.pos u) (D₂.pos v) (apex₂ s(u, v)) ⊆ T_col) ∧
      (∀ ⦃u v : V₂⦄, K₂.G.Adj (Sum.inl u) (Sum.inl v) →
        ∀ w : V₂, D₂.pos w ∉ openTriangle (D₂.pos u) (D₂.pos v) (apex₂ s(u, v))) ∧
      (∀ ⦃u v : V₂⦄, K₂.G.Adj (Sum.inl u) (Sum.inl v) →
        ∀ ⦃c d : V₂⦄ (h : K₂.realGraph.Adj c d), ∀ t ∈ Icc (0 : ℝ) 1,
          (D₂.edgeCurve h).eval t ∉ openTriangle (D₂.pos u) (D₂.pos v) (apex₂ s(u, v))) ∧
      (∀ ⦃u v u' v' : V₂⦄, K₂.G.Adj (Sum.inl u) (Sum.inl v) → K₂.G.Adj (Sum.inl u') (Sum.inl v') →
        s(u, v) ≠ s(u', v') →
        Disjoint (openTriangle (D₂.pos u) (D₂.pos v) (apex₂ s(u, v)))
          (openTriangle (D₂.pos u') (D₂.pos v') (apex₂ s(u', v')))) := by
    rcases hCD₂ with hCD₂' | hCD₂'
    · obtain ⟨CD₂⟩ := hCD₂'
      exact ⟨CD₂.D, CD₂.collarApex, CD₂.onePlanar, CD₂.rac, CD₂.regular,
        CD₂.pos_u_out, CD₂.pos_v_out, CD₂.pos_mem,
        fun v h1 h2 ↦ hQ'_open _ (CD₂.pos_mem v) (CD₂.pos_off_outer v h1 h2),
        CD₂.curve_mem,
        fun u v h hne t ht ↦ hQ'_open _ (CD₂.curve_mem h t ⟨ht.1.le, ht.2.le⟩)
          (CD₂.curve_off_outer h hne t ht),
        CD₂.uncrossed_line, CD₂.uncrossed_no_cross, CD₂.collar_nondeg,
        fun u v h p hp ↦ hQ'_open p (CD₂.collar_sub h hp)
          (Set.disjoint_left.mp (CD₂.collar_off_outer h) hp),
        CD₂.collar_disj_vert, CD₂.collar_disj_curve, CD₂.collar_disj_collar⟩
    · obtain ⟨CD₂⟩ := hCD₂'
      have hswap : closedTriangle P_b P_a Q' = closedTriangle P_a P_b Q' :=
        closedTriangle_swap P_b P_a Q'
      refine ⟨CD₂.D, CD₂.collarApex, CD₂.onePlanar, CD₂.rac, CD₂.regular,
        CD₂.pos_v_out, CD₂.pos_u_out,
        fun v ↦ by
          change CD₂.D.pos v ∈ closedTriangle P_a P_b Q'; rw [← hswap]; exact CD₂.pos_mem v,
        fun v h1 h2 ↦ hQ'_open _ (by
          change CD₂.D.pos v ∈ closedTriangle P_a P_b Q'
          rw [← hswap]; exact CD₂.pos_mem v)
          (by rw [segment_symm]; exact CD₂.pos_off_outer v h2 h1),
        fun u v h t ht ↦ by
          change (CD₂.D.edgeCurve h).eval t ∈ closedTriangle P_a P_b Q'
          rw [← hswap]; exact CD₂.curve_mem h t ht,
        fun u v h hne t ht ↦ hQ'_open _ (by
          change (CD₂.D.edgeCurve h).eval t ∈ closedTriangle P_a P_b Q'
          rw [← hswap]; exact CD₂.curve_mem h t ⟨ht.1.le, ht.2.le⟩)
          (by rw [segment_symm]
              exact CD₂.curve_off_outer h (fun h0 ↦ hne (h0.trans Sym2.eq_swap)) t ht),
        CD₂.uncrossed_line, CD₂.uncrossed_no_cross, CD₂.collar_nondeg,
        fun u v h p hp ↦ hQ'_open p (by
          change p ∈ closedTriangle P_a P_b Q'
          rw [← hswap]; exact CD₂.collar_sub h hp)
          (by rw [segment_symm]; exact Set.disjoint_left.mp (CD₂.collar_off_outer h) hp),
        CD₂.collar_disj_vert, CD₂.collar_disj_curve, CD₂.collar_disj_collar⟩
  obtain ⟨D₂, apex₂, h1p2, hrac2, hreg2, hpos_a2, hpos_b2, hpos2_mem, hpos2_col,
    hcur2_mem, hcur2_col, hunc2_line, hunc2_nocross, hcol2_nd, hcol2_sub,
    hcol2_vert, hcol2_cur, hcol2_disj⟩ := hex_D2
  -- Define merged vertex positions `pos : V → ℝ²` agreeing on `{a, b}`!
  have hmem12 : ∀ v : V, v ∈ Set.range ι₁ ∨ v ∈ Set.range ι₂ := fun v ↦ by
    have : v ∈ Set.range ι₁ ∪ Set.range ι₂ := by rw [hunion]; trivial
    exact this
  let pos : V → EuclideanSpace ℝ (Fin 2) := fun v ↦
    if h1 : v ∈ Set.range ι₁ then CD₁.D.pos h1.choose
    else D₂.pos ((hmem12 v).resolve_left h1).choose
  have hpos_ι1 : ∀ w : V₁, pos (ι₁ w) = CD₁.D.pos w := fun w ↦ by
    have hm : ι₁ w ∈ Set.range ι₁ := ⟨w, rfl⟩
    dsimp only [pos]; simp only [hm, ↓reduceDIte]
    rw [hι₁ hm.choose_spec]
  have hpos_ι2 : ∀ w : V₂, pos (ι₂ w) = D₂.pos w := fun w ↦ by
    by_cases hm : ι₂ w ∈ Set.range ι₁
    · have hinter_w : ι₂ w ∈ ({a, b} : Set V) := hinter ▸ ⟨hm, ⟨w, rfl⟩⟩
      rcases hinter_w with hEq | hEq
      · have hw : w = a₂ := hι₂ (hEq.trans ha2.symm)
        subst hw; rw [ha2, ← ha1, hpos_ι1, hpos_a2]
      · have hw : w = b₂ := hι₂ (hEq.trans hb2.symm)
        subst hw; rw [hb2, ← hb1, hpos_ι1, hpos_b2]
    · dsimp only [pos]; simp only [hm, ↓reduceDIte]
      rw [hι₂ ((hmem12 (ι₂ w)).resolve_left hm).choose_spec]
  have hgood1 := (isKPlanarDrawing_iff.mp CD₁.onePlanar).1.isGoodDrawing
  have hgood2 := (isKPlanarDrawing_iff.mp h1p2).1.isGoodDrawing
  have hpos1_inj : Function.Injective CD₁.D.pos := fun x y h ↦
    hgood1.injective_vertex (congrArg planarToComplex h)
  have hpos2_inj : Function.Injective D₂.pos := fun x y h ↦
    hgood2.injective_vertex (congrArg planarToComplex h)
  have hpos_inj : Function.Injective pos := by
    intro x y hEq
    rcases hmem12 x with ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩ <;> rcases hmem12 y with ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩
    · rw [hpos_ι1, hpos_ι1] at hEq; rw [hpos1_inj hEq]
    · by_cases hy : y₂ = a₂ ∨ y₂ = b₂
      · rcases hy with rfl | rfl
        · rw [ha2, ← ha1] at hEq ⊢; rw [hpos_ι1, hpos_ι1] at hEq; rw [hpos1_inj hEq]
        · rw [hb2, ← hb1] at hEq ⊢; rw [hpos_ι1, hpos_ι1] at hEq; rw [hpos1_inj hEq]
      · push Not at hy
        rw [hpos_ι1, hpos_ι2] at hEq
        exact (CD₁.collar_disj_vert hab1 x₁ (hEq ▸ hpos2_col y₂ hy.1 hy.2)).elim
    · by_cases hx : x₂ = a₂ ∨ x₂ = b₂
      · rcases hx with rfl | rfl
        · rw [ha2, ← ha1] at hEq ⊢; rw [hpos_ι1, hpos_ι1] at hEq; rw [hpos1_inj hEq]
        · rw [hb2, ← hb1] at hEq ⊢; rw [hpos_ι1, hpos_ι1] at hEq; rw [hpos1_inj hEq]
      · push Not at hx
        rw [hpos_ι2, hpos_ι1] at hEq
        exact (CD₁.collar_disj_vert hab1 y₁ (hEq.symm ▸ hpos2_col x₂ hx.1 hx.2)).elim
    · rw [hpos_ι2, hpos_ι2] at hEq; rw [hpos2_inj hEq]
  -- Define merged edge curves: take from `CD₁` if edge lifts to `K₁.realGraph`, else from `D₂`!
  -- If an edge lifts to BOTH `K₁` and `K₂`, its endpoints lie in `{a, b}`, so it is `s(a, b)`,
  -- which is drawn as `CubicBezier.line P_a P_b` in BOTH `CD₁` and `D₂`!
  have hlift1_symm : ∀ {u v : V},
      (∃ u' v' : V₁, ι₁ u' = u ∧ ι₁ v' = v ∧ K₁.realGraph.Adj u' v') ↔
      (∃ u' v' : V₁, ι₁ u' = v ∧ ι₁ v' = u ∧ K₁.realGraph.Adj u' v') := by
    intro u v; constructor
    · rintro ⟨u', v', h1, h2, hadj⟩; exact ⟨v', u', h2, h1, hadj.symm⟩
    · rintro ⟨u', v', h1, h2, hadj⟩; exact ⟨v', u', h2, h1, hadj.symm⟩
  let edgeCurve : ∀ ⦃u v : V⦄, K.realGraph.Adj u v → CubicBezier := fun u v h ↦
    if h1 : ∃ u' v' : V₁, ι₁ u' = u ∧ ι₁ v' = v ∧ K₁.realGraph.Adj u' v' then
      CD₁.D.edgeCurve h1.choose_spec.choose_spec.2.2
    else
      D₂.edgeCurve ((hcov_real u v h).resolve_left h1).choose_spec.choose_spec.2.2
  have hcur_eq1 : ∀ {u v : V} (h : K.realGraph.Adj u v) (u' v' : V₁),
      ι₁ u' = u → ι₁ v' = v → (h1 : K₁.realGraph.Adj u' v') →
      edgeCurve h = CD₁.D.edgeCurve h1 := by
    intro u v h u' v' hu hv h1
    have hex : ∃ x y : V₁, ι₁ x = u ∧ ι₁ y = v ∧ K₁.realGraph.Adj x y := ⟨u', v', hu, hv, h1⟩
    dsimp only [edgeCurve]; simp only [hex, ↓reduceDIte]
    have hx : hex.choose = u' := hι₁ (hex.choose_spec.choose_spec.1.trans hu.symm)
    have hy : hex.choose_spec.choose = v' := hι₁ (hex.choose_spec.choose_spec.2.1.trans hv.symm)
    cases hx; cases hy; rfl
  have hcur_eq2 : ∀ {u v : V} (h : K.realGraph.Adj u v) (u' v' : V₂),
      ι₂ u' = u → ι₂ v' = v → (h2 : K₂.realGraph.Adj u' v') →
      edgeCurve h = D₂.edgeCurve h2 := by
    intro u v h u' v' hu hv h2
    by_cases hex : ∃ x y : V₁, ι₁ x = u ∧ ι₁ y = v ∧ K₁.realGraph.Adj x y
    · obtain ⟨x, y, hx, hy, hxy⟩ := hex
      have hxu : u ∈ ({a, b} : Set V) := hinter ▸ ⟨⟨x, hx⟩, ⟨u', hu⟩⟩
      have hyv : v ∈ ({a, b} : Set V) := hinter ▸ ⟨⟨y, hy⟩, ⟨v', hv⟩⟩
      have huv_ne : u ≠ v := h.ne
      rw [hcur_eq1 h x y hx hy hxy]
      rcases hxu with rfl | rfl <;> rcases hyv with rfl | rfl
      · exact (huv_ne rfl).elim
      · have hx1 : x = a₁ := hι₁ (hx.trans ha1.symm)
        have hy1 : y = b₁ := hι₁ (hy.trans hb1.symm)
        have hu2 : u' = a₂ := hι₂ (hu.trans ha2.symm)
        have hv2 : v' = b₂ := hι₂ (hv.trans hb2.symm)
        subst hx1; subst hy1; subst hu2; subst hv2
        rw [CD₁.uncrossed_line hab1, hunc2_line hab2, hpos_a2, hpos_b2]
      · have hx1 : x = b₁ := hι₁ (hx.trans hb1.symm)
        have hy1 : y = a₁ := hι₁ (hy.trans ha1.symm)
        have hu2 : u' = b₂ := hι₂ (hu.trans hb2.symm)
        have hv2 : v' = a₂ := hι₂ (hv.trans ha2.symm)
        subst hx1; subst hy1; subst hu2; subst hv2
        rw [CD₁.uncrossed_line hab1.symm, hunc2_line hab2.symm, hpos_a2, hpos_b2]
      · exact (huv_ne rfl).elim
    · dsimp only [edgeCurve]; simp only [hex, ↓reduceDIte]
      have hx : ((hcov_real u v h).resolve_left hex).choose = u' :=
        hι₂ (((hcov_real u v h).resolve_left hex).choose_spec.choose_spec.1.trans hu.symm)
      have hy : ((hcov_real u v h).resolve_left hex).choose_spec.choose = v' :=
        hι₂ (((hcov_real u v h).resolve_left hex).choose_spec.choose_spec.2.1.trans hv.symm)
      cases hx; cases hy; rfl
  let D : CubicBezierDrawing K.realGraph :=
    { pos := pos
      edgeCurve := edgeCurve
      p0_eq := fun u v h ↦ by
        rcases hcov_real u v h with ⟨u', v', hu, hv, h1⟩ | ⟨u', v', hu, hv, h2⟩
        · rw [hcur_eq1 h u' v' hu hv h1, CD₁.D.p0_eq, ← hu, hpos_ι1]
        · rw [hcur_eq2 h u' v' hu hv h2, D₂.p0_eq, ← hu, hpos_ι2]
      p3_eq := fun u v h ↦ by
        rcases hcov_real u v h with ⟨u', v', hu, hv, h1⟩ | ⟨u', v', hu, hv, h2⟩
        · rw [hcur_eq1 h u' v' hu hv h1, CD₁.D.p3_eq, ← hv, hpos_ι1]
        · rw [hcur_eq2 h u' v' hu hv h2, D₂.p3_eq, ← hv, hpos_ι2]
      symm_curve := fun u v h ↦ by
        rcases hcov_real u v h with ⟨u', v', hu, hv, h1⟩ | ⟨u', v', hu, hv, h2⟩
        · rw [hcur_eq1 h u' v' hu hv h1, hcur_eq1 h.symm v' u' hv hu h1.symm, CD₁.D.symm_curve]
        · rw [hcur_eq2 h u' v' hu hv h2, hcur_eq2 h.symm v' u' hv hu h2.symm, D₂.symm_curve] }
  -- Helper: any crossing between two edges `e₁, e₂` of `K.realGraph` lies EITHER strictly inside
  -- `K₁` OR strictly inside `K₂` (never one in `K₁` and one in `K₂ \ {s(a, b)}`)!
  have hno_cross_12 : ∀ ⦃u₁' v₁' : V₁⦄ ⦃u₂' v₂' : V₂⦄
      (h1 : K₁.realGraph.Adj u₁' v₁') (h2 : K₂.realGraph.Adj u₂' v₂'),
      s(ι₁ u₁', ι₁ v₁') ≠ s(ι₂ u₂', ι₂ v₂') →
      ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        (CD₁.D.edgeCurve h1).eval t₁ ≠ (D₂.edgeCurve h2).eval t₂ := by
    intro u₁' v₁' u₂' v₂' h1 h2 hne t₁ ht₁ t₂ ht₂ hEq
    by_cases hs2 : s(u₂', v₂') = s(a₂, b₂)
    · -- `e₂ = s(a, b)` is drawn by `CD₁` as `hab1`, contradicting `CD₁.uncrossed_no_cross`!
      have hne1 : s(a₁, b₁) ≠ s(u₁', v₁') := fun hEq1 ↦ hne (by
        have hEq2 : s(ι₂ u₂', ι₂ v₂') = s(a, b) := by
          rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [ha2, hb2]
          · rw [ha2, hb2, Sym2.eq_swap]
        have hEq1' : s(ι₁ u₁', ι₁ v₁') = s(a, b) := by
          rcases Sym2.eq_iff.mp hEq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [ha1, hb1]
          · rw [ha1, hb1, Sym2.eq_swap]
        exact hEq1'.trans hEq2.symm)
      rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hunc2_line hab2, hpos_a2, hpos_b2, ← CD₁.uncrossed_line hab1] at hEq
        exact CD₁.uncrossed_no_cross hab1 h1 hne1 t₂ ht₂ t₁ ht₁ hEq.symm
      · rw [hunc2_line hab2.symm, hpos_a2, hpos_b2, ← CD₁.uncrossed_line hab1.symm] at hEq
        exact CD₁.uncrossed_no_cross hab1.symm h1 (by rwa [Sym2.eq_swap]) t₂ ht₂ t₁ ht₁ hEq.symm
    · exact CD₁.collar_disj_curve hab1 h1 t₁ ⟨ht₁.1.le, ht₁.2.le⟩ (hEq ▸ hcur2_col h2 hs2 t₂ ht₂)
  -- Helper: extract `IsOnePlanar` properties from `CD₁.onePlanar` and `h1p2`!
  have h1p_uniq : ∀ {W : Type u} [Finite W] {G_W : SimpleGraph W} {DW : CubicBezierDrawing G_W},
      DW.IsOnePlanar →
      (∀ ⦃u v : W⦄ (h : G_W.Adj u v), (DW.edgeCurve h).IsSimple) ∧
      (∀ ⦃u v : W⦄ (h : G_W.Adj u v) (w : W) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
        (DW.edgeCurve h).eval t ≠ DW.pos w) ∧
      (∀ ⦃u v u' v' : W⦄ (h : G_W.Adj u v) (h' : G_W.Adj u' v'),
        s(u, v) ≠ s(u', v') → (∃ w, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
        ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
          (DW.edgeCurve h).eval t₁ ≠ (DW.edgeCurve h').eval t₂) ∧
      (∀ ⦃u v u' v' : W⦄ (h : G_W.Adj u v) (h' : G_W.Adj u' v'),
        s(u, v) ≠ s(u', v') →
        ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1,
        ∀ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s₂ ∈ Ioo (0 : ℝ) 1,
          (DW.edgeCurve h).eval t₁ = (DW.edgeCurve h').eval t₂ →
          (DW.edgeCurve h).eval s₁ = (DW.edgeCurve h').eval s₂ →
          (DW.edgeCurve h).eval t₁ = (DW.edgeCurve h).eval s₁) ∧
      (∀ ⦃u v u₁ v₁ u₂ v₂ : W⦄ (h : G_W.Adj u v) (h₁ : G_W.Adj u₁ v₁) (h₂ : G_W.Adj u₂ v₂),
        s(u, v) ≠ s(u₁, v₁) → s(u, v) ≠ s(u₂, v₂) →
        (∃ t ∈ Ioo (0 : ℝ) 1, ∃ t₁ ∈ Ioo (0 : ℝ) 1,
          (DW.edgeCurve h).eval t = (DW.edgeCurve h₁).eval t₁) →
        (∃ s ∈ Ioo (0 : ℝ) 1, ∃ t₂ ∈ Ioo (0 : ℝ) 1,
          (DW.edgeCurve h).eval s = (DW.edgeCurve h₂).eval t₂) →
        s(u₁, v₁) = s(u₂, v₂)) := by
    intro W _ G_W DW h1pW
    rw [CubicBezierDrawing.isOnePlanar_iff, SimpleGraph.isKPlanarDrawing_iff] at h1pW
    have hg := h1pW.1.isGoodDrawing
    refine ⟨fun u v h t₁ ht₁ t₂ ht₂ hEq ↦ ?_, fun u v h w t ht hEq ↦ ?_,
      fun u v u' v' h h' hne hsh t₁ ht₁ t₂ ht₂ hEq ↦ ?_,
      fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq1 hEq2 ↦ ?_,
      fun u v u₁ v₁ u₂ v₂ h h₁ h₂ hne1 hne2 ⟨t, ht, t₁, ht₁, hEq1⟩ ⟨s, hs, t₂, ht₂, hEq2⟩ ↦ ?_⟩
    · exact congrArg Subtype.val
        (hg.injective_arc h (a₁ := ⟨t₁, ht₁⟩) (a₂ := ⟨t₂, ht₂⟩) (congrArg planarToComplex hEq))
    · apply (isGoodDrawing_iff.mp hg).2.2.2.1 h w
      rw [toPath_image_Ioo]
      exact ⟨_, ⟨t, ht, rfl⟩, congrArg planarToComplex hEq⟩
    · apply Set.disjoint_left.mp ((isGoodDrawing_iff.mp hg).2.2.2.2 h h' hne hsh)
      · rw [toPath_image_Ioo]; exact ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩
      · rw [toPath_image_Ioo]; exact ⟨_, ⟨t₂, ht₂, rfl⟩, congrArg planarToComplex hEq.symm⟩
    · have hle1 := h1pW.2 s(u, v) (show s(u, v) ∈ G_W.edgeSet from h)
      rw [SimpleGraph.edgeCrossingCount_def] at hle1
      let S := {q : Sym2 (Sym2 W) × ℂ |
        (∃ a b c d, ∃ (h1 : G_W.Adj a b) (h2 : G_W.Adj c d),
          q.1 = s(s(a, b), s(c, d)) ∧ s(a, b) ≠ s(c, d) ∧
          q.2 ∈ (DW.toPath h1 '' Ioo (0 : I) 1) ∩ (DW.toPath h2 '' Ioo (0 : I) 1)) ∧
        s(u, v) ∈ q.1}
      have hq1 : (s(s(u, v), s(u', v')), planarToComplex ((DW.edgeCurve h).eval t₁)) ∈ S :=
        ⟨⟨u, v, u', v', h, h', rfl, hne,
          by rw [toPath_image_Ioo]; exact ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩,
          by rw [toPath_image_Ioo]; exact ⟨_, ⟨t₂, ht₂, rfl⟩, congrArg planarToComplex hEq1.symm⟩⟩,
          by simp⟩
      have hq2 : (s(s(u, v), s(u', v')), planarToComplex ((DW.edgeCurve h).eval s₁)) ∈ S :=
        ⟨⟨u, v, u', v', h, h', rfl, hne,
          by rw [toPath_image_Ioo]; exact ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩,
          by rw [toPath_image_Ioo]; exact ⟨_, ⟨s₂, hs₂, rfl⟩, congrArg planarToComplex hEq2.symm⟩⟩,
          by simp⟩
      have hfinS : S.Finite := by
        let F : W × W × W × W → Set (Sym2 (Sym2 W) × ℂ) := fun q ↦
          if hc : G_W.Adj q.1 q.2.1 ∧ G_W.Adj q.2.2.1 q.2.2.2 ∧
              s(q.1, q.2.1) ≠ s(q.2.2.1, q.2.2.2) then
            Prod.mk s(s(q.1, q.2.1), s(q.2.2.1, q.2.2.2)) ''
              ((DW.toPath hc.1 '' Ioo (0 : I) 1) ∩ (DW.toPath hc.2.1 '' Ioo (0 : I) 1))
          else ∅
        refine ((Set.toFinite (Set.univ : Set (W × W × W × W))).biUnion (t := F)
          fun q _ ↦ by
            dsimp only [F]; split_ifs with hc
            · exact (h1pW.1.2.1 hc.1 hc.2.1 hc.2.2).image _
            · exact Set.finite_empty).subset ?_
        rintro ⟨p, z⟩ ⟨⟨a, b, c, d, h1, h2, rfl, hne', hz⟩, _⟩
        refine Set.mem_biUnion (Set.mem_univ (a, b, c, d)) ?_
        dsimp only [F]; split_ifs with hc
        · exact ⟨z, hz, rfl⟩
        · exact (hc ⟨h1, h2, hne'⟩).elim
      by_contra hneq
      have hne_q : (s(s(u, v), s(u', v')), planarToComplex ((DW.edgeCurve h).eval t₁)) ≠
          (s(s(u, v), s(u', v')), planarToComplex ((DW.edgeCurve h).eval s₁)) := fun h0 ↦
        hneq (planarToComplex_injective (congrArg Prod.snd h0))
      have h2 := Set.ncard_pair hne_q
      have hle : 2 ≤ S.ncard := h2 ▸ Set.ncard_le_ncard (show {_, _} ⊆ S from fun z hz ↦ by
        rcases hz with rfl | rfl <;> assumption) hfinS
      have hle1' : S.ncard ≤ 1 := hle1
      omega
    · have hle1 := h1pW.2 s(u, v) (show s(u, v) ∈ G_W.edgeSet from h)
      rw [SimpleGraph.edgeCrossingCount_def] at hle1
      let S := {q : Sym2 (Sym2 W) × ℂ |
        (∃ a b c d, ∃ (h1 : G_W.Adj a b) (h2 : G_W.Adj c d),
          q.1 = s(s(a, b), s(c, d)) ∧ s(a, b) ≠ s(c, d) ∧
          q.2 ∈ (DW.toPath h1 '' Ioo (0 : I) 1) ∩ (DW.toPath h2 '' Ioo (0 : I) 1)) ∧
        s(u, v) ∈ q.1}
      have hq1 : (s(s(u, v), s(u₁, v₁)), planarToComplex ((DW.edgeCurve h).eval t)) ∈ S :=
        ⟨⟨u, v, u₁, v₁, h, h₁, rfl, hne1,
          by rw [toPath_image_Ioo]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩,
          by rw [toPath_image_Ioo]; exact ⟨_, ⟨t₁, ht₁, rfl⟩, congrArg planarToComplex hEq1.symm⟩⟩,
          by simp⟩
      have hq2 : (s(s(u, v), s(u₂, v₂)), planarToComplex ((DW.edgeCurve h).eval s)) ∈ S :=
        ⟨⟨u, v, u₂, v₂, h, h₂, rfl, hne2,
          by rw [toPath_image_Ioo]; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩,
          by rw [toPath_image_Ioo]; exact ⟨_, ⟨t₂, ht₂, rfl⟩, congrArg planarToComplex hEq2.symm⟩⟩,
          by simp⟩
      have hfinS : S.Finite := by
        let F : W × W × W × W → Set (Sym2 (Sym2 W) × ℂ) := fun q ↦
          if hc : G_W.Adj q.1 q.2.1 ∧ G_W.Adj q.2.2.1 q.2.2.2 ∧
              s(q.1, q.2.1) ≠ s(q.2.2.1, q.2.2.2) then
            Prod.mk s(s(q.1, q.2.1), s(q.2.2.1, q.2.2.2)) ''
              ((DW.toPath hc.1 '' Ioo (0 : I) 1) ∩ (DW.toPath hc.2.1 '' Ioo (0 : I) 1))
          else ∅
        refine ((Set.toFinite (Set.univ : Set (W × W × W × W))).biUnion (t := F)
          fun q _ ↦ by
            dsimp only [F]; split_ifs with hc
            · exact (h1pW.1.2.1 hc.1 hc.2.1 hc.2.2).image _
            · exact Set.finite_empty).subset ?_
        rintro ⟨p, z⟩ ⟨⟨a, b, c, d, h1, h2, rfl, hne', hz⟩, _⟩
        refine Set.mem_biUnion (Set.mem_univ (a, b, c, d)) ?_
        dsimp only [F]; split_ifs with hc
        · exact ⟨z, hz, rfl⟩
        · exact (hc ⟨h1, h2, hne'⟩).elim
      by_contra hneq
      have hne_q : (s(s(u, v), s(u₁, v₁)), planarToComplex ((DW.edgeCurve h).eval t)) ≠
          (s(s(u, v), s(u₂, v₂)), planarToComplex ((DW.edgeCurve h).eval s)) := fun h0 ↦ by
        have h1 := congrArg Prod.fst h0
        rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact hneq h
        · exact hne2 h
      have h2 := Set.ncard_pair hne_q
      have hle : 2 ≤ S.ncard := h2 ▸ Set.ncard_le_ncard (show {_, _} ⊆ S from fun z hz ↦ by
        rcases hz with rfl | rfl <;> assumption) hfinS
      have hle1' : S.ncard ≤ 1 := hle1
      omega
  obtain ⟨hsimp1, hvert1, hadj1, hpt1, hedge1⟩ := h1p_uniq CD₁.onePlanar
  obtain ⟨hsimp2, hvert2, hadj2, hpt2, hedge2⟩ := h1p_uniq h1p2
  have h1p : D.IsOnePlanar := isOnePlanar_of_at_most_one_crossing D hpos_inj
    (fun u v h ↦ by
      rcases hcov_real u v h with ⟨u', v', hu, hv, h1⟩ | ⟨u', v', hu, hv, h2⟩
      · change (edgeCurve h).IsSimple; rw [hcur_eq1 h u' v' hu hv h1]; exact hsimp1 h1
      · change (edgeCurve h).IsSimple; rw [hcur_eq2 h u' v' hu hv h2]; exact hsimp2 h2)
    (fun u v h w t ht hEq ↦ by
      rcases hcov_real u v h with ⟨u', v', hu, hv, h1⟩ | ⟨u', v', hu, hv, h2⟩
      · change (edgeCurve h).eval t = pos w at hEq
        rw [hcur_eq1 h u' v' hu hv h1] at hEq
        rcases hmem12 w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
        · rw [hpos_ι1] at hEq; exact hvert1 h1 w₁ t ht hEq
        · by_cases hw : w₂ = a₂ ∨ w₂ = b₂
          · rcases hw with rfl | rfl
            · rw [ha2, ← ha1, hpos_ι1] at hEq; exact hvert1 h1 a₁ t ht hEq
            · rw [hb2, ← hb1, hpos_ι1] at hEq; exact hvert1 h1 b₁ t ht hEq
          · push Not at hw; rw [hpos_ι2] at hEq
            exact CD₁.collar_disj_curve hab1 h1 t ⟨ht.1.le, ht.2.le⟩ (hEq ▸ hpos2_col w₂ hw.1 hw.2)
      · change (edgeCurve h).eval t = pos w at hEq
        rw [hcur_eq2 h u' v' hu hv h2] at hEq
        rcases hmem12 w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
        · by_cases hs2 : s(u', v') = s(a₂, b₂)
          · rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hunc2_line hab2, hpos_a2, hpos_b2, ← CD₁.uncrossed_line hab1, hpos_ι1] at hEq
              exact hvert1 ((K₁.realGraph_adj _ _).mpr (Or.inl hab1)) w₁ t ht hEq
            · rw [hunc2_line hab2.symm, hpos_a2, hpos_b2, ← CD₁.uncrossed_line hab1.symm,
                hpos_ι1] at hEq
              exact hvert1 ((K₁.realGraph_adj _ _).mpr (Or.inl hab1.symm)) w₁ t ht hEq
          · rw [hpos_ι1] at hEq
            exact CD₁.collar_disj_vert hab1 w₁ (hEq ▸ hcur2_col h2 hs2 t ht)
        · rw [hpos_ι2] at hEq; exact hvert2 h2 w₂ t ht hEq)
    (fun u v u' v' h h' hne hsh t₁ ht₁ t₂ ht₂ hEq ↦ by
      rcases hcov_real u v h with ⟨x₁, y₁, hx1, hy1, h1⟩ | ⟨x₂, y₂, hx2, hy2, h2⟩ <;>
      rcases hcov_real u' v' h' with ⟨x₁', y₁', hx1', hy1', h1'⟩ | ⟨x₂', y₂', hx2', hy2', h2'⟩
      · change (edgeCurve h).eval t₁ = (edgeCurve h').eval t₂ at hEq
        rw [hcur_eq1 h x₁ y₁ hx1 hy1 h1, hcur_eq1 h' x₁' y₁' hx1' hy1' h1'] at hEq
        have hne1 : s(x₁, y₁) ≠ s(x₁', y₁') := fun h0 ↦ hne (by
          rw [← hx1, ← hy1, ← hx1', ← hy1']
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap)
        have hsh1 : ∃ w, w ∈ s(x₁, y₁) ∧ w ∈ s(x₁', y₁') := by
          obtain ⟨w, hw1, hw2⟩ := hsh
          rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h0 | h0
          · exact ⟨x₁, by simp, by rw [hι₁ (hx1.trans (h0.trans hx1'.symm))]; simp⟩
          · exact ⟨x₁, by simp, by rw [hι₁ (hx1.trans (h0.trans hy1'.symm))]; simp⟩
          · exact ⟨y₁, by simp, by rw [hι₁ (hy1.trans (h0.trans hx1'.symm))]; simp⟩
          · exact ⟨y₁, by simp, by rw [hι₁ (hy1.trans (h0.trans hy1'.symm))]; simp⟩
        exact hadj1 h1 h1' hne1 hsh1 t₁ ht₁ t₂ ht₂ hEq
      · change (edgeCurve h).eval t₁ = (edgeCurve h').eval t₂ at hEq
        rw [hcur_eq1 h x₁ y₁ hx1 hy1 h1, hcur_eq2 h' x₂' y₂' hx2' hy2' h2'] at hEq
        exact hno_cross_12 h1 h2' (by rwa [hx1, hy1, hx2', hy2']) t₁ ht₁ t₂ ht₂ hEq
      · change (edgeCurve h).eval t₁ = (edgeCurve h').eval t₂ at hEq
        rw [hcur_eq2 h x₂ y₂ hx2 hy2 h2, hcur_eq1 h' x₁' y₁' hx1' hy1' h1'] at hEq
        exact hno_cross_12 h1' h2 (by rw [hx1', hy1', hx2, hy2]; exact hne.symm)
          t₂ ht₂ t₁ ht₁ hEq.symm
      · change (edgeCurve h).eval t₁ = (edgeCurve h').eval t₂ at hEq
        rw [hcur_eq2 h x₂ y₂ hx2 hy2 h2, hcur_eq2 h' x₂' y₂' hx2' hy2' h2'] at hEq
        have hne2 : s(x₂, y₂) ≠ s(x₂', y₂') := fun h0 ↦ hne (by
          rw [← hx2, ← hy2, ← hx2', ← hy2']
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap)
        have hsh2 : ∃ w, w ∈ s(x₂, y₂) ∧ w ∈ s(x₂', y₂') := by
          obtain ⟨w, hw1, hw2⟩ := hsh
          rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hw2 with h0 | h0
          · exact ⟨x₂, by simp, by rw [hι₂ (hx2.trans (h0.trans hx2'.symm))]; simp⟩
          · exact ⟨x₂, by simp, by rw [hι₂ (hx2.trans (h0.trans hy2'.symm))]; simp⟩
          · exact ⟨y₂, by simp, by rw [hι₂ (hy2.trans (h0.trans hx2'.symm))]; simp⟩
          · exact ⟨y₂, by simp, by rw [hι₂ (hy2.trans (h0.trans hy2'.symm))]; simp⟩
        exact hadj2 h2 h2' hne2 hsh2 t₁ ht₁ t₂ ht₂ hEq)
    (fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq1 hEq2 ↦ by
      rcases hcov_real u v h with ⟨x₁, y₁, hx1, hy1, h1⟩ | ⟨x₂, y₂, hx2, hy2, h2⟩ <;>
      rcases hcov_real u' v' h' with ⟨x₁', y₁', hx1', hy1', h1'⟩ | ⟨x₂', y₂', hx2', hy2', h2'⟩
      · rw [show D.edgeCurve h = _ from hcur_eq1 h x₁ y₁ hx1 hy1 h1] at hEq1 hEq2 ⊢
        rw [show D.edgeCurve h' = _ from hcur_eq1 h' x₁' y₁' hx1' hy1' h1'] at hEq1 hEq2
        have hne1 : s(x₁, y₁) ≠ s(x₁', y₁') := fun h0 ↦ hne (by
          rw [← hx1, ← hy1, ← hx1', ← hy1']
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact hpt1 h1 h1' hne1 t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq1 hEq2
      · rw [show D.edgeCurve h = _ from hcur_eq1 h x₁ y₁ hx1 hy1 h1,
          show D.edgeCurve h' = _ from hcur_eq2 h' x₂' y₂' hx2' hy2' h2'] at hEq1
        exact (hno_cross_12 h1 h2' (by rwa [hx1, hy1, hx2', hy2']) t₁ ht₁ t₂ ht₂ hEq1).elim
      · rw [show D.edgeCurve h = _ from hcur_eq2 h x₂ y₂ hx2 hy2 h2,
          show D.edgeCurve h' = _ from hcur_eq1 h' x₁' y₁' hx1' hy1' h1'] at hEq1
        exact (hno_cross_12 h1' h2 (by rw [hx1', hy1', hx2, hy2]; exact hne.symm) t₂ ht₂ t₁ ht₁
          hEq1.symm).elim
      · rw [show D.edgeCurve h = _ from hcur_eq2 h x₂ y₂ hx2 hy2 h2] at hEq1 hEq2 ⊢
        rw [show D.edgeCurve h' = _ from hcur_eq2 h' x₂' y₂' hx2' hy2' h2'] at hEq1 hEq2
        have hne2 : s(x₂, y₂) ≠ s(x₂', y₂') := fun h0 ↦ hne (by
          rw [← hx2, ← hy2, ← hx2', ← hy2']
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact hpt2 h2 h2' hne2 t₁ ht₁ t₂ ht₂ s₁ hs₁ s₂ hs₂ hEq1 hEq2)
    (fun u v u₁ v₁ u₂ v₂ h h₁ h₂ hne1 hne2 ⟨t, ht, t₁, ht₁, hEq1⟩ ⟨s, hs, t₂, ht₂, hEq2⟩ ↦ by
      rcases hcov_real u v h with ⟨x, y, hx, hy, h0⟩ | ⟨x, y, hx, hy, h0⟩
      · rcases hcov_real u₁ v₁ h₁ with ⟨x₁, y₁, hx1, hy1, h01⟩ | ⟨x₁, y₁, hx1, hy1, h01⟩
        · rcases hcov_real u₂ v₂ h₂ with ⟨x₂, y₂, hx2, hy2, h02⟩ | ⟨x₂, y₂, hx2, hy2, h02⟩
          · rw [show D.edgeCurve h = _ from hcur_eq1 h x y hx hy h0] at hEq1 hEq2
            rw [show D.edgeCurve h₁ = _ from hcur_eq1 h₁ x₁ y₁ hx1 hy1 h01] at hEq1
            rw [show D.edgeCurve h₂ = _ from hcur_eq1 h₂ x₂ y₂ hx2 hy2 h02] at hEq2
            have hne1' : s(x, y) ≠ s(x₁, y₁) := fun hq ↦ hne1 (by
              rw [← hx, ← hy, ← hx1, ← hy1]
              rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
            have hne2' : s(x, y) ≠ s(x₂, y₂) := fun hq ↦ hne2 (by
              rw [← hx, ← hy, ← hx2, ← hy2]
              rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
            have hEq := hedge1 h0 h01 h02 hne1' hne2' ⟨t, ht, t₁, ht₁, hEq1⟩ ⟨s, hs, t₂, ht₂, hEq2⟩
            rw [← hx1, ← hy1, ← hx2, ← hy2]
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap]
          · rw [show D.edgeCurve h = _ from hcur_eq1 h x y hx hy h0,
              show D.edgeCurve h₂ = _ from hcur_eq2 h₂ x₂ y₂ hx2 hy2 h02] at hEq2
            exact (hno_cross_12 h0 h02 (by rwa [hx, hy, hx2, hy2]) s hs t₂ ht₂ hEq2).elim
        · rw [show D.edgeCurve h = _ from hcur_eq1 h x y hx hy h0,
            show D.edgeCurve h₁ = _ from hcur_eq2 h₁ x₁ y₁ hx1 hy1 h01] at hEq1
          exact (hno_cross_12 h0 h01 (by rwa [hx, hy, hx1, hy1]) t ht t₁ ht₁ hEq1).elim
      · rcases hcov_real u₁ v₁ h₁ with ⟨x₁, y₁, hx1, hy1, h01⟩ | ⟨x₁, y₁, hx1, hy1, h01⟩
        · rw [show D.edgeCurve h = _ from hcur_eq2 h x y hx hy h0,
            show D.edgeCurve h₁ = _ from hcur_eq1 h₁ x₁ y₁ hx1 hy1 h01] at hEq1
          exact (hno_cross_12 h01 h0 (by rw [hx1, hy1, hx, hy]; exact hne1.symm)
            t₁ ht₁ t ht hEq1.symm).elim
        · rcases hcov_real u₂ v₂ h₂ with ⟨x₂, y₂, hx2, hy2, h02⟩ | ⟨x₂, y₂, hx2, hy2, h02⟩
          · rw [show D.edgeCurve h = _ from hcur_eq2 h x y hx hy h0,
              show D.edgeCurve h₂ = _ from hcur_eq1 h₂ x₂ y₂ hx2 hy2 h02] at hEq2
            exact (hno_cross_12 h02 h0 (by rw [hx2, hy2, hx, hy]; exact hne2.symm)
              t₂ ht₂ s hs hEq2.symm).elim
          · rw [show D.edgeCurve h = _ from hcur_eq2 h x y hx hy h0] at hEq1 hEq2
            rw [show D.edgeCurve h₁ = _ from hcur_eq2 h₁ x₁ y₁ hx1 hy1 h01] at hEq1
            rw [show D.edgeCurve h₂ = _ from hcur_eq2 h₂ x₂ y₂ hx2 hy2 h02] at hEq2
            have hne1' : s(x, y) ≠ s(x₁, y₁) := fun hq ↦ hne1 (by
              rw [← hx, ← hy, ← hx1, ← hy1]
              rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
            have hne2' : s(x, y) ≠ s(x₂, y₂) := fun hq ↦ hne2 (by
              rw [← hx, ← hy, ← hx2, ← hy2]
              rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
            have hEq := hedge2 h0 h01 h02 hne1' hne2' ⟨t, ht, t₁, ht₁, hEq1⟩ ⟨s, hs, t₂, ht₂, hEq2⟩
            rw [← hx1, ← hy1, ← hx2, ← hy2]
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
  -- Define merged collar apex: for `e = s(u, v)`, use `apex₂` if `e` lifts to `K₂` (including
  -- `s(a, b)`!), else use `CD₁.collarApex`!
  let collarApex : Sym2 V → EuclideanSpace ℝ (Fin 2) := fun e ↦
    if h2 : ∃ x y : V₂, e = s(ι₂ x, ι₂ y) ∧ K₂.G.Adj (Sum.inl x) (Sum.inl y) then
      apex₂ s(h2.choose, h2.choose_spec.choose)
    else if h1 : ∃ x y : V₁, e = s(ι₁ x, ι₁ y) ∧ K₁.G.Adj (Sum.inl x) (Sum.inl y) then
      CD₁.collarApex s(h1.choose, h1.choose_spec.choose)
    else A
  have hapex_eq2 : ∀ {u v : V} (x y : V₂), ι₂ x = u → ι₂ y = v →
      K₂.G.Adj (Sum.inl x) (Sum.inl y) → collarApex s(u, v) = apex₂ s(x, y) := by
    intro u v x y hx hy hadj
    have hex : ∃ p q : V₂, s(u, v) = s(ι₂ p, ι₂ q) ∧ K₂.G.Adj (Sum.inl p) (Sum.inl q) :=
      ⟨x, y, by rw [hx, hy], hadj⟩
    dsimp only [collarApex]; simp only [hex, ↓reduceDIte]
    have hEq : s(hex.choose, hex.choose_spec.choose) = s(x, y) := by
      have h : s(ι₂ x, ι₂ y) = s(ι₂ hex.choose, ι₂ hex.choose_spec.choose) := by
        rw [hx, hy]; exact hex.choose_spec.choose_spec.1
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg₂ (fun p q ↦ s(p, q)) (hι₂ h1.symm) (hι₂ h2.symm)
      · exact (congrArg₂ (fun p q ↦ s(p, q)) (hι₂ h2.symm) (hι₂ h1.symm)).trans Sym2.eq_swap
    rw [hEq]
  have hapex_eq1 : ∀ {u v : V} (x y : V₁), ι₁ x = u → ι₁ y = v →
      K₁.G.Adj (Sum.inl x) (Sum.inl y) → s(u, v) ≠ s(a, b) →
      collarApex s(u, v) = CD₁.collarApex s(x, y) := by
    intro u v x y hx hy hadj hne_ab
    have hnot2 : ¬ ∃ p q : V₂, s(u, v) = s(ι₂ p, ι₂ q) ∧ K₂.G.Adj (Sum.inl p) (Sum.inl q) := by
      rintro ⟨p, q, hEq, hadj2⟩
      have hu2 : u ∈ Set.range ι₂ := by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨_, rfl⟩
      have hv2 : v ∈ Set.range ι₂ := by
        rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, rfl⟩
      have hu_ab : u ∈ ({a, b} : Set V) := hinter ▸ ⟨⟨x, hx⟩, hu2⟩
      have hv_ab : v ∈ ({a, b} : Set V) := hinter ▸ ⟨⟨y, hy⟩, hv2⟩
      have huv_ne : u ≠ v := fun h0 ↦ hadj.ne (congrArg Sum.inl (hι₁ (hx.trans (h0.trans hy.symm))))
      rcases hu_ab with rfl | rfl <;> rcases hv_ab with rfl | rfl
      · exact huv_ne rfl
      · exact hne_ab rfl
      · exact hne_ab Sym2.eq_swap
      · exact huv_ne rfl
    have hex1 : ∃ p q : V₁, s(u, v) = s(ι₁ p, ι₁ q) ∧ K₁.G.Adj (Sum.inl p) (Sum.inl q) :=
      ⟨x, y, by rw [hx, hy], hadj⟩
    dsimp only [collarApex]; simp only [hnot2, hex1, ↓reduceDIte]
    have hEq : s(hex1.choose, hex1.choose_spec.choose) = s(x, y) := by
      have h : s(ι₁ x, ι₁ y) = s(ι₁ hex1.choose, ι₁ hex1.choose_spec.choose) := by
        rw [hx, hy]; exact hex1.choose_spec.choose_spec.1
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg₂ (fun p q ↦ s(p, q)) (hι₁ h1.symm) (hι₁ h2.symm)
      · exact (congrArg₂ (fun p q ↦ s(p, q)) (hι₁ h2.symm) (hι₁ h1.symm)).trans Sym2.eq_swap
    rw [hEq]
  -- Helper: classify each uncrossed real edge of `K` as either in `K₂` or in `K₁ \ {s(a, b)}`!
  have hunc_class : ∀ ⦃u v : V⦄, K.G.Adj (Sum.inl u) (Sum.inl v) →
      (∃ x y : V₂, ι₂ x = u ∧ ι₂ y = v ∧ K₂.G.Adj (Sum.inl x) (Sum.inl y)) ∨
      (s(u, v) ≠ s(a, b) ∧ ∃ x y : V₁, ι₁ x = u ∧ ι₁ y = v ∧ K₁.G.Adj (Sum.inl x) (Sum.inl y)) := by
    intro u v huv
    rcases hcov_unc u v huv with ⟨x, y, hx, hy, h1⟩ | ⟨x, y, hx, hy, h2⟩
    · by_cases hEq : s(u, v) = s(a, b)
      · left
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨a₂, b₂, ha2, hb2, hab2⟩
        · exact ⟨b₂, a₂, hb2, ha2, hab2.symm⟩
      · exact Or.inr ⟨hEq, x, y, hx, hy, h1⟩
    · exact Or.inl ⟨x, y, hx, hy, h2⟩
  exact ⟨{
    D := D
    onePlanar := h1p
    rac := fun u v u' v' h h' hne t₁ ht₁ t₂ ht₂ hEq ↦ by
      rcases hcov_real u v h with ⟨x₁, y₁, hx1, hy1, h1⟩ | ⟨x₂, y₂, hx2, hy2, h2⟩ <;>
      rcases hcov_real u' v' h' with ⟨x₁', y₁', hx1', hy1', h1'⟩ | ⟨x₂', y₂', hx2', hy2', h2'⟩
      · rw [show D.edgeCurve h = _ from hcur_eq1 h x₁ y₁ hx1 hy1 h1,
          show D.edgeCurve h' = _ from hcur_eq1 h' x₁' y₁' hx1' hy1' h1'] at hEq ⊢
        have hne1 : s(x₁, y₁) ≠ s(x₁', y₁') := fun h0 ↦ hne (by
          rw [← hx1, ← hy1, ← hx1', ← hy1']
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact CD₁.rac h1 h1' hne1 t₁ ht₁ t₂ ht₂ hEq
      · rw [show D.edgeCurve h = _ from hcur_eq1 h x₁ y₁ hx1 hy1 h1,
          show D.edgeCurve h' = _ from hcur_eq2 h' x₂' y₂' hx2' hy2' h2'] at hEq
        exact (hno_cross_12 h1 h2' (by rwa [hx1, hy1, hx2', hy2']) t₁ ht₁ t₂ ht₂ hEq).elim
      · rw [show D.edgeCurve h = _ from hcur_eq2 h x₂ y₂ hx2 hy2 h2,
          show D.edgeCurve h' = _ from hcur_eq1 h' x₁' y₁' hx1' hy1' h1'] at hEq
        exact (hno_cross_12 h1' h2 (by rw [hx1', hy1', hx2, hy2]; exact hne.symm)
          t₂ ht₂ t₁ ht₁ hEq.symm).elim
      · rw [show D.edgeCurve h = _ from hcur_eq2 h x₂ y₂ hx2 hy2 h2,
          show D.edgeCurve h' = _ from hcur_eq2 h' x₂' y₂' hx2' hy2' h2'] at hEq ⊢
        have hne2 : s(x₂, y₂) ≠ s(x₂', y₂') := fun h0 ↦ hne (by
          rw [← hx2, ← hy2, ← hx2', ← hy2']
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact hrac2 h2 h2' hne2 t₁ ht₁ t₂ ht₂ hEq
    regular := fun u v h ↦ by
      rcases hcov_real u v h with ⟨x, y, hx, hy, h1⟩ | ⟨x, y, hx, hy, h2⟩
      · change (edgeCurve h).IsRegular; rw [hcur_eq1 h x y hx hy h1]; exact CD₁.regular h1
      · change (edgeCurve h).IsRegular; rw [hcur_eq2 h x y hx hy h2]; exact hreg2 h2
    pos_u_out := by change pos u_out = A; rw [← hu1, hpos_ι1, CD₁.pos_u_out]
    pos_v_out := by change pos v_out = B; rw [← hv1, hpos_ι1, CD₁.pos_v_out]
    pos_mem := fun v ↦ by
      rcases hmem12 v with ⟨v', rfl⟩ | ⟨v', rfl⟩
      · change pos (ι₁ v') ∈ _; rw [hpos_ι1]; exact CD₁.pos_mem v'
      · change pos (ι₂ v') ∈ _; rw [hpos_ι2]; exact hT_sub_ABC (hpos2_mem v')
    pos_off_outer := fun v hnu hnv ↦ by
      rcases hmem12 v with ⟨v', rfl⟩ | ⟨v', rfl⟩
      · change pos (ι₁ v') ∉ _; rw [hpos_ι1]
        exact CD₁.pos_off_outer v' (fun h ↦ hnu (by rw [h, hu1])) (fun h ↦ hnv (by rw [h, hv1]))
      · by_cases hv : v' = a₂ ∨ v' = b₂
        · rcases hv with rfl | rfl
          · rw [ha2, ← ha1]; change pos (ι₁ a₁) ∉ _; rw [hpos_ι1]
            exact CD₁.pos_off_outer a₁ (fun h ↦ hnu (by rw [ha2, ← ha1, h, hu1]))
              (fun h ↦ hnv (by rw [ha2, ← ha1, h, hv1]))
          · rw [hb2, ← hb1]; change pos (ι₁ b₁) ∉ _; rw [hpos_ι1]
            exact CD₁.pos_off_outer b₁ (fun h ↦ hnu (by rw [hb2, ← hb1, h, hu1]))
              (fun h ↦ hnv (by rw [hb2, ← hb1, h, hv1]))
        · push Not at hv; change pos (ι₂ v') ∉ _; rw [hpos_ι2]
          exact Set.disjoint_left.mp (CD₁.collar_off_outer hab1) (hpos2_col v' hv.1 hv.2)
    curve_mem := fun u v h t ht ↦ by
      rcases hcov_real u v h with ⟨x, y, hx, hy, h1⟩ | ⟨x, y, hx, hy, h2⟩
      · change (edgeCurve h).eval t ∈ _; rw [hcur_eq1 h x y hx hy h1]; exact CD₁.curve_mem h1 t ht
      · change (edgeCurve h).eval t ∈ _; rw [hcur_eq2 h x y hx hy h2]
        exact hT_sub_ABC (hcur2_mem h2 t ht)
    curve_off_outer := fun u v h hne t ht ↦ by
      rcases hcov_real u v h with ⟨x, y, hx, hy, h1⟩ | ⟨x, y, hx, hy, h2⟩
      · change (edgeCurve h).eval t ∉ _; rw [hcur_eq1 h x y hx hy h1]
        have hne1 : s(x, y) ≠ s(u₁, v₁) := fun h0 ↦ hne (by
          rw [← hx, ← hy, ← hu1, ← hv1]
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact CD₁.curve_off_outer h1 hne1 t ht
      · by_cases hs2 : s(x, y) = s(a₂, b₂)
        · have hne1 : s(a₁, b₁) ≠ s(u₁, v₁) := fun h0 ↦ hne (by
            have hs_uv : s(u, v) = s(a, b) := by
              rw [← hx, ← hy]
              rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [ha2, hb2]
              · rw [ha2, hb2, Sym2.eq_swap]
            rw [hs_uv, ← ha1, ← hb1, ← hu1, ← hv1]
            rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
          change (edgeCurve h).eval t ∉ _; rw [hcur_eq2 h x y hx hy h2]
          rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hunc2_line hab2, hpos_a2, hpos_b2, ← CD₁.uncrossed_line hab1]
            exact CD₁.curve_off_outer ((K₁.realGraph_adj _ _).mpr (Or.inl hab1)) hne1 t ht
          · rw [hunc2_line hab2.symm, hpos_a2, hpos_b2, ← CD₁.uncrossed_line hab1.symm]
            exact CD₁.curve_off_outer ((K₁.realGraph_adj _ _).mpr (Or.inl hab1.symm))
              (by rwa [Sym2.eq_swap]) t ht
        · change (edgeCurve h).eval t ∉ _; rw [hcur_eq2 h x y hx hy h2]
          exact Set.disjoint_left.mp (CD₁.collar_off_outer hab1) (hcur2_col h2 hs2 t ht)
    uncrossed_line := fun u v h ↦ by
      let hreal_uv : K.realGraph.Adj u v := (K.realGraph_adj u v).mpr (Or.inl h)
      rcases hcov_unc u v h with ⟨x, y, hx, hy, h1⟩ | ⟨x, y, hx, hy, h2⟩
      · change edgeCurve hreal_uv = CubicBezier.line (pos u) (pos v)
        rw [hcur_eq1 hreal_uv x y hx hy ((K₁.realGraph_adj _ _).mpr (Or.inl h1)),
          CD₁.uncrossed_line h1, ← hx, ← hy, hpos_ι1, hpos_ι1]
      · change edgeCurve hreal_uv = CubicBezier.line (pos u) (pos v)
        rw [hcur_eq2 hreal_uv x y hx hy ((K₂.realGraph_adj _ _).mpr (Or.inl h2)),
          hunc2_line h2, ← hx, ← hy, hpos_ι2, hpos_ι2]
    uncrossed_no_cross := fun u v c d h h' hne t₁ ht₁ t₂ ht₂ hEq ↦ by
      let hreal_uv : K.realGraph.Adj u v := (K.realGraph_adj u v).mpr (Or.inl h)
      rcases hcov_unc u v h with ⟨x, y, hx, hy, h1⟩ | ⟨x, y, hx, hy, h2⟩ <;>
      rcases hcov_real c d h' with ⟨p, q, hp, hq, h1'⟩ | ⟨p, q, hp, hq, h2'⟩
      · rw [show D.edgeCurve hreal_uv = _ from
            hcur_eq1 hreal_uv x y hx hy ((K₁.realGraph_adj _ _).mpr (Or.inl h1)),
          show D.edgeCurve h' = _ from hcur_eq1 h' p q hp hq h1'] at hEq
        have hne1 : s(x, y) ≠ s(p, q) := fun h0 ↦ hne (by
          rw [← hx, ← hy, ← hp, ← hq]
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact CD₁.uncrossed_no_cross h1 h1' hne1 t₁ ht₁ t₂ ht₂ hEq
      · rw [show D.edgeCurve hreal_uv = _ from
            hcur_eq1 hreal_uv x y hx hy ((K₁.realGraph_adj _ _).mpr (Or.inl h1)),
          show D.edgeCurve h' = _ from hcur_eq2 h' p q hp hq h2'] at hEq
        exact hno_cross_12 ((K₁.realGraph_adj _ _).mpr (Or.inl h1)) h2'
          (by rwa [hx, hy, hp, hq]) t₁ ht₁ t₂ ht₂ hEq
      · rw [show D.edgeCurve hreal_uv = _ from
            hcur_eq2 hreal_uv x y hx hy ((K₂.realGraph_adj _ _).mpr (Or.inl h2)),
          show D.edgeCurve h' = _ from hcur_eq1 h' p q hp hq h1'] at hEq
        exact hno_cross_12 h1' ((K₂.realGraph_adj _ _).mpr (Or.inl h2))
          (by rw [hp, hq, hx, hy]; exact hne.symm) t₂ ht₂ t₁ ht₁ hEq.symm
      · rw [show D.edgeCurve hreal_uv = _ from
            hcur_eq2 hreal_uv x y hx hy ((K₂.realGraph_adj _ _).mpr (Or.inl h2)),
          show D.edgeCurve h' = _ from hcur_eq2 h' p q hp hq h2'] at hEq
        have hne2 : s(x, y) ≠ s(p, q) := fun h0 ↦ hne (by
          rw [← hx, ← hy, ← hp, ← hq]
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact hunc2_nocross h2 h2' hne2 t₁ ht₁ t₂ ht₂ hEq
    collarApex := collarApex
    collar_nondeg := fun u v h ↦ by
      rcases hunc_class h with ⟨x, y, hx, hy, h2⟩ | ⟨hne_ab, x, y, hx, hy, h1⟩
      · rw [hapex_eq2 x y hx hy h2]; change IsNonDegenerateTriangle (pos u) (pos v) _
        rw [← hx, ← hy, hpos_ι2, hpos_ι2]; exact hcol2_nd h2
      · rw [hapex_eq1 x y hx hy h1 hne_ab]; change IsNonDegenerateTriangle (pos u) (pos v) _
        rw [← hx, ← hy, hpos_ι1, hpos_ι1]; exact CD₁.collar_nondeg h1
    collar_sub := fun u v h ↦ by
      rcases hunc_class h with ⟨x, y, hx, hy, h2⟩ | ⟨hne_ab, x, y, hx, hy, h1⟩
      · rw [hapex_eq2 x y hx hy h2]; change openTriangle (pos u) (pos v) _ ⊆ _
        rw [← hx, ← hy, hpos_ι2, hpos_ι2]
        exact (hcol2_sub h2).trans (CD₁.collar_sub hab1)
      · rw [hapex_eq1 x y hx hy h1 hne_ab]; change openTriangle (pos u) (pos v) _ ⊆ _
        rw [← hx, ← hy, hpos_ι1, hpos_ι1]; exact CD₁.collar_sub h1
    collar_off_outer := fun u v h ↦ by
      rcases hunc_class h with ⟨x, y, hx, hy, h2⟩ | ⟨hne_ab, x, y, hx, hy, h1⟩
      · rw [hapex_eq2 x y hx hy h2]; change Disjoint (openTriangle (pos u) (pos v) _) _
        rw [← hx, ← hy, hpos_ι2, hpos_ι2]
        exact (CD₁.collar_off_outer hab1).mono_left (hcol2_sub h2)
      · rw [hapex_eq1 x y hx hy h1 hne_ab]; change Disjoint (openTriangle (pos u) (pos v) _) _
        rw [← hx, ← hy, hpos_ι1, hpos_ι1]; exact CD₁.collar_off_outer h1
    collar_disj_vert := fun u v h w hw ↦ by
      rcases hunc_class h with ⟨x, y, hx, hy, h2⟩ | ⟨hne_ab, x, y, hx, hy, h1⟩
      · rw [hapex_eq2 x y hx hy h2] at hw; change pos w ∈ openTriangle (pos u) (pos v) _ at hw
        rw [← hx, ← hy, hpos_ι2, hpos_ι2] at hw
        rcases hmem12 w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
        · rw [hpos_ι1] at hw; exact CD₁.collar_disj_vert hab1 w₁ (hcol2_sub h2 hw)
        · rw [hpos_ι2] at hw; exact hcol2_vert h2 w₂ hw
      · rw [hapex_eq1 x y hx hy h1 hne_ab] at hw
        change pos w ∈ openTriangle (pos u) (pos v) _ at hw
        rw [← hx, ← hy, hpos_ι1, hpos_ι1] at hw
        have hne_col : s(x, y) ≠ s(a₁, b₁) := fun h0 ↦ hne_ab (by
          rw [← hx, ← hy, ← ha1, ← hb1]
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        rcases hmem12 w with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
        · rw [hpos_ι1] at hw; exact CD₁.collar_disj_vert h1 w₁ hw
        · by_cases hw2 : w₂ = a₂ ∨ w₂ = b₂
          · rcases hw2 with rfl | rfl
            · rw [ha2, ← ha1, hpos_ι1] at hw; exact CD₁.collar_disj_vert h1 a₁ hw
            · rw [hb2, ← hb1, hpos_ι1] at hw; exact CD₁.collar_disj_vert h1 b₁ hw
          · push Not at hw2; rw [hpos_ι2] at hw
            exact Set.disjoint_left.mp (CD₁.collar_disj_collar h1 hab1 hne_col)
              hw (hpos2_col w₂ hw2.1 hw2.2)
    collar_disj_curve := fun u v h c d h' t ht hmem ↦ by
      rcases hunc_class h with ⟨x, y, hx, hy, h2⟩ | ⟨hne_ab, x, y, hx, hy, h1⟩
      · rw [hapex_eq2 x y hx hy h2] at hmem
        change (edgeCurve h').eval t ∈ openTriangle (pos u) (pos v) _ at hmem
        rw [← hx, ← hy, hpos_ι2, hpos_ι2] at hmem
        rcases hcov_real c d h' with ⟨p, q, hp, hq, h1'⟩ | ⟨p, q, hp, hq, h2'⟩
        · rw [hcur_eq1 h' p q hp hq h1'] at hmem
          exact CD₁.collar_disj_curve hab1 h1' t ht (hcol2_sub h2 hmem)
        · rw [hcur_eq2 h' p q hp hq h2'] at hmem
          exact hcol2_cur h2 h2' t ht hmem
      · rw [hapex_eq1 x y hx hy h1 hne_ab] at hmem
        change (edgeCurve h').eval t ∈ openTriangle (pos u) (pos v) _ at hmem
        rw [← hx, ← hy, hpos_ι1, hpos_ι1] at hmem
        have hne_col : s(x, y) ≠ s(a₁, b₁) := fun h0 ↦ hne_ab (by
          rw [← hx, ← hy, ← ha1, ← hb1]
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        rcases hcov_real c d h' with ⟨p, q, hp, hq, h1'⟩ | ⟨p, q, hp, hq, h2'⟩
        · rw [hcur_eq1 h' p q hp hq h1'] at hmem
          exact CD₁.collar_disj_curve h1 h1' t ht hmem
        · rw [hcur_eq2 h' p q hp hq h2'] at hmem
          by_cases hseg : (D₂.edgeCurve h2').eval t ∈ segment ℝ P_a P_b
          · rcases hseg with ⟨r, s, hr, hs, hrs, hEq⟩
            have hline : (CD₁.D.edgeCurve ((K₁.realGraph_adj _ _).mpr (Or.inl hab1))).eval s =
                (D₂.edgeCurve h2').eval t := by
              rw [CD₁.uncrossed_line hab1, CubicBezier.eval_line, show 1 - s = r by linarith, hEq]
            exact CD₁.collar_disj_curve h1 ((K₁.realGraph_adj _ _).mpr (Or.inl hab1)) s
              ⟨hs, by linarith⟩ (hline.symm ▸ hmem)
          · exact Set.disjoint_left.mp (CD₁.collar_disj_collar h1 hab1 hne_col)
              hmem (hQ'_open _ (hcur2_mem h2' t ht) hseg)
    collar_disj_collar := fun u v u' v' h h' hne ↦ by
      rcases hunc_class h with ⟨x, y, hx, hy, h2⟩ | ⟨hne_ab, x, y, hx, hy, h1⟩ <;>
      rcases hunc_class h' with ⟨x', y', hx', hy', h2'⟩ | ⟨hne_ab', x', y', hx', hy', h1'⟩
      · rw [hapex_eq2 x y hx hy h2, hapex_eq2 x' y' hx' hy' h2']
        change Disjoint (openTriangle (pos u) (pos v) _) (openTriangle (pos u') (pos v') _)
        rw [← hx, ← hy, ← hx', ← hy', hpos_ι2, hpos_ι2, hpos_ι2, hpos_ι2]
        have hne2 : s(x, y) ≠ s(x', y') := fun h0 ↦ hne (by
          rw [← hx, ← hy, ← hx', ← hy']
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact hcol2_disj h2 h2' hne2
      · rw [hapex_eq2 x y hx hy h2, hapex_eq1 x' y' hx' hy' h1' hne_ab']
        change Disjoint (openTriangle (pos u) (pos v) _) (openTriangle (pos u') (pos v') _)
        rw [← hx, ← hy, ← hx', ← hy', hpos_ι2, hpos_ι2, hpos_ι1, hpos_ι1]
        have hne_col : s(a₁, b₁) ≠ s(x', y') := fun h0 ↦ hne_ab' (by
          rw [← hx', ← hy', ← ha1, ← hb1]
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact (CD₁.collar_disj_collar hab1 h1' hne_col).mono_left (hcol2_sub h2)
      · rw [hapex_eq1 x y hx hy h1 hne_ab, hapex_eq2 x' y' hx' hy' h2']
        change Disjoint (openTriangle (pos u) (pos v) _) (openTriangle (pos u') (pos v') _)
        rw [← hx, ← hy, ← hx', ← hy', hpos_ι1, hpos_ι1, hpos_ι2, hpos_ι2]
        have hne_col : s(x, y) ≠ s(a₁, b₁) := fun h0 ↦ hne_ab (by
          rw [← hx, ← hy, ← ha1, ← hb1]
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact (CD₁.collar_disj_collar h1 hab1 hne_col).mono_right (hcol2_sub h2')
      · rw [hapex_eq1 x y hx hy h1 hne_ab, hapex_eq1 x' y' hx' hy' h1' hne_ab']
        change Disjoint (openTriangle (pos u) (pos v) _) (openTriangle (pos u') (pos v') _)
        rw [← hx, ← hy, ← hx', ← hy', hpos_ι1, hpos_ι1, hpos_ι1, hpos_ι1]
        have hne1 : s(x, y) ≠ s(x', y') := fun h0 ↦ hne (by
          rw [← hx, ← hy, ← hx', ← hy']
          rcases Sym2.eq_iff.mp h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact Sym2.eq_swap])
        exact CD₁.collar_disj_collar h1 h1' hne1 }⟩

end CollaredDrawingCore

end Papers.arxiv_2410_12083
