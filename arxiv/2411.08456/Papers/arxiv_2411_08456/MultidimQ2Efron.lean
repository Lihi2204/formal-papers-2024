module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v1),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.MultidimQ2Aux

/-!
# Efron-Type Formula and Exact `Q_K(2)` Evaluations

This module establishes the Efron-type formula `Q_two_eq_one_sub_two_expect_height` (`eq:gefron`),
Lemma 2.1 `lemma_eq_QL` (`eq:QL`), and the exact evaluations `Q_two_unitMountain` and
`Q_two_unitPrism` for Marckert and Morin (`arXiv:2411.08456v1`).
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Pointwise

public section

/-! ### Efron-type formula (`eq:gefron`) and Lemma 2.1 (`eq:QL`) -/

/-- Interior characterization of `Mountain hd F x` for `0 ≤ lastCoord _ x`:
a point `y` lies in `interior (Mountain hd F x)` iff `0 < y_d < x_d` and its projected base
coordinate lies in `interior F`. -/
private theorem mem_interior_mountain_iff {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 ≤ lastCoord (by omega : 1 ≤ d) x)
    (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ interior (Mountain hd F x) ↔
      0 < lastCoord (by omega : 1 ≤ d) y ∧
      lastCoord (by omega : 1 ≤ d) y < lastCoord (by omega : 1 ≤ d) x ∧
      (1 - lastCoord (by omega : 1 ≤ d) y / lastCoord (by omega : 1 ≤ d) x)⁻¹ •
        (initCoords (by omega : 1 ≤ d) y -
          (lastCoord (by omega : 1 ≤ d) y / lastCoord (by omega : 1 ≤ d) x) •
            initCoords (by omega : 1 ≤ d) x) ∈ interior F := by
  let hd1 : 1 ≤ d := by omega
  set hx_val := lastCoord hd1 x
  set hy_val := lastCoord hd1 y
  constructor
  · intro hy_int
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
    have h_ed_norm : ‖appendCoord hd1 0 (1 : ℝ)‖ = 1 := norm_appendCoord_zero_one hd1
    have hplus : y + (r / 2) • appendCoord hd1 0 1 ∈ Mountain hd F x := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, h_ed_norm, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hminus : y + (-(r / 2)) • appendCoord hd1 0 1 ∈ Mountain hd F x := by
      apply interior_subset; apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, h_ed_norm, mul_one,
        norm_neg, Real.norm_of_nonneg (by linarith)]
      linarith
    have hlast_p : lastCoord hd1 (y + (r / 2) • appendCoord hd1 0 1) = hy_val + r / 2 := by
      rw [lastCoord_add, lastCoord_smul, lastCoord_appendCoord, mul_one]
    have hlast_m : lastCoord hd1 (y + (-(r / 2)) • appendCoord hd1 0 1) = hy_val - r / 2 := by
      rw [lastCoord_add, lastCoord_smul, lastCoord_appendCoord, mul_one, sub_eq_add_neg]
    have hmem_p := lastCoord_mem_Icc_of_mem_mountain hF hx hplus
    have hmem_m := lastCoord_mem_Icc_of_mem_mountain hF hx hminus
    rw [hlast_p] at hmem_p
    rw [hlast_m] at hmem_m
    have hy_pos : 0 < hy_val := by linarith [hmem_m.1]
    have hy_lt : hy_val < hx_val := by linarith [hmem_p.2]
    have hx_pos : 0 < hx_val := lt_trans hy_pos hy_lt
    have hs1 : 0 < 1 - hy_val / hx_val := sub_pos.mpr ((div_lt_one hx_pos).mpr hy_lt)
    refine ⟨hy_pos, hy_lt, ?_⟩
    set w₀ := (1 - hy_val / hx_val)⁻¹ •
      (initCoords hd1 y - (hy_val / hx_val) • initCoords hd1 x)
    have hballF : Metric.ball w₀ ((1 - hy_val / hx_val)⁻¹ * r) ⊆ F := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      set v := (1 - hy_val / hx_val) • (w - w₀)
      have hv_norm : ‖v‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs1)]
        have := mul_lt_mul_of_pos_left hw hs1
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hs1), one_mul] at this
      have hdist : dist (appendCoord hd1 (initCoords hd1 y + v) hy_val) y < r := by
        have hsub : appendCoord hd1 (initCoords hd1 y + v) hy_val - y =
            embedFloor hd1 v := by
          apply (splitLastEquiv hd1).injective
          simp [map_sub, hy_val]
        rw [dist_eq_norm, hsub, norm_embedFloor hd1 v]
        exact hv_norm
      have hmemM : appendCoord hd1 (initCoords hd1 y + v) hy_val ∈ Mountain hd F x :=
        interior_subset (hball (Metric.mem_ball.mpr hdist))
      have hlayer : initCoords hd1 y + v ∈ Layer hd (Mountain hd F x) hy_val :=
        (mem_layer_iff hd (Mountain hd F x) hy_val _).mpr hmemM
      rw [layer_mountain_eq hF hx_pos ⟨le_of_lt hy_pos, le_of_lt hy_lt⟩] at hlayer
      rcases hlayer with ⟨_, ⟨w', hw', rfl⟩, hEq⟩
      have hEq' : (1 - hy_val / hx_val) • w = (1 - hy_val / hx_val) • w' := by
        have h1 : initCoords hd1 y + v =
            (hy_val / hx_val) • initCoords hd1 x + (1 - hy_val / hx_val) • w := by
          have hmul : (1 - hy_val / hx_val) * (1 - hy_val / hx_val)⁻¹ = 1 :=
            mul_inv_cancel₀ (ne_of_gt hs1)
          simp only [v, w₀, smul_sub, smul_smul, ← mul_assoc, hmul, one_mul, one_smul]
          abel
        have hEq_add : (hy_val / hx_val) • initCoords hd1 x + (1 - hy_val / hx_val) • w' =
            initCoords hd1 y + v := by
          simpa only [vadd_eq_add] using hEq
        have h2 : (hy_val / hx_val) • initCoords hd1 x + (1 - hy_val / hx_val) • w' =
            (hy_val / hx_val) • initCoords hd1 x + (1 - hy_val / hx_val) • w :=
          hEq_add.trans h1
        exact (add_left_cancel h2).symm
      have hw_eq : w = w' := smul_right_injective _ (ne_of_gt hs1) hEq'
      exact hw_eq ▸ hw'
    exact mem_interior.mpr ⟨Metric.ball w₀ ((1 - hy_val / hx_val)⁻¹ * r), hballF,
      Metric.isOpen_ball, Metric.mem_ball_self (mul_pos (inv_pos.mpr hs1) hr)⟩
  · rintro ⟨hy_pos, hy_lt, hw_int⟩
    have hx_pos : 0 < hx_val := lt_trans hy_pos hy_lt
    let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)) := fun y' =>
      (1 - lastCoord hd1 y' / hx_val)⁻¹ •
        (initCoords hd1 y' - (lastCoord hd1 y' / hx_val) • initCoords hd1 x)
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      {y' | 0 < lastCoord hd1 y' ∧ lastCoord hd1 y' < hx_val ∧ φ y' ∈ interior F}
    have hUo : IsOpen U := by
      have h1 : IsOpen {y' : EuclideanSpace ℝ (Fin d) | 0 < lastCoord hd1 y'} :=
        isOpen_lt continuous_const (continuous_lastCoord hd1)
      have h2 : IsOpen {y' : EuclideanSpace ℝ (Fin d) | lastCoord hd1 y' < hx_val} :=
        isOpen_lt (continuous_lastCoord hd1) continuous_const
      have hφ_cont : ContinuousOn φ {y' | lastCoord hd1 y' < hx_val} := by
        have ha : ContinuousOn (fun y' => (1 - lastCoord hd1 y' / hx_val)⁻¹)
            {y' | lastCoord hd1 y' < hx_val} :=
          (continuous_const.sub ((continuous_lastCoord hd1).div_const hx_val)).continuousOn.inv₀
            fun y' hy' => ne_of_gt (sub_pos.mpr ((div_lt_one hx_pos).mpr hy'))
        have hb : ContinuousOn (fun y' => initCoords hd1 y' -
            (lastCoord hd1 y' / hx_val) • initCoords hd1 x)
            {y' | lastCoord hd1 y' < hx_val} :=
          ((continuous_initCoords hd1).sub
            (((continuous_lastCoord hd1).div_const hx_val).smul continuous_const)).continuousOn
        exact ha.smul hb
      have h3 : IsOpen ({y' | lastCoord hd1 y' < hx_val} ∩ φ ⁻¹' interior F) :=
        hφ_cont.isOpen_inter_preimage h2 isOpen_interior
      have hU_eq : U = {y' | 0 < lastCoord hd1 y'} ∩
          ({y' | lastCoord hd1 y' < hx_val} ∩ φ ⁻¹' interior F) := by
        ext y'; simp [U, φ]
      rw [hU_eq]
      exact h1.inter h3
    have hU_sub : U ⊆ Mountain hd F x := by
      rintro y' ⟨hy'0, hy'lt, hy'F⟩
      have hs1 : 0 < 1 - lastCoord hd1 y' / hx_val :=
        sub_pos.mpr ((div_lt_one hx_pos).mpr hy'lt)
      have hmemL : initCoords hd1 y' ∈ Layer hd (Mountain hd F x) (lastCoord hd1 y') := by
        rw [layer_mountain_eq hF hx_pos ⟨le_of_lt hy'0, le_of_lt hy'lt⟩]
        refine ⟨(1 - lastCoord hd1 y' / hx_val) • φ y', ⟨φ y', interior_subset hy'F, rfl⟩, ?_⟩
        dsimp only
        rw [vadd_eq_add]
        simp only [φ, smul_smul, mul_inv_cancel₀ (ne_of_gt hs1), one_smul]
        abel
      rw [mem_layer_iff, appendCoord_init_last] at hmemL
      exact hmemL
    exact mem_interior.mpr ⟨U, hU_sub, hUo, ⟨hy_pos, hy_lt, hw_int⟩⟩

/-- The set `{(x, y) | 0 ≤ x_d ∧ y ∈ interior (Mountain hd F x)}` is measurable. -/
private theorem measurableSet_interior_mountain_rel {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      0 ≤ lastCoord (by omega : 1 ≤ d) p.1 ∧ p.2 ∈ interior (Mountain hd F p.1)} := by
  let hd1 : 1 ≤ d := by omega
  let φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin (d - 1)) := fun p =>
    (1 - lastCoord hd1 p.2 / lastCoord hd1 p.1)⁻¹ •
      (initCoords hd1 p.2 - (lastCoord hd1 p.2 / lastCoord hd1 p.1) • initCoords hd1 p.1)
  have hEq : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      0 ≤ lastCoord hd1 p.1 ∧ p.2 ∈ interior (Mountain hd F p.1)} =
      ({p | 0 < lastCoord hd1 p.2} ∩ {p | lastCoord hd1 p.2 < lastCoord hd1 p.1}) ∩
        φ ⁻¹' interior F := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, φ]
    constructor
    · rintro ⟨hx0, hy⟩
      have h := (mem_interior_mountain_iff hF hx0 y).mp hy
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hx0 : 0 ≤ lastCoord hd1 x := le_of_lt (lt_trans h1 h2)
      exact ⟨hx0, (mem_interior_mountain_iff hF hx0 y).mpr ⟨h1, h2, h3⟩⟩
  rw [hEq]
  have h1 : IsOpen {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      0 < lastCoord hd1 p.2} :=
    isOpen_lt continuous_const ((continuous_lastCoord hd1).comp continuous_snd)
  have h2 : IsOpen {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      lastCoord hd1 p.2 < lastCoord hd1 p.1} :=
    isOpen_lt ((continuous_lastCoord hd1).comp continuous_snd)
      ((continuous_lastCoord hd1).comp continuous_fst)
  have hdiv : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      lastCoord hd1 p.2 / lastCoord hd1 p.1)
      ({p | 0 < lastCoord hd1 p.2} ∩ {p | lastCoord hd1 p.2 < lastCoord hd1 p.1}) :=
    ((continuous_lastCoord hd1).comp continuous_snd).continuousOn.div
      ((continuous_lastCoord hd1).comp continuous_fst).continuousOn
      (fun p hp => ne_of_gt (lt_trans hp.1 hp.2))
  have ha : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (1 - lastCoord hd1 p.2 / lastCoord hd1 p.1)⁻¹)
      ({p | 0 < lastCoord hd1 p.2} ∩ {p | lastCoord hd1 p.2 < lastCoord hd1 p.1}) :=
    (continuousOn_const.sub hdiv).inv₀ fun p hp =>
      ne_of_gt (sub_pos.mpr ((div_lt_one (lt_trans hp.1 hp.2)).mpr hp.2))
  have hb : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      initCoords hd1 p.2 - (lastCoord hd1 p.2 / lastCoord hd1 p.1) • initCoords hd1 p.1)
      ({p | 0 < lastCoord hd1 p.2} ∩ {p | lastCoord hd1 p.2 < lastCoord hd1 p.1}) :=
    ((continuous_initCoords hd1).comp continuous_snd).continuousOn.sub
      (hdiv.smul ((continuous_initCoords hd1).comp continuous_fst).continuousOn)
  have hφ_cont : ContinuousOn φ
      ({p | 0 < lastCoord hd1 p.2} ∩ {p | lastCoord hd1 p.2 < lastCoord hd1 p.1}) :=
    ha.smul hb
  exact (hφ_cont.isOpen_inter_preimage (h1.inter h2) isOpen_interior).measurableSet

/-- The set `{(x, y) | y ∈ Mountain hd F x}` is closed (hence measurable). -/
private theorem isClosed_mem_mountain_rel {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) :
    IsClosed {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ Mountain hd F p.1} := by
  let hd1 : 1 ≤ d := by omega
  let S : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    {q | q.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2.2 ∈ F ∧
      q.1.2 = q.2.1 • q.1.1 + (1 - q.2.1) • embedFloor hd1 q.2.2}
  have hproj : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
      p.2 ∈ Mountain hd F p.1} = Prod.fst '' S := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, mem_mountain_iff hF, Set.mem_image, S, Prod.exists]
    constructor
    · rintro ⟨t, ht, w, hw, hEq⟩
      exact ⟨x, y, t, w, ⟨ht, hw, hEq⟩, rfl⟩
    · rintro ⟨_, _, t, w, ⟨ht, hw, hEq⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨t, ht, w, hw, hEq⟩
  rw [hproj, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hcompK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ F) := isCompact_Icc.prod hF.isCompact
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | q.2.1 ∈ Set.Icc (0 : ℝ) 1} :=
      isClosed_Icc.preimage (continuous_fst.comp continuous_snd)
    have h2 : IsClosed {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | q.2.2 ∈ F} :=
      hF.isCompact.isClosed.preimage (continuous_snd.comp continuous_snd)
    have h3 : IsClosed {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) |
        q.1.2 = q.2.1 • q.1.1 + (1 - q.2.1) • embedFloor hd1 q.2.2} := by
      refine isClosed_eq (continuous_snd.comp continuous_fst) ?_
      exact ((continuous_fst.comp continuous_snd).smul (continuous_fst.comp continuous_fst)).add
        ((continuous_const.sub (continuous_fst.comp continuous_snd)).smul
          ((continuous_embedFloor hd1).comp (continuous_snd.comp continuous_snd)))
    exact h1.inter (h2.inter h3)
  have hsub : ({p} : Set _) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ F) ⊆ Sᶜ := by
    rintro ⟨p', tw⟩ ⟨hp', _⟩ hmem
    have hp_eq : p' = p := hp'
    subst hp_eq
    exact hp ⟨(p', tw), hmem, rfl⟩
  obtain ⟨U, V, hUo, _, hpU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hcompK hS_closed.isOpen_compl hsub
  refine Filter.mem_of_superset (hUo.mem_nhds (hpU rfl)) ?_
  rintro p' hp' ⟨⟨_, tw⟩, hmem, rfl⟩
  exact hUV ⟨hp', hKV ⟨hmem.1, hmem.2.1⟩⟩ hmem

/-- If `y ∉ Mountain hd F x` and `x ∉ Mountain hd F y`, then `![x, y]` is in convex position with
the floor `embedFloor _ '' F`. -/
private theorem inConvexPosition_of_not_mem_mountains {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ Mountain hd F x) (hx : x ∉ Mountain hd F y) :
    InConvexPositionWithFloor (embedFloor (by omega : 1 ≤ d) '' F) ![x, y] := by
  let hd1 : 1 ≤ d := by omega
  let F_emb := embedFloor hd1 '' F
  have hstep : ∀ a b : EuclideanSpace ℝ (Fin d), b ∉ Mountain hd F a →
      b ∈ frontier (convexHull ℝ ({a, b} ∪ F_emb)) := by
    intro a b hb
    have hcompC : IsCompact (convexHull ℝ ({a, b} ∪ F_emb)) :=
      isCompact_convexHull_of_isCompact
        ((isCompact_singleton.union isCompact_singleton).union
          (hF.isCompact.image (continuous_embedFloor hd1)))
    have hb_mem : b ∈ convexHull ℝ ({a, b} ∪ F_emb) :=
      subset_convexHull ℝ _ (Or.inl (Or.inr rfl))
    rw [mem_frontier_iff_exists_unit_supporting hd1 (convex_convexHull ℝ _) hcompC.isClosed hb_mem]
    obtain ⟨f, u, hfu, hfb⟩ := geometric_hahn_banach_closed_point
      (convex_mountain F a) (isCompact_mountain hF a).isClosed hb
    let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hw_ne : w ≠ 0 := by
      intro hw0
      have ha_m : a ∈ Mountain hd F a := by
        rw [mountain_def]; exact subset_convexHull ℝ _ (Or.inl rfl)
      have h1 := hfu a ha_m
      have hfa : f a = 0 := by
        have : f a = ⟪w, a⟫ := by simp [w]
        simp [this, hw0]
      have hfb0 : f b = 0 := by
        have : f b = ⟪w, b⟫ := by simp [w]
        simp [this, hw0]
      linarith
    refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
    have hconv_half : Convex ℝ {z : EuclideanSpace ℝ (Fin d) |
        ⟪‖w‖⁻¹ • w, z⟫ ≤ ⟪‖w‖⁻¹ • w, b⟫} := by
      intro p hp q hq s t hs ht hst
      simp only [Set.mem_ofPred_eq] at hp hq ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left hp hs
      have h2 := mul_le_mul_of_nonneg_left hq ht
      calc s * ⟪‖w‖⁻¹ • w, p⟫ + t * ⟪‖w‖⁻¹ • w, q⟫
          ≤ s * ⟪‖w‖⁻¹ • w, b⟫ + t * ⟪‖w‖⁻¹ • w, b⟫ := add_le_add h1 h2
        _ = (s + t) * ⟪‖w‖⁻¹ • w, b⟫ := by ring
        _ = ⟪‖w‖⁻¹ • w, b⟫ := by rw [hst, one_mul]
    refine convexHull_min ?_ hconv_half
    intro z hz
    rcases hz with (hz_ab | hz_F)
    · rcases hz_ab with (hza | hzb)
      · rw [hza]
        have hlt : ⟪w, a⟫ < ⟪w, b⟫ := by
          have ha_m : a ∈ Mountain hd F a := by
            rw [mountain_def]; exact subset_convexHull ℝ _ (Or.inl rfl)
          have h1 := hfu a ha_m
          simpa [w] using lt_trans h1 hfb
        simp only [Set.mem_ofPred_eq, inner_smul_left, RCLike.conj_to_real]
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (inv_nonneg.mpr (norm_nonneg w))
      · simp only [Set.mem_singleton_iff] at hzb
        simp only [Set.mem_ofPred_eq, hzb, le_rfl]
    · have hlt : ⟪w, z⟫ < ⟪w, b⟫ := by
        have hz_m : z ∈ Mountain hd F a := by
          rw [mountain_def]; exact subset_convexHull ℝ _ (Or.inr hz_F)
        have h1 := hfu z hz_m
        simpa [w] using lt_trans h1 hfb
      simp only [Set.mem_ofPred_eq, inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (inv_nonneg.mpr (norm_nonneg w))
  have hrange : Set.range (![x, y] : Fin 2 → EuclideanSpace ℝ (Fin d)) = {x, y} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [inConvexPositionWithFloor_def]
  intro i
  rw [hrange]
  fin_cases i
  · have hcomm : ({x, y} : Set (EuclideanSpace ℝ (Fin d))) = {y, x} := Set.pair_comm x y
    rw [hcomm]
    exact hstep y x hx
  · exact hstep x y hy

/-- Efron-type formula (`arkiv_version.tex:381`, `eq:gefron`): for `K ∈ CCSF hd F`,
`Q_K(2) = 1 - 2 * ∫ u in K, lastCoord _ u / d`. -/
theorem Q_two_eq_one_sub_two_expect_height {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F) :
    QFloor hd F K 2 = 1 - 2 * ∫ u in K, lastCoord (by omega : 1 ≤ d) u / (d : ℝ) := by
  let hd1 : 1 ≤ d := by omega
  rcases (mem_ccsf_iff hd F K).mp hK with ⟨hfloor, hvol⟩
  let F_emb := embedFloor hd1 '' F
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict K
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp [ν, hvol]
  have hunif : uniformMeasureOn K = ν := uniformMeasureOn_of_volume_eq_one hvol
  let e2 : (Fin 2 → EuclideanSpace ℝ (Fin d)) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    MeasurableEquiv.finTwoArrow
  have hmp2 : MeasurePreserving e2 (Measure.pi (fun _ : Fin 2 => ν)) (ν.prod ν) :=
    MeasureTheory.measurePreserving_finTwoArrow ν
  let E_good : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | InConvexPositionWithFloor F_emb ![p.1, p.2]}
  have hpre_good : e2 ⁻¹' E_good = {u : Fin 2 → EuclideanSpace ℝ (Fin d) |
      InConvexPositionWithFloor F_emb u} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_good, e2, MeasurableEquiv.finTwoArrow_apply]
    have hu : ![u 0, u 1] = u := by
      ext i; fin_cases i <;> rfl
    rw [hu]
  have hE_closed : IsClosed E_good := by
    have hcl := isClosed_inConvexPositionWithFloor hd1 (n := 2)
      (hF.isCompact.image (continuous_embedFloor hd1))
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ![p.1, p.2]) := by
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact hcl.preimage hcont
  have hQ_eq : QFloor hd F K 2 = (ν.prod ν).real E_good := by
    rw [QFloor_def, Q_def, hunif, Measure.real, Measure.real, ← hpre_good,
      hmp2.measure_preimage hE_closed.measurableSet.nullMeasurableSet]
  rw [hQ_eq]
  have hcompl : (ν.prod ν).real E_good = 1 - (ν.prod ν).real E_goodᶜ := by
    have hfin1 : (ν.prod ν) E_good ≠ ∞ := measure_ne_top _ _
    have hfin2 : (ν.prod ν) E_goodᶜ ≠ ∞ := measure_ne_top _ _
    have hadd : (ν.prod ν) E_good + (ν.prod ν) E_goodᶜ = 1 := by
      rw [measure_add_measure_compl hE_closed.measurableSet, measure_univ]
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_one] at hreal
    simp only [Measure.real]
    linarith
  rw [hcompl]
  congr 1
  let A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | 0 ≤ lastCoord hd1 p.1 ∧ p.2 ∈ interior (Mountain hd F p.1)}
  let B : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Prod.swap ⁻¹' A
  let N₁ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | 0 ≤ lastCoord hd1 p.1 ∧ p.2 ∈ frontier (Mountain hd F p.1)}
  let N₂ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Prod.swap ⁻¹' N₁
  have hA_meas : MeasurableSet A := measurableSet_interior_mountain_rel hF
  have hB_meas : MeasurableSet B := hA_meas.preimage measurable_swap
  have hN₁_meas : MeasurableSet N₁ := by
    have hEq : N₁ = ({p | 0 ≤ lastCoord hd1 p.1} ∩ {p | p.2 ∈ Mountain hd F p.1}) \ A := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, N₁, A,
        frontier, (isCompact_mountain hF x).isClosed.closure_eq]
      tauto
    rw [hEq]
    have h0_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        0 ≤ lastCoord hd1 p.1} :=
      (isClosed_le continuous_const ((continuous_lastCoord hd1).comp continuous_fst)).measurableSet
    exact (h0_meas.inter (isClosed_mem_mountain_rel hF).measurableSet).diff hA_meas
  have hN₁_zero : (ν.prod ν) N₁ = 0 := by
    rw [Measure.prod_apply hN₁_meas]
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hN₁_meas)]
    refine Filter.Eventually.of_forall fun x => ?_
    have hsub : Prod.mk x ⁻¹' N₁ ⊆ frontier (Mountain hd F x) := fun y hy => hy.2
    have hle : ν (Prod.mk x ⁻¹' N₁) ≤ volume (frontier (Mountain hd F x)) :=
      (measure_mono hsub).trans (Measure.restrict_le_self _)
    have h0 : volume (frontier (Mountain hd F x)) = 0 :=
      (convex_mountain F x).addHaar_frontier volume
    exact le_antisymm (hle.trans (le_of_eq h0)) zero_le
  have hN₂_zero : (ν.prod ν) N₂ = 0 := by
    have hswap := Measure.measurePreserving_swap (μ := ν) (ν := ν)
    rw [hswap.measure_preimage hN₁_meas.nullMeasurableSet]
    exact hN₁_zero
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ hA hB
    have h1 := ((mem_interior_mountain_iff hF hA.1 y).mp hA.2).2.1
    have h2 := ((mem_interior_mountain_iff hF hB.1 x).mp hB.2).2.1
    change lastCoord hd1 y < lastCoord hd1 x at h1
    change lastCoord hd1 x < lastCoord hd1 y at h2
    linarith
  have hsub1 : A ∪ B ⊆ E_goodᶜ := by
    rintro ⟨x, y⟩ (⟨_, hy⟩ | ⟨_, hx⟩) hgood
    · have hgood' := (inConvexPositionWithFloor_def F_emb ![x, y]).mp hgood
      have hsubM : Mountain hd F x ⊆ convexHull ℝ (Set.range ![x, y] ∪ F_emb) := by
        rw [mountain_def]
        refine convexHull_mono ?_
        rintro z (rfl | hz)
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inr hz
      have hy_int : y ∈ interior (convexHull ℝ (Set.range ![x, y] ∪ F_emb)) :=
        interior_mono hsubM hy
      exact (hgood' 1).2 hy_int
    · have hgood' := (inConvexPositionWithFloor_def F_emb ![x, y]).mp hgood
      have hsubM : Mountain hd F y ⊆ convexHull ℝ (Set.range ![x, y] ∪ F_emb) := by
        rw [mountain_def]
        refine convexHull_mono ?_
        rintro z (rfl | hz)
        · exact Or.inl ⟨1, rfl⟩
        · exact Or.inr hz
      have hx_int : x ∈ interior (convexHull ℝ (Set.range ![x, y] ∪ F_emb)) :=
        interior_mono hsubM hx
      exact (hgood' 0).2 hx_int
  have hsub2 : E_goodᶜ ∩ (K ×ˢ K) ⊆ A ∪ B ∪ N₁ ∪ N₂ := by
    rintro ⟨x, y⟩ ⟨hnot, hxK, hyK⟩
    have hx0 : 0 ≤ lastCoord hd1 x := hfloor.lastCoord_nonneg hxK
    have hy0 : 0 ≤ lastCoord hd1 y := hfloor.lastCoord_nonneg hyK
    by_cases h1 : y ∈ Mountain hd F x
    · by_cases hi : y ∈ interior (Mountain hd F x)
      · exact Or.inl (Or.inl (Or.inl ⟨hx0, hi⟩))
      · exact Or.inl (Or.inr ⟨hx0, ⟨subset_closure h1, hi⟩⟩)
    · by_cases h2 : x ∈ Mountain hd F y
      · by_cases hi : x ∈ interior (Mountain hd F y)
        · exact Or.inl (Or.inl (Or.inr ⟨hy0, hi⟩))
        · exact Or.inr ⟨hy0, ⟨subset_closure h2, hi⟩⟩
      · exact absurd (inConvexPosition_of_not_mem_mountains hF h1 h2) hnot
  have hKK_ae : (ν.prod ν) (E_goodᶜ ∩ (K ×ˢ K)) = (ν.prod ν) E_goodᶜ := by
    have hKK_univ : (ν.prod ν) (K ×ˢ K)ᶜ = 0 := by
      have hsub_c : (K ×ˢ K)ᶜ = (Kᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Kᶜ) := by
        ext ⟨x, y⟩; simp; tauto
      have hKc : ν Kᶜ = 0 := by
        rw [Measure.restrict_apply_eq_zero hfloor.isCompact.measurableSet.compl.nullMeasurableSet]
        simp
      rw [hsub_c]
      refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
      rw [Measure.prod_prod, Measure.prod_prod, hKc, zero_mul, mul_zero, add_zero]
    apply le_antisymm (measure_mono Set.inter_subset_left)
    have hcov : E_goodᶜ ⊆ (E_goodᶜ ∩ (K ×ˢ K)) ∪ (K ×ˢ K)ᶜ := by
      intro p hp
      by_cases h : p ∈ K ×ˢ K
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr h
    calc (ν.prod ν) E_goodᶜ
        ≤ (ν.prod ν) ((E_goodᶜ ∩ (K ×ˢ K)) ∪ (K ×ˢ K)ᶜ) := measure_mono hcov
      _ ≤ (ν.prod ν) (E_goodᶜ ∩ (K ×ˢ K)) + (ν.prod ν) (K ×ˢ K)ᶜ := measure_union_le _ _
      _ = (ν.prod ν) (E_goodᶜ ∩ (K ×ˢ K)) := by rw [hKK_univ, add_zero]
  have hEq_meas : (ν.prod ν) E_goodᶜ = (ν.prod ν) A + (ν.prod ν) B := by
    apply le_antisymm
    · rw [← hKK_ae]
      calc (ν.prod ν) (E_goodᶜ ∩ (K ×ˢ K))
          ≤ (ν.prod ν) (A ∪ B ∪ N₁ ∪ N₂) := measure_mono hsub2
        _ ≤ (ν.prod ν) (A ∪ B ∪ N₁) + (ν.prod ν) N₂ := measure_union_le _ _
        _ ≤ ((ν.prod ν) (A ∪ B) + (ν.prod ν) N₁) + (ν.prod ν) N₂ :=
            add_le_add_left (measure_union_le _ _) _
        _ = (ν.prod ν) A + (ν.prod ν) B := by
            rw [hN₁_zero, hN₂_zero, add_zero, add_zero, measure_union hAB_disj hB_meas]
    · rw [← measure_union hAB_disj hB_meas]
      exact measure_mono hsub1
  have hB_eq_A : (ν.prod ν) B = (ν.prod ν) A := by
    have hswap := Measure.measurePreserving_swap (μ := ν) (ν := ν)
    exact hswap.measure_preimage hA_meas.nullMeasurableSet
  have hA_val : (ν.prod ν) A = ∫⁻ x in K, ENNReal.ofReal (lastCoord hd1 x / (d : ℝ)) := by
    rw [Measure.prod_apply hA_meas]
    refine setLIntegral_congr_fun hfloor.isCompact.measurableSet ?_
    intro x hxK
    dsimp only
    have hx0 : 0 ≤ lastCoord hd1 x := hfloor.lastCoord_nonneg hxK
    have hslice : Prod.mk x ⁻¹' A = interior (Mountain hd F x) := by
      ext y; simp [A, hx0]
    rw [hslice]
    have hM_sub_K : Mountain hd F x ⊆ K := by
      rw [mountain_def]
      refine convexHull_min ?_ hfloor.convex
      rintro z (rfl | ⟨w, hw, rfl⟩)
      · exact hxK
      · have := hfloor.floor_eq.symm ▸ Set.mem_image_of_mem (embedFloor hd1) hw
        exact this.1
    have hint_sub_K : interior (Mountain hd F x) ⊆ K := interior_subset.trans hM_sub_K
    rw [Measure.restrict_apply isOpen_interior.measurableSet, Set.inter_eq_left.mpr hint_sub_K]
    have hvol_int : volume (interior (Mountain hd F x)) = volume (Mountain hd F x) := by
      have hEqU : interior (Mountain hd F x) ∪ frontier (Mountain hd F x) = Mountain hd F x := by
        rw [frontier, (isCompact_mountain hF x).isClosed.closure_eq]
        exact Set.union_sdiff_cancel interior_subset
      have hdisj : Disjoint (interior (Mountain hd F x)) (frontier (Mountain hd F x)) := by
        rw [frontier, (isCompact_mountain hF x).isClosed.closure_eq]
        exact disjoint_sdiff_self_right
      calc volume (interior (Mountain hd F x))
          = volume (interior (Mountain hd F x)) + volume (frontier (Mountain hd F x)) := by
              rw [(convex_mountain F x).addHaar_frontier volume, add_zero]
        _ = volume (interior (Mountain hd F x) ∪ frontier (Mountain hd F x)) :=
              (measure_union hdisj isClosed_frontier.measurableSet).symm
        _ = volume (Mountain hd F x) := by rw [hEqU]
    rw [hvol_int, volume_mountain hF hx0]
  have hInt : IntegrableOn (fun u => lastCoord hd1 u / (d : ℝ)) K :=
    ((continuous_lastCoord hd1).div_const (d : ℝ)).continuousOn.integrableOn_compact
      hfloor.isCompact
  have hnn : 0 ≤ᵐ[volume.restrict K] fun u => lastCoord hd1 u / (d : ℝ) := by
    change ∀ᵐ u ∂volume.restrict K, 0 ≤ lastCoord hd1 u / (d : ℝ)
    rw [ae_restrict_iff' hfloor.isCompact.measurableSet]
    exact Filter.Eventually.of_forall fun u hu => div_nonneg (hfloor.lastCoord_nonneg hu)
      (by positivity)
  have hA_real : (ν.prod ν).real A = ∫ u in K, lastCoord hd1 u / (d : ℝ) := by
    rw [Measure.real, hA_val, ← ofReal_integral_eq_lintegral_ofReal hInt hnn,
      ENNReal.toReal_ofReal (setIntegral_nonneg hfloor.isCompact.measurableSet fun u hu =>
        div_nonneg (hfloor.lastCoord_nonneg hu) (by positivity))]
  rw [Measure.real, hEq_meas, hB_eq_A, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rw [← Measure.real, hA_real]
  ring

/-- Lemma 2.1 (`arkiv_version.tex:515-518`, `eq:QL`): for `K ∈ CCSF hd F`,
`Q_K(2) = 1 - 2 * ∫ t in Ioi 0, layerVol hd K t * (t / d)`. -/
theorem lemma_eq_QL {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F) :
    QFloor hd F K 2 = 1 - 2 * ∫ t in Set.Ioi (0 : ℝ), layerVol hd K t * (t / (d : ℝ)) := by
  have hfloor := ((mem_ccsf_iff hd F K).mp hK).1
  rw [Q_two_eq_one_sub_two_expect_height hF hK]
  congr 2
  rw [setIntegral_comp_lastCoord_eq_integral_layerVol hd hfloor.isCompact
    (g := fun t => t / (d : ℝ)) (continuous_id.div_const (d : ℝ))]
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0] with t ht
  by_cases hpos : 0 < t
  · simp [Set.mem_Ioi.mpr hpos]
  · have hnot : t ∉ Set.Icc 0 (maxHeight hd K) := by
      intro hcc
      exact hpos (lt_of_le_of_ne hcc.1 (Ne.symm ht))
    simp [Set.mem_Ioi, hpos, layerVol_eq_zero_of_not_mem_Icc hfloor hnot]

/-- Interval-integral form of Lemma 2.1 (`eq:QL`) over `[0, maxHeight hd K]`. -/
theorem lemma_eq_QL_interval {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F) :
    QFloor hd F K 2 =
      1 - 2 * ∫ t in (0 : ℝ)..(maxHeight hd K), layerVol hd K t * (t / (d : ℝ)) := by
  have hfloor := ((mem_ccsf_iff hd F K).mp hK).1
  rw [lemma_eq_QL hF hK]
  congr 2
  have hm : 0 ≤ maxHeight hd K := le_of_lt (maxHeight_pos_of_mem_ccsf hF hK)
  rw [intervalIntegral.integral_of_le hm, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  by_cases hpos : 0 < t
  · by_cases hle : t ≤ maxHeight hd K
    · simp [Set.mem_Ioi.mpr hpos, Set.mem_Ioc, hpos, hle]
    · have hnot : t ∉ Set.Icc 0 (maxHeight hd K) := fun hcc => hle hcc.2
      simp [Set.mem_Ioi.mpr hpos, Set.mem_Ioc, hle, layerVol_eq_zero_of_not_mem_Icc hfloor hnot]
  · simp [Set.mem_Ioi, Set.mem_Ioc, hpos]

/-- Exact evaluation (`arkiv_version.tex:402-403, 524`): for any unit mountain `M`,
`Q_M(2) = 1 - 2 / (d + 1)`. -/
theorem Q_two_unitMountain {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsUnitMountain hd F M) :
    QFloor hd F M 2 = 1 - 2 / ((d : ℝ) + 1) := by
  have hM_ccsf := isUnitMountain_mem_ccsf hF hM
  rcases (isUnitMountain_def hd F M).mp hM with ⟨z, hz, rfl⟩
  have hz_pos : 0 < lastCoord (by omega : 1 ≤ d) z := by rw [hz]; positivity
  rw [Q_two_eq_one_sub_two_expect_height hF hM_ccsf,
    setIntegral_comp_lastCoord_eq_integral_layerVol hd (isCompact_mountain hF z)
      (g := fun t => t / (d : ℝ)) (continuous_id.div_const (d : ℝ))]
  have hcongr : ∫ t : ℝ, layerVol hd (Mountain hd F z) t * (t / (d : ℝ)) =
      ∫ t in (0 : ℝ)..(d : ℝ), (1 - t / (d : ℝ)) ^ (d - 1) * (t / (d : ℝ)) := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ d),
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with t ht
    rw [layerVol_mountain_eq hF hz_pos t, hz]
    by_cases hmem : t ∈ Set.Ioc 0 (d : ℝ)
    · have hcc : t ∈ Set.Icc 0 (d : ℝ) := ⟨le_of_lt hmem.1, hmem.2⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left hcc]
    · have hnot : t ∉ Set.Icc 0 (d : ℝ) := by
        intro hcc
        exact hmem ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht), hcc.2⟩
      rw [Set.indicator_of_notMem hmem, ite_eq_right hnot, zero_mul]
  rw [hcongr]
  have hint_eq : ∫ t in (0 : ℝ)..(d : ℝ), (1 - t / (d : ℝ)) ^ (d - 1) * (t / (d : ℝ)) =
      1 / ((d : ℝ) + 1) := by
    let G : ℝ → ℝ := fun t => -(1 - t / (d : ℝ)) ^ d +
      ((d : ℝ) / ((d : ℝ) + 1)) * (1 - t / (d : ℝ)) ^ (d + 1)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (d : ℝ),
        HasDerivAt G ((1 - t / (d : ℝ)) ^ (d - 1) * (t / (d : ℝ))) t := by
      intro t _
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      have hu : HasDerivAt (fun s => 1 - s / (d : ℝ)) (-(1 / (d : ℝ))) t := by
        have := ((hasDerivAt_id t).div_const (d : ℝ)).const_sub (1 : ℝ)
        simpa using this
      have h1 : HasDerivAt (fun s => -(1 - s / (d : ℝ)) ^ d)
          (-((d : ℝ) * (1 - t / (d : ℝ)) ^ (d - 1) * (-(1 / (d : ℝ))))) t :=
        (hu.pow d).neg
      have h2 : HasDerivAt (fun s => ((d : ℝ) / ((d : ℝ) + 1)) * (1 - s / (d : ℝ)) ^ (d + 1))
          (((d : ℝ) / ((d : ℝ) + 1)) *
            (((d + 1 : ℕ) : ℝ) * (1 - t / (d : ℝ)) ^ d * (-(1 / (d : ℝ))))) t :=
        (hu.pow (d + 1)).const_mul _
      convert h1.add h2 using 1
      have hpow : (1 - t / (d : ℝ)) ^ d = (1 - t / (d : ℝ)) ^ (d - 1) * (1 - t / (d : ℝ)) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
      push_cast
      rw [hpow]
      field_simp [hd0, hd1]
      ring
    have hInt : IntervalIntegrable
        (fun t => (1 - t / (d : ℝ)) ^ (d - 1) * (t / (d : ℝ))) volume 0 (d : ℝ) :=
      (((continuous_const.sub (continuous_id.div_const (d : ℝ))).pow (d - 1)).mul
        (continuous_id.div_const (d : ℝ))).intervalIntegrable 0 (d : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
    have hd_ne : d ≠ 0 := by omega
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    simp only [G, div_self hd0, sub_self, zero_pow hd_ne, zero_pow (Nat.succ_ne_zero d),
      zero_div, sub_zero, one_pow, mul_zero, mul_one, neg_zero, add_zero]
    field_simp [hd1]
    ring
  rw [hint_eq]
  ring

/-- Exact evaluation (`arkiv_version.tex:404-405, 526`):
`Q_{UnitPrism}(2) = 1 - 1 / d`. -/
theorem Q_two_unitPrism {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) :
    QFloor hd F (UnitPrism hd F) 2 = 1 - 1 / (d : ℝ) := by
  have hP := subPrism_subset_ccsf hd F (unitPrism_mem_subPrism hF)
  have hfloor := ((mem_ccsf_iff hd F _).mp hP).1
  rw [Q_two_eq_one_sub_two_expect_height hF hP,
    setIntegral_comp_lastCoord_eq_integral_layerVol hd hfloor.isCompact
      (g := fun t => t / (d : ℝ)) (continuous_id.div_const (d : ℝ))]
  have hcongr : ∫ t : ℝ, layerVol hd (UnitPrism hd F) t * (t / (d : ℝ)) =
      ∫ t in (0 : ℝ)..1, t / (d : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with t ht
    rw [layerVol_unitPrism_eq hF t]
    by_cases hmem : t ∈ Set.Ioc (0 : ℝ) 1
    · have hcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hmem.1, hmem.2⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left hcc, one_mul]
    · have hnot : t ∉ Set.Icc (0 : ℝ) 1 := by
        intro hcc
        exact hmem ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht), hcc.2⟩
      rw [Set.indicator_of_notMem hmem, ite_eq_right hnot, zero_mul]
  rw [hcongr]
  have hint : ∫ t in (0 : ℝ)..1, t / (d : ℝ) = 1 / (2 * (d : ℝ)) := by
    rw [intervalIntegral.integral_div]
    have h1 : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        intro t _
        have h := ((hasDerivAt_id t).pow 2).div_const 2
        have hfun : (fun x : ℝ => (id ^ 2) x / 2) = fun s : ℝ => s ^ 2 / 2 := by funext s; rfl
        rw [hfun] at h
        convert h using 1
        simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [h1]
    ring
  rw [hint]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  field_simp [hd0]

end

end Papers.arxiv_2411_08456
