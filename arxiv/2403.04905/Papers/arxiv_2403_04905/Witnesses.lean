module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.DistanceOracle
public import Papers.arxiv_2403_04905.PolylineTubes
public import Papers.arxiv_2403_04905.CircleChords

import Mathlib.Topology.Connected.PathConnected

/-!
# Intended-Domain Witnesses: Euclidean Plane Metric and Non-Degenerate Disk Configurations

Proves that the standard Euclidean metric on $\mathbb{R}^2$ (`Set.univ : Set Plane`) is a
well-behaved shortest-path metric (`euclideanShortestPathMetric_isWellBehaved`), and constructs
unconditional, non-degenerate joint-hypothesis witnesses instantiating Lemma 2.7, Proposition 2.3,
Theorem 2.5, Corollary 2.6, and Theorem 3.1 on a concrete 4-disk configuration (a triangle plus an
isolated disk).

## Main definitions

- `euclideanShortestPathMetric`: canonical Euclidean `ShortestPathMetric (Set.univ : Set Plane)`.
- `witnessDisks`: concrete non-degenerate 4-disk family in `euclideanShortestPathMetric` whose
  intersection graph is $K_3 \sqcup K_1$.

## Main results

- `euclideanShortestPathMetric_isWellBehaved`: proof that `IsWellBehavedMetric` holds on the
  Euclidean plane $\mathbb{R}^2$ via planar straight-line arrangement subdivision.
- `witness_lemma_2_7`, `witness_proposition_2_3`, `witness_theorem_2_5`,
  `witness_corollary_2_6`, `witness_theorem_3_1`: non-degenerate joint-hypothesis witnesses for
  the headline theorems.

## References

- B. Aronov, M. de Berg, L. Theocharous, *A Clique-Based Separator for Intersection Graphs of
  Geodesic Disks in $\mathbb{R}^2$*, SoCG 2024, arXiv:2403.04905.
-/

namespace Papers.arxiv_2403_04905

public section

open SimpleGraph Set ProperPathSet PolylineTubes
open scoped unitInterval BigOperators

section Witnesses

/-! ### 1. Euclidean Plane Shortest-Path Metric -/

/-- Canonical Euclidean shortest-path metric on the full plane `(Set.univ : Set Plane)`. -/
noncomputable def euclideanShortestPathMetric : ShortestPathMetric (Set.univ : Set Plane) where
  isClosed := isClosed_univ
  isPathConnected := isPathConnected_univ
  dist x y := dist x.1 y.1
  dist_self x := dist_self x.1
  dist_comm x y := dist_comm x.1 y.1
  dist_triangle x y z := dist_triangle x.1 y.1 z.1
  eq_of_dist_eq_zero h := Subtype.ext (dist_eq_zero.mp h)
  continuous_dist := continuous_dist.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- If `cross2 u v = 0` and `u ≠ 0`, then `v` is a real scalar multiple of `u`. -/
private lemma eq_smul_of_cross2_eq_zero {u v : ℂ} (hu : u ≠ 0) (h : cross2 u v = 0) :
    ∃ k : ℝ, v = k • u := by
  have hnorm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hsq : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcr : u.re * v.im - u.im * v.re = 0 := by simpa [cross2] using h
  refine ⟨dot2 v u / ‖u‖ ^ 2, ?_⟩
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    apply mul_right_cancel₀ (ne_of_gt hnorm)
    rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hnorm)]
    unfold dot2; linear_combination -v.re * hsq - u.im * hcr
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    apply mul_right_cancel₀ (ne_of_gt hnorm)
    rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hnorm)]
    unfold dot2; linear_combination -v.im * hsq + u.re * hcr

/-- 2D Cramer-rule intersection point of the affine lines through `(a, b)` and `(c, d)`. -/
private noncomputable def lineInter (a b c d : ℂ) : ℂ :=
  seg a b (cross2 (c - a) (d - c) / cross2 (b - a) (d - c))

/-- If `x` lies on both segments `[a, b]` and `[c, d]` and `cross2 (b - a) (d - c) ≠ 0`, then
`x = lineInter a b c d`. -/
private lemma eq_lineInter_of_mem_segSet {a b c d x : ℂ}
    (hx1 : x ∈ segSet a b) (hx2 : x ∈ segSet c d) (hcr : cross2 (b - a) (d - c) ≠ 0) :
    x = lineInter a b c d := by
  rcases hx1 with ⟨t, _, rfl⟩
  rcases hx2 with ⟨s, _, hs⟩
  have h1 : seg a b t - c = s • (d - c) := by
    rw [← hs, seg_eq_add_smul]; ring
  have h2 : seg a b t - c = (a - c) + t • (b - a) := by
    rw [seg_eq_add_smul]; ring
  have hzero : cross2 (seg a b t - c) (d - c) = 0 := by
    rw [h1, cross2_smul_left, cross2_self, mul_zero]
  rw [h2, cross2_add_left, cross2_smul_left] at hzero
  have hca : cross2 (a - c) (d - c) = -cross2 (c - a) (d - c) := by
    unfold cross2; simp; ring
  have ht_mul : t * cross2 (b - a) (d - c) = cross2 (c - a) (d - c) := by linarith
  have ht : t = cross2 (c - a) (d - c) / cross2 (b - a) (d - c) :=
    (eq_div_iff hcr).mpr ht_mul
  unfold lineInter
  rw [ht]

/-- Parameter along segment `[a, b]` (`a ≠ b`) recovering `x ∈ segSet a b`. -/
private lemma seg_param_of_mem {a b x : ℂ} (hab : a ≠ b) (hx : x ∈ segSet a b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = seg a b t ∧ t = dot2 (x - a) (b - a) / ‖b - a‖ ^ 2 := by
  rcases hx with ⟨t, ht, rfl⟩
  refine ⟨t, ht, rfl, ?_⟩
  have hnorm_pos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
  have hsub : seg a b t - a = t • (b - a) := by rw [seg_eq_add_smul]; ring
  rw [hsub, dot2_smul_left, dot2_self, mul_div_cancel_right₀ _ (ne_of_gt hnorm_pos)]

/-- If `u, v ∈ segSet p q`, then `segSet u v ⊆ segSet p q`. -/
private lemma segSet_subset_of_endpoints_mem {p q u v : ℂ}
    (hu : u ∈ segSet p q) (hv : v ∈ segSet p q) :
    segSet u v ⊆ segSet p q := by
  rcases hu with ⟨tu, htu, rfl⟩
  rcases hv with ⟨tv, htv, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨(1 - s) * tu + s * tv,
    ⟨by nlinarith [hs.1, hs.2, htu.1, htv.1], by nlinarith [hs.1, hs.2, htu.2, htv.2]⟩, ?_⟩
  apply Complex.ext <;> simp [seg] <;> ring

/-- Straight-line path in `(Set.univ : Set Plane)` between `u` and `v`. -/
private noncomputable def euclidSegPath (u v : (Set.univ : Set Plane)) : _root_.Path u v where
  toFun t := ⟨planeToComplex.symm (seg (planeToComplex u.1) (planeToComplex v.1) t.1), trivial⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine planeToComplex.symm.continuous.comp ?_
    unfold seg
    fun_prop
  source' := by apply Subtype.ext; simp [seg_zero]
  target' := by apply Subtype.ext; simp [seg_one]

private lemma euclidSegPath_map_apply (u v : (Set.univ : Set Plane)) (t : I) :
    ((euclidSegPath u v).map (planeToComplex.continuous.comp continuous_subtype_val)) t =
      seg (planeToComplex u.1) (planeToComplex v.1) t.1 := by
  change planeToComplex (planeToComplex.symm (seg (planeToComplex u.1) (planeToComplex v.1) t.1)) =
    _
  exact planeToComplex.apply_symm_apply _

private lemma seg_inj_on_I {p q : ℂ} (hpq : p ≠ q) {s t : I}
    (hst : seg p q s.1 = seg p q t.1) : s = t := by
  have h1 : (s.1 : ℝ) • (q - p) = (t.1 : ℝ) • (q - p) :=
    add_left_cancel (by simpa only [seg_eq_add_smul] using hst)
  have h2 : ((s.1 : ℝ) - (t.1 : ℝ)) • (q - p) = 0 := by rw [sub_smul, h1, sub_self]
  have h3 : (s.1 : ℝ) - (t.1 : ℝ) = 0 :=
    (smul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hpq.symm)
  exact Subtype.ext (sub_eq_zero.mp h3)

private lemma euclidSegPath_map_injective {u v : (Set.univ : Set Plane)} (huv : u ≠ v) :
    Function.Injective
      ((euclidSegPath u v).map (planeToComplex.continuous.comp continuous_subtype_val)) := by
  intro s t hst
  rw [euclidSegPath_map_apply, euclidSegPath_map_apply] at hst
  exact seg_inj_on_I (fun h ↦ huv (Subtype.ext (planeToComplex.injective h))) hst

private lemma euclidSegPath_map_range (u v : (Set.univ : Set Plane)) :
    Set.range ((euclidSegPath u v).map (planeToComplex.continuous.comp continuous_subtype_val)) =
      segSet (planeToComplex u.1) (planeToComplex v.1) := by
  ext x
  simp only [Set.mem_range, euclidSegPath_map_apply, segSet, Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, t.2, ht⟩, fun ⟨t, ht, hx⟩ ↦ ⟨⟨t, ht⟩, hx⟩⟩

private lemma euclidSegPath_map_image_Ioo (u v : (Set.univ : Set Plane)) :
    ((euclidSegPath u v).map (planeToComplex.continuous.comp continuous_subtype_val)) ''
        Set.Ioo (0 : I) 1 =
      openSegSet (planeToComplex u.1) (planeToComplex v.1) := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioo, euclidSegPath_map_apply, openSegSet]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨t.1, ⟨h0, h1⟩, rfl⟩
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨⟨t, le_of_lt h0, le_of_lt h1⟩, ⟨h0, h1⟩, rfl⟩

private lemma euclidSegPath_isShortest (u v : (Set.univ : Set Plane)) :
    euclideanShortestPathMetric.IsShortestPath (euclidSegPath u v) := by
  refine ⟨fun hne s t hst ↦ ?_, fun s t w hst htw ↦ ?_⟩
  · have hz_ne : planeToComplex u.1 ≠ planeToComplex v.1 := fun h ↦
      hne (Subtype.ext (planeToComplex.injective h))
    have hval : planeToComplex (euclidSegPath u v s).1 =
        planeToComplex (euclidSegPath u v t).1 := congrArg (fun x ↦ planeToComplex x.1) hst
    have hs : planeToComplex (euclidSegPath u v s).1 =
        seg (planeToComplex u.1) (planeToComplex v.1) s.1 := euclidSegPath_map_apply u v s
    have ht : planeToComplex (euclidSegPath u v t).1 =
        seg (planeToComplex u.1) (planeToComplex v.1) t.1 := euclidSegPath_map_apply u v t
    rw [hs, ht] at hval
    exact seg_inj_on_I hz_ne hval
  · have hdist : ∀ a b : I, a ≤ b →
        euclideanShortestPathMetric.dist (euclidSegPath u v a) (euclidSegPath u v b) =
          ((b : ℝ) - (a : ℝ)) * ‖planeToComplex v.1 - planeToComplex u.1‖ := by
      intro a b hab
      change dist (planeToComplex.symm (seg (planeToComplex u.1) (planeToComplex v.1) a.1))
        (planeToComplex.symm (seg (planeToComplex u.1) (planeToComplex v.1) b.1)) = _
      rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
      have hsub : seg (planeToComplex u.1) (planeToComplex v.1) a.1 -
          seg (planeToComplex u.1) (planeToComplex v.1) b.1 =
          -((b : ℝ) - (a : ℝ)) • (planeToComplex v.1 - planeToComplex u.1) := by
        apply Complex.ext <;> simp [seg] <;> ring
      have hab_r : (a : ℝ) ≤ (b : ℝ) := hab
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hab_r)]
    rw [hdist s t hst, hdist t w htw, hdist s w (hst.trans htw)]
    ring

/-- **Euclidean Plane Well-Behavedness**: `euclideanShortestPathMetric` on `(Set.univ : Set Plane)`
is a well-behaved shortest-path metric in the sense of Section 2.3 of `arXiv:2403.04905`. -/
theorem euclideanShortestPathMetric_isWellBehaved :
    IsWellBehavedMetric euclideanShortestPathMetric := by
  classical
  intro P
  let toC : ↥(Set.univ : Set Plane) → ℂ := fun p ↦ planeToComplex p.1
  let fromC : ℂ → (Set.univ : Set Plane) := fun z ↦ ⟨planeToComplex.symm z, trivial⟩
  have htoC_fromC : ∀ z : ℂ, toC (fromC z) = z := fun z ↦ by simp [toC, fromC]
  have hfromC_toC : ∀ p : (Set.univ : Set Plane), fromC (toC p) = p := fun p ↦ by
    apply Subtype.ext; simp [toC, fromC]
  have htoC_inj : Function.Injective toC := fun p q h ↦ Subtype.ext (planeToComplex.injective h)
  let P_C : Finset ℂ := P.image toC
  let quads := P_C ×ˢ (P_C ×ˢ (P_C ×ˢ P_C))
  let crossPts : Finset ℂ := quads.image (fun q ↦ lineInter q.1 q.2.1 q.2.2.1 q.2.2.2)
  let V_C : Finset ℂ := P_C ∪ crossPts
  let V : Finset (Set.univ : Set Plane) := V_C.image fromC
  have hP_sub_V : P ⊆ V := by
    intro p hp
    refine Finset.mem_image.mpr ⟨toC p, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
      hfromC_toC p⟩
  let z : V → ℂ := fun v ↦ toC v.1
  have hz_inj : Function.Injective z := fun u v h ↦ Subtype.ext (htoC_inj h)
  have hmem_V_of_mem_VC : ∀ x ∈ V_C, ∃ v : V, z v = x := fun x hx ↦
    ⟨⟨fromC x, Finset.mem_image_of_mem _ hx⟩, htoC_fromC x⟩
  -- Plane graph `G⁺`: adjacent iff `u ≠ v`, both lie on some segment `[p, q]` (`p, q ∈ P`), and
  -- no vertex of `V` lies in the open segment `(z u, z v)`.
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧
        (∃ p ∈ P, ∃ q ∈ P, z u ∈ segSet (toC p) (toC q) ∧ z v ∈ segSet (toC p) (toC q)) ∧
        (∀ w : V, z w ∉ openSegSet (z u) (z v))
      symm := ⟨fun u v ⟨hne, ⟨p, hp, q, hq, hu, hv⟩, hopen⟩ ↦
        ⟨hne.symm, ⟨p, hp, q, hq, hv, hu⟩, fun w hw ↦ hopen w (by rwa [openSegSet_symm])⟩⟩
      loopless := ⟨fun u h ↦ h.1 rfl⟩ }
  let edgePath : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path u.1 v.1 := fun u v _ ↦
    euclidSegPath u.1 v.1
  -- Disjoint open interiors for distinct edges of `G`:
  have hdisj_Ioo : ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (openSegSet (z u₁) (z v₁)) (openSegSet (z u₂) (z v₂)) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    by_cases hcr : cross2 (z v₁ - z u₁) (z v₂ - z u₂) = 0
    · -- Collinear case: all 4 endpoints lie on the line `t ↦ z u₁ + t • (z v₁ - z u₁)`!
      let d := z v₁ - z u₁
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr (hz_inj.ne h₁.1.symm)
      have hdn : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
      rcases hx1 with ⟨t₁, ⟨ht1_0, ht1_1⟩, rfl⟩
      rcases hx2 with ⟨t₂, ⟨ht2_0, ht2_1⟩, hx2_eq⟩
      obtain ⟨k, hk_eq⟩ := eq_smul_of_cross2_eq_zero hd_ne hcr
      have hk_ne : k ≠ 0 := fun hk0 ↦ by
        rw [hk0, zero_smul] at hk_eq
        exact sub_ne_zero.mpr (hz_inj.ne h₂.1.symm) hk_eq
      -- Coordinates of `z u₂` and `z v₂` along `z u₁ + s • d`:
      let s₂ := t₁ - t₂ * k
      let r₂ := t₁ + (1 - t₂) * k
      have hu2_eq : z u₂ = seg (z u₁) (z v₁) s₂ := by
        have h1 : seg (z u₂) (z v₂) t₂ = z u₂ + t₂ • (z v₂ - z u₂) := seg_eq_add_smul _ _ _
        have h2 : seg (z u₁) (z v₁) t₁ = z u₁ + t₁ • d := seg_eq_add_smul _ _ _
        rw [← hx2_eq, h1, hk_eq] at h2
        rw [seg_eq_add_smul]
        have h3 : z u₂ = z u₁ + (t₁ - t₂ * k) • d := by
          have : t₂ • (k • d) = (t₂ * k) • d := smul_smul t₂ k d
          rw [this] at h2
          rw [sub_smul]; linear_combination h2
        exact h3
      have hv2_eq : z v₂ = seg (z u₁) (z v₁) r₂ := by
        rw [seg_eq_add_smul]
        have : z v₂ = z u₂ + k • d := by linear_combination hk_eq
        rw [this, hu2_eq, seg_eq_add_smul]
        dsimp only [s₂, r₂, d]; rw [add_assoc, ← add_smul]; congr 2; ring
      -- Helper: if `0 < a < 1` and `w` is at `seg (z u₁) (z v₁) a`, contradicts `h₁.2.2 w`!
      have hnot_in1 : ∀ (w : V) (a : ℝ), z w = seg (z u₁) (z v₁) a → 0 < a → a < 1 → False :=
        fun w a hwa ha0 ha1 ↦ h₁.2.2 w ⟨a, ⟨ha0, ha1⟩, hwa.symm⟩
      -- Helper: if `a` is strictly between `s₂` and `r₂` and `w` is at `a`, contradicts `h₂.2.2 w`!
      have hnot_in2 : ∀ (w : V) (a : ℝ), z w = seg (z u₁) (z v₁) a →
          min s₂ r₂ < a → a < max s₂ r₂ → False := by
        intro w a hwa hmin hmax
        let lam := (a - s₂) / (r₂ - s₂)
        have hrdiff : r₂ - s₂ = k := by dsimp only [s₂, r₂]; ring
        have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 := by
          dsimp only [lam]
          rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
          · have hlt : r₂ < s₂ := by linarith
            rw [min_eq_right (le_of_lt hlt)] at hmin
            rw [max_eq_left (le_of_lt hlt)] at hmax
            exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
              (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
          · have hlt : s₂ < r₂ := by linarith
            rw [min_eq_left (le_of_lt hlt)] at hmin
            rw [max_eq_right (le_of_lt hlt)] at hmax
            exact ⟨div_pos (by linarith) (by linarith),
              (div_lt_one (by linarith)).mpr (by linarith)⟩
        apply h₂.2.2 w
        refine ⟨lam, hlam_mem, ?_⟩
        rw [hwa, seg_eq_add_smul, seg_eq_add_smul, hk_eq, hu2_eq, seg_eq_add_smul, smul_smul]
        have hmul : lam * k = a - s₂ := by
          dsimp only [lam]; rw [hrdiff]; exact div_mul_cancel₀ _ hk_ne
        dsimp only [d]
        rw [hmul, add_assoc, ← add_smul]
        congr 2; ring
      -- Neither `s₂` nor `r₂` can lie in `(0, 1)`, and neither `0` nor `1` can lie in `(min, max)`!
      have hs2_out : s₂ ≤ 0 ∨ 1 ≤ s₂ := by
        by_contra h; push Not at h; exact hnot_in1 u₂ s₂ hu2_eq h.1 h.2
      have hr2_out : r₂ ≤ 0 ∨ 1 ≤ r₂ := by
        by_contra h; push Not at h; exact hnot_in1 v₂ r₂ hv2_eq h.1 h.2
      have h0_out : 0 ≤ min s₂ r₂ ∨ max s₂ r₂ ≤ 0 := by
        by_contra h; push Not at h
        exact hnot_in2 u₁ 0 (by simp [seg_zero]) h.1 h.2
      have h1_out : 1 ≤ min s₂ r₂ ∨ max s₂ r₂ ≤ 1 := by
        by_contra h; push Not at h
        exact hnot_in2 v₁ 1 (by simp [seg_one]) h.1 h.2
      -- Moreover `min s₂ r₂ < t₁ < max s₂ r₂` (since `t₁` is strictly between `s₂` and `r₂`)!
      have ht1_between : min s₂ r₂ < t₁ ∧ t₁ < max s₂ r₂ := by
        rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
        · have h1 : r₂ < t₁ := by dsimp [r₂]; nlinarith
          have h2 : t₁ < s₂ := by dsimp [s₂]; nlinarith
          exact ⟨lt_of_le_of_lt (min_le_right _ _) h1, lt_of_lt_of_le h2 (le_max_left _ _)⟩
        · have h1 : s₂ < t₁ := by dsimp [s₂]; nlinarith
          have h2 : t₁ < r₂ := by dsimp [r₂]; nlinarith
          exact ⟨lt_of_le_of_lt (min_le_left _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
      -- Force `min s₂ r₂ = 0` and `max s₂ r₂ = 1`, hence `s(u₁, v₁) = s(u₂, v₂)`!
      have hmin0 : min s₂ r₂ = 0 := by
        have hle0 : min s₂ r₂ ≤ 0 := by
          rcases hs2_out with hs0 | hs1 <;> rcases hr2_out with hr0 | hr1
          · exact le_trans (min_le_left _ _) hs0
          · exact le_trans (min_le_left _ _) hs0
          · exact le_trans (min_le_right _ _) hr0
          · linarith [le_min hs1 hr1]
        have hge0 : 0 ≤ min s₂ r₂ := h0_out.resolve_right (by linarith)
        linarith
      have hmax1 : max s₂ r₂ = 1 := by
        have hge1 : 1 ≤ max s₂ r₂ := by
          rcases hs2_out with hs0 | hs1 <;> rcases hr2_out with hr0 | hr1
          · linarith [max_le hs0 hr0]
          · exact le_trans hr1 (le_max_right _ _)
          · exact le_trans hs1 (le_max_left _ _)
          · exact le_trans hs1 (le_max_left _ _)
        have hle1 : max s₂ r₂ ≤ 1 := h1_out.resolve_left (by linarith)
        linarith
      apply hne
      rcases le_total s₂ r₂ with hsr | hrs
      · rw [min_eq_left hsr] at hmin0; rw [max_eq_right hsr] at hmax1
        have hu : u₂ = u₁ := hz_inj (by rw [hu2_eq, hmin0, seg_zero])
        have hv : v₂ = v₁ := hz_inj (by rw [hv2_eq, hmax1, seg_one])
        rw [hu, hv]
      · rw [min_eq_right hrs] at hmin0; rw [max_eq_left hrs] at hmax1
        have hu : u₂ = v₁ := hz_inj (by rw [hu2_eq, hmax1, seg_one])
        have hv : v₂ = u₁ := hz_inj (by rw [hv2_eq, hmin0, seg_zero])
        rw [hu, hv, Sym2.eq_swap]
    · -- Non-parallel case: crossing point `x` is in `crossPts ⊆ V_C`, contradicting `h₁.2.2`!
      obtain ⟨p₁, hp₁, q₁, hq₁, hu₁_pq, hv₁_pq⟩ := h₁.2.1
      obtain ⟨p₂, hp₂, q₂, hq₂, hu₂_pq, hv₂_pq⟩ := h₂.2.1
      have hcr_pq : cross2 (toC q₁ - toC p₁) (toC q₂ - toC p₂) ≠ 0 := by
        rcases hu₁_pq with ⟨a₁, _, ha₁⟩; rcases hv₁_pq with ⟨b₁, _, hb₁⟩
        rcases hu₂_pq with ⟨a₂, _, ha₂⟩; rcases hv₂_pq with ⟨b₂, _, hb₂⟩
        have hdiff1 : z v₁ - z u₁ = (b₁ - a₁) • (toC q₁ - toC p₁) := by
          rw [← ha₁, ← hb₁, seg_eq_add_smul, seg_eq_add_smul, sub_smul]; ring
        have hdiff2 : z v₂ - z u₂ = (b₂ - a₂) • (toC q₂ - toC p₂) := by
          rw [← ha₂, ← hb₂, seg_eq_add_smul, seg_eq_add_smul, sub_smul]; ring
        rw [hdiff1, hdiff2, cross2_smul_left, cross2_smul_right] at hcr
        intro h0; apply hcr; rw [h0, mul_zero, mul_zero]
      have hx_pq1 : x ∈ segSet (toC p₁) (toC q₁) :=
        segSet_subset_of_endpoints_mem hu₁_pq hv₁_pq
          (by rcases hx1 with ⟨t, ht, rfl⟩; exact ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, rfl⟩)
      have hx_pq2 : x ∈ segSet (toC p₂) (toC q₂) :=
        segSet_subset_of_endpoints_mem hu₂_pq hv₂_pq
          (by rcases hx2 with ⟨t, ht, rfl⟩; exact ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩, rfl⟩)
      have hx_eq : x = lineInter (toC p₁) (toC q₁) (toC p₂) (toC q₂) :=
        eq_lineInter_of_mem_segSet hx_pq1 hx_pq2 hcr_pq
      have hx_VC : x ∈ V_C := by
        rw [hx_eq]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(toC p₁, toC q₁, toC p₂, toC q₂), ?_, rfl⟩)
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp₁,
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq₁,
            Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp₂,
              Finset.mem_image_of_mem _ hq₂⟩⟩⟩
      obtain ⟨w, hw⟩ := hmem_V_of_mem_VC x hx_VC
      exact h₁.2.2 w (hw ▸ hx1)
  have hPlan : G.IsPlanarDrawing z
      (fun u v h ↦ (edgePath h).map (planeToComplex.continuous.comp continuous_subtype_val)) := by
    rw [SimpleGraph.isPlanarDrawing_iff]
    refine ⟨hz_inj, ?_, ?_, ?_, ?_⟩
    · intro u v h
      exact euclidSegPath_map_injective (fun heq ↦ h.1 (Subtype.ext heq))
    · intro u v h
      rw [euclidSegPath_map_range, euclidSegPath_map_range, segSet_symm]
    · intro u v h w
      rw [euclidSegPath_map_image_Ioo]
      exact h.2.2 w
    · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
      rw [euclidSegPath_map_image_Ioo, euclidSegPath_map_image_Ioo]
      exact hdisj_Ioo h₁ h₂ hne
  -- Construct exact shortest walks between any two points `p, q : P`!
  have hex_walk : ∀ p q : P,
      ∃ w : G.Walk ⟨p.1, hP_sub_V p.2⟩ ⟨q.1, hP_sub_V q.2⟩,
        euclideanShortestPathMetric.walkMetricLength w =
          euclideanShortestPathMetric.dist p.1 q.1 := by
    intro p q
    by_cases hpq : p = q
    · subst hpq; exact ⟨.nil, by simp [euclideanShortestPathMetric]⟩
    · let u₀ : V := ⟨p.1, hP_sub_V p.2⟩
      let v₀ : V := ⟨q.1, hP_sub_V q.2⟩
      have huv_ne : z u₀ ≠ z v₀ := fun h ↦ hpq (Subtype.ext (htoC_inj h))
      let S_uv : Finset V := Finset.univ.filter (fun w : V ↦ z w ∈ segSet (z u₀) (z v₀))
      let τ : V → ℝ := fun w ↦ dot2 (z w - z u₀) (z v₀ - z u₀) / ‖z v₀ - z u₀‖ ^ 2
      have hτ_seg : ∀ w ∈ S_uv, τ w ∈ Set.Icc (0 : ℝ) 1 ∧ z w = seg (z u₀) (z v₀) (τ w) := by
        intro w hw
        obtain ⟨t, ht, hzw, hteq⟩ := seg_param_of_mem huv_ne (Finset.mem_filter.mp hw).2
        dsimp only [τ]; rw [← hteq]; exact ⟨ht, hzw⟩
      have hv₀_S : v₀ ∈ S_uv := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨1, ⟨zero_le_one, le_refl 1⟩, seg_one _ _⟩⟩
      have hu₀_S : u₀ ∈ S_uv := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨0, ⟨le_refl 0, zero_le_one⟩, seg_zero _ _⟩⟩
      have hτ_v₀ : τ v₀ = 1 := by
        have hpos : 0 < ‖z v₀ - z u₀‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv_ne.symm))
        simp [τ, dot2_self, div_self (ne_of_gt hpos)]
      have hτ_u₀ : τ u₀ = 0 := by simp [τ, dot2]
      have hrec : ∀ (k : ℕ) (a : V), a ∈ S_uv →
          (S_uv.filter (fun w ↦ τ a < τ w)).card ≤ k →
          ∃ w : G.Walk a v₀,
            euclideanShortestPathMetric.walkMetricLength w = (1 - τ a) * ‖z v₀ - z u₀‖ := by
        intro k
        induction k with
        | zero =>
          intro a ha hcard0
          have ha_eq : a = v₀ := by
            by_contra hne
            have hlt : τ a < 1 := lt_of_le_of_ne (hτ_seg a ha).1.2 fun h1 ↦
              hne (hz_inj (by rw [(hτ_seg a ha).2, h1, seg_one]))
            have hv_mem : v₀ ∈ S_uv.filter (fun w ↦ τ a < τ w) :=
              Finset.mem_filter.mpr ⟨hv₀_S, by rw [hτ_v₀]; exact hlt⟩
            have hpos := Finset.card_pos.mpr ⟨v₀, hv_mem⟩
            omega
          subst ha_eq
          exact ⟨.nil, by simp [hτ_v₀]⟩
        | succ k ih =>
          intro a ha hcard
          by_cases hav : a = v₀
          · subst hav; exact ⟨.nil, by simp [hτ_v₀]⟩
          · have hτa_lt1 : τ a < 1 := lt_of_le_of_ne (hτ_seg a ha).1.2 fun h1 ↦
              hav (hz_inj (by rw [(hτ_seg a ha).2, h1, seg_one]))
            let After := S_uv.filter (fun w ↦ τ a < τ w)
            have hAfter_ne : After.Nonempty :=
              ⟨v₀, Finset.mem_filter.mpr ⟨hv₀_S, by rw [hτ_v₀]; exact hτa_lt1⟩⟩
            obtain ⟨b, hb_mem, hb_min⟩ := After.exists_min_image τ hAfter_ne
            obtain ⟨hb_S, hτab⟩ := Finset.mem_filter.mp hb_mem
            have hab_adj : G.Adj a b := by
              refine ⟨fun heq ↦ by rw [heq] at hτab; linarith,
                ⟨p.1, p.2, q.1, q.2, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb_S).2⟩,
                fun w hw ↦ ?_⟩
              rcases hw with ⟨t, ⟨ht0, ht1⟩, hzw⟩
              have hzw_uv : z w = seg (z u₀) (z v₀) ((1 - t) * τ a + t * τ b) := by
                rw [← hzw, (hτ_seg a ha).2, (hτ_seg b hb_S).2]
                apply Complex.ext <;> simp [seg] <;> ring
              have hpar_mem : (1 - t) * τ a + t * τ b ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨by nlinarith [(hτ_seg a ha).1.1, (hτ_seg b hb_S).1.1],
                 by nlinarith [(hτ_seg a ha).1.2, (hτ_seg b hb_S).1.2]⟩
              have hw_S : w ∈ S_uv := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, ⟨_, hpar_mem, hzw_uv.symm⟩⟩
              have hτw : τ w = (1 - t) * τ a + t * τ b := by
                have hpos : 0 < ‖z v₀ - z u₀‖ ^ 2 :=
                  sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv_ne.symm))
                dsimp only [τ]
                rw [hzw_uv, seg_eq_add_smul]
                simp only [add_sub_cancel_left, dot2_smul_left, dot2_self]
                exact mul_div_cancel_right₀ _ (ne_of_gt hpos)
              have hw_After : w ∈ After := Finset.mem_filter.mpr ⟨hw_S, by nlinarith⟩
              nlinarith [hb_min w hw_After]
            have hsub_after : S_uv.filter (fun w ↦ τ b < τ w) ⊂ After := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
              · obtain ⟨hwS, hbw⟩ := Finset.mem_filter.mp hw
                exact Finset.mem_filter.mpr ⟨hwS, hτab.trans hbw⟩
              · have hb_in := heq ▸ hb_mem
                exact lt_irrefl _ (Finset.mem_filter.mp hb_in).2
            have hcard_b : (S_uv.filter (fun w ↦ τ b < τ w)).card ≤ k := by
              have hlt := Finset.card_lt_card hsub_after
              dsimp only [After] at hlt
              omega
            obtain ⟨rest, hrest_len⟩ := ih b hb_S hcard_b
            refine ⟨.cons hab_adj rest, ?_⟩
            rw [euclideanShortestPathMetric.walkMetricLength_cons, hrest_len]
            have hdist_ab : euclideanShortestPathMetric.dist a.1 b.1 =
                (τ b - τ a) * ‖z v₀ - z u₀‖ := by
              change dist a.1.1 b.1.1 = _
              rw [← planeToComplex.dist_map, dist_eq_norm]
              change ‖z a - z b‖ = _
              rw [(hτ_seg a ha).2, (hτ_seg b hb_S).2]
              have hsub : seg (z u₀) (z v₀) (τ a) - seg (z u₀) (z v₀) (τ b) =
                  -(τ b - τ a) • (z v₀ - z u₀) := by
                apply Complex.ext <;> simp [seg] <;> ring
              rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
            rw [hdist_ab]; ring
      obtain ⟨w, hw_len⟩ := hrec (S_uv.filter (fun w ↦ τ u₀ < τ w)).card u₀ hu₀_S le_rfl
      refine ⟨w, ?_⟩
      rw [hw_len, hτ_u₀, sub_zero, one_mul]
      change ‖planeToComplex q.1.1 - planeToComplex p.1.1‖ = dist p.1.1 q.1.1
      rw [← dist_eq_norm, _root_.dist_comm, planeToComplex.dist_map]
  choose shortestWalk shortestWalk_length using hex_walk
  -- Separation radii `δ₁ > 0` and `δ₂ > 0`:
  have hex_δ₁ : ∃ δ₁ > 0,
      (∀ u v : V, u ≠ v → Disjoint (Metric.ball u.1.1 δ₁) (Metric.ball v.1.1 δ₁)) ∧
      (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), w ≠ u → w ≠ v →
        Disjoint (Set.range (fun t : I ↦ (edgePath h t).1)) (Metric.ball w.1.1 δ₁)) := by
    -- Positive minimum distance between distinct vertices
    let vpairs := (Finset.univ : Finset (V × V)).filter (fun p ↦ p.1 ≠ p.2)
    have hex_v : ∃ dv > 0, ∀ u v : V, u ≠ v → dv ≤ dist u.1.1 v.1.1 := by
      by_cases hne : vpairs.Nonempty
      · obtain ⟨p₀, hp₀, hp₀_min⟩ := vpairs.exists_min_image (fun p ↦ dist p.1.1.1 p.2.1.1) hne
        refine ⟨dist p₀.1.1.1 p₀.2.1.1,
          dist_pos.mpr (fun h ↦ (Finset.mem_filter.mp hp₀).2 (Subtype.ext (Subtype.ext h))),
          fun u v huv ↦ hp₀_min (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)⟩
      · exact ⟨1, one_pos, fun u v huv ↦ (hne ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩).elim⟩
    obtain ⟨dv, hdv_pos, hdv⟩ := hex_v
    -- Positive minimum distance between non-incident vertex and edge segment
    let veTriples := (Finset.univ : Finset ((V × V) × V)).filter
      (fun t ↦ G.Adj t.1.1 t.1.2 ∧ t.2 ≠ t.1.1 ∧ t.2 ≠ t.1.2)
    have hve_d : ∀ t ∈ veTriples, ∃ d > 0,
        ∀ x ∈ segSet (z t.1.1) (z t.1.2), d ≤ dist x (z t.2) := by
      intro t ht
      obtain ⟨hadj, hne1, hne2⟩ := (Finset.mem_filter.mp ht).2
      have hdisj : Disjoint (segSet (z t.1.1) (z t.1.2)) {z t.2} := by
        rw [Set.disjoint_singleton_right]
        rintro ⟨s, ⟨hs0, hs1⟩, hse⟩
        rcases eq_or_lt_of_le hs0 with rfl | hs0'
        · rw [seg_zero] at hse; exact hne1 (hz_inj hse.symm)
        · rcases eq_or_lt_of_le hs1 with rfl | hs1'
          · rw [seg_one] at hse; exact hne2 (hz_inj hse.symm)
          · exact hadj.2.2 t.2 ⟨s, ⟨hs0', hs1'⟩, hse⟩
      obtain ⟨d, hd_pos, hd⟩ :=
        exists_pos_dist_of_disjoint_compact (isCompact_segSet _ _) isCompact_singleton hdisj
      exact ⟨d, hd_pos, fun x hx ↦ hd x hx (z t.2) rfl⟩
    have hex_ve : ∃ dve > 0, ∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, w ≠ u → w ≠ v →
        ∀ x ∈ segSet (z u) (z v), dve ≤ dist x (z w) := by
      by_cases hne : veTriples.Nonempty
      · choose f hf_pos hf_le using fun t (ht : t ∈ veTriples) ↦ hve_d t ht
        let g : ((V × V) × V) → ℝ := fun t ↦ if ht : t ∈ veTriples then f t ht else 1
        obtain ⟨t₀, ht₀, ht₀_min⟩ := veTriples.exists_min_image g hne
        refine ⟨g t₀, by simp only [g, ht₀, ↓reduceDIte]; exact hf_pos t₀ ht₀, ?_⟩
        intro u v huv w hwu hwv x hx
        have ht : ((u, v), w) ∈ veTriples :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hwu, hwv⟩
        have hle := ht₀_min _ ht
        simp only [g, ht, ↓reduceDIte] at hle
        exact hle.trans (hf_le _ ht x hx)
      · exact ⟨1, one_pos, fun u v huv w hwu hwv ↦ (hne ⟨((u, v), w),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hwu, hwv⟩⟩).elim⟩
    obtain ⟨dve, hdve_pos, hdve⟩ := hex_ve
    refine ⟨min (dv / 3) (dve / 2), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · intro u v huv
      rw [Set.disjoint_left]
      intro x hxu hxv
      rw [Metric.mem_ball] at hxu hxv
      have htri := dist_triangle u.1.1 x v.1.1
      rw [_root_.dist_comm u.1.1 x] at htri
      linarith [hdv u v huv, min_le_left (dv / 3) (dve / 2)]
    · intro u v huv w hwu hwv
      rw [Set.disjoint_left]
      rintro x ⟨t, rfl⟩ hxw
      rw [Metric.mem_ball] at hxw
      have hdist_eq : dist (planeToComplex (edgePath huv t).1) (z w) =
          dist (edgePath huv t).1 w.1.1 := planeToComplex.dist_map _ _
      have hx_mem : planeToComplex (edgePath huv t).1 ∈ segSet (z u) (z v) :=
        ⟨t.1, t.2, by simp [edgePath, euclidSegPath, z, toC]⟩
      have hge := hdve huv w hwu hwv _ hx_mem
      rw [hdist_eq] at hge
      linarith [min_le_right (dv / 3) (dve / 2)]
  obtain ⟨δ₁, hδ₁_pos, hballs_disj, hball_avoids⟩ := hex_δ₁
  -- Exterior separation `δ₂ > 0`:
  let epairs := (Finset.univ : Finset ((V × V) × (V × V))).filter
    (fun p ↦ G.Adj p.1.1 p.1.2 ∧ G.Adj p.2.1 p.2.2 ∧ s(p.1.1, p.1.2) ≠ s(p.2.1, p.2.2))
  let openBalls : Set ℂ := ⋃ w : V, Metric.ball (z w) δ₁
  have hopenBalls : IsOpen openBalls := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hep_d : ∀ p ∈ epairs, ∃ d > 0,
      ∀ x ∈ segSet (z p.1.1) (z p.1.2) \ openBalls,
      ∀ y ∈ segSet (z p.2.1) (z p.2.2) \ openBalls, d ≤ dist x y := by
    intro p hp
    obtain ⟨h1, h2, hne⟩ := (Finset.mem_filter.mp hp).2
    have hcomp1 : IsCompact (segSet (z p.1.1) (z p.1.2) \ openBalls) :=
      (isCompact_segSet _ _).diff hopenBalls
    have hcomp2 : IsCompact (segSet (z p.2.1) (z p.2.2) \ openBalls) :=
      (isCompact_segSet _ _).diff hopenBalls
    have hdisj : Disjoint (segSet (z p.1.1) (z p.1.2) \ openBalls)
        (segSet (z p.2.1) (z p.2.2) \ openBalls) := by
      rw [Set.disjoint_left]
      rintro x ⟨⟨t₁, ⟨ht10, ht11⟩, rfl⟩, hx_not⟩ ⟨⟨t₂, ⟨ht20, ht21⟩, hx2⟩, _⟩
      have hnot_v : ∀ w : V, seg (z p.1.1) (z p.1.2) t₁ ≠ z w := fun w heq ↦
        hx_not (Set.mem_iUnion.mpr ⟨w, by rw [heq]; exact Metric.mem_ball_self hδ₁_pos⟩)
      have ht1_mem : t₁ ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht10 fun h0 ↦ hnot_v p.1.1 (by rw [← h0, seg_zero]),
                lt_of_le_of_ne ht11 fun h1 ↦ hnot_v p.1.2 (by rw [h1, seg_one])⟩
      have ht2_mem : t₂ ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht20 fun h0 ↦ hnot_v p.2.1 (by rw [← hx2, ← h0, seg_zero]),
                lt_of_le_of_ne ht21 fun h1 ↦ hnot_v p.2.2 (by rw [← hx2, h1, seg_one])⟩
      exact Set.disjoint_left.mp (hdisj_Ioo h1 h2 hne) ⟨t₁, ht1_mem, rfl⟩ ⟨t₂, ht2_mem, hx2⟩
    exact exists_pos_dist_of_disjoint_compact hcomp1 hcomp2 hdisj
  have hex_δ₂ : ∃ δ₂ > 0, ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ t₁ t₂ : I,
        (∀ w : V, (edgePath h₁ t₁).1 ∉ Metric.ball w.1.1 δ₁) →
        (∀ w : V, (edgePath h₂ t₂).1 ∉ Metric.ball w.1.1 δ₁) →
        δ₂ ≤ dist (edgePath h₁ t₁).1 (edgePath h₂ t₂).1 := by
    by_cases hne : epairs.Nonempty
    · choose f hf_pos hf_le using fun p (hp : p ∈ epairs) ↦ hep_d p hp
      let g : ((V × V) × (V × V)) → ℝ := fun p ↦ if hp : p ∈ epairs then f p hp else 1
      obtain ⟨p₀, hp₀, hp₀_min⟩ := epairs.exists_min_image g hne
      refine ⟨g p₀, by simp only [g, hp₀, ↓reduceDIte]; exact hf_pos p₀ hp₀, ?_⟩
      intro u₁ v₁ u₂ v₂ h₁ h₂ hne_e t₁ t₂ hout₁ hout₂
      have hp : ((u₁, v₁), (u₂, v₂)) ∈ epairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂, hne_e⟩
      have hle := hp₀_min _ hp
      simp only [g, hp, ↓reduceDIte] at hle
      have hmem1 : planeToComplex (edgePath h₁ t₁).1 ∈ segSet (z u₁) (z v₁) \ openBalls := by
        refine ⟨⟨t₁.1, t₁.2, by simp [edgePath, euclidSegPath, z, toC]⟩, fun hm ↦ ?_⟩
        rcases Set.mem_iUnion.mp hm with ⟨w, hw⟩
        rw [Metric.mem_ball, show z w = planeToComplex w.1.1 from rfl,
          planeToComplex.dist_map] at hw
        exact hout₁ w hw
      have hmem2 : planeToComplex (edgePath h₂ t₂).1 ∈ segSet (z u₂) (z v₂) \ openBalls := by
        refine ⟨⟨t₂.1, t₂.2, by simp [edgePath, euclidSegPath, z, toC]⟩, fun hm ↦ ?_⟩
        rcases Set.mem_iUnion.mp hm with ⟨w, hw⟩
        rw [Metric.mem_ball, show z w = planeToComplex w.1.1 from rfl,
          planeToComplex.dist_map] at hw
        exact hout₂ w hw
      have hdist_eq : dist (planeToComplex (edgePath h₁ t₁).1)
          (planeToComplex (edgePath h₂ t₂).1) = dist (edgePath h₁ t₁).1 (edgePath h₂ t₂).1 :=
        planeToComplex.dist_map _ _
      rw [← hdist_eq]
      exact hle.trans (hf_le _ hp _ hmem1 _ hmem2)
    · exact ⟨1, one_pos, fun u₁ v₁ u₂ v₂ h₁ h₂ hne_e ↦ (hne ⟨((u₁, v₁), (u₂, v₂)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂, hne_e⟩⟩).elim⟩
  obtain ⟨δ₂, hδ₂_pos, hext_sep⟩ := hex_δ₂
  exact ⟨⟨V, hP_sub_V, G, edgePath, fun u v _ ↦ euclidSegPath_isShortest u.1 v.1, hPlan,
    shortestWalk, shortestWalk_length, δ₁, δ₂, hδ₁_pos, hδ₂_pos, hballs_disj,
    hball_avoids, hext_sep⟩⟩

/-! ### 2. Concrete Non-Degenerate 4-Disk Configuration ($K_3 \sqcup K_1$) and Joint Witnesses -/

/-- Helper constructing a point in `(Set.univ : Set Plane)` from Cartesian coordinates `(x, y)`. -/
noncomputable def planePt (x y : ℝ) : (Set.univ : Set Plane) :=
  ⟨planeToComplex.symm ⟨x, y⟩, trivial⟩

private lemma euclid_dist_planePt (x₁ y₁ x₂ y₂ : ℝ) :
    euclideanShortestPathMetric.dist (planePt x₁ y₁) (planePt x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  change dist (planeToComplex.symm ⟨x₁, y₁⟩) (planeToComplex.symm ⟨x₂, y₂⟩) = _
  rw [LinearIsometryEquiv.dist_map, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  congr 1; simp [sq]

/-- Concrete non-degenerate 4-disk family in `euclideanShortestPathMetric`:
- `D 0`: center `(0, 0)`, radius `1`
- `D 1`: center `(1, 0)`, radius `1`
- `D 2`: center `(0, 1)`, radius `1`
- `D 3`: center `(5, 5)`, radius `1`

Its intersection graph is $K_3 \sqcup K_1$ (a triangle `{0, 1, 2}` plus an isolated disk `3`):
neither empty, nor complete, nor bipartite (`χ = 3`). -/
noncomputable def witnessDisks : Fin 4 → GeodesicDisk euclideanShortestPathMetric
  | 0 => ⟨planePt 0 0, 1, zero_le_one⟩
  | 1 => ⟨planePt 1 0, 1, zero_le_one⟩
  | 2 => ⟨planePt 0 1, 1, zero_le_one⟩
  | 3 => ⟨planePt 5 5, 1, zero_le_one⟩

lemma witnessDisks_adj_01 : (diskIntersectionGraph witnessDisks).Adj 0 1 := by
  rw [diskIntersectionGraph_adj]
  refine ⟨by decide, ⟨planePt 0 0, ?_, ?_⟩⟩
  · simp [witnessDisks, euclid_dist_planePt]
  · simp [witnessDisks, euclid_dist_planePt]

lemma witnessDisks_adj_02 : (diskIntersectionGraph witnessDisks).Adj 0 2 := by
  rw [diskIntersectionGraph_adj]
  refine ⟨by decide, ⟨planePt 0 0, ?_, ?_⟩⟩
  · simp [witnessDisks, euclid_dist_planePt]
  · simp [witnessDisks, euclid_dist_planePt]

lemma witnessDisks_adj_12 : (diskIntersectionGraph witnessDisks).Adj 1 2 := by
  rw [diskIntersectionGraph_adj]
  refine ⟨by decide, ⟨planePt 0 0, ?_, ?_⟩⟩
  · simp [witnessDisks, euclid_dist_planePt]
  · simp [witnessDisks, euclid_dist_planePt]

lemma witnessDisks_not_adj_03 : ¬ (diskIntersectionGraph witnessDisks).Adj 0 3 := by
  rw [diskIntersectionGraph_adj]
  rintro ⟨_, hne⟩
  have hle := GeodesicDisk.dist_centers_le_of_inter_nonempty hne
  simp only [witnessDisks, euclid_dist_planePt] at hle
  have h50 : Real.sqrt 50 ≤ 2 := by convert hle using 2 <;> norm_num
  have hsq : (50 : ℝ) ≤ 4 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 50)
    nlinarith [Real.sqrt_nonneg 50]
  linarith

lemma witnessDisks_not_adj_13 : ¬ (diskIntersectionGraph witnessDisks).Adj 1 3 := by
  rw [diskIntersectionGraph_adj]
  rintro ⟨_, hne⟩
  have hle := GeodesicDisk.dist_centers_le_of_inter_nonempty hne
  simp only [witnessDisks, euclid_dist_planePt] at hle
  have h41 : Real.sqrt 41 ≤ 2 := by convert hle using 2 <;> norm_num
  have hsq : (41 : ℝ) ≤ 4 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)
    nlinarith [Real.sqrt_nonneg 41]
  linarith

lemma witnessDisks_not_adj_23 : ¬ (diskIntersectionGraph witnessDisks).Adj 2 3 := by
  rw [diskIntersectionGraph_adj]
  rintro ⟨_, hne⟩
  have hle := GeodesicDisk.dist_centers_le_of_inter_nonempty hne
  simp only [witnessDisks, euclid_dist_planePt] at hle
  have h41 : Real.sqrt 41 ≤ 2 := by convert hle using 2 <;> norm_num
  have hsq : (41 : ℝ) ≤ 4 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)
    nlinarith [Real.sqrt_nonneg 41]
  linarith

lemma witnessDisks_not_twoColorable :
    ¬ Nonempty ((diskIntersectionGraph witnessDisks).Coloring (Fin 2)) := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid witnessDisks_adj_01
  have h02 : c 0 ≠ c 2 := c.valid witnessDisks_adj_02
  have h12 : c 1 ≠ c 2 := c.valid witnessDisks_adj_12
  have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
  omega

lemma witnessDisks_threeColorable :
    Nonempty ((diskIntersectionGraph witnessDisks).Coloring (Fin 3)) := by
  refine ⟨SimpleGraph.Coloring.mk (fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0) ?_⟩
  intro u v huv
  fin_cases u <;> fin_cases v
  all_goals first
    | exact (huv.ne rfl).elim
    | decide
    | exact (witnessDisks_not_adj_03 huv).elim
    | exact (witnessDisks_not_adj_03 huv.symm).elim

lemma witnessDisks_edist_03 : (diskIntersectionGraph witnessDisks).edist 0 3 = ⊤ := by
  apply SimpleGraph.edist_eq_top_of_not_reachable
  rintro ⟨w⟩
  have hstay : ∀ {a b : Fin 4} (p : (diskIntersectionGraph witnessDisks).Walk a b),
      a ≠ 3 → b ≠ 3 := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons u v _ huv _ ih =>
      intro hu
      apply ih
      intro hv3; subst hv3
      fin_cases u
      · exact witnessDisks_not_adj_03 huv
      · exact witnessDisks_not_adj_13 huv
      · exact witnessDisks_not_adj_23 huv
      · exact hu rfl
  exact hstay w (by decide) rfl

/-- Joint non-degenerate witness for **Lemma 2.7**: `witnessDisks` admits
a proper path set in `ℂ ≃ ℝ²`. -/
theorem witness_lemma_2_7 :
    ∃ (ν : Fin 4 → ℂ) (γ : ∀ ⦃i j : Fin 4⦄,
      (diskIntersectionGraph witnessDisks).Adj i j → _root_.Path (ν i) (ν j)),
      IsProperPathSet (diskIntersectionGraph witnessDisks) ν γ := by
  let P : Finset (Set.univ : Set Plane) :=
    Finset.univ.image (fun i : Fin 4 ↦ (witnessDisks i).center)
  have hP : ∀ i : Fin 4, (witnessDisks i).center ∈ P := fun i ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨W⟩ := euclideanShortestPathMetric_isWellBehaved P
  obtain ⟨ν, γ, hprop, _⟩ := lemma_2_7_perturb witnessDisks P hP W
  exact ⟨ν, γ, hprop⟩

/-- Joint non-degenerate witness for **Proposition 2.3** on `witnessDisks`. -/
theorem witness_proposition_2_3 :
    ∃ (C : ℝ) (S : Finset (Finset (Fin 4))),
      0 < C ∧ IsBalancedCliqueSeparator (diskIntersectionGraph witnessDisks) S ∧
      (S.card : ℝ) ≤ C * (4 : ℝ) ^ ((4 : ℝ) / 5) := by
  obtain ⟨C, hC, hall⟩ := proposition_2_3_separator
  obtain ⟨S, hsep, hcard⟩ := hall euclideanShortestPathMetric_isWellBehaved witnessDisks
  exact ⟨C, S, hC, hsep, by simpa using hcard⟩

/-- Joint non-degenerate witness for **Theorem 2.5** on `witnessDisks`
with `ε = 1 / 4`. -/
theorem witness_theorem_2_5 :
    ∃ (C : ℝ) (S : Finset (Finset (Fin 4))),
      0 < C ∧ IsBalancedCliqueSeparator (diskIntersectionGraph witnessDisks) S ∧
      (S.card : ℝ) ≤ C * (4 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 4) := by
  obtain ⟨C, hC, hall⟩ := theorem_2_5_separator (ε := (1 : ℝ) / 4) (by norm_num)
  obtain ⟨S, hsep, hcard⟩ := hall euclideanShortestPathMetric_isWellBehaved witnessDisks
  exact ⟨C, S, hC, hsep, by simpa using hcard⟩

/-- Joint non-degenerate witness for **Corollary 2.6** on `witnessDisks` (`ε = 1 / 4`):
`solveQColoring` finds a valid 3-coloring and rejects 2-coloring within the sub-exponential step
bound. -/
theorem witness_corollary_2_6 :
    ∃ (K₂ K₃ : ℝ) (T₂ T₃ : CliqueSeparatorTree (diskIntersectionGraph witnessDisks) Finset.univ),
      0 < K₂ ∧ 0 < K₃ ∧
      solveQColoring (q := 2) (by decide) T₂ = none ∧
      (solveQColoring (q := 3) (by decide) T₃).isSome ∧
      (listColoringSteps 2 T₂ : ℝ) ≤ (2 : ℝ) ^ (K₂ * (4 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 4)) ∧
      (listColoringSteps 3 T₃ : ℝ) ≤ (2 : ℝ) ^ (K₃ * (4 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 4)) := by
  obtain ⟨K₂, hK₂, hall₂⟩ := corollary_2_6_q_coloring (q := 2) (by decide) (ε := (1 : ℝ) / 4)
    (by norm_num)
  obtain ⟨K₃, hK₃, hall₃⟩ := corollary_2_6_q_coloring (q := 3) (by decide) (ε := (1 : ℝ) / 4)
    (by norm_num)
  obtain ⟨T₂, hiff₂, hst₂⟩ := hall₂ euclideanShortestPathMetric_isWellBehaved witnessDisks
  obtain ⟨T₃, hiff₃, hst₃⟩ := hall₃ euclideanShortestPathMetric_isWellBehaved witnessDisks
  have hnone₂ : solveQColoring (q := 2) (by decide) T₂ = none := by
    rw [← Option.not_isSome_iff_eq_none]
    exact fun hs ↦ witnessDisks_not_twoColorable (hiff₂.mp hs)
  have hsome₃ : (solveQColoring (q := 3) (by decide) T₃).isSome :=
    hiff₃.mpr witnessDisks_threeColorable
  exact ⟨K₂, K₃, T₂, T₃, hK₂, hK₃, hnone₂, hsome₃, by simpa using hst₂, by simpa using hst₃⟩

/-- Joint non-degenerate witness for **Theorem 3.1** on `witnessDisks` (`ε = 1 / 4`):
the distance oracle reports `d* ≤ 1` for the adjacent pair `(0, 1)` and `d* = ⊤` for the
unreachable pair `(0, 3)`. -/
theorem witness_theorem_3_1 :
    ∃ (C₁ C₂ : ℝ) (O : DistanceOracle (diskIntersectionGraph witnessDisks) Finset.univ),
      0 < C₁ ∧ 0 < C₂ ∧
      (oracleStorage O : ℝ) ≤ C₁ * (4 : ℝ) ^ ((7 : ℝ) / 4 + (1 : ℝ) / 4) ∧
      (oracleQuerySteps O 0 1 : ℝ) ≤ C₂ * (4 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 4) ∧
      oracleQuery O 0 1 ≤ 1 ∧ oracleQuery O 0 3 = ⊤ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hall⟩ := theorem_3_1_distance_oracle (ε := (1 : ℝ) / 4) (by norm_num)
  obtain ⟨O, hst, hq⟩ := hall euclideanShortestPathMetric_isWellBehaved witnessDisks
  obtain ⟨hq01_st, hq01_lb, _⟩ := hq 0 1
  obtain ⟨_, _, hq03_ub⟩ := hq 0 3
  have hed01 : (diskIntersectionGraph witnessDisks).edist 0 1 = 1 :=
    SimpleGraph.edist_eq_one_iff_adj.mpr witnessDisks_adj_01
  have hq01_le1 : oracleQuery O 0 1 ≤ 1 := by rwa [hed01] at hq01_lb
  have hq03_top : oracleQuery O 0 3 = ⊤ := by
    rw [witnessDisks_edist_03] at hq03_ub
    by_contra hne
    rcases WithTop.ne_top_iff_exists.mp hne with ⟨n, hn⟩
    rw [← hn] at hq03_ub
    exact (WithTop.coe_lt_top (n + 1)).not_ge hq03_ub
  exact ⟨C₁, C₂, O, hC₁, hC₂, by simpa using hst, by simpa using hq01_st, hq01_le1, hq03_top⟩

end Witnesses

end

end Papers.arxiv_2403_04905
