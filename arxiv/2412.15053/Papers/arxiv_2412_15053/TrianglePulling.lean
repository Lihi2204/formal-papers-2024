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

public import Papers.arxiv_2412_15053.DualTree

import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Basic visibility topology and triangle-pulling base lemmas

Establishes closedness, compactness, filled-hull closure, and visibility convexity of `V(P, q)`
and `C(P, S)`, together with exact barycentric coordinates and the base triangle-inclusion lemma
used for polygonal geodesic shortening.

## Main results

* `Papers.arxiv_2412_15053.isClosed_sees`, `Papers.arxiv_2412_15053.isCompact_coveringRegion`
* `Papers.arxiv_2412_15053.filledHull_coveringRegion_eq_self`
* `Papers.arxiv_2412_15053.segment_subset_coveringRegion_of_sees`
* `Papers.arxiv_2412_15053.convex_kernel`
* `Papers.arxiv_2412_15053.triangle_subset_polyRegion_of_no_vertices`
-/

public section

namespace Papers.arxiv_2412_15053

open Set Topology

/-- Mutual visibility in a simple polygon is a closed relation on `ℂ × ℂ`. -/
theorem isClosed_sees {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) :
    IsClosed {p : ℂ × ℂ | Sees poly p.1 p.2} := by
  have heq : {p : ℂ × ℂ | Sees poly p.1 p.2} =
      ⋂ s ∈ Icc (0 : ℝ) 1, (fun p : ℂ × ℂ => (1 - s) • p.1 + s • p.2) ⁻¹' polyRegion poly := by
    ext ⟨a, b⟩
    simp only [mem_ofPred_eq, sees_iff, mem_iInter, mem_preimage]
    constructor
    · intro h s hs'
      exact h (segment_eq_image ℝ a b ▸ ⟨s, hs', rfl⟩)
    · intro h x hx
      rw [segment_eq_image] at hx
      obtain ⟨s, hs', rfl⟩ := hx
      exact h s hs'
  rw [heq]
  exact isClosed_biInter fun s _ => (isClosed_polyRegion hs).preimage (by fun_prop)

/-- The visibility region `V(P, q)` of a point in a simple polygon is closed. -/
theorem isClosed_visibilityRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (q : ℂ) : IsClosed (visibilityRegion poly q) := by
  have heq : visibilityRegion poly q =
      (fun p : ℂ => (q, p)) ⁻¹' {z : ℂ × ℂ | Sees poly z.1 z.2} := by
    ext p; simp [mem_visibilityRegion_iff]
  rw [heq]
  exact (isClosed_sees hs).preimage (by fun_prop)

/-- Every visibility region `V(P, q)` is contained in `polyRegion poly`. -/
theorem visibilityRegion_subset_polyRegion {n : ℕ} (poly : Polygon ℂ n) (q : ℂ) :
    visibilityRegion poly q ⊆ polyRegion poly :=
  fun _ hp => (mem_visibilityRegion_iff.mp hp).right_mem

/-- The visibility region `V(P, q)` in a simple polygon is compact. -/
theorem isCompact_visibilityRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (q : ℂ) : IsCompact (visibilityRegion poly q) :=
  (isCompact_polyRegion hs).of_isClosed_subset (isClosed_visibilityRegion hs q)
    (visibilityRegion_subset_polyRegion poly q)

/-- The covering region `C(P, S)` of any set `S` in a simple polygon is closed. -/
theorem isClosed_coveringRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (S : Set ℂ) : IsClosed (coveringRegion poly S) := by
  have heq : coveringRegion poly S = polyRegion poly ∩ ⋂ x ∈ S, visibilityRegion poly x := by
    ext g
    simp only [mem_coveringRegion_iff, mem_inter_iff, mem_iInter, mem_visibilityRegion_iff]
    exact ⟨fun ⟨hg, h⟩ => ⟨hg, fun x hx => (h x hx).symm⟩,
      fun ⟨hg, h⟩ => ⟨hg, fun x hx => (h x hx).symm⟩⟩
  rw [heq]
  exact (isClosed_polyRegion hs).inter (isClosed_biInter fun x _ => isClosed_visibilityRegion hs x)

/-- The covering region `C(P, S)` is contained in `polyRegion poly`. -/
theorem coveringRegion_subset_polyRegion {n : ℕ} (poly : Polygon ℂ n) (S : Set ℂ) :
    coveringRegion poly S ⊆ polyRegion poly :=
  fun _ hg => (mem_coveringRegion_iff.mp hg).1

/-- The covering region `C(P, S)` of any set `S` in a simple polygon is compact. -/
theorem isCompact_coveringRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    (S : Set ℂ) : IsCompact (coveringRegion poly S) :=
  (isCompact_polyRegion hs).of_isClosed_subset (isClosed_coveringRegion hs S)
    (coveringRegion_subset_polyRegion poly S)

/-- Every visibility region `V(P, q)` (`q ∈ polyRegion poly`) has no holes: its filled hull equals
itself. -/
theorem filledHull_visibilityRegion_eq_self {n : ℕ} {poly : Polygon ℂ n} {q : ℂ}
    (hq : q ∈ polyRegion poly) :
    TauCeti.filledHull (visibilityRegion poly q) = visibilityRegion poly q := by
  refine Subset.antisymm ?_ TauCeti.subset_filledHull
  intro z hz
  by_contra hnot
  have hzq : z ≠ q := fun heq => hnot (by
    subst heq; exact mem_visibilityRegion_iff.mpr (sees_self_iff.mpr hq))
  let R : Set ℂ := {w | ∃ t : ℝ, 1 ≤ t ∧ w = q + t • (z - q)}
  have hR_sub : R ⊆ (visibilityRegion poly q)ᶜ := by
    rintro w ⟨t, ht, rfl⟩ hw
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hz_seg : z ∈ segment ℝ q (q + t • (z - q)) := by
      rw [segment_eq_image']
      refine ⟨1 / t, ⟨by positivity, (div_le_one htpos).mpr ht⟩, ?_⟩
      dsimp only
      rw [add_sub_cancel_left, smul_smul, one_div_mul_cancel htpos.ne', one_smul]
      abel
    have hseg : segment ℝ q z ⊆ segment ℝ q (q + t • (z - q)) :=
      (convex_segment q (q + t • (z - q))).segment_subset (left_mem_segment ℝ _ _) hz_seg
    exact hnot (mem_visibilityRegion_iff.mpr
      (sees_iff.mpr (hseg.trans (mem_visibilityRegion_iff.mp hw).segment_subset)))
  have hR_conn : IsPreconnected R := by
    have hR_img : R = (fun t : ℝ => q + t • (z - q)) '' Ici 1 := by
      ext w; simp [R, eq_comm]
    rw [hR_img]
    exact (convex_Ici (1 : ℝ)).isPreconnected.image _ (by fun_prop)
  have hzR : z ∈ R := ⟨1, le_rfl, by simp⟩
  have hR_cc : R ⊆ connectedComponentIn (visibilityRegion poly q)ᶜ z :=
    hR_conn.subset_connectedComponentIn hzR hR_sub
  have hbdd : Bornology.IsBounded R := (TauCeti.mem_filledHull_iff.mp hz).subset hR_cc
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall q
  have hnorm : 0 < ‖z - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzq)
  set t₀ : ℝ := max 1 (M / ‖z - q‖ + 1)
  have ht₀ : q + t₀ • (z - q) ∈ R := ⟨t₀, le_max_left _ _, rfl⟩
  have hdist : dist (q + t₀ • (z - q)) q ≤ M := Metric.mem_closedBall.mp (hM ht₀)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))] at hdist
  have : M / ‖z - q‖ + 1 ≤ t₀ := le_max_right _ _
  have : t₀ * ‖z - q‖ ≥ (M / ‖z - q‖ + 1) * ‖z - q‖ := by
    exact mul_le_mul_of_nonneg_right this hnorm.le
  rw [add_mul, div_mul_cancel₀ _ hnorm.ne', one_mul] at this
  linarith

/-- Every covering region `C(P, S)` (`S ⊆ polyRegion poly`) equals its own filled hull (no holes).
-/
theorem filledHull_coveringRegion_eq_self {n : ℕ} {poly : Polygon ℂ n} {S : Set ℂ}
    (hS : S ⊆ polyRegion poly) :
    TauCeti.filledHull (coveringRegion poly S) = coveringRegion poly S := by
  refine Subset.antisymm ?_ TauCeti.subset_filledHull
  intro g hg
  rw [mem_coveringRegion_iff]
  refine ⟨filledHull_subset_polyRegion (coveringRegion_subset_polyRegion poly S) hg, fun x hx => ?_⟩
  have hsub : coveringRegion poly S ⊆ visibilityRegion poly x := fun y hy =>
    mem_visibilityRegion_iff.mpr ((mem_coveringRegion_iff.mp hy).2 x hx).symm
  have hgV := TauCeti.filledHull_mono hsub hg
  rw [filledHull_visibilityRegion_eq_self (hS hx)] at hgV
  exact (mem_visibilityRegion_iff.mp hgV).symm

/-- **Visibility convexity of covering regions**: if `p, q ∈ C(P, S)` see each other in `poly`,
then the entire closed segment `[p, q]` lies in `C(P, S)`. -/
theorem segment_subset_coveringRegion_of_sees {n : ℕ} {poly : Polygon ℂ n} {S : Set ℂ} {p q : ℂ}
    (hp : p ∈ coveringRegion poly S) (hq : q ∈ coveringRegion poly S) (hpq : Sees poly p q) :
    segment ℝ p q ⊆ coveringRegion poly S := by
  intro z hz
  rw [mem_coveringRegion_iff]
  refine ⟨hpq.segment_subset hz, fun x hx => ?_⟩
  have htri : convexHull ℝ ({p, q, x} : Set ℂ) ⊆ polyRegion poly :=
    convexHull_triangle_subset_polyRegion hpq ((mem_coveringRegion_iff.mp hq).2 x hx)
      ((mem_coveringRegion_iff.mp hp).2 x hx).symm
  have hz_tri : z ∈ convexHull ℝ ({p, q, x} : Set ℂ) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) hz
  exact sees_iff.mpr (((convex_convexHull ℝ _).segment_subset hz_tri
    (subset_convexHull ℝ _ (by simp))).trans htri)

/-- The kernel of any simple polygon is convex. -/
theorem convex_kernel {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) :
    Convex ℝ (kernel poly) := by
  rw [convex_iff_segment_subset]
  intro p hp q hq
  have hp_bd := (mem_kernel_iff_sees_boundary hs).mp hp
  have hq_bd := (mem_kernel_iff_sees_boundary hs).mp hq
  have hpq : Sees poly p q := (mem_kernel_iff.mp hp).2 q hq_bd.1
  have hsub := segment_subset_coveringRegion_of_sees
    (mem_coveringRegion_iff.mpr hp_bd) (mem_coveringRegion_iff.mpr hq_bd) hpq
  intro z hz
  exact (mem_kernel_iff_sees_boundary hs).mpr (mem_coveringRegion_iff.mp (hsub hz))

/-! ### Triangle-pulling shortcut lemma in a simple CCW polygon -/

/-- Exact barycentric coordinates `(λ_u, λ_v, λ_w)` for any `x ∈ convexHull ℝ {u, v, w}` when
`orient u v w ≠ 0`. -/
theorem barycentric_of_mem_convexHull_triple {u v w x : ℂ} (hdet : orient u v w ≠ 0)
    (hx : x ∈ convexHull ℝ ({u, v, w} : Set ℂ)) :
    let d := orient u v w
    let lu := orient x v w / d
    let lv := orient u x w / d
    let lw := orient u v x / d
    0 ≤ lu ∧ 0 ≤ lv ∧ 0 ≤ lw ∧ lu + lv + lw = 1 ∧ lu • u + lv • v + lw • w = x := by
  intro d lu lv lw
  rw [convexHull_insert (by simp : ({v, w} : Set ℂ).Nonempty), convexHull_pair] at hx
  obtain ⟨y, hy, r, s, hr, hs, hrs, rfl⟩ := by
    simpa only [convexJoin_singleton_left, mem_iUnion] using hx
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hy
  have hcomb : r • u + s • (p • v + q • w) = r • u + (s * p) • v + (s * q) • w := by
    rw [smul_add, mul_smul, mul_smul, add_assoc]
  have hsum : r + s * p + s * q = 1 := by
    calc r + s * p + s * q = r + s * (p + q) := by ring
      _ = r + s * 1 := by rw [hpq]
      _ = 1 := by linarith
  have hlu : lu = r := by
    dsimp only [lu, d]
    rw [hcomb]
    have hnum : orient (r • u + (s * p) • v + (s * q) • w) v w = r * orient u v w := by
      simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have : r = 1 - s * p - s * q := by linarith
      rw [this]; ring
    rw [hnum, mul_div_cancel_right₀ _ hdet]
  have hlv : lv = s * p := by
    dsimp only [lv, d]
    rw [hcomb]
    have hnum : orient u (r • u + (s * p) • v + (s * q) • w) w = (s * p) * orient u v w := by
      simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have : r = 1 - s * p - s * q := by linarith
      rw [this]; ring
    rw [hnum, mul_div_cancel_right₀ _ hdet]
  have hlw : lw = s * q := by
    dsimp only [lw, d]
    rw [hcomb]
    have hnum : orient u v (r • u + (s * p) • v + (s * q) • w) = (s * q) * orient u v w := by
      simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have : r = 1 - s * p - s * q := by linarith
      rw [this]; ring
    rw [hnum, mul_div_cancel_right₀ _ hdet]
  rw [hlu, hlv, hlw, ← hcomb]
  exact ⟨hr, mul_nonneg hs hp, mul_nonneg hs hq, hsum, rfl⟩

/-- Existential form of barycentric coordinates in a non-degenerate triangle. -/
theorem exists_barycentric_of_mem_convexHull_triple {u v w x : ℂ} (hdet : orient u v w ≠ 0)
    (hx : x ∈ convexHull ℝ ({u, v, w} : Set ℂ)) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ a • u + b • v + c • w = x := by
  obtain ⟨h1, h2, h3, hsum, hcomb⟩ := barycentric_of_mem_convexHull_triple hdet hx
  exact ⟨_, _, _, h1, h2, h3, hsum, hcomb⟩

/-- A point `x` lies in `interior (convexHull ℝ {u, v, w})` iff all three barycentric coordinates
are strictly positive (when `orient u v w ≠ 0`). -/
theorem mem_interior_convexHull_triple_iff {u v w x : ℂ} (hdet : orient u v w ≠ 0) :
    x ∈ interior (convexHull ℝ ({u, v, w} : Set ℂ)) ↔
      0 < orient x v w / orient u v w ∧
      0 < orient u x w / orient u v w ∧
      0 < orient u v x / orient u v w := by
  let f1 : ℂ → ℝ := fun z => orient z v w / orient u v w
  let f2 : ℂ → ℝ := fun z => orient u z w / orient u v w
  let f3 : ℂ → ℝ := fun z => orient u v z / orient u v w
  have hf1 : Continuous f1 := by
    dsimp only [f1]; simp only [orient_eq_cross, cross_eq_re_im]; fun_prop
  have hf2 : Continuous f2 := by
    dsimp only [f2]; simp only [orient_eq_cross, cross_eq_re_im]; fun_prop
  have hf3 : Continuous f3 := by
    dsimp only [f3]; simp only [orient_eq_cross, cross_eq_re_im]; fun_prop
  constructor
  · intro hx
    obtain ⟨h1, h2, h3, hsum, hcomb⟩ :=
      barycentric_of_mem_convexHull_triple hdet (interior_subset hx)
    have hne0 : ∀ {a : ℝ}, 0 ≤ a → a ≠ 0 → 0 < a := fun h hne => lt_of_le_of_ne h hne.symm
    have hnot_seg : x ∉ segment ℝ u v ∪ segment ℝ v w ∪ segment ℝ w u := by
      intro hmem
      have hfr : ∀ {a b c : ℂ}, orient a b c ≠ 0 → ({u, v, w} : Set ℂ) = {a, b, c} →
          segment ℝ a b ⊆ frontier (convexHull ℝ ({u, v, w} : Set ℂ)) := by
        intro a b c hdet_abc hset_eq z hz
        have hba : b - a ≠ 0 :=
          sub_ne_zero.mpr fun h => hdet_abc (by rw [h]; simp only [orient_eq_cross]; simp)
        refine ⟨subset_closure (by
          rw [hset_eq]
          exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp)) hz), fun hint => ?_⟩
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hint
        let dir : ℂ := if 0 < orient a b c then -(Complex.I * (b - a)) else Complex.I * (b - a)
        have hnorm_dir : ‖dir‖ = ‖b - a‖ := by
          dsimp only [dir]; split_ifs <;> simp
        have hdir_pos : 0 < ‖dir‖ := by rw [hnorm_dir]; exact norm_pos_iff.mpr hba
        set t := r / (2 * ‖dir‖)
        have htpos : 0 < t := div_pos hr (mul_pos two_pos hdir_pos)
        have hmem_ball : z + t • dir ∈ Metric.ball z r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos htpos]
          have hne : ‖dir‖ ≠ 0 := hdir_pos.ne'
          dsimp only [t]; field_simp [hne]; linarith
        have hmem_tri : z + t • dir ∈ convexHull ℝ ({a, b, c} : Set ℂ) :=
          hset_eq ▸ interior_subset (hball hmem_ball)
        obtain ⟨_, _, hlc, _, _⟩ := barycentric_of_mem_convexHull_triple hdet_abc hmem_tri
        have hcross_z : orient a b z = 0 := by
          obtain ⟨p', q', _, _, hpq', rfl⟩ := hz
          simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have : p' = 1 - q' := by linarith
          rw [this]; ring
        have hcross_step : orient a b (z + t • dir) = t * cross (b - a) dir := by
          simp only [orient_eq_cross]
          have hsub : z + t • dir - a = (z - a) + t • dir := by abel
          rw [hsub, cross_add_right, cross_smul_right]
          change orient a b z + t * cross (b - a) dir = _
          rw [hcross_z, zero_add]
        have hneg : orient a b (z + t • dir) / orient a b c < 0 := by
          rw [hcross_step]
          dsimp only [dir]
          split_ifs with hpos
          · rw [cross_neg_right, cross_I_mul_right]
            exact div_neg_of_neg_of_pos
              (mul_neg_of_pos_of_neg htpos (neg_lt_zero.mpr (Complex.normSq_pos.mpr hba))) hpos
          · rw [cross_I_mul_right]
            exact div_neg_of_pos_of_neg
              (mul_pos htpos (Complex.normSq_pos.mpr hba))
              (lt_of_le_of_ne (not_lt.mp hpos) hdet_abc)
        linarith
      rcases hmem with (h | h) | h
      · exact (hfr hdet rfl h).2 hx
      · exact (hfr (by rwa [orient_cyclic] at hdet) (by ext q; simp; tauto) h).2 hx
      · exact (hfr (by rw [orient_cyclic]; exact hdet) (by ext q; simp; tauto) h).2 hx
    refine ⟨hne0 h1 fun heq => hnot_seg ?_, hne0 h2 fun heq => hnot_seg ?_,
      hne0 h3 fun heq => hnot_seg ?_⟩
    · rw [heq, zero_smul, zero_add] at hcomb
      exact Or.inl (Or.inr ⟨_, _, h2, h3, by linarith, hcomb⟩)
    · rw [heq, zero_smul, add_zero] at hcomb
      refine Or.inr ?_
      rw [segment_symm]
      exact ⟨_, _, h1, h3, by linarith, hcomb⟩
    · rw [heq, zero_smul, add_zero] at hcomb
      exact Or.inl (Or.inl ⟨_, _, h1, h2, by linarith, hcomb⟩)
  · rintro ⟨h1, h2, h3⟩
    let U : Set ℂ := {z | 0 < f1 z ∧ 0 < f2 z ∧ 0 < f3 z}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const hf1).inter
        ((isOpen_lt continuous_const hf2).inter (isOpen_lt continuous_const hf3))
    have hUsub : U ⊆ convexHull ℝ ({u, v, w} : Set ℂ) := by
      intro z ⟨hz1, hz2, hz3⟩
      have hsumz : f1 z + f2 z + f3 z = 1 := by
        dsimp only [f1, f2, f3]
        have hnum : orient z v w + orient u z w + orient u v z = orient u v w := by
          simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
            Complex.sub_im]; ring
        rw [← add_div, ← add_div, hnum, div_self hdet]
      have hreconst : f1 z • u + f2 z • v + f3 z • w = z := by
        dsimp only [f1, f2, f3]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          field_simp [hdet]; simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
            Complex.sub_im]; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          field_simp [hdet]; simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re,
            Complex.sub_im]; ring
      have h23pos : 0 < f2 z + f3 z := add_pos hz2 hz3
      have hy_seg : (f2 z / (f2 z + f3 z)) • v + (f3 z / (f2 z + f3 z)) • w ∈ segment ℝ v w :=
        ⟨_, _, div_nonneg hz2.le h23pos.le, div_nonneg hz3.le h23pos.le,
          by rw [← add_div, div_self h23pos.ne'], rfl⟩
      rw [convexHull_insert (by simp : ({v, w} : Set ℂ).Nonempty), convexHull_pair]
      simp only [convexJoin_singleton_left, mem_iUnion]
      refine ⟨(f2 z / (f2 z + f3 z)) • v + (f3 z / (f2 z + f3 z)) • w, hy_seg,
        f1 z, f2 z + f3 z, hz1.le, h23pos.le, by linarith, ?_⟩
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23pos.ne',
        mul_div_cancel₀ _ h23pos.ne', ← add_assoc, hreconst]
    exact mem_interior.mpr ⟨U, hUsub, hUopen, ⟨h1, h2, h3⟩⟩

/-- Every point of a non-degenerate triangle `△ u v w` lies in the closure of its interior. -/
theorem convexHull_triple_subset_closure_interior {u v w : ℂ} (hdet : orient u v w ≠ 0) :
    convexHull ℝ ({u, v, w} : Set ℂ) ⊆ closure (interior (convexHull ℝ ({u, v, w} : Set ℂ))) := by
  have hmid : ((1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w) ∈
      interior (convexHull ℝ ({u, v, w} : Set ℂ)) := by
    rw [mem_interior_convexHull_triple_iff hdet]
    have hcalc : ∀ (a b c : ℂ), orient a b c = cross (b - a) (c - a) := fun _ _ _ => rfl
    have h1 : orient ((1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w) v w =
        (1 / 3 : ℝ) * orient u v w := by
      simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have h2 : orient u ((1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w) w =
        (1 / 3 : ℝ) * orient u v w := by
      simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have h3 : orient u v ((1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w) =
        (1 / 3 : ℝ) * orient u v w := by
      simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [h1, h2, h3]
    simp only [mul_div_cancel_right₀ _ hdet]
    norm_num
  have hconv := convex_convexHull ℝ ({u, v, w} : Set ℂ)
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨_, hmid⟩]
  exact subset_closure

private theorem mem_segment_iff_openSegment_or_endpoints {x y z : ℂ}
    (hz : z ∈ segment ℝ x y) : z ∈ openSegment ℝ x y ∨ z = x ∨ z = y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rcases eq_or_lt_of_le ha with rfl | ha'
  · right; right; have : b = 1 := by linarith
    rw [this]; simp
  rcases eq_or_lt_of_le hb with rfl | hb'
  · right; left; have : a = 1 := by linarith
    rw [this]; simp
  left; exact ⟨a, b, ha', hb', hab, rfl⟩

/-- **Triangle-interior pulling lemma**: if `u, v, w ∈ ℂ` are non-collinear, `Sees poly u v`,
`Sees poly v w`, `polyRegion poly` contains an open corner of `interior (△ u v w)` at `v`, and
no vertex of `poly` lies in `△ u v w \ (segment ℝ u w ∪ {v})`, then the entire triangle `△ u v w`
lies in `polyRegion poly`. -/
theorem triangle_subset_polyRegion_of_no_vertices {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (hccw : IsCCW poly)
    {u v w : ℂ} (huv : Sees poly u v) (hvw : Sees poly v w) (hdet : orient u v w ≠ 0)
    (hcorner : ∃ ε > 0, Metric.ball v ε ∩ interior (convexHull ℝ ({u, v, w} : Set ℂ)) ⊆
      polyRegion poly)
    (hno : ∀ i : Fin n, poly i ∈ convexHull ℝ ({u, v, w} : Set ℂ) →
      poly i ∈ segment ℝ u w ∨ poly i = v) :
    convexHull ℝ ({u, v, w} : Set ℂ) ⊆ polyRegion poly := by
  set T := convexHull ℝ ({u, v, w} : Set ℂ)
  obtain ⟨ε, hε, hball_v⟩ := hcorner
  have hcorner_open : IsOpen (Metric.ball v ε ∩ interior T) :=
    Metric.isOpen_ball.inter isOpen_interior
  have hcorner_int : Metric.ball v ε ∩ interior T ⊆ polyInterior poly := by
    rw [polyInterior_eq]
    exact interior_maximal hball_v hcorner_open
  -- First show `interior T` is disjoint from `poly.boundary ℝ`.
  have hdisj : Disjoint (interior T) (poly.boundary ℝ) := by
    rw [Set.disjoint_left]
    intro x hxT hxbd
    obtain ⟨e, hxe⟩ := mem_iUnion.mp hxbd
    rw [Polygon.edgeSet_eq_image_edgePath] at hxe
    obtain ⟨s₀, hs₀, hxs₀⟩ := hxe
    set p₁ := poly e
    set p₂ := poly (nextVertex e)
    have hp₁₂ : p₁ ≠ p₂ := hs.hasNondegenerateEdges e
    have hγ : ∀ s : ℝ, poly.edgePath ℝ e s = (1 - s) • p₁ + s • p₂ := fun s =>
      AffineMap.lineMap_apply_module _ _ _
    have hp₁_not : p₁ ∉ interior T := by
      intro hp₁
      have hmem := hno e (interior_subset hp₁)
      obtain ⟨h1, h2, _⟩ := (mem_interior_convexHull_triple_iff hdet).mp hp₁
      rcases hmem with hseg | hveq
      · obtain ⟨a, b, _, _, hab, hcomb⟩ := hseg
        have h0 : orient u p₁ w = 0 := by
          dsimp only [p₁]; rw [← hcomb]; simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have : a = 1 - b := by linarith
          rw [this]; ring
        rw [h0, zero_div] at h2; linarith
      · dsimp only [p₁] at h1; rw [hveq] at h1
        have : orient v v w = 0 := by simp only [orient_eq_cross]; simp
        rw [this, zero_div] at h1; linarith
    have hp₂_not : p₂ ∉ interior T := by
      intro hp₂
      have hmem := hno (nextVertex e) (interior_subset hp₂)
      obtain ⟨h1, h2, _⟩ := (mem_interior_convexHull_triple_iff hdet).mp hp₂
      rcases hmem with hseg | hveq
      · obtain ⟨a, b, _, _, hab, hcomb⟩ := hseg
        have h0 : orient u p₂ w = 0 := by
          dsimp only [p₂]; rw [← hcomb]; simp only [orient_eq_cross, cross_eq_re_im]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          have : a = 1 - b := by linarith
          rw [this]; ring
        rw [h0, zero_div] at h2; linarith
      · dsimp only [p₂] at h1; rw [hveq] at h1
        have : orient v v w = 0 := by simp only [orient_eq_cross]; simp
        rw [this, zero_div] at h1; linarith
    -- Define the open interval `(sLo, sHi)` where `γ(s) ∈ interior T`.
    let γ : ℝ → ℂ := fun s => (1 - s) • p₁ + s • p₂
    have hγs₀ : γ s₀ ∈ interior T := by dsimp only [γ]; rwa [← hγ, hxs₀]
    let A := {s ∈ Icc (0 : ℝ) 1 | γ s ∈ interior T}
    have hA_ne : A.Nonempty := ⟨s₀, hs₀, hγs₀⟩
    have hA_conv : Convex ℝ A := by
      intro a ha b hb α β hα hβ hαβ
      refine ⟨(convex_Icc (0 : ℝ) 1) ha.1 hb.1 hα hβ hαβ, ?_⟩
      have haff : γ (α • a + β • b) = α • γ a + β • γ b := by
        dsimp only [γ, smul_eq_mul]
        have h1 : 1 - (α * a + β * b) = α * (1 - a) + β * (1 - b) := by linarith
        rw [h1]; module
      rw [haff]
      exact (convex_convexHull ℝ ({u, v, w} : Set ℂ)).interior ha.2 hb.2 hα hβ hαβ
    set sLo := sInf A
    set sHi := sSup A
    have hA_bdd_below : BddBelow A := ⟨0, fun _ h => h.1.1⟩
    have hA_bdd_above : BddAbove A := ⟨1, fun _ h => h.1.2⟩
    have hs_open : IsOpen {s : ℝ | γ s ∈ interior T} :=
      isOpen_interior.preimage (by fun_prop)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hs_open s₀ hγs₀
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 (fun h => hp₁_not (by simpa [γ, ← h] using hγs₀))
    have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀.2 (fun h => hp₂_not (by simpa [γ, h] using hγs₀))
    have hsLo_lt : sLo < s₀ := by
      set s' := max 0 (s₀ - δ / 2)
      have hs'_lt : s' < s₀ := max_lt hs₀_pos (by linarith)
      have hs'_A : s' ∈ A := by
        refine ⟨⟨le_max_left _ _, by linarith [hs₀.2]⟩, hδ_sub ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : s₀ - δ / 2 ≤ s' := le_max_right _ _
        exact ⟨by linarith, by linarith⟩
      exact lt_of_le_of_lt (csInf_le hA_bdd_below hs'_A) hs'_lt
    have hs₀_lt : s₀ < sHi := by
      set s' := min 1 (s₀ + δ / 2)
      have hs'_gt : s₀ < s' := lt_min hs₀_lt1 (by linarith)
      have hs'_A : s' ∈ A := by
        refine ⟨⟨by linarith [hs₀.1], min_le_left _ _⟩, hδ_sub ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : s' ≤ s₀ + δ / 2 := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      exact lt_of_lt_of_le hs'_gt (le_csSup hA_bdd_above hs'_A)
    have hsLo_Icc : sLo ∈ Icc (0 : ℝ) 1 :=
      ⟨le_csInf hA_ne fun _ h => h.1.1, le_trans hsLo_lt.le hs₀.2⟩
    have hsHi_Icc : sHi ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans hs₀.1 hs₀_lt.le, csSup_le hA_ne fun _ h => h.1.2⟩
    have hIoo_sub : Ioo sLo sHi ⊆ A := by
      intro s ⟨h1, h2⟩
      obtain ⟨a, haA, has⟩ := exists_lt_of_csInf_lt hA_ne h1
      obtain ⟨b, hbA, hsb⟩ := exists_lt_of_lt_csSup hA_ne h2
      have hba : 0 < b - a := by linarith
      have hmem : s ∈ segment ℝ a b :=
        ⟨(b - s) / (b - a), (s - a) / (b - a), div_nonneg (by linarith) hba.le,
          div_nonneg (by linarith) hba.le,
          by field_simp [hba.ne']; ring,
          by simp only [smul_eq_mul]; field_simp [hba.ne']; ring⟩
      exact hA_conv.segment_subset haA hbA hmem
    -- Show both `γ sLo` and `γ sHi` lie on `segment ℝ u w`.
    have hend_on_uw : ∀ s ∈ ({sLo, sHi} : Set ℝ), γ s ∈ segment ℝ u w := by
      intro s hs_end
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs_end with rfl | rfl; exacts [hsLo_Icc, hsHi_Icc]
      have hnot_int : γ s ∉ interior T := by
        intro hint
        obtain ⟨δ', hδ', hδ'_sub⟩ := Metric.isOpen_iff.mp hs_open s hint
        rcases hs_end with rfl | rfl
        · have hspos : 0 < sLo := lt_of_le_of_ne hsLo_Icc.1
            (fun h => hp₁_not (by simpa [γ, ← h] using hint))
          set s' := max 0 (sLo - δ' / 2)
          have hs'_lt : s' < sLo := max_lt hspos (by linarith)
          have hs'_A : s' ∈ A := by
            refine ⟨⟨le_max_left _ _, by linarith [hsLo_Icc.2]⟩, hδ'_sub ?_⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have : sLo - δ' / 2 ≤ s' := le_max_right _ _
            exact ⟨by linarith, by linarith⟩
          have : sLo ≤ s' := csInf_le hA_bdd_below hs'_A
          linarith
        · have hslt1 : sHi < 1 := lt_of_le_of_ne hsHi_Icc.2
            (fun h => hp₂_not (by simpa [γ, h] using hint))
          set s' := min 1 (sHi + δ' / 2)
          have hs'_gt : sHi < s' := lt_min hslt1 (by linarith)
          have hs'_A : s' ∈ A := by
            refine ⟨⟨by linarith [hsHi_Icc.1], min_le_left _ _⟩, hδ'_sub ?_⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            have : s' ≤ sHi + δ' / 2 := min_le_right _ _
            exact ⟨by linarith, by linarith⟩
          have : s' ≤ sHi := le_csSup hA_bdd_above hs'_A
          linarith
      have hcl_T : IsClosed T :=
        ((by simp : ({u, v, w} : Set ℂ).Finite).isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hγs_T : γ s ∈ T := by
        have hseq : ∀ k : ℕ, ∃ r ∈ A, |r - s| < 1 / ((k : ℝ) + 1) := by
          intro k
          have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          rcases hs_end with rfl | rfl
          · obtain ⟨r, hrA, hlt⟩ :=
              exists_lt_of_csInf_lt hA_ne (by linarith : sLo < sLo + 1 / ((k : ℝ) + 1))
            exact ⟨r, hrA, by
              rw [abs_of_nonneg (sub_nonneg.mpr (csInf_le hA_bdd_below hrA))]; linarith⟩
          · obtain ⟨r, hrA, hgt⟩ :=
              exists_lt_of_lt_csSup hA_ne (by linarith : sHi - 1 / ((k : ℝ) + 1) < sHi)
            exact ⟨r, hrA, by
              rw [abs_of_nonpos (sub_nonpos.mpr (le_csSup hA_bdd_above hrA))]; linarith⟩
        rw [← hcl_T.closure_eq, Metric.mem_closure_iff]
        intro r hr
        have hcont : Continuous γ := by dsimp only [γ]; fun_prop
        obtain ⟨η, hη, hη_sub⟩ := Metric.continuous_iff.mp hcont s r hr
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
        obtain ⟨r', hr'A, hdist⟩ := hseq k
        exact ⟨γ r', interior_subset hr'A.2, by
          rw [dist_comm]; exact hη_sub r' (by rw [Real.dist_eq]; exact hdist.trans hk)⟩
      have hfr : γ s ∈ frontier T := ⟨subset_closure hγs_T, hnot_int⟩
      have hsides := frontier_convexHull_triple_subset_sides u v w hfr
      -- Rule out `γ s = v` using the open corner `hcorner_int`.
      have hne_v : γ s ≠ v := by
        intro heqv
        have hdist_pos : 0 < ‖p₂ - p₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp₁₂.symm)
        have hstep_in : ∃ r ∈ Ioo sLo sHi, γ r ∈ Metric.ball v ε := by
          set η := min ((sHi - sLo) / 2) (ε / (2 * ‖p₂ - p₁‖))
          have hηpos : 0 < η := lt_min (by linarith) (div_pos hε (mul_pos two_pos hdist_pos))
          have hmul_eq : ε / (2 * ‖p₂ - p₁‖) * ‖p₂ - p₁‖ = ε / 2 := by
            field_simp [hdist_pos.ne']
          have hη_mul : η * ‖p₂ - p₁‖ ≤ ε / 2 :=
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hdist_pos.le).trans hmul_eq.le
          rcases hs_end with rfl | rfl
          · refine ⟨sLo + η, ⟨by linarith,
              by linarith [min_le_left ((sHi - sLo) / 2) (ε / (2 * ‖p₂ - p₁‖))]⟩, ?_⟩
            rw [Metric.mem_ball, ← heqv, dist_eq_norm]
            have hsub : γ (sLo + η) - γ sLo = η • (p₂ - p₁) := by dsimp only [γ]; module
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hηpos]
            linarith
          · refine ⟨sHi - η, ⟨by linarith [min_le_left ((sHi - sLo) / 2) (ε / (2 * ‖p₂ - p₁‖))],
              by linarith⟩, ?_⟩
            rw [Metric.mem_ball, ← heqv, dist_eq_norm]
            have hsub : γ (sHi - η) - γ sHi = (-η) • (p₂ - p₁) := by dsimp only [γ]; module
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hηpos]
            linarith
        obtain ⟨r, hrIoo, hrBall⟩ := hstep_in
        have hrA := hIoo_sub hrIoo
        have hr_int := hcorner_int ⟨hrBall, hrA.2⟩
        have hr_bd : γ r ∈ poly.boundary ℝ := by
          refine mem_iUnion.mpr ⟨e, ?_⟩
          rw [Polygon.edgeSet_eq_image_edgePath]
          exact ⟨r, hrA.1, hγ r⟩
        rw [polyInterior_eq_sdiff hs] at hr_int
        exact hr_int.2 hr_bd
      -- Do the two sides `(u, v)` and `(v, w)` cleanly with explicit `s ∈ (0, 1)`.
      have hnot_side : ∀ {a b : ℂ}, Sees poly a b →
          (∀ z ∈ openSegment ℝ a b, z ∉ segment ℝ u w ∧ z ≠ v) →
          (∀ z ∈ interior T, cross (b - a) (z - a) ≠ 0) →
          γ s ∉ openSegment ℝ a b := by
        intro a b hab hdisj_uw hne_line hmem_open
        have hs_pos : 0 < s := lt_of_le_of_ne hsIcc.1 fun h0 => by
          have hp₁_open : p₁ ∈ openSegment ℝ a b := by simpa [γ, ← h0] using hmem_open
          have hp₁_T : p₁ ∈ T := by simpa [γ, ← h0] using hγs_T
          rcases hno e hp₁_T with h1 | h2
          · exact (hdisj_uw p₁ hp₁_open).1 h1
          · exact (hdisj_uw p₁ hp₁_open).2 h2
        have hs_lt1 : s < 1 := lt_of_le_of_ne hsIcc.2 fun h1 => by
          have hp₂_open : p₂ ∈ openSegment ℝ a b := by simpa [γ, h1] using hmem_open
          have hp₂_T : p₂ ∈ T := by simpa [γ, h1] using hγs_T
          rcases hno (nextVertex e) hp₂_T with h1' | h2'
          · exact (hdisj_uw p₂ hp₂_open).1 h1'
          · exact (hdisj_uw p₂ hp₂_open).2 h2'
        have htIoo : (e.val : ℝ) + s ∈ Ioo (e.val : ℝ) ((e.val : ℝ) + 1) :=
          ⟨by linarith, by linarith⟩
        have hbp : poly.boundaryParam ((e.val : ℝ) + s) = γ s := by
          rw [poly.boundaryParam_natCast_add e hsIcc, hγ]
        obtain ⟨r, hr, _, hright⟩ := exists_ball_edge_halfdisks hs hccw e htIoo
        rw [hbp] at hright
        -- Since `γ s₀ ∈ interior T` lies on line `e` while `cross (b - a) (γ s₀ - a) ≠ 0`,
        -- `a` and `b` lie on strictly opposite sides of line `e` through `γ s`.
        have hline_ne : cross (p₂ - p₁) (b - a) ≠ 0 := by
          intro hzero
          have hsub_s : γ s₀ - γ s = (s₀ - s) • (p₂ - p₁) := by dsimp only [γ]; module
          have hne_s : s₀ - s ≠ 0 := by
            rcases hs_end with rfl | rfl <;> linarith
          obtain ⟨α, β, hα, hβ, hαβ, hγs_eq⟩ := hmem_open
          have hγs_a : γ s - a = β • (b - a) := by
            have hα1 : α = 1 - β := by linarith
            rw [hα1] at hγs_eq; rw [← hγs_eq]; module
          have hzero' : cross (b - a) (γ s₀ - a) = 0 := by
            have : γ s₀ - a = (γ s₀ - γ s) + (γ s - a) := by abel
            rw [this, cross_add_right, hsub_s, cross_smul_right, cross_antisymm (b - a) (p₂ - p₁),
              hzero, neg_zero, mul_zero, zero_add, hγs_a, cross_smul_right, cross_self, mul_zero]
          exact hne_line (γ s₀) hγs₀ hzero'
        have hcross_ab : cross (p₂ - p₁) (a - p₁) < 0 ∨ cross (p₂ - p₁) (b - p₁) < 0 := by
          have hcross_γs : cross (p₂ - p₁) (γ s - p₁) = 0 := by
            have : γ s - p₁ = s • (p₂ - p₁) := by dsimp only [γ]; module
            rw [this, cross_smul_right, cross_self, mul_zero]
          obtain ⟨α, β, hα, hβ, hαβ, hγs_eq⟩ := hmem_open
          have hlin : α * cross (p₂ - p₁) (a - p₁) + β * cross (p₂ - p₁) (b - p₁) = 0 := by
            have : γ s - p₁ = α • (a - p₁) + β • (b - p₁) := by
              rw [← hγs_eq]
              have hp1_eq : p₁ = (α + β) • p₁ := by rw [hαβ, one_smul]
              conv_lhs => rw [hp1_eq]
              module
            rw [this, cross_add_right, cross_smul_right, cross_smul_right] at hcross_γs
            exact hcross_γs
          have hdiff : cross (p₂ - p₁) (b - p₁) - cross (p₂ - p₁) (a - p₁) =
              cross (p₂ - p₁) (b - a) := by
            rw [← cross_sub_right]; congr 1; abel
          by_contra hnot_neg
          push Not at hnot_neg
          have ha0 : cross (p₂ - p₁) (a - p₁) = 0 := by nlinarith
          have hb0 : cross (p₂ - p₁) (b - p₁) = 0 := by nlinarith
          exact hline_ne (by linarith)
        -- Step from `γ s` slightly toward whichever of `a, b` has negative cross product.
        have hstep_out : ∀ {c : ℂ}, c ∈ ({a, b} : Set ℂ) → cross (p₂ - p₁) (c - p₁) < 0 →
          False := by
          intro c hc hneg
          have hcg : c ≠ γ s := fun heq => by
            subst heq
            have : γ s - p₁ = s • (p₂ - p₁) := by dsimp only [γ]; module
            rw [this, cross_smul_right, cross_self, mul_zero] at hneg
            linarith
          have hnorm_pos : 0 < ‖c - γ s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcg)
          set τ := min (1 / 2 : ℝ) (r / (2 * ‖c - γ s‖))
          have hτpos : 0 < τ := lt_min (by norm_num) (div_pos hr (mul_pos two_pos hnorm_pos))
          have hτle1 : τ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
          set z := (1 - τ) • γ s + τ • c
          have hz_seg : z ∈ segment ℝ a b := by
            have hγ_seg : γ s ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hmem_open
            have hc_seg : c ∈ segment ℝ a b := by
              rcases hc with hca | hcb
              · rw [hca]; exact left_mem_segment ℝ a b
              · rw [hcb]; exact right_mem_segment ℝ a b
            exact (convex_segment a b).segment_subset hγ_seg hc_seg
              (segment_eq_image ℝ (γ s) c ▸ ⟨τ, ⟨hτpos.le, hτle1⟩, rfl⟩)
          have hz_ball : z ∈ Metric.ball (γ s) r := by
            rw [Metric.mem_ball, dist_eq_norm]
            have : z - γ s = τ • (c - γ s) := by dsimp only [z]; module
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hτpos]
            have h1 : τ ≤ r / (2 * ‖c - γ s‖) := min_le_right _ _
            have hmul : r / (2 * ‖c - γ s‖) * ‖c - γ s‖ = r / 2 := by
              field_simp [hnorm_pos.ne']
            have h2 : τ * ‖c - γ s‖ ≤ r / 2 :=
              (mul_le_mul_of_nonneg_right h1 hnorm_pos.le).trans hmul.le
            linarith
          have hz_cross : cross (p₂ - p₁) (z - p₁) < 0 := by
            have hγ_c : cross (p₂ - p₁) (γ s - p₁) = 0 := by
              have : γ s - p₁ = s • (p₂ - p₁) := by dsimp only [γ]; module
              rw [this, cross_smul_right, cross_self, mul_zero]
            have : z - p₁ = (1 - τ) • (γ s - p₁) + τ • (c - p₁) := by dsimp only [z]; module
            rw [this, cross_add_right, cross_smul_right, cross_smul_right, hγ_c, mul_zero, zero_add]
            exact mul_neg_of_pos_of_neg hτpos hneg
          exact hright ⟨hz_ball, hz_cross⟩ (hab.segment_subset hz_seg)
        rcases hcross_ab with ha_neg | hb_neg
        · exact hstep_out (by simp) ha_neg
        · exact hstep_out (by simp) hb_neg
      rcases hsides with (huv_s | hvw_s) | hwu_s
      · rcases mem_segment_iff_openSegment_or_endpoints huv_s with hopen | hgu | hgv
        · exfalso
          refine hnot_side huv (fun z hz => ⟨fun hzuw => ?_, fun hzv => ?_⟩) (fun z hz => ?_) hopen
          · obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
            obtain ⟨α', β', _, _, hαβ', heq⟩ := hzuw
            have h0 : orient u (α • u + β • v) w = 0 := by
              rw [← heq]; simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]
              have : α' = 1 - β' := by linarith
              rw [this]; ring
            have h1 : orient u (α • u + β • v) w = β * orient u v w := by
              simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]
              have : α = 1 - β := by linarith
              rw [this]; ring
            rw [h1] at h0
            exact (mul_ne_zero hβ.ne' hdet) h0
          · obtain ⟨α, β, hα, _, hαβ, heq⟩ := hz
            have : α • (v - u) = 0 := by
              have h1 : α • u + β • v - v = -α • (v - u) := by
                have hβ1 : β = 1 - α := by linarith
                rw [hβ1]; module
              have h2 := congrArg (· - v) (heq.trans hzv)
              rw [sub_self, h1, neg_smul, neg_eq_zero] at h2; exact h2
            rcases smul_eq_zero.mp this with hα0 | hvu
            · linarith
            · exact hdet (by simp only [orient_eq_cross]; rw [hvu, cross_zero_left])
          · obtain ⟨_, _, h3⟩ := (mem_interior_convexHull_triple_iff hdet).mp hz
            intro h0; change orient u v z = 0 at h0; rw [h0, zero_div] at h3; linarith
        · rw [hgu]; exact left_mem_segment ℝ u w
        · exact absurd hgv hne_v
      · rcases mem_segment_iff_openSegment_or_endpoints hvw_s with hopen | hgv | hgw
        · exfalso
          refine hnot_side hvw (fun z hz => ⟨fun hzuw => ?_, fun hzv => ?_⟩) (fun z hz => ?_) hopen
          · obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hz
            obtain ⟨α', β', _, _, hαβ', heq⟩ := hzuw
            have h0 : orient u (α • v + β • w) w = 0 := by
              rw [← heq]; simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]
              have : α' = 1 - β' := by linarith
              rw [this]; ring
            have h1 : orient u (α • v + β • w) w = α * orient u v w := by
              simp only [orient_eq_cross, cross_eq_re_im]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]
              have : β = 1 - α := by linarith
              rw [this]; ring
            rw [h1] at h0
            exact (mul_ne_zero hα.ne' hdet) h0
          · obtain ⟨α, β, _, hβ, hαβ, heq⟩ := hz
            have : β • (w - v) = 0 := by
              have h1 : α • v + β • w - v = β • (w - v) := by
                have hα1 : α = 1 - β := by linarith
                rw [hα1]; module
              have h2 := congrArg (· - v) (heq.trans hzv)
              rw [sub_self, h1] at h2; exact h2
            rcases smul_eq_zero.mp this with hβ0 | hwv
            · linarith
            · exact hdet (by rw [orient_cyclic]; simp only [orient_eq_cross]; rw [hwv,
              cross_zero_left])
          · obtain ⟨h1, _, _⟩ := (mem_interior_convexHull_triple_iff hdet).mp hz
            intro h0
            have h1' : orient z v w = 0 := by
              rw [orient_cyclic]; exact h0
            rw [h1', zero_div] at h1; linarith
        · exact absurd hgv hne_v
        · rw [hgw]; exact right_mem_segment ℝ u w
      · rwa [segment_symm] at hwu_s
    have hqLo : γ sLo ∈ segment ℝ u w := hend_on_uw sLo (by simp)
    have hqHi : γ sHi ∈ segment ℝ u w := hend_on_uw sHi (by simp)
    have hs₀_seg : γ s₀ ∈ segment ℝ (γ sLo) (γ sHi) := by
      have hpos : 0 < sHi - sLo := by linarith
      refine ⟨(sHi - s₀) / (sHi - sLo), (s₀ - sLo) / (sHi - sLo),
        div_nonneg (by linarith) hpos.le, div_nonneg (by linarith) hpos.le, ?_, ?_⟩
      · field_simp [hpos.ne']; ring
      · dsimp only [γ]
        have hne : sHi - sLo ≠ 0 := hpos.ne'
        apply Complex.ext
        · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]; field_simp [hne]; ring
        · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]; field_simp [hne]; ring
    have hx_uw : γ s₀ ∈ segment ℝ u w := (convex_segment u w).segment_subset hqLo hqHi hs₀_seg
    obtain ⟨_, h2, _⟩ := (mem_interior_convexHull_triple_iff hdet).mp hγs₀
    obtain ⟨α, β, _, _, hαβ, heq⟩ := hx_uw
    have h0 : orient u (γ s₀) w = 0 := by
      rw [← heq]; simp only [orient_eq_cross, cross_eq_re_im]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have : α = 1 - β := by linarith
      rw [this]; ring
    rw [h0, zero_div] at h2; linarith
  -- `interior T` is convex (hence preconnected), disjoint from `poly.boundary ℝ`, and intersects
  -- `polyRegion poly` inside `Metric.ball v ε ∩ interior T`.
  have hne_corner : (Metric.ball v ε ∩ interior T).Nonempty := by
    have hv_cl : v ∈ closure (interior T) :=
      convexHull_triple_subset_closure_interior hdet (subset_convexHull ℝ _ (by simp))
    obtain ⟨z, hzint, hzball⟩ := Metric.mem_closure_iff.mp hv_cl ε hε
    exact ⟨z, Metric.mem_ball.mpr (by rwa [dist_comm]), hzint⟩
  obtain ⟨z₀, hz₀_ball, hz₀_int⟩ := hne_corner
  have hint_sub : interior T ⊆ polyRegion poly := by
    rw [polyRegion_eq]
    exact (convex_convexHull ℝ _).interior.isPreconnected.subset_filledHull hdisj
      ⟨z₀, hz₀_int, by rw [← polyRegion_eq]; exact hball_v ⟨hz₀_ball, hz₀_int⟩⟩
  exact (convexHull_triple_subset_closure_interior hdet).trans
    ((isClosed_polyRegion hs).closure_subset_iff.mpr hint_sub)

/-- Euclidean length of a polygonal vertex list. -/
noncomputable def pathLength : List ℂ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => ‖b - a‖ + pathLength (b :: rest)

@[simp]
theorem pathLength_nil : pathLength [] = 0 := by rfl

@[simp]
theorem pathLength_singleton (a : ℂ) : pathLength [a] = 0 := by rfl

@[simp]
theorem pathLength_cons_cons (a b : ℂ) (rest : List ℂ) :
    pathLength (a :: b :: rest) = ‖b - a‖ + pathLength (b :: rest) := by rfl

theorem pathLength_append {a b : ℂ} (l₁ l₂ : List ℂ) :
    pathLength (l₁ ++ a :: b :: l₂) =
      pathLength (l₁ ++ [a]) + ‖b - a‖ + pathLength (b :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp [add_assoc]
    | cons y ys =>
      change ‖y - x‖ + pathLength (y :: ys ++ a :: b :: l₂) =
        ‖y - x‖ + pathLength (y :: ys ++ [a]) + ‖b - a‖ + pathLength (b :: l₂)
      rw [ih]; ring

theorem pathLength_reverse (l : List ℂ) : pathLength l.reverse = pathLength l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have h1 : (x :: y :: ys).reverse = (y :: ys).reverse ++ [x] := by simp
      have h2 : (y :: ys).reverse = ys.reverse ++ [y] := by simp
      have hlen : ∀ (m : List ℂ) (a b : ℂ),
          pathLength (m ++ [a, b]) = pathLength (m ++ [a]) + ‖b - a‖ := by
        intro m a b
        simpa using pathLength_append (a := a) (b := b) m []
      rw [h1, h2, List.append_assoc]
      change pathLength (ys.reverse ++ [y, x]) = ‖y - x‖ + pathLength (y :: ys)
      rw [hlen, ← h2, ih, norm_sub_rev, add_comm]

theorem norm_sub_lt_add_of_orient_ne_zero {u v w : ℂ} (hdet : orient u v w ≠ 0) :
    ‖w - u‖ < ‖v - u‖ + ‖w - v‖ := by
  have hle : ‖w - u‖ ≤ ‖v - u‖ + ‖w - v‖ := by
    simpa [sub_add_sub_cancel', add_comm] using norm_add_le (w - v) (v - u)
  refine lt_of_le_of_ne hle fun heq => hdet ?_
  have hsq : Complex.normSq (w - u) = (‖v - u‖ + ‖w - v‖) ^ 2 := by
    rw [← Complex.sq_norm, heq]
  have hwu : w - u = (w - v) + (v - u) := by abel
  have hnorm_sum : ‖w - u‖ ^ 2 = ‖v - u‖ ^ 2 + ‖w - v‖ ^ 2 +
      2 * ((v - u).re * (w - v).re + (v - u).im * (w - v).im) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, hwu]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
  have hdot : (v - u).re * (w - v).re + (v - u).im * (w - v).im = ‖v - u‖ * ‖w - v‖ := by
    have h1 : ‖w - u‖ ^ 2 = (‖v - u‖ + ‖w - v‖) ^ 2 := by rw [heq]
    linarith
  have hlagrange : ((v - u).re * (w - v).re + (v - u).im * (w - v).im) ^ 2 +
      (cross (v - u) (w - v)) ^ 2 = ‖v - u‖ ^ 2 * ‖w - v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [cross_eq_re_im]
    simp only [Complex.normSq_apply]; ring
  have hcross0 : cross (v - u) (w - v) = 0 := by
    have hsq0 : (cross (v - u) (w - v)) ^ 2 = 0 := by
      rw [hdot, mul_pow] at hlagrange; linarith
    exact sq_eq_zero_iff.mp hsq0
  have heq_orient : orient u v w = cross (v - u) (w - v) := by
    simp only [orient_eq_cross, cross_eq_re_im]; simp only [Complex.sub_re, Complex.sub_im]; ring
  rw [heq_orient, hcross0]

end Papers.arxiv_2412_15053
