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

public import Papers.arxiv_2412_15053.PlanarGeometry

import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Cyclic boundary arcs and internal diagonals of simple polygons

This module establishes the cyclic boundary-arc combinatorics (`shiftFin`, `cyclicEdgeArc`) and
proves O'Rourke's classical internal-diagonal theorem: every simple polygon `poly : Polygon ℂ n`
with `n ≥ 4` vertices has an internal diagonal `(a, b)` whose open segment lies strictly inside
`polyInterior poly`.

## Main definitions

* `Papers.arxiv_2412_15053.shiftFin`: cyclic modular index shift on `Fin n`.
* `Papers.arxiv_2412_15053.cyclicEdgeArc`: the `len` consecutive boundary edges starting at a
  given vertex index.
* `Papers.arxiv_2412_15053.IsInternalDiagonal`: a non-adjacent vertex pair whose open segment
  lies strictly inside `polyInterior poly`.

## Main results

* `Papers.arxiv_2412_15053.exists_internal_diagonal`: every simple polygon with `n ≥ 4` vertices
  has an internal diagonal.
-/

public section

namespace Papers.arxiv_2412_15053

open Set

/-! ### Cyclic vertex indexing and consecutive edge arcs -/

/-- Cyclic shift of vertex index `a : Fin n` forward by `k : ℕ` steps modulo `n`. -/
@[expose] def shiftFin {n : ℕ} [NeZero n] (a : Fin n) (k : ℕ) : Fin n :=
  ⟨(a.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩

theorem shiftFin_val {n : ℕ} [NeZero n] (a : Fin n) (k : ℕ) :
    (shiftFin a k).val = (a.val + k) % n := (rfl)

theorem shiftFin_eq {n : ℕ} [NeZero n] (a : Fin n) (k : ℕ) :
    shiftFin a k = ⟨(a.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := (rfl)

@[simp]
theorem shiftFin_zero {n : ℕ} [NeZero n] (a : Fin n) : shiftFin a 0 = a := by
  ext
  simp [shiftFin, Nat.mod_eq_of_lt a.isLt]

theorem shiftFin_add {n : ℕ} [NeZero n] (a : Fin n) (j k : ℕ) :
    shiftFin (shiftFin a j) k = shiftFin a (j + k) := by
  ext
  dsimp only [shiftFin]
  rw [Nat.mod_add_mod, add_assoc]

theorem shiftFin_one {n : ℕ} [NeZero n] (a : Fin n) : shiftFin a 1 = nextVertex a := by
  ext
  simp only [shiftFin, nextVertex_eq_finRotate, finRotate_apply]
  by_cases h : a.val + 1 < n
  · simp [Fin.val_add, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show 1 < n by omega)]
  · have ha : a.val + 1 = n := by omega
    simp [Fin.val_add, ha]

theorem shiftFin_succ {n : ℕ} [NeZero n] (a : Fin n) (k : ℕ) :
    shiftFin a (k + 1) = nextVertex (shiftFin a k) := by
  rw [← shiftFin_add, shiftFin_one]

private theorem mod_add_sub_cancel {n a m : ℕ} (ha : a < n) (hm : m < n) :
    ((a + m) % n + n - a) % n = m := by
  by_cases h : a + m < n
  · have hmod : (a + m) % n = a + m := Nat.mod_eq_of_lt h
    rw [hmod, show a + m + n - a = m + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  · have hmod : (a + m) % n = a + m - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a + m - n + n - a = m by omega, Nat.mod_eq_of_lt hm]

/-- The `Finset` of `len` consecutive boundary edge indices starting at `start`:
`{start, start + 1, ..., start + len - 1}` modulo `n`. -/
def cyclicEdgeArc (n : ℕ) [NeZero n] (start : Fin n) (len : ℕ) : Finset (Fin n) :=
  (Finset.range len).image (fun k => shiftFin start k)

theorem mem_cyclicEdgeArc_iff {n : ℕ} [NeZero n] {start e : Fin n} {len : ℕ} :
    e ∈ cyclicEdgeArc n start len ↔ ∃ k < len, shiftFin start k = e := by
  simp [cyclicEdgeArc]

theorem card_cyclicEdgeArc {n : ℕ} [NeZero n] (start : Fin n) {len : ℕ} (hlen : len ≤ n) :
    (cyclicEdgeArc n start len).card = len := by
  unfold cyclicEdgeArc
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j hj k hk hjk
  simp only [Finset.mem_coe, Finset.mem_range] at hj hk
  have hval : (start.val + j) % n = (start.val + k) % n := congrArg Fin.val hjk
  have h1 := mod_add_sub_cancel start.isLt (lt_of_lt_of_le hj hlen)
  have h2 := mod_add_sub_cancel start.isLt (lt_of_lt_of_le hk hlen)
  rw [← h1, hval, h2]

theorem cyclicEdgeArc_compl {n : ℕ} [NeZero n] (start : Fin n) {len : ℕ} (hlen : len ≤ n) :
    (cyclicEdgeArc n start len)ᶜ = cyclicEdgeArc n (shiftFin start len) (n - len) := by
  ext e
  simp only [Finset.mem_compl, mem_cyclicEdgeArc_iff]
  set d := (e.val + n - start.val) % n
  have hd_lt : d < n := Nat.mod_lt _ (NeZero.pos n)
  have hd_shift : shiftFin start d = e := by
    ext
    dsimp only [shiftFin, d]
    have hst : start.val < n := start.isLt
    have hev : e.val < n := e.isLt
    by_cases h : start.val ≤ e.val
    · have h1 : (e.val + n - start.val) % n = e.val - start.val := by
        rw [show e.val + n - start.val = (e.val - start.val) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show start.val + (e.val - start.val) = e.val by omega, Nat.mod_eq_of_lt hev]
    · have h1 : (e.val + n - start.val) % n = e.val + n - start.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, show start.val + (e.val + n - start.val) = e.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hev]
  have huniq : ∀ k < n, shiftFin start k = e → k = d := by
    intro k hk hke
    have hval : (start.val + k) % n = (start.val + d) % n :=
      congrArg Fin.val (hke.trans hd_shift.symm)
    rw [← mod_add_sub_cancel start.isLt hk, hval, mod_add_sub_cancel start.isLt hd_lt]
  constructor
  · intro hnot
    have hge : len ≤ d := by
      by_contra hlt
      exact hnot ⟨d, by omega, hd_shift⟩
    refine ⟨d - len, by omega, ?_⟩
    rw [shiftFin_add, show len + (d - len) = d by omega, hd_shift]
  · rintro ⟨k, hk, hke⟩ ⟨j, hj, hje⟩
    rw [shiftFin_add] at hke
    have h1 := huniq (len + k) (by omega) hke
    have h2 := huniq j (by omega) hje
    omega

/-! ### Internal diagonals -/

/-- A pair of vertex indices `(a, b)` forms an internal diagonal of `poly` if `a` and `b` are
non-adjacent distinct vertices and the open segment between `poly a` and `poly b` lies strictly
inside `polyInterior poly`. -/
def IsInternalDiagonal {n : ℕ} (poly : Polygon ℂ n) (a b : Fin n) : Prop :=
  a ≠ b ∧ b ≠ nextVertex a ∧ a ≠ nextVertex b ∧
    openSegment ℝ (poly a) (poly b) ⊆ polyInterior poly

theorem isInternalDiagonal_iff {n : ℕ} {poly : Polygon ℂ n} {a b : Fin n} :
    IsInternalDiagonal poly a b ↔
      a ≠ b ∧ b ≠ nextVertex a ∧ a ≠ nextVertex b ∧
        openSegment ℝ (poly a) (poly b) ⊆ polyInterior poly := Iff.rfl

/-- Helper: every point in `polyRegion poly` has real part at least the minimum vertex real part. -/
private theorem le_re_of_mem_polyRegion {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {x0 : ℝ}
    (hx0 : ∀ i : Fin n, x0 ≤ (poly i).re) {z : ℂ} (hz : z ∈ polyRegion poly) : x0 ≤ z.re := by
  have hbd : poly.boundary ℝ ⊆ {w : ℂ | x0 ≤ w.re} := by
    intro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    rw [Polygon.edgeSet_eq_image_edgePath] at hi
    obtain ⟨s, hs, rfl⟩ := hi
    simp only [mem_ofPred_eq, Polygon.edgePath, AffineMap.lineMap_apply_module',
      Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
    have hi0 := hx0 i
    have hi1 := hx0 (nextVertex i)
    simp only [nextVertex_eq_finRotate] at hi1
    nlinarith [hs.1, hs.2]
  have hcl : IsClosed {w : ℂ | x0 ≤ w.re} := isClosed_le continuous_const Complex.continuous_re
  have hcvx : Convex ℝ {w : ℂ | x0 ≤ w.re} := by
    intro a ha b hb s u hs hu hsu
    simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at ha hb ⊢
    have h1 := mul_le_mul_of_nonneg_left ha hs
    have h2 := mul_le_mul_of_nonneg_left hb hu
    have h3 : s * x0 + u * x0 = x0 := by rw [← add_mul, hsu, one_mul]
    linarith
  have hne : (poly.boundary ℝ).Nonempty := ⟨poly 0, poly.apply_mem_boundary ℝ 0⟩
  have hsub : polyRegion poly ⊆ closedConvexHull ℝ (poly.boundary ℝ) := by
    rw [polyRegion_eq]
    exact TauCeti.filledHull_subset_closedConvexHull hne
  exact (closedConvexHull_min hbd hcvx hcl) (hsub hz)

/-- At a lexicographically leftmost vertex `v_i` of a simple polygon, the two incident edges
`v_i → v_{i-1}` and `v_i → v_{i+1}` are linearly independent, and the open convex corner sector
around `v_i` inside `△(v_{i-1}, v_i, v_{i+1})` lies in `polyInterior poly`. -/
private theorem lex_min_corner_sector_subset_polyInterior {n : ℕ} [NeZero n]
    {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ) (i : Fin n)
    (hmin : ∀ k : Fin n, (poly i).re < (poly k).re ∨
      ((poly i).re = (poly k).re ∧ (poly i).im ≤ (poly k).im)) :
    let u := poly (prevVertex i) - poly i
    let w := poly (nextVertex i) - poly i
    cross u w ≠ 0 ∧
      ∃ r > 0, ∀ z ∈ Metric.ball (poly i) r,
        0 < cross (z - poly i) w / cross u w →
        0 < cross u (z - poly i) / cross u w →
        z ∈ polyInterior poly := by
  intro u w
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr (by
    have hnd := hs.hasNondegenerateEdges (prevVertex i)
    rw [show finRotate n (prevVertex i) = i from nextVertex_prevVertex i] at hnd
    exact hnd)
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr (hs.hasNondegenerateEdges i).symm
  have hmin_dir : ∀ d : ℂ, (d = u ∨ d = w) → 0 < d.re ∨ (d.re = 0 ∧ 0 < d.im) := by
    intro d hd
    have hne : d ≠ 0 := hd.elim (fun h => h ▸ hu_ne) (fun h => h ▸ hw_ne)
    have hlex : (poly i).re < (poly i + d).re ∨
        ((poly i).re = (poly i + d).re ∧ (poly i).im ≤ (poly i + d).im) := by
      rcases hd with rfl | rfl
      · simpa [u] using hmin (prevVertex i)
      · simpa [w] using hmin (nextVertex i)
    rcases hlex with hlt | ⟨heq, hle⟩
    · left
      simp only [Complex.add_re] at hlt
      linarith
    · right
      simp only [Complex.add_re, Complex.add_im] at heq hle
      have hdre : d.re = 0 := by linarith
      have hdim_nn : 0 ≤ d.im := by linarith
      refine ⟨hdre, lt_of_le_of_ne hdim_nn fun h0 => hne (Complex.ext hdre h0.symm)⟩
  have hcross : cross u w ≠ 0 := by
    intro h0
    -- If `cross u w = 0`, both `u, w` lie in the open-plus-upper-ray right halfplane, so one is
    -- a positive scalar multiple of the other, contradicting simplicity at vertex `i`.
    have hpos_scale : ∃ t : ℝ, 0 < t ∧ w = t • u := by
      rcases hmin_dir u (Or.inl rfl) with hure | ⟨hure, huim⟩
      · refine ⟨w.re / u.re, ?_, Complex.ext ?_ ?_⟩
        · rcases hmin_dir w (Or.inr rfl) with hwre | ⟨hwre, hwim⟩
          · exact div_pos hwre hure
          · exfalso
            simp only [cross_eq_re_im] at h0
            rw [hwre, mul_zero, sub_zero] at h0
            exact mul_ne_zero hure.ne' hwim.ne' h0
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          field_simp [hure.ne']
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          simp only [cross_eq_re_im] at h0
          field_simp [hure.ne']
          linarith
      · rcases hmin_dir w (Or.inr rfl) with hwre | ⟨hwre, hwim⟩
        · exfalso
          simp only [cross_eq_re_im] at h0
          rw [hure, zero_mul, zero_sub, neg_eq_zero] at h0
          exact mul_ne_zero huim.ne' hwre.ne' h0
        · refine ⟨w.im / u.im, div_pos hwim huim, Complex.ext ?_ ?_⟩
          · simp [Complex.real_smul, hure, hwre]
          · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero]
            field_simp [huim.ne']
    obtain ⟨t, htpos, hwt⟩ := hpos_scale
    have hprev_ne : prevVertex i ≠ i := by
      intro heq
      have := hs.hasNondegenerateEdges (prevVertex i)
      rw [show finRotate n (prevVertex i) = i from nextVertex_prevVertex i, heq] at this
      exact this rfl
    -- Take `s = min (1 / 2) (1 / (2 * t))`; then `poly i + s • w` lies on both incident edges.
    set s := min (1 / 2 : ℝ) (1 / (2 * t))
    have hspos : 0 < s := lt_min (by norm_num) (one_div_pos.mpr (mul_pos two_pos htpos))
    have hsle1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hstle1 : s * t ≤ 1 := by
      have : s ≤ 1 / (2 * t) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right this htpos.le
      have hsimp : 1 / (2 * t) * t = 1 / 2 := by field_simp [htpos.ne']
      linarith
    let p := poly i + s • w
    have hp_next : p ∈ poly.edgeSet ℝ i := by
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨s, ⟨hspos.le, hsle1⟩, ?_⟩
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module', p, w, nextVertex_eq_finRotate]
      module
    have hp_prev : p ∈ poly.edgeSet ℝ (prevVertex i) := by
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨1 - s * t, ⟨by linarith, by nlinarith [hspos, htpos]⟩, ?_⟩
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
        show finRotate n (prevVertex i) = i from nextVertex_prevVertex i, p, hwt, smul_smul, u]
      module
    have hp_ne : p ≠ poly i := by
      intro heq
      have : s • w = 0 := by simpa [p] using congrArg (fun z => z - poly i) heq
      rcases smul_eq_zero.mp this with h1 | h2
      · exact hspos.ne' h1
      · exact hw_ne h2
    have hsub := hs.subsingleton_edgeSet_inter hprev_ne
    have hi_prev : poly i ∈ poly.edgeSet ℝ (prevVertex i) := by
      rw [Polygon.edgeSet, show finRotate n (prevVertex i) = i from nextVertex_prevVertex i]
      exact right_mem_affineSegment _ _ _
    have hi_next : poly i ∈ poly.edgeSet ℝ i := poly.apply_mem_edgeSet_self ℝ i
    exact hp_ne (hsub ⟨hp_prev, hp_next⟩ ⟨hi_prev, hi_next⟩)
  refine ⟨hcross, ?_⟩
  -- Build a small ball around `poly i` avoiding all edges not incident to `i` and shorter than
  -- both incident edges.
  have hclosed_other : IsClosed
      (⋃ (j : Fin n) (_ : j ≠ prevVertex i ∧ j ≠ i), poly.edgeSet ℝ j) :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hi_not_other : poly i ∉
      ⋃ (j : Fin n) (_ : j ≠ prevVertex i ∧ j ≠ i), poly.edgeSet ℝ j := by
    simp only [mem_iUnion, not_exists]
    intro j ⟨hjp, hji⟩ hij
    have hrot : i ≠ finRotate n j := fun heq => hjp (by
      rw [prevVertex_eq_finRotate_symm, heq, Equiv.symm_apply_apply])
    exact hs.apply_notMem_edgeSet (Ne.symm hji) hrot hij
  obtain ⟨r0, hr0, hball0⟩ := Metric.isOpen_iff.mp hclosed_other.isOpen_compl _ hi_not_other
  set r := min r0 (min ‖u‖ ‖w‖)
  have hr : 0 < r := lt_min hr0 (lt_min (norm_pos_iff.mpr hu_ne) (norm_pos_iff.mpr hw_ne))
  refine ⟨r, hr, ?_⟩
  let α : ℂ → ℝ := fun z => cross (z - poly i) w / cross u w
  let β : ℂ → ℝ := fun z => cross u (z - poly i) / cross u w
  have hreconst : ∀ z : ℂ, z - poly i = α z • u + β z • w := by
    intro z
    dsimp only [α, β]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hcross]
      simp only [cross_eq_re_im]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    · simp only [Complex.add_im, Complex.sub_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hcross]
      simp only [cross_eq_re_im]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
  have hα_lin : ∀ a b : ℂ, ∀ s t : ℝ, s + t = 1 →
      α (s • a + t • b) = s * α a + t * α b := by
    intro a b s t hst
    dsimp only [α]
    have hsub : s • a + t • b - poly i = s • (a - poly i) + t • (b - poly i) := by
      have : poly i = (s + t) • poly i := by rw [hst, one_smul]
      conv_lhs => rw [this]
      module
    rw [hsub, cross_add_left, cross_smul_left, cross_smul_left, add_div, mul_div_assoc,
      mul_div_assoc]
  have hβ_lin : ∀ a b : ℂ, ∀ s t : ℝ, s + t = 1 →
      β (s • a + t • b) = s * β a + t * β b := by
    intro a b s t hst
    dsimp only [β]
    have hsub : s • a + t • b - poly i = s • (a - poly i) + t • (b - poly i) := by
      have : poly i = (s + t) • poly i := by rw [hst, one_smul]
      conv_lhs => rw [this]
      module
    rw [hsub, cross_add_right, cross_smul_right, cross_smul_right, add_div, mul_div_assoc,
      mul_div_assoc]
  -- Boundary points in `ball (poly i) r` lie on the two rays `(α ≥ 0, β = 0)` or `(α = 0, β ≥ 0)`.
  have hbd_eq : ∀ z ∈ Metric.ball (poly i) r, z ∈ poly.boundary ℝ →
      (0 ≤ α z ∧ β z = 0) ∨ (α z = 0 ∧ 0 ≤ β z) := by
    intro z hz hzbd
    obtain ⟨j, hzj⟩ := mem_iUnion.mp hzbd
    by_cases hji : j = i
    · right
      rw [hji, Polygon.edgeSet_eq_image_edgePath] at hzj
      obtain ⟨s, hsIcc, rfl⟩ := hzj
      have hsub : poly.edgePath ℝ i s - poly i = s • w := by
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_module', w, nextVertex_eq_finRotate]
        module
      refine ⟨?_, ?_⟩
      · dsimp only [α]; rw [hsub, cross_smul_left, cross_self, mul_zero, zero_div]
      · dsimp only [β]; rw [hsub, cross_smul_right, mul_div_cancel_right₀ _ hcross]; exact hsIcc.1
    · by_cases hjp : j = prevVertex i
      · left
        rw [hjp, Polygon.edgeSet_eq_image_edgePath] at hzj
        obtain ⟨s, hsIcc, rfl⟩ := hzj
        have hsub : poly.edgePath ℝ (prevVertex i) s - poly i = (1 - s) • u := by
          simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
            show finRotate n (prevVertex i) = i from nextVertex_prevVertex i, u]
          module
        refine ⟨?_, ?_⟩
        · dsimp only [α]
          rw [hsub, cross_smul_left, mul_div_cancel_right₀ _ hcross]
          linarith [hsIcc.2]
        · dsimp only [β]
          rw [hsub, cross_smul_right, cross_self, mul_zero, zero_div]
      · exfalso
        have hz0 : z ∈ Metric.ball (poly i) r0 :=
          Metric.ball_subset_ball (min_le_left _ _) hz
        exact hball0 hz0 (mem_iUnion₂_of_mem ⟨hjp, hji⟩ hzj)
  -- Conversely, points in `ball (poly i) r` on the two non-negative axes lie in `poly.boundary ℝ`.
  have haxes_bd : ∀ z ∈ Metric.ball (poly i) r,
      ((0 ≤ α z ∧ β z = 0) ∨ (α z = 0 ∧ 0 ≤ β z)) → z ∈ poly.boundary ℝ := by
    intro z hz hax
    have hnorm : ‖z - poly i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    rcases hax with ⟨hα0, hβ0⟩ | ⟨hα0, hβ0⟩
    · have hz_eq : z = poly i + α z • u := by
        have := hreconst z; rw [hβ0, zero_smul, add_zero] at this; exact eq_add_of_sub_eq' this
      have hα_lt : α z < 1 := by
        have hlt_u : ‖z - poly i‖ < ‖u‖ :=
          lt_of_lt_of_le hnorm ((min_le_right _ _).trans (min_le_left _ _))
        rw [hz_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0] at hlt_u
        nlinarith [norm_pos_iff.mpr hu_ne]
      refine mem_iUnion.mpr ⟨prevVertex i, ?_⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨1 - α z, ⟨by linarith, by linarith⟩, ?_⟩
      conv_rhs => rw [hz_eq]
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
        show finRotate n (prevVertex i) = i from nextVertex_prevVertex i, u]
      module
    · have hz_eq : z = poly i + β z • w := by
        have := hreconst z; rw [hα0, zero_smul, zero_add] at this; exact eq_add_of_sub_eq' this
      have hβ_lt : β z < 1 := by
        have hlt_w : ‖z - poly i‖ < ‖w‖ :=
          lt_of_lt_of_le hnorm ((min_le_right _ _).trans (min_le_right _ _))
        rw [hz_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ0] at hlt_w
        nlinarith [norm_pos_iff.mpr hw_ne]
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨β z, ⟨hβ0, hβ_lt.le⟩, ?_⟩
      conv_rhs => rw [hz_eq]
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module', w, nextVertex_eq_finRotate]
      module
  -- Define `W_in` and `W_out = U₁ ∪ U₂`.
  let Win : Set ℂ := {z | z ∈ Metric.ball (poly i) r ∧ 0 < α z ∧ 0 < β z}
  let U1 : Set ℂ := {z | z ∈ Metric.ball (poly i) r ∧ α z < 0}
  let U2 : Set ℂ := {z | z ∈ Metric.ball (poly i) r ∧ β z < 0}
  let Wout : Set ℂ := U1 ∪ U2
  have hWin_disj : Disjoint Win (poly.boundary ℝ) := by
    refine Set.disjoint_left.mpr fun z hz hzbd => ?_
    rcases hbd_eq z hz.1 hzbd with ⟨_, h0⟩ | ⟨h0, _⟩
    · exact hz.2.2.ne' h0
    · exact hz.2.1.ne' h0
  have hWout_disj : Disjoint Wout (poly.boundary ℝ) := by
    refine Set.disjoint_left.mpr fun z hz hzbd => ?_
    rcases hbd_eq z (hz.elim (fun h => h.1) (fun h => h.1)) hzbd with ⟨hα0, hβ0⟩ | ⟨hα0, hβ0⟩
    · rcases hz with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
    · rcases hz with ⟨_, h1⟩ | ⟨_, h2⟩ <;> linarith
  have hconv_sub : ∀ (f : ℂ → ℝ)
      (hlin : ∀ a b : ℂ, ∀ s t : ℝ, s + t = 1 → f (s • a + t • b) = s * f a + t * f b),
      Convex ℝ {z | z ∈ Metric.ball (poly i) r ∧ f z < 0} := by
    intro f hlin
    change Convex ℝ (Metric.ball (poly i) r ∩ {z | f z < 0})
    refine (convex_ball _ _).inter ?_
    intro a ha b hb s t hs' ht' hst
    simp only [mem_ofPred_eq] at ha hb ⊢
    rw [hlin a b s t hst]
    rcases eq_or_lt_of_le hs' with rfl | hspos
    · have ht1 : t = 1 := by linarith
      subst ht1; simpa using hb
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hspos ha)
        (mul_nonpos_of_nonneg_of_nonpos ht' hb.le)
  have hconv_Win : Convex ℝ Win := by
    have hpos_cvx : ∀ (f : ℂ → ℝ)
        (hlin : ∀ a b : ℂ, ∀ s t : ℝ, s + t = 1 → f (s • a + t • b) = s * f a + t * f b),
        Convex ℝ {z | 0 < f z} := by
      intro f hlin a ha b hb s t hs' ht' hst
      simp only [mem_ofPred_eq] at ha hb ⊢
      rw [hlin a b s t hst]
      rcases eq_or_lt_of_le hs' with rfl | hspos
      · have ht1 : t = 1 := by linarith
        subst ht1; simpa using hb
      · exact add_pos_of_pos_of_nonneg (mul_pos hspos ha) (mul_nonneg ht' hb.le)
    have hEq : Win = (Metric.ball (poly i) r ∩ {z | 0 < α z}) ∩ {z | 0 < β z} := by
      ext z
      simp only [Win, mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [hEq]
    exact ((convex_ball _ _).inter (hpos_cvx α hα_lin)).inter (hpos_cvx β hβ_lin)
  -- Construct `z₀ ∈ U1 ∩ U2` with `z₀.re < (poly i).re`, hence `z₀ ∉ polyRegion poly`.
  have hsum_re : 0 < (u + w).re := by
    rw [Complex.add_re]
    rcases hmin_dir u (Or.inl rfl) with hure | ⟨hure, huim⟩
    · rcases hmin_dir w (Or.inr rfl) with hwre | ⟨hwre, _⟩
      · linarith
      · linarith
    · rcases hmin_dir w (Or.inr rfl) with hwre | ⟨hwre, _⟩
      · linarith
      · exfalso
        apply hcross
        simp only [cross_eq_re_im]; rw [hure, hwre]; ring
  have hsum_ne : u + w ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp only [Complex.zero_re] at this
    linarith
  set ε := r / (2 * ‖u + w‖)
  have hεpos : 0 < ε := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hsum_ne))
  let z0 := poly i - ε • (u + w)
  have hz0_ball : z0 ∈ Metric.ball (poly i) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [z0]
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hεpos]
    have hne : ‖u + w‖ ≠ 0 := (norm_pos_iff.mpr hsum_ne).ne'
    have : ε * ‖u + w‖ = r / 2 := by dsimp only [ε]; field_simp [hne]
    linarith
  have hz0_α : α z0 < 0 := by
    dsimp only [α, z0]
    rw [sub_sub_cancel_left, cross_neg_left, cross_smul_left, cross_add_left, cross_self,
      add_zero, neg_div, mul_div_cancel_right₀ _ hcross]
    linarith
  have hz0_β : β z0 < 0 := by
    dsimp only [β, z0]
    rw [sub_sub_cancel_left, cross_neg_right, cross_smul_right, cross_add_right, cross_self,
      zero_add, neg_div, mul_div_cancel_right₀ _ hcross]
    linarith
  have hz0_notMem : z0 ∉ polyRegion poly := by
    intro hmem
    have hle := le_re_of_mem_polyRegion (x0 := (poly i).re)
      (fun k => (hmin k).elim le_of_lt (fun h => le_of_eq h.1)) hmem
    dsimp only [z0] at hle
    simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hle
    nlinarith [hεpos, hsum_re]
  have hWout_pre : IsPreconnected Wout :=
    (hconv_sub α hα_lin).isPreconnected.union' ⟨z0, ⟨hz0_ball, hz0_α⟩, ⟨hz0_ball, hz0_β⟩⟩
      (hconv_sub β hβ_lin).isPreconnected
  have hWout_out : ∀ z ∈ Wout, z ∉ polyRegion poly := by
    intro z hz hzP
    have hsub := hWout_pre.subset_filledHull hWout_disj ⟨z, hz, by rwa [← polyRegion_eq]⟩
    exact hz0_notMem (by rw [polyRegion_eq]; exact hsub (Or.inl ⟨hz0_ball, hz0_α⟩))
  -- Since `poly i ∈ frontier (polyInterior poly)`, `ball (poly i) r` meets `polyInterior poly`,
  -- and any point there must lie in `Win`.
  have hi_fr : poly i ∈ frontier (polyInterior poly) := by
    rw [polyInterior_eq_sdiff hs, polyRegion_eq,
      hs.isJordanCurve_boundary.frontier_filledHull_sdiff]
    exact poly.apply_mem_boundary ℝ i
  have hmeet : (Metric.ball (poly i) r ∩ polyInterior poly).Nonempty :=
    mem_closure_iff_nhds.mp hi_fr.1 (Metric.ball (poly i) r) (Metric.ball_mem_nhds _ hr)
  obtain ⟨p0, hp0_ball, hp0_int⟩ := hmeet
  have hp0_notbd : p0 ∉ poly.boundary ℝ := by
    rw [polyInterior_eq_sdiff hs] at hp0_int
    exact hp0_int.2
  have hp0_reg : p0 ∈ polyRegion poly := by
    rw [polyInterior_eq_sdiff hs] at hp0_int
    exact hp0_int.1
  have hp0_Win : p0 ∈ Win := by
    have hα_nn : 0 ≤ α p0 := by
      by_contra hlt; push Not at hlt
      exact hWout_out p0 (Or.inl ⟨hp0_ball, hlt⟩) hp0_reg
    have hβ_nn : 0 ≤ β p0 := by
      by_contra hlt; push Not at hlt
      exact hWout_out p0 (Or.inr ⟨hp0_ball, hlt⟩) hp0_reg
    refine ⟨hp0_ball, lt_of_le_of_ne hα_nn fun h0 => ?_, lt_of_le_of_ne hβ_nn fun h0 => ?_⟩
    · exact hp0_notbd (haxes_bd p0 hp0_ball (Or.inr ⟨h0.symm, hβ_nn⟩))
    · exact hp0_notbd (haxes_bd p0 hp0_ball (Or.inl ⟨hα_nn, h0.symm⟩))
  -- Therefore all of `Win` lies in `polyInterior poly`.
  intro z hz hαz hβz
  have hsub := hconv_Win.isPreconnected.subset_filledHull hWin_disj
    ⟨p0, hp0_Win, by rwa [← polyRegion_eq]⟩
  rw [polyInterior_eq_sdiff hs, polyRegion_eq]
  exact ⟨hsub ⟨hz, hαz, hβz⟩, Set.disjoint_left.mp hWin_disj ⟨hz, hαz, hβz⟩⟩

/-- Corner barycentric coordinate along the previous edge at vertex `i`. -/
private noncomputable def cornerAlpha {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) (z : ℂ) : ℝ :=
  cross (z - poly i) (poly (nextVertex i) - poly i) /
    cross (poly (prevVertex i) - poly i) (poly (nextVertex i) - poly i)

/-- Corner barycentric coordinate along the next edge at vertex `i`. -/
private noncomputable def cornerBeta {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) (z : ℂ) : ℝ :=
  cross (poly (prevVertex i) - poly i) (z - poly i) /
    cross (poly (prevVertex i) - poly i) (poly (nextVertex i) - poly i)

private theorem corner_reconst {n : ℕ} {poly : Polygon ℂ n} {i : Fin n}
    (hcross : cross (poly (prevVertex i) - poly i) (poly (nextVertex i) - poly i) ≠ 0) (z : ℂ) :
    z - poly i = cornerAlpha poly i z • (poly (prevVertex i) - poly i) +
      cornerBeta poly i z • (poly (nextVertex i) - poly i) := by
  dsimp only [cornerAlpha, cornerBeta]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hcross]; simp only [cross_eq_re_im]; simp only [Complex.sub_re,
      Complex.sub_im]; ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp [hcross]; simp only [cross_eq_re_im]; simp only [Complex.sub_re,
      Complex.sub_im]; ring

private theorem cornerAlpha_affine {n : ℕ} {poly : Polygon ℂ n} {i : Fin n}
    (x y : ℂ) (s t : ℝ) (hst : s + t = 1) :
    cornerAlpha poly i (s • x + t • y) =
      s * cornerAlpha poly i x + t * cornerAlpha poly i y := by
  dsimp only [cornerAlpha]
  have hsub : s • x + t • y - poly i = s • (x - poly i) + t • (y - poly i) := by
    have : poly i = (s + t) • poly i := by rw [hst, one_smul]
    conv_lhs => rw [this]
    module
  rw [hsub, cross_add_left, cross_smul_left, cross_smul_left, add_div, mul_div_assoc, mul_div_assoc]

private theorem cornerBeta_affine {n : ℕ} {poly : Polygon ℂ n} {i : Fin n}
    (x y : ℂ) (s t : ℝ) (hst : s + t = 1) :
    cornerBeta poly i (s • x + t • y) =
      s * cornerBeta poly i x + t * cornerBeta poly i y := by
  dsimp only [cornerBeta]
  have hsub : s • x + t • y - poly i = s • (x - poly i) + t • (y - poly i) := by
    have : poly i = (s + t) • poly i := by rw [hst, one_smul]
    conv_lhs => rw [this]
    module
  rw [hsub, cross_add_right, cross_smul_right, cross_smul_right, add_div, mul_div_assoc,
    mul_div_assoc]

private theorem cornerAlpha_self {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) :
    cornerAlpha poly i (poly i) = 0 := by simp [cornerAlpha]

private theorem cornerBeta_self {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) :
    cornerBeta poly i (poly i) = 0 := by simp [cornerBeta]

private theorem cornerAlpha_prev {n : ℕ} {poly : Polygon ℂ n} {i : Fin n}
    (hcross : cross (poly (prevVertex i) - poly i) (poly (nextVertex i) - poly i) ≠ 0) :
    cornerAlpha poly i (poly (prevVertex i)) = 1 := div_self hcross

private theorem cornerBeta_prev {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) :
    cornerBeta poly i (poly (prevVertex i)) = 0 := by simp [cornerBeta]

private theorem cornerAlpha_next {n : ℕ} (poly : Polygon ℂ n) (i : Fin n) :
    cornerAlpha poly i (poly (nextVertex i)) = 0 := by simp [cornerAlpha]

private theorem cornerBeta_next {n : ℕ} {poly : Polygon ℂ n} {i : Fin n}
    (hcross : cross (poly (prevVertex i) - poly i) (poly (nextVertex i) - poly i) ≠ 0) :
    cornerBeta poly i (poly (nextVertex i)) = 1 := div_self hcross

/-- If no vertex outside `{prevVertex i, i, nextVertex i}` lies in the closed subtriangle
`{0 ≤ α, 0 ≤ β, α + β < c}` (`0 < c ≤ 1`), then no boundary edge enters the open subtriangle. -/
private theorem no_edge_in_subtriangle {n : ℕ} {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (i : Fin n)
    (hcross : cross (poly (prevVertex i) - poly i) (poly (nextVertex i) - poly i) ≠ 0)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hnov : ∀ k : Fin n, k ≠ prevVertex i → k ≠ i → k ≠ nextVertex i →
      ¬ (0 ≤ cornerAlpha poly i (poly k) ∧ 0 ≤ cornerBeta poly i (poly k) ∧
        cornerAlpha poly i (poly k) + cornerBeta poly i (poly k) < c)) :
    ∀ z : ℂ, 0 < cornerAlpha poly i z → 0 < cornerBeta poly i z →
      cornerAlpha poly i z + cornerBeta poly i z < c → z ∉ poly.boundary ℝ := by
  intro z hαz hβz hsumz hzbd
  set a := prevVertex i
  set b := nextVertex i
  let α := cornerAlpha poly i
  let β := cornerBeta poly i
  have hα_lin : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 →
      α (s • x + t • y) = s * α x + t * α y := cornerAlpha_affine
  have hβ_lin : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 →
      β (s • x + t • y) = s * β x + t * β y := cornerBeta_affine
  have hreconst : ∀ q : ℂ, q - poly i =
      α q • (poly a - poly i) + β q • (poly b - poly i) := corner_reconst hcross
  have hα_i : α (poly i) = 0 := cornerAlpha_self poly i
  have hβ_i : β (poly i) = 0 := cornerBeta_self poly i
  have hα_a : α (poly a) = 1 := cornerAlpha_prev hcross
  have hβ_a : β (poly a) = 0 := cornerBeta_prev poly i
  have hα_b : α (poly b) = 0 := cornerAlpha_next poly i
  have hβ_b : β (poly b) = 1 := cornerBeta_next hcross
  obtain ⟨j, hzj⟩ := mem_iUnion.mp hzbd
  have hja : j ≠ a := by
    intro hjeq
    rw [hjeq, Polygon.edgeSet_eq_image_edgePath] at hzj
    obtain ⟨s, _, hs_eq⟩ := hzj
    have hβ0 : β (poly.edgePath ℝ a s) = 0 := by
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
        show finRotate n a = i from nextVertex_prevVertex i]
      have heq : s • (poly i - poly a) + poly a = (1 - s) • poly a + s • poly i := by module
      rw [heq, hβ_lin _ _ (1 - s) s (by ring), hβ_a, hβ_i]; ring
    rw [hs_eq] at hβ0; linarith
  have hji : j ≠ i := by
    intro hjeq
    rw [hjeq, Polygon.edgeSet_eq_image_edgePath] at hzj
    obtain ⟨s, _, hs_eq⟩ := hzj
    have hα0 : α (poly.edgePath ℝ i s) = 0 := by
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
        show finRotate n i = b from rfl]
      have heq : s • (poly b - poly i) + poly i = (1 - s) • poly i + s • poly b := by module
      rw [heq, hα_lin _ _ (1 - s) s (by ring), hα_i, hα_b]
      ring
    rw [hs_eq] at hα0; linarith
  rw [Polygon.edgeSet_eq_image_edgePath] at hzj
  obtain ⟨s0, hs0, hz_eq⟩ := hzj
  set p1 := poly j
  set p2 := poly (nextVertex j)
  have hγ : ∀ s : ℝ, poly.edgePath ℝ j s = (1 - s) • p1 + s • p2 := fun s => by
    simp only [Polygon.edgePath, AffineMap.lineMap_apply_module', p1, p2,
      nextVertex_eq_finRotate]; module
  have hα_s : ∀ s : ℝ, α (poly.edgePath ℝ j s) = (1 - s) * α p1 + s * α p2 := fun s => by
    rw [hγ s, hα_lin _ _ (1 - s) s (by ring)]
  have hβ_s : ∀ s : ℝ, β (poly.edgePath ℝ j s) = (1 - s) * β p1 + s * β p2 := fun s => by
    rw [hγ s, hβ_lin _ _ (1 - s) s (by ring)]
  have hno_end : ∀ k : Fin n, k = j ∨ k = nextVertex j →
      ¬ (0 ≤ α (poly k) ∧ 0 ≤ β (poly k) ∧ α (poly k) + β (poly k) < c) := by
    intro k hk htri
    by_cases hka : k = a
    · subst hka; rw [hα_a, hβ_a] at htri; linarith
    by_cases hkb : k = b
    · subst hkb; rw [hα_b, hβ_b] at htri; linarith
    by_cases hki : k = i
    · subst hki
      rcases hk with hkj | hkj
      · exact hji hkj.symm
      · exact hja (by rw [← prevVertex_nextVertex j, ← hkj])
    exact hnov k hka hki hkb htri
  have hno_side_a : ∀ s ∈ Icc (0 : ℝ) 1, ¬ (0 ≤ α (poly.edgePath ℝ j s) ∧
      α (poly.edgePath ℝ j s) < 1 ∧ β (poly.edgePath ℝ j s) = 0) := by
    intro s hsI ⟨hα0, hα1, hβ0⟩
    set q := poly.edgePath ℝ j s
    have hq_eq : q = poly i + α q • (poly a - poly i) := by
      have := hreconst q; rw [hβ0, zero_smul, add_zero] at this
      exact eq_add_of_sub_eq' this
    have hq_a : q ∈ poly.edgeSet ℝ a := by
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨1 - α q, ⟨by linarith, by linarith⟩, ?_⟩
      conv_rhs => rw [hq_eq]
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
        show finRotate n a = i from nextVertex_prevVertex i]
      module
    have hq_j : q ∈ poly.edgeSet ℝ j := poly.edgePath_mem_edgeSet j hsI
    rcases hs.eq_vertex_of_mem_edgeSet hja hq_j hq_a with ⟨_, hq_v⟩ | ⟨h1, _⟩
    · have := congrArg α hq_v
      rw [hα_a] at this; linarith
    · exact hji (by rwa [show finRotate n a = i from nextVertex_prevVertex i] at h1)
  have hno_side_b : ∀ s ∈ Icc (0 : ℝ) 1, ¬ (0 ≤ β (poly.edgePath ℝ j s) ∧
      β (poly.edgePath ℝ j s) < 1 ∧ α (poly.edgePath ℝ j s) = 0) := by
    intro s hsI ⟨hβ0, hβ1, hα0⟩
    set q := poly.edgePath ℝ j s
    have hq_eq : q = poly i + β q • (poly b - poly i) := by
      have := hreconst q; rw [hα0, zero_smul, zero_add] at this
      exact eq_add_of_sub_eq' this
    have hq_i : q ∈ poly.edgeSet ℝ i := by
      rw [Polygon.edgeSet_eq_image_edgePath]
      refine ⟨β q, ⟨hβ0, hβ1.le⟩, ?_⟩
      conv_rhs => rw [hq_eq]
      simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
        show finRotate n i = b from rfl]
      module
    have hq_j : q ∈ poly.edgeSet ℝ j := poly.edgePath_mem_edgeSet j hsI
    rcases hs.eq_vertex_of_mem_edgeSet hji hq_j hq_i with ⟨h1, _⟩ | ⟨h1, hq_v⟩
    · exact hja (by rw [← prevVertex_nextVertex j, nextVertex_eq_finRotate, ← h1])
    · have := congrArg β hq_v
      rw [h1, show finRotate n i = b from rfl, hβ_b] at this; linarith
  have hexit_side : ∀ (e : ℝ), e ∈ ({0, 1} : Set ℝ) →
      c ≤ α (poly.edgePath ℝ j e) + β (poly.edgePath ℝ j e) := by
    intro e he
    have he_end : ¬ (0 ≤ α (poly.edgePath ℝ j e) ∧ 0 ≤ β (poly.edgePath ℝ j e) ∧
        α (poly.edgePath ℝ j e) + β (poly.edgePath ℝ j e) < c) := by
      rcases he with rfl | rfl
      · simpa [hγ] using hno_end j (Or.inl rfl)
      · simpa [hγ] using hno_end (nextVertex j) (Or.inr rfl)
    by_contra hlt_c
    push Not at hlt_c
    have he_neg : α (poly.edgePath ℝ j e) < 0 ∨ β (poly.edgePath ℝ j e) < 0 := by
      by_contra hnn; push Not at hnn
      exact he_end ⟨hnn.1, hnn.2, hlt_c⟩
    set A0 := α (poly.edgePath ℝ j s0)
    set B0 := β (poly.edgePath ℝ j s0)
    set Ae := α (poly.edgePath ℝ j e)
    set Be := β (poly.edgePath ℝ j e)
    have hA0 : 0 < A0 := by dsimp only [A0]; rwa [hz_eq]
    have hB0 : 0 < B0 := by dsimp only [B0]; rwa [hz_eq]
    have hS0 : A0 + B0 < c := by dsimp only [A0, B0]; rwa [hz_eq]
    have hlin_comb : ∀ θ : ℝ,
        α (poly.edgePath ℝ j ((1 - θ) * s0 + θ * e)) = (1 - θ) * A0 + θ * Ae ∧
        β (poly.edgePath ℝ j ((1 - θ) * s0 + θ * e)) = (1 - θ) * B0 + θ * Be := fun θ => by
      simp only [hα_s, hβ_s, A0, B0, Ae, Be]; constructor <;> ring
    have hs_Icc : ∀ θ ∈ Icc (0 : ℝ) 1, (1 - θ) * s0 + θ * e ∈ Icc (0 : ℝ) 1 := by
      intro θ hθ
      have heI : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
      exact ⟨by nlinarith [hs0.1, heI.1, hθ.1, hθ.2], by nlinarith [hs0.2, heI.2, hθ.1, hθ.2]⟩
    have hcomb_lt : ∀ θ ∈ Icc (0 : ℝ) 1,
        ((1 - θ) * A0 + θ * Ae) + ((1 - θ) * B0 + θ * Be) < c := by
      intro θ hθ
      have hre : ((1 - θ) * A0 + θ * Ae) + ((1 - θ) * B0 + θ * Be) =
          (1 - θ) * (A0 + B0) + θ * (Ae + Be) := by ring
      rw [hre]
      rcases eq_or_lt_of_le hθ.1 with rfl | hθpos
      · simpa using hS0
      · have h1 : (1 - θ) * (A0 + B0) ≤ (1 - θ) * c :=
          mul_le_mul_of_nonneg_left hS0.le (by linarith [hθ.2])
        have h2 : θ * (Ae + Be) < θ * c := mul_lt_mul_of_pos_left hlt_c hθpos
        linarith
    by_cases hAe : Ae < 0
    · by_cases hBe : Be < 0
      · set θA := A0 / (A0 - Ae)
        set θB := B0 / (B0 - Be)
        have hθA : θA ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hA0.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have hθB : θB ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hB0.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        by_cases hAB : θA ≤ θB
        · have hq := hlin_comb θA
          have hαq : α (poly.edgePath ℝ j ((1 - θA) * s0 + θA * e)) = 0 := by
            rw [hq.1]; dsimp only [θA]; field_simp [show A0 - Ae ≠ 0 by linarith]; ring
          have hβq : 0 ≤ β (poly.edgePath ℝ j ((1 - θA) * s0 + θA * e)) := by
            rw [hq.2]; have h1 : θA * (B0 - Be) ≤ B0 := (le_div_iff₀ (by linarith)).mp hAB; linarith
          have hsumq : α (poly.edgePath ℝ j ((1 - θA) * s0 + θA * e)) +
              β (poly.edgePath ℝ j ((1 - θA) * s0 + θA * e)) < c := by
            rw [hq.1, hq.2]; exact hcomb_lt θA hθA
          exact hno_side_b _ (hs_Icc θA hθA) ⟨hβq, by linarith, hαq⟩
        · push Not at hAB
          have hq := hlin_comb θB
          have hβq : β (poly.edgePath ℝ j ((1 - θB) * s0 + θB * e)) = 0 := by
            rw [hq.2]; dsimp only [θB]; field_simp [show B0 - Be ≠ 0 by linarith]; ring
          have hαq : 0 ≤ α (poly.edgePath ℝ j ((1 - θB) * s0 + θB * e)) := by
            rw [hq.1]; have h1 : θB * (A0 - Ae) ≤ A0 := (le_div_iff₀ (by linarith)).mp hAB.le
            linarith
          have hsumq : α (poly.edgePath ℝ j ((1 - θB) * s0 + θB * e)) +
              β (poly.edgePath ℝ j ((1 - θB) * s0 + θB * e)) < c := by
            rw [hq.1, hq.2]; exact hcomb_lt θB hθB
          exact hno_side_a _ (hs_Icc θB hθB) ⟨hαq, by linarith, hβq⟩
      · push Not at hBe
        set θA := A0 / (A0 - Ae)
        have hθA : θA ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hA0.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
        have hq := hlin_comb θA
        have hαq : α (poly.edgePath ℝ j ((1 - θA) * s0 + θA * e)) = 0 := by
          rw [hq.1]; dsimp only [θA]; field_simp [show A0 - Ae ≠ 0 by linarith]; ring
        have hβq : 0 ≤ β (poly.edgePath ℝ j ((1 - θA) * s0 + θA * e)) := by
          rw [hq.2]; nlinarith [hθA.1, hθA.2, hB0, hBe]
        have hsumq : α (poly.edgePath ℝ j ((1 - θA) * s0 + θA * e)) +
            β (poly.edgePath ℝ j ((1 - θA) * s0 + θA * e)) < c := by
          rw [hq.1, hq.2]; exact hcomb_lt θA hθA
        exact hno_side_b _ (hs_Icc θA hθA) ⟨hβq, by linarith, hαq⟩
    · push Not at hAe
      have hBe : Be < 0 := he_neg.resolve_left (not_lt.mpr hAe)
      set θB := B0 / (B0 - Be)
      have hθB : θB ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hB0.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
      have hq := hlin_comb θB
      have hβq : β (poly.edgePath ℝ j ((1 - θB) * s0 + θB * e)) = 0 := by
        rw [hq.2]; dsimp only [θB]; field_simp [show B0 - Be ≠ 0 by linarith]; ring
      have hαq : 0 ≤ α (poly.edgePath ℝ j ((1 - θB) * s0 + θB * e)) := by
        rw [hq.1]; nlinarith [hθB.1, hθB.2, hA0, hAe]
      have hsumq : α (poly.edgePath ℝ j ((1 - θB) * s0 + θB * e)) +
          β (poly.edgePath ℝ j ((1 - θB) * s0 + θB * e)) < c := by
        rw [hq.1, hq.2]; exact hcomb_lt θB hθB
      exact hno_side_a _ (hs_Icc θB hθB) ⟨hαq, by linarith, hβq⟩
  have hc0' := hexit_side 0 (Or.inl rfl)
  have hc1' := hexit_side 1 (Or.inr rfl)
  have hAtS0 : α (poly.edgePath ℝ j s0) + β (poly.edgePath ℝ j s0) =
      (1 - s0) * (α (poly.edgePath ℝ j 0) + β (poly.edgePath ℝ j 0)) +
        s0 * (α (poly.edgePath ℝ j 1) + β (poly.edgePath ℝ j 1)) := by
    simp only [hα_s, hβ_s]; ring
  rw [hz_eq] at hAtS0
  have h1 := mul_le_mul_of_nonneg_left hc0' (show 0 ≤ 1 - s0 by linarith [hs0.2])
  have h2 := mul_le_mul_of_nonneg_left hc1' hs0.1
  linarith

/-- **Existence of an internal diagonal**: every simple polygon with `n ≥ 4` vertices has an
internal diagonal `(a, b)`. -/
theorem exists_internal_diagonal {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) (hn : 4 ≤ n) :
    ∃ a b : Fin n, IsInternalDiagonal poly a b := by
  -- Pick the lexicographically leftmost vertex `i`.
  let lexLE : Fin n → Fin n → Prop := fun j k =>
    (poly j).re < (poly k).re ∨ ((poly j).re = (poly k).re ∧ (poly j).im ≤ (poly k).im)
  have hlex_exists : ∃ i : Fin n, ∀ k : Fin n, lexLE i k := by
    classical
    let s : Finset (Fin n) := Finset.univ
    have hs_ne : s.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let minRe := (s.image fun k => (poly k).re).min' (hs_ne.image _)
    let sRe := s.filter fun k => (poly k).re = minRe
    have hsRe_ne : sRe.Nonempty := by
      have hmem := Finset.min'_mem (s.image fun k => (poly k).re) (hs_ne.image _)
      obtain ⟨k, hk, hkre⟩ := Finset.mem_image.mp hmem
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkre⟩⟩
    obtain ⟨i, hi_mem, hi_min⟩ := sRe.exists_min_image (fun k => (poly k).im) hsRe_ne
    refine ⟨i, fun k => ?_⟩
    have hire : (poly i).re = minRe := (Finset.mem_filter.mp hi_mem).2
    have hle : minRe ≤ (poly k).re :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (hire ▸ hlt)
    · exact Or.inr ⟨hire.trans heq, hi_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq.symm⟩)⟩
  obtain ⟨i, hmin⟩ := hlex_exists
  obtain ⟨hcross, r, hr, hsector⟩ := lex_min_corner_sector_subset_polyInterior hs i hmin
  set a := prevVertex i
  set b := nextVertex i
  set u := poly a - poly i
  set w := poly b - poly i
  let α := cornerAlpha poly i
  let β := cornerBeta poly i
  have hα_i : α (poly i) = 0 := cornerAlpha_self poly i
  have hβ_i : β (poly i) = 0 := cornerBeta_self poly i
  have hα_a : α (poly a) = 1 := cornerAlpha_prev hcross
  have hβ_a : β (poly a) = 0 := cornerBeta_prev poly i
  have hα_b : α (poly b) = 0 := cornerAlpha_next poly i
  have hβ_b : β (poly b) = 1 := cornerBeta_next hcross
  have hα_lin : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 →
      α (s • x + t • y) = s * α x + t * α y := cornerAlpha_affine
  have hβ_lin : ∀ x y : ℂ, ∀ s t : ℝ, s + t = 1 →
      β (s • x + t • y) = s * β x + t * β y := cornerBeta_affine
  have hreconst : ∀ z : ℂ, z - poly i = α z • u + β z • w := corner_reconst hcross
  have hai : a ≠ i := by
    intro heq
    have hnd := hs.hasNondegenerateEdges a
    rw [show finRotate n a = i from nextVertex_prevVertex i, heq] at hnd
    exact hnd rfl
  have hbi : b ≠ i := by
    intro heq
    exact hs.hasNondegenerateEdges i (by change poly i = poly b; rw [heq])
  have hab : a ≠ b := by
    intro heq
    have h1 : α (poly a) = α (poly b) := congrArg (fun k => α (poly k)) heq
    rw [hα_a, hα_b] at h1; norm_num at h1
  have hba_next : b ≠ nextVertex a := by
    intro heq; rw [nextVertex_prevVertex] at heq; exact hbi heq
  have hab_next : a ≠ nextVertex b := by
    intro heq
    have h1 : nextVertex (nextVertex (nextVertex a)) = a := by
      rw [show nextVertex a = i from nextVertex_prevVertex i, ← heq]
    have h2 : shiftFin a 3 = a := by
      simpa only [shiftFin_succ, shiftFin_zero] using h1
    have hval := congrArg Fin.val h2
    dsimp only [shiftFin] at hval
    have ha_lt : a.val < n := a.isLt
    by_cases hlt : a.val + 3 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hno_edge_in_subtri := no_edge_in_subtriangle hs i hcross
  -- Now split into Case 1 (no other vertex in closed `△(a, i, b)`) and Case 2 (some vertex in `△`).
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun k =>
    k ≠ a ∧ k ≠ i ∧ k ≠ b ∧ 0 ≤ α (poly k) ∧ 0 ≤ β (poly k) ∧ α (poly k) + β (poly k) ≤ 1
  by_cases hS : S.Nonempty
  · -- Case 2: pick `m ∈ S` minimizing `α (poly m) + β (poly m)`!
    obtain ⟨m, hmS, hm_min⟩ := S.exists_min_image (fun k => α (poly k) + β (poly k)) hS
    obtain ⟨hma, hmi, hmb, hαm, hβm, hsumm⟩ := (Finset.mem_filter.mp hmS).2
    -- Note `0 < α (poly m)` and `0 < β (poly m)` because `poly m` cannot lie on edges `a` or `i`!
    have hαm_pos : 0 < α (poly m) := by
      refine lt_of_le_of_ne hαm fun h0 => ?_
      have hm_eq : poly m = poly i + β (poly m) • w := by
        have := hreconst (poly m); rw [← h0, zero_smul, zero_add] at this
        exact eq_add_of_sub_eq' this
      have hm_edge : poly m ∈ poly.edgeSet ℝ i := by
        rw [Polygon.edgeSet_eq_image_edgePath]
        refine ⟨β (poly m), ⟨hβm, by linarith⟩, ?_⟩
        conv_rhs => rw [hm_eq]
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
          show finRotate n i = b from rfl, w]
        module
      exact hs.apply_notMem_edgeSet hmi hmb hm_edge
    have hβm_pos : 0 < β (poly m) := by
      refine lt_of_le_of_ne hβm fun h0 => ?_
      have hm_eq : poly m = poly i + α (poly m) • u := by
        have := hreconst (poly m); rw [← h0, zero_smul, add_zero] at this
        exact eq_add_of_sub_eq' this
      have hm_edge : poly m ∈ poly.edgeSet ℝ a := by
        rw [Polygon.edgeSet_eq_image_edgePath]
        refine ⟨1 - α (poly m), ⟨by linarith, by linarith⟩, ?_⟩
        conv_rhs => rw [hm_eq]
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
          show finRotate n a = i from nextVertex_prevVertex i, u]
        module
      exact hs.apply_notMem_edgeSet hma
        (by rwa [show finRotate n a = i from nextVertex_prevVertex i]) hm_edge
    set c := α (poly m) + β (poly m)
    have hcpos : 0 < c := add_pos hαm_pos hβm_pos
    have hnov : ∀ k : Fin n, k ≠ a → k ≠ i → k ≠ b →
        ¬ (0 ≤ α (poly k) ∧ 0 ≤ β (poly k) ∧ α (poly k) + β (poly k) < c) := by
      intro k hka hki hkb ⟨h1, h2, h3⟩
      have hkS : k ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, hka, hki, hkb, h1, h2, h3.le.trans hsumm⟩
      linarith [hm_min k hkS]
    -- Every `z ∈ openSegment ℝ (poly i) (poly m)` satisfies `0 < α z`, `0 < β z`, `α z + β z < c`.
    have hdisj : Disjoint (openSegment ℝ (poly i) (poly m)) (poly.boundary ℝ) := by
      refine Set.disjoint_left.mpr fun z hz => ?_
      rw [openSegment_eq_image'] at hz
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
      have hcomb : poly i + s • (poly m - poly i) = (1 - s) • poly i + s • poly m := by module
      have hαz : 0 < α (poly i + s • (poly m - poly i)) := by
        rw [hcomb, hα_lin _ _ (1 - s) s (by ring), hα_i]; nlinarith
      have hβz : 0 < β (poly i + s • (poly m - poly i)) := by
        rw [hcomb, hβ_lin _ _ (1 - s) s (by ring), hβ_i]; nlinarith
      have hsumz : α (poly i + s • (poly m - poly i)) + β (poly i + s • (poly m - poly i)) < c := by
        rw [hcomb, hα_lin _ _ (1 - s) s (by ring), hβ_lin _ _ (1 - s) s (by ring), hα_i, hβ_i]
        dsimp only [c]; nlinarith
      exact hno_edge_in_subtri c hcpos hsumm hnov _ hαz hβz hsumz
    -- Pick a small point on `openSegment ℝ (poly i) (poly m)` inside `ball (poly i) r`!
    have hmi_ne : poly m - poly i ≠ 0 := by
      intro h0
      have := congrArg α (sub_eq_zero.mp h0)
      rw [hα_i] at this; linarith
    set s0 := min (1 / 2 : ℝ) (r / (2 * ‖poly m - poly i‖))
    have hs0_pos : 0 < s0 :=
      lt_min (by norm_num) (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hmi_ne)))
    have hs0_lt1 : s0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let p0 := poly i + s0 • (poly m - poly i)
    have hp0_seg : p0 ∈ openSegment ℝ (poly i) (poly m) :=
      openSegment_eq_image' ℝ (poly i) (poly m) ▸ ⟨s0, ⟨hs0_pos, hs0_lt1⟩, rfl⟩
    have hp0_ball : p0 ∈ Metric.ball (poly i) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [p0]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0_pos]
      have h1 : s0 ≤ r / (2 * ‖poly m - poly i‖) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (poly m - poly i))
      have hne : ‖poly m - poly i‖ ≠ 0 := (norm_pos_iff.mpr hmi_ne).ne'
      have h3 : r / (2 * ‖poly m - poly i‖) * ‖poly m - poly i‖ = r / 2 := by field_simp [hne]
      linarith
    have hp0_int : p0 ∈ polyInterior poly := by
      have hcomb : p0 = (1 - s0) • poly i + s0 • poly m := by dsimp only [p0]; module
      refine hsector p0 hp0_ball ?_ ?_
      · change 0 < α p0
        rw [hcomb, hα_lin _ _ (1 - s0) s0 (by ring), hα_i]; nlinarith
      · change 0 < β p0
        rw [hcomb, hβ_lin _ _ (1 - s0) s0 (by ring), hβ_i]; nlinarith
    have hopen_sub : openSegment ℝ (poly i) (poly m) ⊆ polyInterior poly := by
      have hopen_pre : IsPreconnected (openSegment ℝ (poly i) (poly m)) := by
        rw [openSegment_eq_image']
        exact isPreconnected_Ioo.image _
          (by fun_prop : Continuous fun s : ℝ => poly i + s • (poly m - poly i)).continuousOn
      have hsub := hopen_pre.subset_filledHull hdisj ⟨p0, hp0_seg, by
        rw [polyInterior_eq_sdiff hs, polyRegion_eq] at hp0_int; exact hp0_int.1⟩
      intro z hz
      rw [polyInterior_eq_sdiff hs, polyRegion_eq]
      exact ⟨hsub hz, Set.disjoint_left.mp hdisj hz⟩
    refine ⟨i, m, hmi.symm, hmb, ?_, hopen_sub⟩
    intro heq
    exact hma (by rw [← prevVertex_nextVertex m, ← heq])
  · -- Case 1: `S = ∅`, so `(a, b)` is an internal diagonal!
    have hnov : ∀ k : Fin n, k ≠ a → k ≠ i → k ≠ b →
        ¬ (0 ≤ α (poly k) ∧ 0 ≤ β (poly k) ∧ α (poly k) + β (poly k) < 1) := by
      intro k hka hki hkb ⟨h1, h2, h3⟩
      exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hka, hki, hkb, h1, h2, h3.le⟩⟩
    -- First show the open triangle `T_open = {z | 0 < α z ∧ 0 < β z ∧ α z + β z < 1}` lies in
    -- `polyInterior poly`.
    let Topen : Set ℂ := {z | 0 < α z ∧ 0 < β z ∧ α z + β z < 1}
    have hTopen_disj : Disjoint Topen (poly.boundary ℝ) :=
      Set.disjoint_left.mpr fun z ⟨h1, h2, h3⟩ =>
        hno_edge_in_subtri 1 zero_lt_one le_rfl hnov z h1 h2 h3
    have hTopen_conv : Convex ℝ Topen := by
      intro x hx y hy s t hs' ht' hst
      simp only [Topen, mem_ofPred_eq] at hx hy ⊢
      rw [hα_lin x y s t hst, hβ_lin x y s t hst]
      rcases eq_or_lt_of_le hs' with rfl | hspos
      · have ht1 : t = 1 := by linarith
        subst ht1; simpa using hy
      · refine ⟨add_pos_of_pos_of_nonneg (mul_pos hspos hx.1) (mul_nonneg ht' hy.1.le),
          add_pos_of_pos_of_nonneg (mul_pos hspos hx.2.1) (mul_nonneg ht' hy.2.1.le), ?_⟩
        nlinarith [hspos, ht', hst, hx.2.2, hy.2.2]
    -- Find a point `p0 ∈ Topen ∩ polyInterior poly` near `poly i`.
    have huw_ne : u + w ≠ 0 := by
      intro h0
      have : cross u w = 0 := by
        have hw_eq : w = -u := eq_neg_of_add_eq_zero_right h0
        rw [hw_eq, cross_neg_right, cross_self, neg_zero]
      exact hcross this
    set ε := min (1 / 4 : ℝ) (r / (2 * ‖u + w‖))
    have hεpos : 0 < ε :=
      lt_min (by norm_num) (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr huw_ne)))
    let p0 := poly i + ε • (u + w)
    have hp0_α : α p0 = ε := by
      dsimp only [α, cornerAlpha, p0]
      rw [add_sub_cancel_left, cross_smul_left, cross_add_left, cross_self, add_zero,
        mul_div_cancel_right₀ _ hcross]
    have hp0_β : β p0 = ε := by
      dsimp only [β, cornerBeta, p0]
      rw [add_sub_cancel_left, cross_smul_right, cross_add_right, cross_self, zero_add,
        mul_div_cancel_right₀ _ hcross]
    have hp0_Topen : p0 ∈ Topen := ⟨by linarith [hp0_α], by linarith [hp0_β],
      by linarith [hp0_α, hp0_β, min_le_left (1 / 4 : ℝ) (r / (2 * ‖u + w‖))]⟩
    have hp0_ball : p0 ∈ Metric.ball (poly i) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [p0]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hεpos]
      have h1 : ε ≤ r / (2 * ‖u + w‖) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (u + w))
      have hne : ‖u + w‖ ≠ 0 := (norm_pos_iff.mpr huw_ne).ne'
      have h3 : r / (2 * ‖u + w‖) * ‖u + w‖ = r / 2 := by field_simp [hne]
      linarith
    have hp0_int : p0 ∈ polyInterior poly :=
      hsector p0 hp0_ball (by change 0 < α p0; linarith) (by change 0 < β p0; linarith)
    have hTopen_sub : Topen ⊆ polyInterior poly := by
      have hsub := hTopen_conv.isPreconnected.subset_filledHull hTopen_disj
        ⟨p0, hp0_Topen, by rw [polyInterior_eq_sdiff hs, polyRegion_eq] at hp0_int; exact hp0_int.1⟩
      intro z hz
      rw [polyInterior_eq_sdiff hs, polyRegion_eq]
      exact ⟨hsub hz, Set.disjoint_left.mp hTopen_disj hz⟩
    -- Now show `openSegment ℝ (poly a) (poly b)` is disjoint from `poly.boundary ℝ`!
    have hdiag_disj : Disjoint (openSegment ℝ (poly a) (poly b)) (poly.boundary ℝ) := by
      refine Set.disjoint_left.mpr fun z hz hzbd => ?_
      rw [openSegment_eq_image] at hz
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
      have hαz : α ((1 - s) • poly a + s • poly b) = 1 - s := by
        rw [hα_lin _ _ (1 - s) s (by ring), hα_a, hα_b]; ring
      have hβz : β ((1 - s) • poly a + s • poly b) = s := by
        rw [hβ_lin _ _ (1 - s) s (by ring), hβ_a, hβ_b]; ring
      obtain ⟨j, hzj⟩ := mem_iUnion.mp hzbd
      -- Edge `j` cannot be `a` or `i` (where `β = 0` or `α = 0`).
      have hja : j ≠ a := by
        rintro rfl
        rw [Polygon.edgeSet_eq_image_edgePath] at hzj
        obtain ⟨t, _, ht⟩ := hzj
        have hβ0 : β (poly.edgePath ℝ a t) = 0 := by
          simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
            show finRotate n a = i from nextVertex_prevVertex i]
          have heq : t • (poly i - poly a) + poly a = (1 - t) • poly a + t • poly i := by module
          rw [heq, hβ_lin _ _ (1 - t) t (by ring), hβ_a, hβ_i]; ring
        rw [ht, hβz] at hβ0; linarith
      have hji : j ≠ i := by
        intro hjeq
        rw [hjeq, Polygon.edgeSet_eq_image_edgePath] at hzj
        obtain ⟨t, _, ht⟩ := hzj
        have hα0 : α (poly.edgePath ℝ i t) = 0 := by
          simp only [Polygon.edgePath, AffineMap.lineMap_apply_module',
            show finRotate n i = b from rfl]
          have heq : t • (poly b - poly i) + poly i = (1 - t) • poly i + t • poly b := by module
          rw [heq, hα_lin _ _ (1 - t) t (by ring), hα_i, hα_b]; ring
        rw [ht, hαz] at hα0; linarith
      -- Parameterize edge `j` as `(1 - t) • p1 + t • p2`.
      rw [Polygon.edgeSet_eq_image_edgePath] at hzj
      obtain ⟨t0, ht0, ht_eq⟩ := hzj
      set p1 := poly j
      set p2 := poly (nextVertex j)
      have hγ : ∀ t : ℝ, poly.edgePath ℝ j t = (1 - t) • p1 + t • p2 := fun t => by
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_module', p1, p2,
          nextVertex_eq_finRotate]; module
      -- Neither `p1` nor `p2` can be strictly inside `{0 < α, 0 < β, α + β = 1}` (else in `S`),
      -- and the segment cannot enter `Topen` (disjoint from `poly.boundary ℝ`).
      -- Hence `α + β ≥ 1` at both `p1` and `p2` — in fact `α + β = 1` at both if `t0 ∈ (0, 1)`.
      have hsum_ge1 : ∀ t ∈ Icc (0 : ℝ) 1,
          0 < α (poly.edgePath ℝ j t) → 0 < β (poly.edgePath ℝ j t) →
          1 ≤ α (poly.edgePath ℝ j t) + β (poly.edgePath ℝ j t) := by
        intro t ht h1 h2
        by_contra hlt; push Not at hlt
        exact Set.disjoint_left.mp hTopen_disj ⟨h1, h2, hlt⟩
          (mem_iUnion.mpr ⟨j, poly.edgePath_mem_edgeSet j ht⟩)
      -- Check if `t0 = 0` or `t0 = 1`: then `z = poly j` or `z = poly (nextVertex j)` is a vertex
      -- with `0 < α < 1`, `0 < β < 1`, `α + β = 1`, contradicting `S = ∅`!
      have ht0_Ioo : t0 ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht0.1 fun h0 => ?_, lt_of_le_of_ne ht0.2 fun h1 => ?_⟩
        · have hj_eq : poly j = (1 - s) • poly a + s • poly b := by
            have := ht_eq; rw [← h0, hγ 0] at this; simpa [p1] using this
          have hja' : j ≠ a := hja
          have hji' : j ≠ i := hji
          have hjb' : j ≠ b := by
            rintro rfl; have := congrArg α hj_eq; rw [hα_b, hαz] at this; linarith
          exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hja', hji', hjb',
            by rw [hj_eq, hαz]; linarith, by rw [hj_eq, hβz]; linarith,
            by rw [hj_eq, hαz, hβz]; linarith⟩⟩
        · have hnj_eq : poly (nextVertex j) = (1 - s) • poly a + s • poly b := by
            have := ht_eq; rw [h1, hγ 1] at this; simpa [p2] using this
          have hnja : nextVertex j ≠ a := by
            intro h; have := congrArg β hnj_eq; rw [h, hβ_a, hβz] at this; linarith
          have hnji : nextVertex j ≠ i := by
            intro h; exact hja (by rw [← prevVertex_nextVertex j, h])
          have hnjb : nextVertex j ≠ b := by
            intro h; have := congrArg α hnj_eq; rw [h, hα_b, hαz] at this; linarith
          exact hS ⟨nextVertex j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnja, hnji, hnjb,
            by rw [hnj_eq, hαz]; linarith, by rw [hnj_eq, hβz]; linarith,
            by rw [hnj_eq, hαz, hβz]; linarith⟩⟩
      -- Since `t0 ∈ (0, 1)` and `α(γ t0) = 1 - s > 0`, `β(γ t0) = s > 0`, for small `δ > 0`,
      -- both `t0 - δ` and `t0 + δ` keep `α > 0, β > 0`, hence `α + β ≥ 1` on both sides of `t0`!
      -- Since `t ↦ α(γ t) + β(γ t)` is affine and equals `1` at `t0`, it must be CONSTANTLY `1`!
      have hα_t : ∀ t : ℝ, α (poly.edgePath ℝ j t) = (1 - t) * α p1 + t * α p2 := fun t => by
        rw [hγ t, hα_lin _ _ (1 - t) t (by ring)]
      have hβ_t : ∀ t : ℝ, β (poly.edgePath ℝ j t) = (1 - t) * β p1 + t * β p2 := fun t => by
        rw [hγ t, hβ_lin _ _ (1 - t) t (by ring)]
      set g1 := α p1 + β p1
      set g2 := α p2 + β p2
      have hgt : ∀ t : ℝ, α (poly.edgePath ℝ j t) + β (poly.edgePath ℝ j t) =
          (1 - t) * g1 + t * g2 := fun t => by rw [hα_t t, hβ_t t]; dsimp only [g1, g2]; ring
      have hgt0 : (1 - t0) * g1 + t0 * g2 = 1 := by
        rw [← hgt t0, ht_eq, hαz, hβz]; ring
      have hslope0 : g2 - g1 = 0 := by
        by_contra hne
        -- Continuity of `α(γ t)` and `β(γ t)` at `t0` gives small `δ > 0` with `α > 0, β > 0`.
        set M := |α p2 - α p1| + |β p2 - β p1| + 1
        have hM : 0 < M := by positivity
        set δ := min (min t0 (1 - t0)) (min (1 - s) s / (2 * M))
        have hδ : 0 < δ := lt_min (lt_min ht0_Ioo.1 (by linarith [ht0_Ioo.2]))
          (div_pos (lt_min (by linarith) hs0) (mul_pos two_pos hM))
        have hstep : ∀ σ : ℝ, |σ| = δ →
            t0 + σ ∈ Icc (0 : ℝ) 1 ∧ 0 < α (poly.edgePath ℝ j (t0 + σ)) ∧
              0 < β (poly.edgePath ℝ j (t0 + σ)) := by
          intro σ hσ
          have hσle1 : |σ| ≤ t0 := hσ ▸ (min_le_left _ _).trans (min_le_left _ _)
          have hσle2 : |σ| ≤ 1 - t0 := hσ ▸ (min_le_left _ _).trans (min_le_right _ _)
          have hσle3 : |σ| * M ≤ min (1 - s) s / 2 := by
            have h3 : δ ≤ min (1 - s) s / (2 * M) := min_le_right _ _
            have hmul := mul_le_mul_of_nonneg_right (hσ ▸ h3) hM.le
            have hsimp : min (1 - s) s / (2 * M) * M = min (1 - s) s / 2 := by
              field_simp [hM.ne']
            linarith
          have hIcc : t0 + σ ∈ Icc (0 : ℝ) 1 :=
            ⟨by linarith [neg_abs_le σ], by linarith [le_abs_self σ]⟩
          have hα_diff : α (poly.edgePath ℝ j (t0 + σ)) = (1 - s) + σ * (α p2 - α p1) := by
            have := hα_t t0; rw [ht_eq, hαz] at this
            rw [hα_t (t0 + σ)]; linarith
          have hβ_diff : β (poly.edgePath ℝ j (t0 + σ)) = s + σ * (β p2 - β p1) := by
            have := hβ_t t0; rw [ht_eq, hβz] at this
            rw [hβ_t (t0 + σ)]; linarith
          have h1 : |σ * (α p2 - α p1)| ≤ |σ| * M := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith [abs_nonneg (β p2 - β p1)])
              (abs_nonneg σ)
          have h2 : |σ * (β p2 - β p1)| ≤ |σ| * M := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith [abs_nonneg (α p2 - α p1)])
              (abs_nonneg σ)
          refine ⟨hIcc, ?_, ?_⟩
          · rw [hα_diff]
            have := neg_abs_le (σ * (α p2 - α p1))
            linarith [min_le_left (1 - s) s]
          · rw [hβ_diff]
            have := neg_abs_le (σ * (β p2 - β p1))
            linarith [min_le_right (1 - s) s]
        obtain ⟨hI1, hα1, hβ1⟩ := hstep δ (abs_of_pos hδ)
        obtain ⟨hI2, hα2, hβ2⟩ := hstep (-δ) (by rw [abs_neg, abs_of_pos hδ])
        have hge1 := hsum_ge1 _ hI1 hα1 hβ1
        have hge2 := hsum_ge1 _ hI2 hα2 hβ2
        rw [hgt (t0 + δ)] at hge1
        rw [hgt (t0 + -δ)] at hge2
        have hpos1 : 0 ≤ δ * (g2 - g1) := by nlinarith
        have hpos2 : 0 ≤ -δ * (g2 - g1) := by nlinarith
        have hmul0 : δ * (g2 - g1) = 0 := by linarith
        exact hne ((mul_eq_zero.mp hmul0).resolve_left hδ.ne')
      -- So `g1 = g2 = 1`: the ENTIRE edge `j` lies on the line `α + β = 1`!
      have hg21 : g2 = g1 := sub_eq_zero.mp hslope0
      have hg1 : g1 = 1 := by rw [hg21] at hgt0; linarith
      have hg2 : g2 = 1 := by linarith
      -- Since `α(γ t0) = 1 - s ∈ (0, 1)`, either `p1` or `p2` lies on `segment (poly a) (poly b)`
      -- or the segment `p1 p2` crosses both `poly a` (`α = 1`) and `poly b` (`α = 0`).
      -- Either way, edge `j` contains `poly a` or `poly b` or a vertex in `S`!
      have hα_end : ∀ k : Fin n, (k = j ∨ k = nextVertex j) → α (poly k) + β (poly k) = 1 →
          α (poly k) ≤ 0 ∨ 1 ≤ α (poly k) := by
        intro k hk hsum1
        by_contra hmid; push Not at hmid
        have hka : k ≠ a := by rintro rfl; linarith [hα_a]
        have hki : k ≠ i := by rintro rfl; linarith [hα_i]
        have hkb : k ≠ b := by rintro rfl; linarith [hα_b]
        exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hka, hki, hkb,
          hmid.1.le, by linarith, hsum1.le⟩⟩
      have h1_out := hα_end j (Or.inl rfl) hg1
      have h2_out := hα_end (nextVertex j) (Or.inr rfl) hg2
      -- Since `(1 - t0) * α p1 + t0 * α p2 = 1 - s ∈ (0, 1)`, one of `α p1, α p2` is `≤ 0` and
      -- the other is `≥ 1`! So BOTH `poly a` (`α = 1, β = 0`) and `poly b` (`α = 0, β = 1`) lie
      -- on edge `j`!
      have hαt0 : (1 - t0) * α p1 + t0 * α p2 = 1 - s := by
        have := hα_t t0; rw [ht_eq, hαz] at this; exact this.symm
      have hcross_both : (α p1 ≤ 0 ∧ 1 ≤ α p2) ∨ (1 ≤ α p1 ∧ α p2 ≤ 0) := by
        rcases h1_out with h1 | h1 <;> rcases h2_out with h2 | h2
        · exfalso; nlinarith [ht0_Ioo.1, ht0_Ioo.2, hs0, hs1]
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exfalso; nlinarith [ht0_Ioo.1, ht0_Ioo.2, hs0, hs1]
      have hmem_of_α : ∀ (target : ℝ), target ∈ Icc (0 : ℝ) 1 →
          (α p1 ≤ target ∧ target ≤ α p2) ∨ (α p2 ≤ target ∧ target ≤ α p1) →
          ∃ t ∈ Icc (0 : ℝ) 1, α (poly.edgePath ℝ j t) = target ∧
            β (poly.edgePath ℝ j t) = 1 - target := by
        intro target _ hbet
        have hne : α p2 - α p1 ≠ 0 := by
          rcases hcross_both with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        set t := (target - α p1) / (α p2 - α p1)
        have htI : t ∈ Icc (0 : ℝ) 1 := by
          rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hpos : 0 < α p2 - α p1 := by
              rcases hcross_both with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
            exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
          · have hneg : α p2 - α p1 < 0 := by
              rcases hcross_both with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
            refine ⟨div_nonneg_of_nonpos (by linarith) hneg.le,
              (div_le_one_of_neg hneg).mpr (by linarith)⟩
        refine ⟨t, htI, ?_, ?_⟩
        · rw [hα_t t]; dsimp only [t]; field_simp [hne]; ring
        · have hsumt : α (poly.edgePath ℝ j t) + β (poly.edgePath ℝ j t) = 1 := by
            rw [hgt t, hg1, hg2]; ring
          have hαval : α (poly.edgePath ℝ j t) = target := by
            rw [hα_t t]; dsimp only [t]; field_simp [hne]; ring
          linarith
      -- Both `poly a` and `poly b` lie on `poly.edgeSet ℝ j`!
      have ha_mem_j : poly a ∈ poly.edgeSet ℝ j := by
        obtain ⟨t, htI, hαt', hβt'⟩ := hmem_of_α 1 ⟨zero_le_one, le_rfl⟩
          (hcross_both.imp (fun h => ⟨by linarith, h.2⟩) (fun h => ⟨by linarith, h.1⟩))
        have heq : poly.edgePath ℝ j t = poly a := by
          have := hreconst (poly.edgePath ℝ j t)
          rw [hαt', hβt', sub_self, one_smul, zero_smul, add_zero] at this
          dsimp only [u] at this
          exact sub_left_injective this
        rw [← heq]
        exact poly.edgePath_mem_edgeSet j htI
      have hb_mem_j : poly b ∈ poly.edgeSet ℝ j := by
        obtain ⟨t, htI, hαt', hβt'⟩ := hmem_of_α 0 ⟨le_rfl, zero_le_one⟩
          (hcross_both.imp (fun h => ⟨h.1, by linarith⟩) (fun h => ⟨h.2, by linarith⟩))
        have heq : poly.edgePath ℝ j t = poly b := by
          have := hreconst (poly.edgePath ℝ j t)
          rw [hαt', hβt', sub_zero, zero_smul, one_smul, zero_add] at this
          dsimp only [w] at this
          exact sub_left_injective this
        rw [← heq]
        exact poly.edgePath_mem_edgeSet j htI
      -- Since `poly a ∈ edgeSet j` and `poly b ∈ edgeSet j`, by `IsSimple.apply_notMem_edgeSet`,
      -- `a ∈ {j, nextVertex j}` and `b ∈ {j, nextVertex j}`!
      have ha_end : a = j ∨ a = nextVertex j := by
        by_contra hnot; push Not at hnot
        exact hs.apply_notMem_edgeSet hnot.1 hnot.2 ha_mem_j
      have hb_end : b = j ∨ b = nextVertex j := by
        by_contra hnot; push Not at hnot
        exact hs.apply_notMem_edgeSet hnot.1 hnot.2 hb_mem_j
      rcases ha_end with haj | haj
      · exact hja haj.symm
      · rcases hb_end with hbj | hbj
        · exact hab_next (haj.trans (congrArg nextVertex hbj.symm))
        · exact hab (haj.trans hbj.symm)
    -- Every point `z ∈ openSegment ℝ (poly a) (poly b)` is connected inside `(poly.boundary ℝ)ᶜ`
    -- to `Topen ⊆ polyInterior poly` (along the ray toward `poly i`)!
    have hdiag_sub : openSegment ℝ (poly a) (poly b) ⊆ polyInterior poly := by
      intro z hz
      have hseg_disj : Disjoint (Ioc (0 : ℝ) 1 |>.image fun t => (1 - t) • poly i + t • z)
          (poly.boundary ℝ) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rcases eq_or_lt_of_le ht1 with rfl | htlt
        · simp only [sub_self, zero_smul, one_smul, zero_add]
          exact Set.disjoint_left.mp hdiag_disj hz
        · rw [openSegment_eq_image] at hz
          obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
          dsimp only at *
          have hαz' : α ((1 - s) • poly a + s • poly b) = 1 - s := by
            rw [hα_lin _ _ (1 - s) s (by ring), hα_a, hα_b]; ring
          have hβz' : β ((1 - s) • poly a + s • poly b) = s := by
            rw [hβ_lin _ _ (1 - s) s (by ring), hβ_a, hβ_b]; ring
          have h1 : 0 < α ((1 - t) • poly i + t • ((1 - s) • poly a + s • poly b)) := by
            rw [hα_lin _ _ (1 - t) t (by ring), hα_i, hαz']; nlinarith
          have h2 : 0 < β ((1 - t) • poly i + t • ((1 - s) • poly a + s • poly b)) := by
            rw [hβ_lin _ _ (1 - t) t (by ring), hβ_i, hβz']; nlinarith
          have h3 : α ((1 - t) • poly i + t • ((1 - s) • poly a + s • poly b)) +
              β ((1 - t) • poly i + t • ((1 - s) • poly a + s • poly b)) < 1 := by
            rw [hα_lin _ _ (1 - t) t (by ring), hβ_lin _ _ (1 - t) t (by ring), hα_i, hβ_i,
              hαz', hβz']
            nlinarith
          exact Set.disjoint_left.mp hTopen_disj ⟨h1, h2, h3⟩
      have hconn : IsPreconnected ((fun t : ℝ => (1 - t) • poly i + t • z) '' Ioc 0 1) :=
        isPreconnected_Ioc.image _
          (by fun_prop : Continuous fun t : ℝ => (1 - t) • poly i + t • z).continuousOn
      have hhalf_in : (1 - (1 / 2 : ℝ)) • poly i + (1 / 2 : ℝ) • z ∈ Topen := by
        rw [openSegment_eq_image] at hz
        obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
        dsimp only at *
        have hαz' : α ((1 - s) • poly a + s • poly b) = 1 - s := by
          rw [hα_lin _ _ (1 - s) s (by ring), hα_a, hα_b]; ring
        have hβz' : β ((1 - s) • poly a + s • poly b) = s := by
          rw [hβ_lin _ _ (1 - s) s (by ring), hβ_a, hβ_b]; ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hα_lin _ _ (1 - 1 / 2) (1 / 2) (by ring), hα_i, hαz']; linarith
        · rw [hβ_lin _ _ (1 - 1 / 2) (1 / 2) (by ring), hβ_i, hβz']; linarith
        · rw [hα_lin _ _ (1 - 1 / 2) (1 / 2) (by ring), hβ_lin _ _ (1 - 1 / 2) (1 / 2) (by ring),
            hα_i, hβ_i, hαz', hβz']; linarith
      have hsub := hconn.subset_filledHull hseg_disj
        ⟨(1 - (1 / 2 : ℝ)) • poly i + (1 / 2 : ℝ) • z, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, by
          have := hTopen_sub hhalf_in
          rw [polyInterior_eq_sdiff hs, polyRegion_eq] at this
          exact this.1⟩
      rw [polyInterior_eq_sdiff hs, polyRegion_eq]
      exact ⟨hsub ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp⟩, Set.disjoint_left.mp hdiag_disj hz⟩
    exact ⟨a, b, hab, hba_next, hab_next, hdiag_sub⟩

end Papers.arxiv_2412_15053
