module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.ConvexPolygon

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Sector, Rotation, and Edge-Polygon Geometry (Section 3.1)

Auxiliary planar convex-geometry machinery used to prove
**Lemma `lemma:greedy-island-intersection-bound`** (`main.tex:508-510`):

* `InOpenSector` / `OnPosRay` and the purely algebraic `segment_crosses_sector_boundary`;
* Planar rotations `rotPt` around the origin preserving `det2` and `convexHull`, and `Complex.arg`
  characterizations of `InOpenSector`;
* `edge_inter_polygon_interval`: general-position intersection of a segment with a convex polygon;
* `polygon_boundary_rot_arg_strictMono`: strict monotonicity of rotated polar angle along a
  convex polygon boundary avoiding a chosen ray;
* `convex_sectorBarrier`: convexity of the sector barrier set excluding external witnesses.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Algebraic Sector & Ray Helpers -/

private lemma det2_anticomm'' (a b : Point) : det2 a b = -det2 b a := by
  simp [det2_apply]; ring

private lemma det2_self'' (a : Point) : det2 a a = 0 := by
  simp [det2_apply]; ring

private lemma det2_add_right'' (a b c : Point) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2_apply]; ring

private lemma det2_smul_right'' (t : ℝ) (a b : Point) : det2 a (t • b) = t * det2 a b := by
  simp [det2_apply]; ring

private lemma det2_smul_left'' (t : ℝ) (a b : Point) : det2 (t • a) b = t * det2 a b := by
  simp [det2_apply]; ring

/-- Open counterclockwise angular sector from ray `O → a` to ray `O → b` (defined purely via
`det2` without branch cuts). -/
def InOpenSector (O a b z : Point) : Prop :=
  if 0 < det2 (a - O) (b - O) then
    0 < det2 (a - O) (z - O) ∧ 0 < det2 (z - O) (b - O)
  else if det2 (a - O) (b - O) = 0 then
    0 < det2 (a - O) (z - O)
  else
    0 < det2 (a - O) (z - O) ∨ 0 < det2 (z - O) (b - O)

/-- Positive ray `{O + λ • (a - O) | λ > 0}`. -/
def OnPosRay (O a z : Point) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ z = O + lam • (a - O)

theorem onPosRay_iff (O a z : Point) :
    OnPosRay O a z ↔ ∃ lam : ℝ, 0 < lam ∧ z = O + lam • (a - O) := Iff.rfl

/-- If `det2 u v = 0` and `u ≠ 0`, then `v` is a real scalar multiple of `u`. -/
theorem exists_smul_of_det2_eq_zero {u v : Point} (hu : u ≠ 0) (h0 : det2 u v = 0) :
    ∃ t : ℝ, v = t • u := by
  have hsq : 0 < (u 0) ^ 2 + (u 1) ^ 2 := by
    have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    rw [EuclideanSpace.norm_sq_eq] at hpos
    simpa [Fin.sum_univ_two, Real.norm_eq_abs] using hpos
  refine ⟨(v 0 * u 0 + v 1 * u 1) / ((u 0) ^ 2 + (u 1) ^ 2), ?_⟩
  ext c; fin_cases c
  · change v 0 = (v 0 * u 0 + v 1 * u 1) / ((u 0) ^ 2 + (u 1) ^ 2) * u 0
    field_simp [hsq.ne']
    simp only [det2_apply] at h0; linear_combination -(u 1) * h0
  · change v 1 = (v 0 * u 0 + v 1 * u 1) / ((u 0) ^ 2 + (u 1) ^ 2) * u 1
    field_simp [hsq.ne']
    simp only [det2_apply] at h0; linear_combination (u 0) * h0

/-- Purely algebraic sector-boundary crossing lemma: if `y ∈ InOpenSector O a b` and
`x ∉ InOpenSector O a b` (where `a ≠ O`, `b ≠ O`, and `a, b` do not lie on the same positive ray
from `O`), then `segment ℝ x y` meets `{O} ∪ OnPosRay O a ∪ OnPosRay O b`. -/
theorem segment_crosses_sector_boundary {O a b x y : Point}
    (ha : a ≠ O) (hb : b ≠ O) (hnot_ray : ¬ OnPosRay O a b)
    (hx : ¬ InOpenSector O a b x) (hy : InOpenSector O a b y) :
    ∃ z ∈ segment ℝ x y, z = O ∨ OnPosRay O a z ∨ OnPosRay O b z := by
  let u := a - O
  let v := b - O
  have hu : u ≠ 0 := sub_ne_zero.mpr ha
  have hv : v ≠ 0 := sub_ne_zero.mpr hb
  have hpos_case : ∀ {u' v' p q : Point},
      0 < det2 u' v' →
      (0 < det2 u' (q - O) ∧ 0 < det2 (q - O) v') →
      ¬ (0 < det2 u' (p - O) ∧ 0 < det2 (p - O) v') →
      ∃ z ∈ segment ℝ p q,
        z = O ∨ (∃ lam : ℝ, 0 < lam ∧ z = O + lam • u') ∨
          (∃ lam : ℝ, 0 < lam ∧ z = O + lam • v') := by
    intro u' v' p q huv hq hp
    have hu' : u' ≠ 0 := fun h ↦ by simp [h, det2_apply] at huv
    have hv' : v' ≠ 0 := fun h ↦ by simp [h, det2_apply] at huv
    let g₁ (w : Point) : ℝ := det2 u' (w - O)
    let g₂ (w : Point) : ℝ := det2 (w - O) v'
    have hg_aff₁ : ∀ t : ℝ, g₁ ((1 - t) • q + t • p) = (1 - t) * g₁ q + t * g₁ p := fun t ↦ by
      simp only [g₁, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hg_aff₂ : ∀ t : ℝ, g₂ ((1 - t) • q + t • p) = (1 - t) * g₂ q + t * g₂ p := fun t ↦ by
      simp only [g₂, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hcases : g₁ p ≤ 0 ∨ g₂ p ≤ 0 := by
      by_contra h; push Not at h; exact hp h
    let t₁ : ℝ := if g₁ p ≤ 0 then g₁ q / (g₁ q - g₁ p) else 2
    let t₂ : ℝ := if g₂ p ≤ 0 then g₂ q / (g₂ q - g₂ p) else 2
    let t : ℝ := min t₁ t₂
    have ht_bounds : 0 < t ∧ t ≤ 1 := by
      rcases hcases with h1 | h2
      · have ht1_pos : 0 < t₁ := by
          simp only [t₁, h1, ↓reduceIte]; exact div_pos hq.1 (by linarith [hq.1])
        have ht1_le : t₁ ≤ 1 := by
          simp only [t₁, h1, ↓reduceIte]; rw [div_le_one (by linarith [hq.1])]; linarith
        have ht2_pos : 0 < t₂ := by
          simp only [t₂]; split_ifs with h2'
          · exact div_pos hq.2 (by linarith [hq.2])
          · norm_num
        exact ⟨lt_min ht1_pos ht2_pos, (min_le_left _ _).trans ht1_le⟩
      · have ht2_pos : 0 < t₂ := by
          simp only [t₂, h2, ↓reduceIte]; exact div_pos hq.2 (by linarith [hq.2])
        have ht2_le : t₂ ≤ 1 := by
          simp only [t₂, h2, ↓reduceIte]; rw [div_le_one (by linarith [hq.2])]; linarith
        have ht1_pos : 0 < t₁ := by
          simp only [t₁]; split_ifs with h1'
          · exact div_pos hq.1 (by linarith [hq.1])
          · norm_num
        exact ⟨lt_min ht1_pos ht2_pos, (min_le_right _ _).trans ht2_le⟩
    let z : Point := (1 - t) • q + t • p
    have hz_seg : z ∈ segment ℝ p q := ⟨t, 1 - t, ht_bounds.1.le, by linarith, by ring,
      by simp [z, add_comm]⟩
    have hg1_nonneg : 0 ≤ g₁ z := by
      rw [hg_aff₁]
      by_cases h1 : g₁ p ≤ 0
      · have htle : t ≤ g₁ q / (g₁ q - g₁ p) := by
          have : t ≤ t₁ := min_le_left _ _; simpa only [t₁, h1, ↓reduceIte] using this
        have hden : 0 < g₁ q - g₁ p := by linarith [hq.1]
        have := (le_div_iff₀ hden).mp htle; linarith
      · push Not at h1; nlinarith [hq.1, ht_bounds.1, ht_bounds.2]
    have hg2_nonneg : 0 ≤ g₂ z := by
      rw [hg_aff₂]
      by_cases h2 : g₂ p ≤ 0
      · have htle : t ≤ g₂ q / (g₂ q - g₂ p) := by
          have : t ≤ t₂ := min_le_right _ _; simpa only [t₂, h2, ↓reduceIte] using this
        have hden : 0 < g₂ q - g₂ p := by linarith [hq.2]
        have := (le_div_iff₀ hden).mp htle; linarith
      · push Not at h2; nlinarith [hq.2, ht_bounds.1, ht_bounds.2]
    have hzero : g₁ z = 0 ∨ g₂ z = 0 := by
      rcases le_total t₁ t₂ with hle | hle
      · left
        have ht_eq : t = t₁ := min_eq_left hle
        have h1 : g₁ p ≤ 0 := by
          by_contra hgt; have : t₁ = 2 := by simp [t₁, hgt]
          linarith [ht_bounds.2]
        have hden : g₁ q - g₁ p ≠ 0 := by linarith [hq.1]
        rw [hg_aff₁, ht_eq]; simp only [t₁, h1, ↓reduceIte]; field_simp [hden]; ring
      · right
        have ht_eq : t = t₂ := min_eq_right hle
        have h2 : g₂ p ≤ 0 := by
          by_contra hgt; have : t₂ = 2 := by simp [t₂, hgt]
          linarith [ht_bounds.2]
        have hden : g₂ q - g₂ p ≠ 0 := by linarith [hq.2]
        rw [hg_aff₂, ht_eq]; simp only [t₂, h2, ↓reduceIte]; field_simp [hden]; ring
    refine ⟨z, hz_seg, ?_⟩
    rcases hzero with h1 | h2
    · obtain ⟨lam, hlam⟩ := exists_smul_of_det2_eq_zero hu' h1
      have hlam_nn : 0 ≤ lam := by
        have : g₂ z = lam * det2 u' v' := by simp only [g₂, hlam, det2_smul_left'']
        nlinarith
      rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
      · left; exact sub_eq_zero.mp (by simpa using hlam)
      · right; left; exact ⟨lam, hlam_pos, by rw [← hlam]; abel⟩
    · have h2' : det2 v' (z - O) = 0 := by rw [det2_anticomm'']; linarith
      obtain ⟨lam, hlam⟩ := exists_smul_of_det2_eq_zero hv' h2'
      have hlam_nn : 0 ≤ lam := by
        have : g₁ z = lam * det2 u' v' := by simp only [g₁, hlam, det2_smul_right'']
        nlinarith
      rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
      · left; exact sub_eq_zero.mp (by simpa using hlam)
      · right; right; exact ⟨lam, hlam_pos, by rw [← hlam]; abel⟩
  rcases lt_trichotomy 0 (det2 u v) with hpos | h0 | hneg
  · have hpos' : 0 < det2 (a - O) (b - O) := hpos
    simp only [InOpenSector, hpos', ↓reduceIte] at hx hy
    exact hpos_case hpos hy hx
  · have h0' : det2 (a - O) (b - O) = 0 := h0.symm
    simp only [InOpenSector, h0', lt_irrefl, ↓reduceIte] at hx hy
    push Not at hx
    obtain ⟨c, hc⟩ := exists_smul_of_det2_eq_zero hu h0'
    have hc_neg : c < 0 := by
      rcases lt_trichotomy c 0 with hlt | rfl | hgt
      · exact hlt
      · exfalso; exact hv (by simpa using hc)
      · exfalso; exact hnot_ray ⟨c, hgt, by rw [← hc]; abel⟩
    let t := det2 u (y - O) / (det2 u (y - O) - det2 u (x - O))
    have hden : 0 < det2 u (y - O) - det2 u (x - O) := by linarith
    have ht0 : 0 < t := div_pos hy hden
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    let z := (1 - t) • y + t • x
    have hz_seg : z ∈ segment ℝ x y := ⟨t, 1 - t, ht0.le, by linarith, by ring,
      by simp [z, add_comm]⟩
    have hz0 : det2 u (z - O) = 0 := by
      have haff : det2 u (z - O) = (1 - t) * det2 u (y - O) + t * det2 u (x - O) := by
        simp only [z, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [haff]; dsimp only [t]; field_simp [hden.ne']; ring
    obtain ⟨lam, hlam⟩ := exists_smul_of_det2_eq_zero hu hz0
    refine ⟨z, hz_seg, ?_⟩
    rcases lt_trichotomy lam 0 with hlt | rfl | hgt
    · right; right
      refine ⟨lam / c, div_pos_of_neg_of_neg hlt hc_neg, ?_⟩
      rw [hc, smul_smul, div_mul_cancel₀ _ hc_neg.ne, ← hlam]; abel
    · left; exact sub_eq_zero.mp (by simpa using hlam)
    · right; left; exact ⟨lam, hgt, by rw [← hlam]; abel⟩
  · have hnot_pos : ¬ (0 < det2 (a - O) (b - O)) := not_lt.mpr hneg.le
    have hne0 : det2 (a - O) (b - O) ≠ 0 := hneg.ne
    simp only [InOpenSector, hnot_pos, hne0, ↓reduceIte] at hx hy
    push Not at hx
    have hvu_pos : 0 < det2 v u := by rw [det2_anticomm'']; linarith
    have hx_le1 : 0 ≤ det2 v (x - O) := by rw [det2_anticomm'']; linarith [hx.2]
    have hx_le2 : 0 ≤ det2 (x - O) u := by rw [det2_anticomm'']; linarith [hx.1]
    by_cases hxeq1 : det2 v (x - O) = 0
    · obtain ⟨lam, hlam⟩ := exists_smul_of_det2_eq_zero hv hxeq1
      have hlam_nn : 0 ≤ lam := by
        have : det2 (x - O) u = lam * det2 v u := by simp only [hlam, det2_smul_left'']
        nlinarith
      refine ⟨x, left_mem_segment ℝ x y, ?_⟩
      rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
      · left; exact sub_eq_zero.mp (by simpa using hlam)
      · right; right; exact ⟨lam, hlam_pos, by rw [← hlam]; abel⟩
    · by_cases hxeq2 : det2 (x - O) u = 0
      · have hxeq2' : det2 u (x - O) = 0 := by rw [det2_anticomm'']; linarith
        obtain ⟨lam, hlam⟩ := exists_smul_of_det2_eq_zero hu hxeq2'
        have hlam_nn : 0 ≤ lam := by
          have : det2 v (x - O) = lam * det2 v u := by simp only [hlam, det2_smul_right'']
          nlinarith
        refine ⟨x, left_mem_segment ℝ x y, ?_⟩
        rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
        · left; exact sub_eq_zero.mp (by simpa using hlam)
        · right; left; exact ⟨lam, hlam_pos, by rw [← hlam]; abel⟩
      · have hx_in : 0 < det2 v (x - O) ∧ 0 < det2 (x - O) u :=
          ⟨lt_of_le_of_ne hx_le1 (Ne.symm hxeq1), lt_of_le_of_ne hx_le2 (Ne.symm hxeq2)⟩
        have hy_out : ¬ (0 < det2 v (y - O) ∧ 0 < det2 (y - O) u) := by
          rintro ⟨h1, h2⟩
          rcases hy with h3 | h3
          · rw [det2_anticomm''] at h2; linarith
          · rw [det2_anticomm''] at h1; linarith
        obtain ⟨z, hz_seg, hres⟩ := hpos_case hvu_pos hx_in hy_out
        refine ⟨z, segment_symm ℝ y x ▸ hz_seg, ?_⟩
        rcases hres with hO | hR1 | hR2
        · exact Or.inl hO
        · exact Or.inr (Or.inr hR1)
        · exact Or.inr (Or.inl hR2)

/-! ### Planar Rotations and Sector Angle Characterizations -/

/-- Rotation of a point `p` around the origin by a complex unit `ζ` (`‖ζ‖ = 1`). -/
noncomputable def rotPt (ζ : ℂ) (p : Point) : Point :=
  pt (ζ.re * p 0 - ζ.im * p 1) (ζ.im * p 0 + ζ.re * p 1)

theorem toComplex_rotPt (ζ : ℂ) (p : Point) :
    toComplex (rotPt ζ p) = ζ * toComplex p := by
  apply Complex.ext
  · simp only [toComplex_re, toComplex_im, rotPt, pt_zero, Complex.mul_re]
  · simp only [toComplex_re, toComplex_im, rotPt, pt_one, Complex.mul_im]; ring

theorem det2_rotPt (ζ : ℂ) (hζ : ‖ζ‖ = 1) (a b : Point) :
    det2 (rotPt ζ a) (rotPt ζ b) = det2 a b := by
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h1 : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
    simpa [Complex.normSq_apply, sq] using h1
  simp only [det2_apply, rotPt, pt_zero, pt_one]
  linear_combination (a 0 * b 1 - a 1 * b 0) * hsq

theorem rotPt_sub (ζ : ℂ) (a b : Point) : rotPt ζ (a - b) = rotPt ζ a - rotPt ζ b := by
  ext c; fin_cases c
  · change (rotPt ζ (a - b)) 0 = (rotPt ζ a - rotPt ζ b) 0; simp [rotPt]; ring
  · change (rotPt ζ (a - b)) 1 = (rotPt ζ a - rotPt ζ b) 1; simp [rotPt]; ring

theorem rotPt_add (ζ : ℂ) (a b : Point) : rotPt ζ (a + b) = rotPt ζ a + rotPt ζ b := by
  ext c; fin_cases c
  · change (rotPt ζ (a + b)) 0 = (rotPt ζ a + rotPt ζ b) 0; simp [rotPt]; ring
  · change (rotPt ζ (a + b)) 1 = (rotPt ζ a + rotPt ζ b) 1; simp [rotPt]; ring

theorem rotPt_smul (ζ : ℂ) (t : ℝ) (a : Point) : rotPt ζ (t • a) = t • rotPt ζ a := by
  ext c; fin_cases c
  · change (rotPt ζ (t • a)) 0 = (t • rotPt ζ a) 0; simp [rotPt]; ring
  · change (rotPt ζ (t • a)) 1 = (t • rotPt ζ a) 1; simp [rotPt]; ring

theorem rotPt_zero (ζ : ℂ) : rotPt ζ 0 = 0 := by
  ext c; fin_cases c <;> simp [rotPt]

theorem rotPt_inv (ζ : ℂ) (hζ : ‖ζ‖ = 1) (p : Point) :
    rotPt (starRingEnd ℂ ζ) (rotPt ζ p) = p := by
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h1 : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
    simpa [Complex.normSq_apply, sq] using h1
  ext c; fin_cases c
  · change (rotPt (starRingEnd ℂ ζ) (rotPt ζ p)) 0 = p 0
    simp only [rotPt, pt_zero, pt_one, Complex.conj_re, Complex.conj_im]
    linear_combination (p 0) * hsq
  · change (rotPt (starRingEnd ℂ ζ) (rotPt ζ p)) 1 = p 1
    simp only [rotPt, pt_zero, pt_one, Complex.conj_re, Complex.conj_im]
    linear_combination (p 1) * hsq

theorem rotPt_sub_ne_zero {ζ : ℂ} (hζ : ‖ζ‖ = 1) {O x : Point} (hx : x ≠ O) :
    rotPt ζ (x - O) ≠ 0 := fun h0 ↦ by
  have := congr_arg (rotPt (starRingEnd ℂ ζ)) h0
  rw [rotPt_inv ζ hζ, rotPt_zero] at this
  exact hx (sub_eq_zero.mp this)

theorem mem_convexHull_rotPt {ζ : ℂ} (hζ : ‖ζ‖ = 1) {s : Set Point} {x : Point} :
    rotPt ζ x ∈ convexHull ℝ (rotPt ζ '' s) ↔ x ∈ convexHull ℝ s := by
  let f : Point →ₗ[ℝ] Point :=
    { toFun := rotPt ζ
      map_add' := rotPt_add ζ
      map_smul' := fun t a ↦ by simpa using rotPt_smul ζ t a }
  let g : Point →ₗ[ℝ] Point :=
    { toFun := rotPt (starRingEnd ℂ ζ)
      map_add' := rotPt_add (starRingEnd ℂ ζ)
      map_smul' := fun t a ↦ by simpa using rotPt_smul (starRingEnd ℂ ζ) t a }
  have hfg : ∀ p, g (f p) = p := rotPt_inv ζ hζ
  constructor
  · intro hx
    have h1 : g (f x) ∈ g '' convexHull ℝ (f '' s) := ⟨f x, hx, rfl⟩
    rw [← LinearMap.image_convexHull, ← Set.image_comp] at h1
    have hcomp : (g ∘ f) = id := funext hfg
    simpa [hfg, hcomp] using h1
  · intro hx
    have h1 : f x ∈ f '' convexHull ℝ s := ⟨x, hx, rfl⟩
    rwa [LinearMap.image_convexHull] at h1

theorem inOpenSector_rotPt_iff {ζ : ℂ} (hζ : ‖ζ‖ = 1) (O a b z : Point) :
    InOpenSector O a b z ↔
      InOpenSector 0 (rotPt ζ (a - O)) (rotPt ζ (b - O)) (rotPt ζ (z - O)) := by
  simp only [InOpenSector, sub_zero, det2_rotPt ζ hζ]

/-- If both `rotPt ζ (x - O)` and `rotPt ζ (p0 - O)` are nonzero with `Complex.arg = π`, then
`x` lies on the positive ray `OnPosRay O p0`. -/
theorem onPosRay_of_rot_arg_eq_pi {ζ : ℂ} (hζ : ‖ζ‖ = 1) {O p0 x : Point}
    (hp0 : p0 ≠ O) (hx : x ≠ O)
    (hp0_pi : (toComplex (rotPt ζ (p0 - O))).arg = Real.pi)
    (hx_pi : (toComplex (rotPt ζ (x - O))).arg = Real.pi) :
    OnPosRay O p0 x := by
  have hnx : 0 < ‖toComplex (rotPt ζ (x - O))‖ :=
    norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (rotPt_sub_ne_zero hζ hx))
  have hnp : 0 < ‖toComplex (rotPt ζ (p0 - O))‖ :=
    norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (rotPt_sub_ne_zero hζ hp0))
  have h1 : toComplex (rotPt ζ (x - O)) = (-(‖toComplex (rotPt ζ (x - O))‖) : ℂ) := by
    apply Complex.ext
    · rw [← Complex.norm_mul_cos_arg, hx_pi, Real.cos_pi]; simp
    · rw [← Complex.norm_mul_sin_arg, hx_pi, Real.sin_pi]; simp
  have h2 : toComplex (rotPt ζ (p0 - O)) = (-(‖toComplex (rotPt ζ (p0 - O))‖) : ℂ) := by
    apply Complex.ext
    · rw [← Complex.norm_mul_cos_arg, hp0_pi, Real.cos_pi]; simp
    · rw [← Complex.norm_mul_sin_arg, hp0_pi, Real.sin_pi]; simp
  let lam := ‖toComplex (rotPt ζ (x - O))‖ / ‖toComplex (rotPt ζ (p0 - O))‖
  have hrot_eq : rotPt ζ (x - O) = lam • rotPt ζ (p0 - O) := by
    ext c; fin_cases c
    · change (rotPt ζ (x - O)) 0 = lam * (rotPt ζ (p0 - O)) 0
      rw [← toComplex_re, ← toComplex_re, h1, h2]
      simp only [Complex.neg_re, Complex.ofReal_re, lam]; field_simp [hnp.ne']
    · change (rotPt ζ (x - O)) 1 = lam * (rotPt ζ (p0 - O)) 1
      rw [← toComplex_im, ← toComplex_im, h1, h2]; simp
  have hray : x - O = lam • (p0 - O) := by
    have := congr_arg (rotPt (starRingEnd ℂ ζ)) hrot_eq
    rw [rotPt_smul, rotPt_inv ζ hζ, rotPt_inv ζ hζ] at this
    exact this
  exact ⟨lam, div_pos hnx hnp, by rw [← hray]; abel⟩

/-- Characterization of `InOpenSector O a b z` in terms of `Complex.arg` when `a` and `b` have
angles `θ_a < θ_b` in `(-π, π]`. -/
theorem inOpenSector_iff_arg_between {O a b z : Point}
    (ha : a ≠ O) (hb : b ≠ O) (hz : z ≠ O)
    (hab : (toComplex (a - O)).arg < (toComplex (b - O)).arg) :
    InOpenSector O a b z ↔
      (toComplex (a - O)).arg < (toComplex (z - O)).arg ∧
        (toComplex (z - O)).arg < (toComplex (b - O)).arg := by
  have hna : 0 < ‖toComplex (a - O)‖ :=
    norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (sub_ne_zero.mpr ha))
  have hnb : 0 < ‖toComplex (b - O)‖ :=
    norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (sub_ne_zero.mpr hb))
  have hnz : 0 < ‖toComplex (z - O)‖ :=
    norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (sub_ne_zero.mpr hz))
  set θa := (toComplex (a - O)).arg
  set θb := (toComplex (b - O)).arg
  set θz := (toComplex (z - O)).arg
  have ha_lo : -Real.pi < θa := Complex.neg_pi_lt_arg _
  have ha_hi : θa ≤ Real.pi := Complex.arg_le_pi _
  have hb_lo : -Real.pi < θb := Complex.neg_pi_lt_arg _
  have hb_hi : θb ≤ Real.pi := Complex.arg_le_pi _
  have hz_lo : -Real.pi < θz := Complex.neg_pi_lt_arg _
  have hz_hi : θz ≤ Real.pi := Complex.arg_le_pi _
  have hsin_iff : ∀ {x y : Point}, 0 < ‖toComplex (x - O)‖ → 0 < ‖toComplex (y - O)‖ →
      (0 < det2 (x - O) (y - O) ↔
        0 < Real.sin ((toComplex (y - O)).arg - (toComplex (x - O)).arg)) := fun hx hy ↦ by
    rw [det2_eq_norm_mul_sin_sub_arg, mul_pos_iff_of_pos_left (mul_pos hx hy)]
  have hsin_zero_iff : ∀ {x y : Point}, 0 < ‖toComplex (x - O)‖ → 0 < ‖toComplex (y - O)‖ →
      (det2 (x - O) (y - O) = 0 ↔
        Real.sin ((toComplex (y - O)).arg - (toComplex (x - O)).arg) = 0) := fun hx hy ↦ by
    rw [det2_eq_norm_mul_sin_sub_arg, mul_eq_zero]
    simp [(mul_pos hx hy).ne']
  have hsin_pos_iff : ∀ δ : ℝ, -2 * Real.pi < δ → δ < 2 * Real.pi →
      (0 < Real.sin δ ↔ (0 < δ ∧ δ < Real.pi) ∨ (-2 * Real.pi < δ ∧ δ < -Real.pi)) := by
    intro δ hlo hhi
    constructor
    · intro hpos
      by_contra hnot
      push Not at hnot
      rcases le_or_gt δ 0 with hle0 | hgt0
      · rcases le_or_gt (-Real.pi) δ with hge | hlt
        · have : Real.sin δ ≤ 0 := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -δ) (by linarith)
            rw [Real.sin_neg] at this; linarith
          linarith
        · exact absurd hlt (not_lt.mpr (hnot.2 hlo))
      · have hge : Real.pi ≤ δ := hnot.1 hgt0
        have : Real.sin δ ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ δ - Real.pi) (by linarith)
          rw [Real.sin_sub_pi] at this; linarith
        linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Real.sin_pos_of_pos_of_lt_pi h1 h2
      · have hrew : δ = (δ + 2 * Real.pi) - 2 * Real.pi := by ring
        rw [hrew, Real.sin_sub_two_pi]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases lt_trichotomy (θb - θa) Real.pi with hlt | heq | hgt
  · have hdet_pos : 0 < det2 (a - O) (b - O) :=
      (hsin_iff hna hnb).mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt)
    simp only [InOpenSector, hdet_pos, ↓reduceIte, hsin_iff hna hnz, hsin_iff hnz hnb]
    rw [hsin_pos_iff (θz - θa) (by linarith) (by linarith),
      hsin_pos_iff (θb - θz) (by linarith) (by linarith)]
    constructor
    · rintro ⟨(⟨h1, _⟩ | ⟨_, h1⟩), (⟨h2, _⟩ | ⟨_, h2⟩)⟩ <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
  · have hdet0 : det2 (a - O) (b - O) = 0 :=
      (hsin_zero_iff hna hnb).mpr (by rw [heq, Real.sin_pi])
    simp only [InOpenSector, hdet0, lt_irrefl, ↓reduceIte, hsin_iff hna hnz]
    rw [hsin_pos_iff (θz - θa) (by linarith) (by linarith)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩; left; exact ⟨by linarith, by linarith⟩
  · have hdet_neg : det2 (a - O) (b - O) < 0 := by
      rw [det2_eq_norm_mul_sin_sub_arg]
      have hsin_neg : Real.sin (θb - θa) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θb - θa - Real.pi) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      nlinarith [mul_pos hna hnb]
    simp only [InOpenSector, not_lt.mpr hdet_neg.le, hdet_neg.ne, ↓reduceIte,
      hsin_iff hna hnz, hsin_iff hnz hnb]
    rw [hsin_pos_iff (θz - θa) (by linarith) (by linarith),
      hsin_pos_iff (θb - θz) (by linarith) (by linarith)]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨_, h2⟩) | (⟨h1, h2⟩ | ⟨_, h2⟩)) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      by_cases hlt' : θz - θa < Real.pi
      · left; left; exact ⟨by linarith, hlt'⟩
      · right; left; exact ⟨by linarith, by linarith⟩

/-- Wrap-around characterization: when `θa = π` and `θb ∈ (-π, π)`, `InOpenSector O a b z ↔
θz < θb` (since `-π < θz` always). -/
theorem inOpenSector_iff_arg_lt_of_pi {O a b z : Point}
    (ha : a ≠ O) (hb : b ≠ O) (hz : z ≠ O)
    (ha_pi : (toComplex (a - O)).arg = Real.pi)
    (hb_lt : (toComplex (b - O)).arg < Real.pi) :
    InOpenSector O a b z ↔ (toComplex (z - O)).arg < (toComplex (b - O)).arg := by
  have hna : 0 < ‖toComplex (a - O)‖ :=
    norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (sub_ne_zero.mpr ha))
  have hnb : 0 < ‖toComplex (b - O)‖ :=
    norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (sub_ne_zero.mpr hb))
  have hnz : 0 < ‖toComplex (z - O)‖ :=
    norm_pos_iff.mpr (mt (toComplex_eq_zero_iff _).mp (sub_ne_zero.mpr hz))
  set θb := (toComplex (b - O)).arg
  set θz := (toComplex (z - O)).arg
  have hb_lo : -Real.pi < θb := Complex.neg_pi_lt_arg _
  have hz_lo : -Real.pi < θz := Complex.neg_pi_lt_arg _
  have hz_hi : θz ≤ Real.pi := Complex.arg_le_pi _
  have hsin_iff : ∀ {x y : Point}, 0 < ‖toComplex (x - O)‖ → 0 < ‖toComplex (y - O)‖ →
      (0 < det2 (x - O) (y - O) ↔
        0 < Real.sin ((toComplex (y - O)).arg - (toComplex (x - O)).arg)) := fun hx hy ↦ by
    rw [det2_eq_norm_mul_sin_sub_arg, mul_pos_iff_of_pos_left (mul_pos hx hy)]
  have hsin_neg_pi : ∀ θ : ℝ, Real.sin (θ - Real.pi) = - Real.sin θ := fun θ ↦ Real.sin_sub_pi θ
  have hdet_ab : det2 (a - O) (b - O) =
      ‖toComplex (a - O)‖ * ‖toComplex (b - O)‖ * (- Real.sin θb) := by
    rw [det2_eq_norm_mul_sin_sub_arg, ha_pi, hsin_neg_pi]
  have hsin_pos_iff : ∀ δ : ℝ, -2 * Real.pi < δ → δ < 2 * Real.pi →
      (0 < Real.sin δ ↔ (0 < δ ∧ δ < Real.pi) ∨ (-2 * Real.pi < δ ∧ δ < -Real.pi)) := by
    intro δ hlo hhi
    constructor
    · intro hpos; by_contra hnot; push Not at hnot
      rcases le_or_gt δ 0 with hle0 | hgt0
      · rcases le_or_gt (-Real.pi) δ with hge | hlt
        · have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -δ) (by linarith)
          rw [Real.sin_neg] at this; linarith
        · exact absurd hlt (not_lt.mpr (hnot.2 hlo))
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hnot.1 hgt0] : 0 ≤ δ - Real.pi)
          (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Real.sin_pos_of_pos_of_lt_pi h1 h2
      · rw [show δ = (δ + 2 * Real.pi) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_az : 0 < det2 (a - O) (z - O) ↔ θz < 0 := by
    rw [hsin_iff hna hnz, ha_pi, hsin_neg_pi, neg_pos]
    constructor
    · intro hneg; by_contra hge; push Not at hge
      have := Real.sin_nonneg_of_nonneg_of_le_pi hge hz_hi; linarith
    · intro hlt
      have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θz) (by linarith)
      rw [Real.sin_neg] at this; linarith
  rcases lt_trichotomy θb 0 with hb_neg | hb_0 | hb_pos
  · have hdet_pos : 0 < det2 (a - O) (b - O) := by
      rw [hdet_ab]
      have h1 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -θb) (by linarith)
      rw [Real.sin_neg] at h1
      nlinarith [mul_pos hna hnb]
    simp only [InOpenSector, hdet_pos, ↓reduceIte, hsin_az, hsin_iff hnz hnb]
    rw [hsin_pos_iff (θb - θz) (by linarith) (by linarith)]
    constructor
    · rintro ⟨_, (⟨h1, _⟩ | ⟨_, h1⟩)⟩ <;> linarith
    · intro hlt; exact ⟨by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
  · have hdet0 : det2 (a - O) (b - O) = 0 := by rw [hdet_ab, hb_0, Real.sin_zero]; ring
    simp only [InOpenSector, hdet0, lt_irrefl, ↓reduceIte, hsin_az, hb_0]
  · have hdet_neg : det2 (a - O) (b - O) < 0 := by
      rw [hdet_ab]
      have h1 := Real.sin_pos_of_pos_of_lt_pi hb_pos hb_lt
      nlinarith [mul_pos hna hnb]
    simp only [InOpenSector, not_lt.mpr hdet_neg.le, hdet_neg.ne, ↓reduceIte,
      hsin_az, hsin_iff hnz hnb]
    rw [hsin_pos_iff (θb - θz) (by linarith) (by linarith)]
    constructor
    · rintro (h1 | (⟨h1, _⟩ | ⟨_, h1⟩)) <;> linarith
    · intro hlt
      by_cases h0 : θz < 0
      · exact Or.inl h0
      · right; left; exact ⟨by linarith, by linarith⟩

/-! ### Edge–Polygon Intersection Structure -/

/-- Under general position, if an edge `[q₁, q₂]` (`q₁, q₂ ∉ P`, no vertex of `P` on `[q₁, q₂]`,
and no edge of `P` collinear with `[q₁, q₂]`) intersects `P = convexHull ℝ (Set.range p)`, then the
intersection is a non-degenerate closed sub-segment `[γ(t_min), γ(t_max)]` with
`0 < t_min < t_max < 1`, whose open interior lies in `interior P` and whose intersection with
`frontier P` is `{γ(t_min), γ(t_max)}`. -/
theorem edge_inter_polygon_interval {a : ℕ} (ha : 3 ≤ a) {p : Fin a → Point}
    (hp : IsCyclicConvexOrder p) {q₁ q₂ : Point}
    (hq₁_out : q₁ ∉ convexHull ℝ (Set.range p))
    (hq₂_out : q₂ ∉ convexHull ℝ (Set.range p))
    (hno_vtx : ∀ r : Fin a, p r ∉ segment ℝ q₁ q₂)
    (hno_col : ∀ r : Fin a, ¬ (det2 (p (finNext r) - p r) (q₁ - p r) = 0 ∧
      det2 (p (finNext r) - p r) (q₂ - p r) = 0))
    (hne : (segment ℝ q₁ q₂ ∩ convexHull ℝ (Set.range p)).Nonempty) :
    ∃ t_min t_max : ℝ, 0 < t_min ∧ t_min < t_max ∧ t_max < 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) • q₁ + t • q₂ ∈ convexHull ℝ (Set.range p) ↔ t ∈ Set.Icc t_min t_max)) ∧
      (∀ t ∈ Set.Ioo t_min t_max,
        (1 - t) • q₁ + t • q₂ ∈ interior (convexHull ℝ (Set.range p))) ∧
      (segment ℝ q₁ q₂ ∩ frontier (convexHull ℝ (Set.range p)) =
        {(1 - t_min) • q₁ + t_min • q₂, (1 - t_max) • q₁ + t_max • q₂}) := by
  let γ (t : ℝ) : Point := (1 - t) • q₁ + t • q₂
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ convexHull ℝ (Set.range p)}
  have hT_ne : T.Nonempty := by
    rcases hne with ⟨x, ⟨u, v, hu, hv, huv, rfl⟩, hxP⟩
    have hu_eq : u = 1 - v := by linarith
    exact ⟨v, ⟨hv, by linarith⟩, by simpa [γ, hu_eq] using hxP⟩
  have hT_bdd_below : BddBelow T := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hT_bdd_above : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hT_closed : IsClosed T := by
    have hcont : Continuous γ := by unfold γ; fun_prop
    have hP_closed : IsClosed (convexHull ℝ (Set.range p)) :=
      ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
    exact isClosed_Icc.inter (hP_closed.preimage hcont)
  have hT_conv : Convex ℝ T := by
    intro t₁ ht₁ t₂ ht₂ u v hu hv huv
    refine ⟨convex_Icc (0 : ℝ) 1 ht₁.1 ht₂.1 hu hv huv, ?_⟩
    have hγ_aff : γ (u * t₁ + v * t₂) = u • γ t₁ + v • γ t₂ := by
      ext c; fin_cases c
      · change (1 - (u * t₁ + v * t₂)) * q₁ 0 + (u * t₁ + v * t₂) * q₂ 0 =
            u * ((1 - t₁) * q₁ 0 + t₁ * q₂ 0) + v * ((1 - t₂) * q₁ 0 + t₂ * q₂ 0)
        linear_combination -(q₁ 0) * huv
      · change (1 - (u * t₁ + v * t₂)) * q₁ 1 + (u * t₁ + v * t₂) * q₂ 1 =
            u * ((1 - t₁) * q₁ 1 + t₁ * q₂ 1) + v * ((1 - t₂) * q₁ 1 + t₂ * q₂ 1)
        linear_combination -(q₁ 1) * huv
    simp only [smul_eq_mul]
    rw [hγ_aff]
    exact (convex_convexHull ℝ _) ht₁.2 ht₂.2 hu hv huv
  let t_min := sInf T
  let t_max := sSup T
  have htmin_mem : t_min ∈ T := hT_closed.csInf_mem hT_ne hT_bdd_below
  have htmax_mem : t_max ∈ T := hT_closed.csSup_mem hT_ne hT_bdd_above
  have hT_eq_Icc : T = Set.Icc t_min t_max := by
    ext t
    constructor
    · intro ht; exact ⟨csInf_le hT_bdd_below ht, le_csSup hT_bdd_above ht⟩
    · rintro ⟨hlo, hhi⟩
      by_cases heq : t_min = t_max
      · have : t = t_min := by linarith
        rwa [this]
      · have hlt : t_min < t_max := lt_of_le_of_ne (by linarith) heq
        let lam := (t - t_min) / (t_max - t_min)
        have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
        have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have ht_comb : t = (1 - lam) * t_min + lam * t_max := by
          dsimp only [lam]; field_simp [(sub_ne_zero.mpr hlt.ne')]; ring
        rw [ht_comb]
        exact hT_conv htmin_mem htmax_mem (by linarith) hlam0 (by ring)
  have htmin_pos : 0 < t_min := lt_of_le_of_ne htmin_mem.1.1 fun h0 ↦
    hq₁_out (by simpa [γ, ← h0] using htmin_mem.2)
  have htmax_lt : t_max < 1 := lt_of_le_of_ne htmax_mem.1.2 fun h1 ↦
    hq₂_out (by simpa [γ, h1] using htmax_mem.2)
  have htmin_le : t_min ≤ t_max := csInf_le hT_bdd_below htmax_mem
  let g (r : Fin a) (t : ℝ) : ℝ := det2 (p (finNext r) - p r) (γ t - p r)
  have hg_aff : ∀ r t, g r t = (1 - t) * g r 0 + t * g r 1 := fun r t ↦ by
    simp only [g, γ, det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hg_not_const0 : ∀ r, ¬ (g r 0 = 0 ∧ g r 1 = 0) := fun r ⟨h0, h1⟩ ↦
    hno_col r ⟨by simpa [g, γ] using h0, by simpa [g, γ] using h1⟩
  have htmin_lt : t_min < t_max := by
    refine lt_of_le_of_ne htmin_le fun heq ↦ ?_
    have hall_nn : ∀ r : Fin a, 0 ≤ g r t_min := (hp.mem_convexHull_iff ha).mp htmin_mem.2
    have hslope_ne0 : ∀ r : Fin a, g r t_min = 0 → g r 1 - g r 0 ≠ 0 := by
      intro r hr0 hdiff0
      have h0 := hg_aff r t_min
      exact hg_not_const0 r ⟨by nlinarith, by nlinarith⟩
    have hex_pos_slope : ∃ r : Fin a, g r t_min = 0 ∧ 0 < g r 1 - g r 0 := by
      by_contra hnone; push Not at hnone
      let posSet := (Finset.univ : Finset (Fin a)).filter fun r ↦ 0 < g r t_min
      let margins : Finset ℝ := insert t_min (posSet.image fun r ↦
        g r t_min / (|g r 1 - g r 0| + 1))
      have hm_ne : margins.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
      let η := margins.min' hm_ne / 2
      have hη_pos : 0 < η := by
        apply half_pos
        have hmem := Finset.min'_mem margins hm_ne
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · rw [h1]; exact htmin_pos
        · rcases Finset.mem_image.mp h2 with ⟨r, hr, hreq⟩
          rw [← hreq]
          exact div_pos (Finset.mem_filter.mp hr).2 (by positivity)
      have hη_le_tmin : η < t_min := by
        have h1 : margins.min' hm_ne ≤ t_min :=
          Finset.min'_le margins _ (Finset.mem_insert_self _ _)
        dsimp only [η]; linarith
      have ht'_mem : t_min - η ∈ T := by
        refine ⟨⟨by linarith, by linarith⟩, (hp.mem_convexHull_iff ha).mpr fun r ↦ ?_⟩
        change 0 ≤ g r (t_min - η)
        have hlin : g r (t_min - η) = g r t_min - η * (g r 1 - g r 0) := by
          rw [hg_aff r (t_min - η), hg_aff r t_min]; ring
        rw [hlin]
        rcases eq_or_lt_of_le (hall_nn r) with h0 | hpos
        · have hsl := lt_of_le_of_ne (hnone r h0.symm) (hslope_ne0 r h0.symm)
          nlinarith
        · have hr_in : r ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          have hle_m : margins.min' hm_ne ≤ g r t_min / (|g r 1 - g r 0| + 1) :=
            Finset.min'_le margins _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, hr_in,
              rfl⟩))
          have hη_lt : η * (|g r 1 - g r 0| + 1) ≤ g r t_min := by
            have h1 : η ≤ g r t_min / (|g r 1 - g r 0| + 1) := by
              dsimp only [η] at hη_pos ⊢; linarith
            exact (le_div_iff₀ (by positivity)).mp h1
          have hle_abs : g r 1 - g r 0 ≤ |g r 1 - g r 0| := le_abs_self _
          nlinarith
      linarith [csInf_le hT_bdd_below ht'_mem]
    have hex_neg_slope : ∃ r : Fin a, g r t_min = 0 ∧ g r 1 - g r 0 < 0 := by
      by_contra hnone; push Not at hnone
      let posSet := (Finset.univ : Finset (Fin a)).filter fun r ↦ 0 < g r t_min
      let margins : Finset ℝ := insert (1 - t_min) (posSet.image fun r ↦
        g r t_min / (|g r 1 - g r 0| + 1))
      have hm_ne : margins.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
      let η := margins.min' hm_ne / 2
      have hη_pos : 0 < η := by
        apply half_pos
        have hmem := Finset.min'_mem margins hm_ne
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · rw [h1]; linarith
        · rcases Finset.mem_image.mp h2 with ⟨r, hr, hreq⟩
          rw [← hreq]
          exact div_pos (Finset.mem_filter.mp hr).2 (by positivity)
      have hη_le : η < 1 - t_min := by
        have h1 : margins.min' hm_ne ≤ 1 - t_min :=
          Finset.min'_le margins _ (Finset.mem_insert_self _ _)
        dsimp only [η]; linarith
      have ht'_mem : t_min + η ∈ T := by
        refine ⟨⟨by linarith, by linarith⟩, (hp.mem_convexHull_iff ha).mpr fun r ↦ ?_⟩
        change 0 ≤ g r (t_min + η)
        have hlin : g r (t_min + η) = g r t_min + η * (g r 1 - g r 0) := by
          rw [hg_aff r (t_min + η), hg_aff r t_min]; ring
        rw [hlin]
        rcases eq_or_lt_of_le (hall_nn r) with h0 | hpos
        · have hsl := lt_of_le_of_ne (hnone r h0.symm) (Ne.symm (hslope_ne0 r h0.symm))
          nlinarith
        · have hr_in : r ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          have hle_m : margins.min' hm_ne ≤ g r t_min / (|g r 1 - g r 0| + 1) :=
            Finset.min'_le margins _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, hr_in,
              rfl⟩))
          have hη_lt : η * (|g r 1 - g r 0| + 1) ≤ g r t_min := by
            have h1 : η ≤ g r t_min / (|g r 1 - g r 0| + 1) := by
              dsimp only [η] at hη_pos ⊢; linarith
            exact (le_div_iff₀ (by positivity)).mp h1
          have hle_abs : -(g r 1 - g r 0) ≤ |g r 1 - g r 0| := neg_le_abs _
          nlinarith
      linarith [le_csSup hT_bdd_above ht'_mem]
    obtain ⟨r₁, hr₁0, hr₁_pos⟩ := hex_pos_slope
    obtain ⟨r₂, hr₂0, hr₂_neg⟩ := hex_neg_slope
    have hr12 : r₁ ≠ r₂ := fun h ↦ by rw [h] at hr₁_pos; linarith
    have hw_front : γ t_min ∈ frontier (convexHull ℝ (Set.range p)) := by
      have hcl : IsClosed (convexHull ℝ (Set.range p)) :=
        ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
      rw [frontier, hcl.closure_eq]
      refine ⟨htmin_mem.2, fun hint ↦ ?_⟩
      have := (hp.mem_interior_convexHull_iff ha).mp hint r₁
      change 0 < g r₁ t_min at this; linarith
    -- Helper: if `γ t_min` lies on edge `s` and `g r t_min = 0` with `s ≠ r`, contradiction.
    have hedge_conflict : ∀ (r s : Fin a), s ≠ r → g r t_min = 0 →
        γ t_min ∈ segment ℝ (p s) (p (finNext s)) → False := by
      intro r s hsr hgr0 ⟨u, v, hu, hv, huv, hseg⟩
      have hlin : g r t_min = u * det2 (p (finNext r) - p r) (p s - p r) +
          v * det2 (p (finNext r) - p r) (p (finNext s) - p r) := by
        simp only [g, ← hseg]
        have hrew : u • p s + v • p (finNext s) - p r =
            u • (p s - p r) + v • (p (finNext s) - p r) := by
          ext c; fin_cases c
          · change (u • p s + v • p (finNext s) - p r) 0 =
                (u • (p s - p r) + v • (p (finNext s) - p r)) 0
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (p r 0) * huv
          · change (u • p s + v • p (finNext s) - p r) 1 =
                (u • (p s - p r) + v • (p (finNext s) - p r)) 1
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination (p r 1) * huv
        rw [hrew, det2_add_right'', det2_smul_right'', det2_smul_right'']
      have hd1 := hp.edge_det2_nonneg r s
      have hd2 := hp.edge_det2_nonneg r (finNext s)
      by_cases hu0 : u = 0
      · have hv1 : v = 1 := by linarith
        have hwv : γ t_min = p (finNext s) := by rw [← hseg, hu0, hv1]; simp
        exact hno_vtx (finNext s)
          (hwv ▸ ⟨1 - t_min, t_min, by linarith, htmin_pos.le, by ring, rfl⟩)
      · by_cases hv0 : v = 0
        · have hu1 : u = 1 := by linarith
          have hwv : γ t_min = p s := by rw [← hseg, hu1, hv0]; simp
          exact hno_vtx s (hwv ▸ ⟨1 - t_min, t_min, by linarith, htmin_pos.le, by ring, rfl⟩)
        · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
          have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
          have hd10 : det2 (p (finNext r) - p r) (p s - p r) = 0 := by nlinarith
          have hd20 : det2 (p (finNext r) - p r) (p (finNext s) - p r) = 0 := by nlinarith
          have hs_eq : s = finNext r := by
            by_contra hne
            have := hp.edge_det2_pos r s hsr hne; linarith
          have hns_eq : finNext s = r ∨ finNext s = finNext r := by
            by_contra hne; push Not at hne
            have := hp.edge_det2_pos r (finNext s) hne.1 hne.2; linarith
          have hval_s : s.val = (r.val + 1) % a := congr_arg Fin.val hs_eq
          rcases hns_eq with h1 | h2
          · have hv1 := congr_arg Fin.val h1
            simp only [finNext_eq, hval_s] at hv1
            have : ((r.val + 1) % a + 1) % a = (r.val + 2) % a := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [this] at hv1
            have hrlt := r.isLt
            by_cases hlt2 : r.val + 2 < a
            · rw [Nat.mod_eq_of_lt hlt2] at hv1; omega
            · have : r.val + 2 = a ∨ r.val + 2 = a + 1 := by omega
              rcases this with h | h
              · rw [h, Nat.mod_self] at hv1; omega
              · rw [h, show a + 1 = 1 + a by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at hv1; omega
          · have hv2 := congr_arg Fin.val h2
            simp only [finNext_eq] at hv2
            have hne_fn : (s.val + 1) % a ≠ s.val := by
              have hslt := s.isLt
              by_cases hl : s.val + 1 < a
              · rw [Nat.mod_eq_of_lt hl]; omega
              · have : s.val + 1 = a := by omega
                rw [this, Nat.mod_self]; omega
            exact hne_fn (hv2.trans hval_s.symm)
    rw [hp.frontier_convexHull_eq ha, Set.mem_iUnion] at hw_front
    rcases hw_front with ⟨s, hseg_s⟩
    by_cases hsr1 : s = r₁
    · exact hedge_conflict r₂ r₁ hr12 hr₂0 (hsr1 ▸ hseg_s)
    · exact hedge_conflict r₁ s hsr1 hr₁0 hseg_s
  have hopen_int : ∀ t ∈ Set.Ioo t_min t_max, γ t ∈ interior (convexHull ℝ (Set.range p)) := by
    intro t ⟨hlo, hhi⟩
    rw [hp.mem_interior_convexHull_iff ha]
    intro r
    change 0 < g r t
    have hg_lo : 0 ≤ g r t_min := (hp.mem_convexHull_iff ha).mp htmin_mem.2 r
    have hg_hi : 0 ≤ g r t_max := (hp.mem_convexHull_iff ha).mp htmax_mem.2 r
    let lam := (t - t_min) / (t_max - t_min)
    have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
    have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hg_comb : g r t = (1 - lam) * g r t_min + lam * g r t_max := by
      rw [hg_aff r t, hg_aff r t_min, hg_aff r t_max]
      dsimp only [lam]; field_simp [(sub_ne_zero.mpr htmin_lt.ne')]; ring
    rw [hg_comb]
    refine lt_of_le_of_ne (by nlinarith) fun h0 ↦ ?_
    have hmin0 : g r t_min = 0 := by nlinarith
    have hmax0 : g r t_max = 0 := by nlinarith
    have h1 := hg_aff r t_min; have h2 := hg_aff r t_max
    have hdiff0 : g r 1 - g r 0 = 0 := by nlinarith
    exact hg_not_const0 r ⟨by nlinarith, by nlinarith⟩
  have hclP : IsClosed (convexHull ℝ (Set.range p)) :=
    ((Set.finite_range p).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hend_front : γ t_min ∈ frontier (convexHull ℝ (Set.range p)) ∧
      γ t_max ∈ frontier (convexHull ℝ (Set.range p)) := by
    rw [frontier, hclP.closure_eq]
    constructor
    · refine ⟨htmin_mem.2, fun hint ↦ ?_⟩
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (γ t_min) hint
      let d := ‖q₂ - q₁‖ + 1
      let δ := min (t_min / 2) (η / (2 * d))
      have hδ_pos : 0 < δ := lt_min (half_pos htmin_pos) (by positivity)
      have hmem : t_min - δ ∈ T := by
        refine ⟨⟨by linarith [min_le_left (t_min / 2) (η / (2 * d))], by linarith⟩,
          interior_subset (hball ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : γ (t_min - δ) - γ t_min = (-δ) • (q₂ - q₁) := by
          ext c; fin_cases c <;> (simp [γ]; ring)
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
        have hle1 : δ ≤ η / (2 * d) := min_le_right _ _
        have hle2 : ‖q₂ - q₁‖ < d := by dsimp only [d]; linarith
        have hmul : δ * d ≤ η / 2 := by
          have := (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hle1; linarith
        nlinarith [norm_nonneg (q₂ - q₁)]
      linarith [csInf_le hT_bdd_below hmem]
    · refine ⟨htmax_mem.2, fun hint ↦ ?_⟩
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (γ t_max) hint
      let d := ‖q₂ - q₁‖ + 1
      let δ := min ((1 - t_max) / 2) (η / (2 * d))
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      have hmem : t_max + δ ∈ T := by
        refine ⟨⟨by linarith, by linarith [min_le_left ((1 - t_max) / 2) (η / (2 * d))]⟩,
          interior_subset (hball ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : γ (t_max + δ) - γ t_max = δ • (q₂ - q₁) := by
          ext c; fin_cases c <;> (simp [γ]; ring)
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        have hle1 : δ ≤ η / (2 * d) := min_le_right _ _
        have hle2 : ‖q₂ - q₁‖ < d := by dsimp only [d]; linarith
        have hmul : δ * d ≤ η / 2 := by
          have := (le_div_iff₀ (by positivity : 0 < 2 * d)).mp hle1; linarith
        nlinarith [norm_nonneg (q₂ - q₁)]
      linarith [le_csSup hT_bdd_above hmem]
  refine ⟨t_min, t_max, htmin_pos, htmin_lt, htmax_lt, fun t ht ↦ ?_, hopen_int, ?_⟩
  · have hiff : t ∈ T ↔ t ∈ Set.Icc t_min t_max := by rw [hT_eq_Icc]
    simpa only [T, Set.mem_ofPred_eq, ht, true_and] using hiff
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, t, hu, ht, hut, rfl⟩, hxF⟩
      have hu_eq : u = 1 - t := by linarith
      have hx_eq : u • q₁ + t • q₂ = γ t := by simp [γ, hu_eq]
      rw [hx_eq] at hxF ⊢
      have hxP : γ t ∈ convexHull ℝ (Set.range p) := by
        rw [frontier, hclP.closure_eq] at hxF; exact hxF.1
      have ht_in : t ∈ Set.Icc t_min t_max := by
        rw [← hT_eq_Icc]; exact ⟨⟨ht, by linarith⟩, hxP⟩
      rcases eq_or_lt_of_le ht_in.1 with rfl | hlo
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht_in.2 with rfl | hhi
        · exact Or.inr rfl
        · exfalso
          rw [frontier, hclP.closure_eq] at hxF
          exact hxF.2 (hopen_int t ⟨hlo, hhi⟩)
    · rintro (rfl | rfl)
      · exact ⟨⟨1 - t_min, t_min, by linarith, htmin_pos.le, by ring, rfl⟩, hend_front.1⟩
      · exact ⟨⟨1 - t_max, t_max, by linarith, by linarith, by ring, rfl⟩, hend_front.2⟩

/-! ### Polygon Boundary Parameterization & Angle Monotonicity -/

/-- Shifted vertex `q ((r0 + k) % b)` along a convex `b`-gon (`b ≥ 3`). -/
def polyShift {b : ℕ} (hb : 3 ≤ b) (q : Fin b → Point) (r0 : Fin b) (k : ℕ) : Point :=
  q ⟨(r0.val + k) % b, Nat.mod_lt _ (by omega)⟩

theorem polyShift_eq {b : ℕ} (hb : 3 ≤ b) (q : Fin b → Point) (r0 : Fin b) (k : ℕ) :
    polyShift hb q r0 k = q ⟨(r0.val + k) % b, Nat.mod_lt _ (by omega)⟩ := by
  unfold polyShift; rfl

/-- Piecewise-linear CCW boundary walk `u ↦ (1 - {u}) • q_{r0 + ⌊u⌋} + {u} • q_{r0 + ⌊u⌋ + 1}`. -/
noncomputable def polyWalk {b : ℕ} (hb : 3 ≤ b) (q : Fin b → Point) (r0 : Fin b) (u : ℝ) : Point :=
  let k := Nat.floor u
  let f_u := u - (k : ℝ)
  (1 - f_u) • polyShift hb q r0 k + f_u • polyShift hb q r0 (k + 1)

theorem polyWalk_edge {b : ℕ} (hb : 3 ≤ b) (q : Fin b → Point) (r0 : Fin b)
    (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    polyWalk hb q r0 ((k : ℝ) + t) =
      (1 - t) • polyShift hb q r0 k + t • polyShift hb q r0 (k + 1) := by
  rcases eq_or_lt_of_le ht1 with rfl | htlt
  · have hfl : Nat.floor ((k : ℝ) + 1) = k + 1 := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    simp [polyWalk, hfl]
  · have hfl : Nat.floor ((k : ℝ) + t) = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact ⟨by linarith, by linarith⟩
    simp only [polyWalk, hfl, add_sub_cancel_left]

/-- Along a strictly convex `b`-gon `q` with interior point `O`, if `p0 ≠ O` projects onto the
open edge `(q r0, q (finNext r0))` at parameter `t₀ ∈ (0, 1)` and `ζ` rotates `p0 - O` to angle
`π`, then for `u ∈ (t₀, t₀ + b)`:
1. `polyWalk hb q r0 u` never lies on `OnPosRay O p0`;
2. `u ↦ (toComplex (rotPt ζ (polyWalk hb q r0 u - O))).arg` is strictly increasing. -/
theorem polygon_boundary_rot_arg_strictMono {b : ℕ} (hb : 3 ≤ b) {q : Fin b → Point}
    (hq : IsCyclicConvexOrder q) {O p0 : Point}
    (hO : O ∈ interior (convexHull ℝ (Set.range q))) (hp0 : p0 ≠ O)
    {r0 : Fin b} {t₀ lam₀ : ℝ} (ht0_0 : 0 < t₀) (ht0_1 : t₀ < 1) (hlam0_0 : 0 < lam₀)
    (hz0_ray : ((1 - t₀) • q r0 + t₀ • q (finNext r0)) - O = lam₀ • (p0 - O))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hφ_p0 : (toComplex (rotPt ζ (p0 - O))).arg = Real.pi) :
    (∀ {u : ℝ}, t₀ < u → u < t₀ + (b : ℝ) → ¬ OnPosRay O p0 (polyWalk hb q r0 u)) ∧
    (∀ {u₁ u₂ : ℝ}, t₀ < u₁ → u₁ < u₂ → u₂ < t₀ + (b : ℝ) →
      (toComplex (rotPt ζ (polyWalk hb q r0 u₁ - O))).arg <
        (toComplex (rotPt ζ (polyWalk hb q r0 u₂ - O))).arg) := by
  let Q := convexHull ℝ (Set.range q)
  let γQ := polyWalk hb q r0
  let qShift := polyShift hb q r0
  let φ (x : Point) : ℝ := (toComplex (rotPt ζ (x - O))).arg
  let z₀ : Point := (1 - t₀) • q r0 + t₀ • q (finNext r0)
  have hqShift_next : ∀ k : ℕ, finNext (⟨(r0.val + k) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) =
      ⟨(r0.val + (k + 1)) % b, Nat.mod_lt _ (by omega)⟩ := by
    intro k; ext; simp only [finNext_eq]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hqShift_det_pos : ∀ k : ℕ, 0 < det2 (qShift k - O) (qShift (k + 1) - O) := by
    intro k
    let s : Fin b := ⟨(r0.val + k) % b, Nat.mod_lt _ (by omega)⟩
    have hs1 : qShift k = q s := rfl
    have hs2 : qShift (k + 1) = q (finNext s) := by
      dsimp only [qShift, polyShift]; rw [hqShift_next]
    rw [hs1, hs2]
    have hpos := (hq.mem_interior_convexHull_iff hb).mp hO s
    have heq : det2 (q s - O) (q (finNext s) - O) = det2 (q (finNext s) - q s) (O - q s) := by
      simp [det2_apply]; ring
    linarith
  have hO_pos_r0 : 0 < det2 (q (finNext r0) - q r0) (O - q r0) :=
    (hq.mem_interior_convexHull_iff hb).mp hO r0
  have hQ_nn_r0 : ∀ x ∈ Q, 0 ≤ det2 (q (finNext r0) - q r0) (x - q r0) := fun x hx ↦
    (hq.mem_convexHull_iff hb).mp hx r0
  have hfr0_aff : ∀ (u v : ℝ) (x y : Point), u + v = 1 →
      det2 (q (finNext r0) - q r0) (u • x + v • y - q r0) =
        u * det2 (q (finNext r0) - q r0) (x - q r0) +
          v * det2 (q (finNext r0) - q r0) (y - q r0) := fun u v x y huv ↦ by
    simp only [det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination
      ((q (finNext r0) 0 - q r0 0) * (q r0 1) - (q (finNext r0) 1 - q r0 1) * (q r0 0)) * huv
  have hγQ_not_z0 : ∀ {u : ℝ}, t₀ < u → u < t₀ + (b : ℝ) → ¬ OnPosRay O p0 (γQ u) := by
    intro u hu_lo hu_hi ⟨lam, hlam, hEq⟩
    let k := Nat.floor u
    let t := u - (k : ℝ)
    have hu_nn : 0 ≤ u := by linarith
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hu_nn)
    have ht1 : t < 1 := by
      have := Nat.lt_floor_add_one u; dsimp only [t, k]; linarith
    have hu_eq : u = (k : ℝ) + t := by dsimp only [t]; ring
    let s : Fin b := ⟨(r0.val + k) % b, Nat.mod_lt _ (by omega)⟩
    have hγ_eq : γQ u = (1 - t) • q s + t • q (finNext s) := by
      have h1 := polyWalk_edge hb q r0 k ht0 ht1.le
      rw [← hu_eq] at h1
      change γQ u = _ at h1
      rw [h1]; dsimp only [polyShift]; rw [hqShift_next]
    have hγ_Q : γQ u ∈ Q := by
      rw [hγ_eq]
      exact segment_subset_convexHull (Set.mem_range_self s) (Set.mem_range_self (finNext s))
        ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
    have hfz0 : det2 (q (finNext r0) - q r0) (z₀ - q r0) = 0 := by
      simp only [z₀]
      have hrew : (1 - t₀) • q r0 + t₀ • q (finNext r0) - q r0 =
          t₀ • (q (finNext r0) - q r0) := by ext c; fin_cases c <;> (simp; ring)
      rw [hrew, det2_smul_right'', det2_self'', mul_zero]
    have hγ_z0 : γQ u = z₀ := by
      have hrel : γQ u - O = (lam / lam₀) • (z₀ - O) := by
        rw [hz0_ray, hEq, add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hlam0_0.ne']
      have hfγ_s : det2 (q (finNext s) - q s) (γQ u - q s) = 0 := by
        rw [hγ_eq]
        have hrew : (1 - t) • q s + t • q (finNext s) - q s = t • (q (finNext s) - q s) := by
          ext c; fin_cases c <;> (simp; ring)
        rw [hrew, det2_smul_right'', det2_self'', mul_zero]
      have hle1 : lam / lam₀ ≤ 1 := by
        have h1 : det2 (q (finNext r0) - q r0) (γQ u - q r0) =
            (1 - lam / lam₀) * det2 (q (finNext r0) - q r0) (O - q r0) +
            (lam / lam₀) * det2 (q (finNext r0) - q r0) (z₀ - q r0) := by
          have hcomb : γQ u = (1 - lam / lam₀) • O + (lam / lam₀) • z₀ := by
            rw [← sub_eq_zero]
            have h' : γQ u - ((1 - lam / lam₀) • O + (lam / lam₀) • z₀) =
                (γQ u - O) - (lam / lam₀) • (z₀ - O) := by ext c; fin_cases c <;> (simp; ring)
            rw [h', hrel, sub_self]
          rw [hcomb, hfr0_aff _ _ _ _ (by ring)]
        rw [hfz0, mul_zero, add_zero] at h1
        nlinarith [hQ_nn_r0 (γQ u) hγ_Q]
      have hle2 : lam₀ / lam ≤ 1 := by
        have hz0_Q : z₀ ∈ Q :=
          segment_subset_convexHull (Set.mem_range_self r0) (Set.mem_range_self (finNext r0))
            ⟨1 - t₀, t₀, by linarith, ht0_0.le, by ring, rfl⟩
        have hz0_comb : z₀ = (1 - lam₀ / lam) • O + (lam₀ / lam) • γQ u := by
          rw [← sub_eq_zero]
          have h' : z₀ - ((1 - lam₀ / lam) • O + (lam₀ / lam) • γQ u) =
              (z₀ - O) - (lam₀ / lam) • (γQ u - O) := by ext c; fin_cases c <;> (simp; ring)
          rw [h', hrel, smul_smul, div_mul_div_comm, mul_comm lam₀ lam,
            div_self (mul_pos hlam hlam0_0).ne', one_smul, sub_self]
        have h1 : det2 (q (finNext s) - q s) (z₀ - q s) =
            (1 - lam₀ / lam) * det2 (q (finNext s) - q s) (O - q s) +
            (lam₀ / lam) * det2 (q (finNext s) - q s) (γQ u - q s) := by
          rw [hz0_comb]
          have hrew : (1 - lam₀ / lam) • O + (lam₀ / lam) • γQ u - q s =
              (1 - lam₀ / lam) • (O - q s) + (lam₀ / lam) • (γQ u - q s) := by
            ext c; fin_cases c <;> (simp; ring)
          rw [hrew, det2_add_right'', det2_smul_right'', det2_smul_right'']
        rw [hfγ_s, mul_zero, add_zero] at h1
        have hz0_ge := (hq.mem_convexHull_iff hb).mp hz0_Q s
        have hO_pos := (hq.mem_interior_convexHull_iff hb).mp hO s
        nlinarith
      have hlam_eq : lam = lam₀ := by
        have := (div_le_one hlam0_0).mp hle1
        have := (div_le_one hlam).mp hle2
        linarith
      have : γQ u - O = z₀ - O := by rw [hrel, hlam_eq, div_self hlam0_0.ne', one_smul]
      exact sub_left_injective this
    have hs_eq : s = r0 := by
      by_contra hs_ne
      have hlin : det2 (q (finNext r0) - q r0) (z₀ - q r0) =
          (1 - t) * det2 (q (finNext r0) - q r0) (q s - q r0) +
          t * det2 (q (finNext r0) - q r0) (q (finNext s) - q r0) := by
        rw [← hγ_z0, hγ_eq, hfr0_aff _ _ _ _ (by ring)]
      rw [hfz0] at hlin
      have hd1 := hq.edge_det2_nonneg r0 s
      have hd2 := hq.edge_det2_nonneg r0 (finNext s)
      by_cases ht_z : t = 0
      · have hz_qs : z₀ = q s := by rw [← hγ_z0, hγ_eq, ht_z]; simp
        have h0 : det2 (q (finNext r0) - q r0) (q s - q r0) = 0 := by rw [← hz_qs]; exact hfz0
        have hsn : s = finNext r0 := by
          by_contra hne
          have := hq.edge_det2_pos r0 s hs_ne hne; linarith
        rw [hsn] at hz_qs
        have : (1 - t₀) • (q r0 - q (finNext r0)) = 0 := by
          have h1 : z₀ - q (finNext r0) = (1 - t₀) • (q r0 - q (finNext r0)) := by
            ext c; fin_cases c <;> (simp [z₀]; ring)
          rw [← h1, hz_qs, sub_self]
        rcases smul_eq_zero.mp this with h1 | h2
        · linarith
        · have h1 := hq.injective hb (sub_eq_zero.mp h2)
          have hv := congr_arg Fin.val h1; simp only [finNext_eq] at hv
          by_cases hl : r0.val + 1 < b
          · rw [Nat.mod_eq_of_lt hl] at hv; omega
          · have : r0.val + 1 = b := by omega
            rw [this, Nat.mod_self] at hv; omega
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_z)
        have hd10 : det2 (q (finNext r0) - q r0) (q s - q r0) = 0 := by nlinarith
        have hd20 : det2 (q (finNext r0) - q r0) (q (finNext s) - q r0) = 0 := by nlinarith
        have hs_eq' : s = finNext r0 := by
          by_contra hne
          have := hq.edge_det2_pos r0 s hs_ne hne; linarith
        have hns_eq : finNext s = r0 ∨ finNext s = finNext r0 := by
          by_contra hne; push Not at hne
          have := hq.edge_det2_pos r0 (finNext s) hne.1 hne.2; linarith
        have hvs : s.val = (r0.val + 1) % b := congr_arg Fin.val hs_eq'
        rcases hns_eq with h1 | h2
        · have hv1 := congr_arg Fin.val h1; simp only [finNext_eq, hvs] at hv1
          have : ((r0.val + 1) % b + 1) % b = (r0.val + 2) % b := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [this] at hv1
          have hr0lt := r0.isLt
          by_cases hlt2 : r0.val + 2 < b
          · rw [Nat.mod_eq_of_lt hlt2] at hv1; omega
          · have : r0.val + 2 = b ∨ r0.val + 2 = b + 1 := by omega
            rcases this with h | h
            · rw [h, Nat.mod_self] at hv1; omega
            · rw [h, show b + 1 = 1 + b by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hv1; omega
        · have hv2 := congr_arg Fin.val h2; simp only [finNext_eq] at hv2
          have hne_fn : (s.val + 1) % b ≠ s.val := by
            have hslt := s.isLt
            by_cases hl : s.val + 1 < b
            · rw [Nat.mod_eq_of_lt hl]; omega
            · have : s.val + 1 = b := by omega
              rw [this, Nat.mod_self]; omega
          exact hne_fn (hv2.trans hvs.symm)
    have ht_eq : t = t₀ := by
      rw [hs_eq] at hγ_eq
      have hdiff : (t - t₀) • (q (finNext r0) - q r0) = 0 := by
        have h1 : γQ u - z₀ = (t - t₀) • (q (finNext r0) - q r0) := by
          rw [hγ_eq]; ext c; fin_cases c <;> (simp [z₀]; ring)
        rw [← h1, hγ_z0, sub_self]
      rcases smul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · exfalso
        have h1 := hq.injective hb (sub_eq_zero.mp h2)
        have hv := congr_arg Fin.val h1; simp only [finNext_eq] at hv
        by_cases hl : r0.val + 1 < b
        · rw [Nat.mod_eq_of_lt hl] at hv; omega
        · have : r0.val + 1 = b := by omega
          rw [this, Nat.mod_self] at hv; omega
    have hdiv : b ∣ k := by
      have hv : (r0.val + k) % b = r0.val := congr_arg Fin.val hs_eq
      have hr0lt := r0.isLt
      have hmod : k % b = 0 := by
        have h1 : (r0.val + k % b) % b = r0.val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hv
        have hklt := Nat.mod_lt k (by omega : 0 < b)
        by_cases hsum : r0.val + k % b < b
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · rw [show r0.val + k % b = (r0.val + k % b - b) + b by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      exact Nat.dvd_of_mod_eq_zero hmod
    rcases hdiv with ⟨q_k, hqk⟩
    have hu_eq' : u = (q_k : ℝ) * (b : ℝ) + t₀ := by rw [hu_eq, ht_eq, hqk]; push_cast; ring
    rcases eq_or_ne q_k 0 with rfl | hne0
    · simp at hu_eq'; linarith
    · have hge1 : (1 : ℝ) ≤ (q_k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne0)
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      nlinarith
  refine ⟨hγQ_not_z0, ?_⟩
  have hφ_edge_lt : ∀ {k : ℕ} {t₁ t₂ : ℝ},
      0 ≤ t₁ → t₁ < t₂ → t₂ ≤ 1 →
      t₀ < (k : ℝ) + t₁ → (k : ℝ) + t₂ < t₀ + (b : ℝ) →
      φ (γQ ((k : ℝ) + t₁)) < φ (γQ ((k : ℝ) + t₂)) := by
    intro k t₁ t₂ ht10 ht12 ht21 hlo hhi
    let x := γQ ((k : ℝ) + t₁)
    let y := γQ ((k : ℝ) + t₂)
    have hx_eq : x = (1 - t₁) • qShift k + t₁ • qShift (k + 1) :=
      polyWalk_edge hb q r0 k ht10 (by linarith)
    have hy_eq : y = (1 - t₂) • qShift k + t₂ • qShift (k + 1) :=
      polyWalk_edge hb q r0 k (by linarith) ht21
    have hdet_pos : 0 < det2 (x - O) (y - O) := by
      have h1 : det2 (x - O) (y - O) = (t₂ - t₁) * det2 (qShift k - O) (qShift (k + 1) - O) := by
        rw [hx_eq, hy_eq]; simp only [det2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [h1]; exact mul_pos (by linarith) (hqShift_det_pos k)
    have hx_ne_O : x ≠ O := fun h ↦ by rw [h, sub_self] at hdet_pos; simp [det2_apply] at hdet_pos
    have hdet_rot : 0 < det2 (rotPt ζ (x - O)) (rotPt ζ (y - O)) := by
      rwa [det2_rotPt ζ hζ]
    have hnx : 0 < ‖toComplex (rotPt ζ (x - O))‖ := by
      apply norm_pos_iff.mpr; intro h0
      have : rotPt ζ (x - O) = 0 := (toComplex_eq_zero_iff _).mp h0
      rw [this] at hdet_rot; simp [det2_apply] at hdet_rot
    have hny : 0 < ‖toComplex (rotPt ζ (y - O))‖ := by
      apply norm_pos_iff.mpr; intro h0
      have : rotPt ζ (y - O) = 0 := (toComplex_eq_zero_iff _).mp h0
      rw [this] at hdet_rot; simp [det2_apply] at hdet_rot
    rw [det2_eq_norm_mul_sin_sub_arg] at hdet_rot
    have hsin_pos : 0 < Real.sin (φ y - φ x) :=
      (mul_pos_iff_of_pos_left (mul_pos hnx hny)).mp hdet_rot
    by_contra hge; push Not at hge
    have hφy_neg : φ y < 0 := by
      by_contra hnn; push Not at hnn
      have hdiff : φ y - φ x ∈ Set.Icc (-Real.pi) 0 :=
        ⟨by linarith [Complex.arg_le_pi (toComplex (rotPt ζ (x - O)))], by linarith⟩
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hdiff.2] : 0 ≤ -(φ y - φ x))
        (by linarith [hdiff.1])
      rw [Real.sin_neg] at this; linarith
    have hφx_pos : 0 < φ x := by
      by_contra hle; push Not at hle
      have hdiff_ge : -Real.pi < φ y - φ x := by
        linarith [Complex.neg_pi_lt_arg (toComplex (rotPt ζ (y - O)))]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(φ y - φ x)) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have hx_im : 0 < (rotPt ζ (x - O)) 1 := by
      rw [← toComplex_im, ← Complex.norm_mul_sin_arg]
      have hφx_lt : φ x < Real.pi :=
        lt_of_le_of_ne (Complex.arg_le_pi _) fun hpi ↦
          hγQ_not_z0 hlo (by linarith) (onPosRay_of_rot_arg_eq_pi hζ hp0 hx_ne_O hφ_p0 hpi)
      exact mul_pos hnx (Real.sin_pos_of_pos_of_lt_pi hφx_pos hφx_lt)
    have hy_im : (rotPt ζ (y - O)) 1 < 0 := by
      rw [← toComplex_im, ← Complex.norm_mul_sin_arg]
      have hsin_neg : Real.sin (φ y) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -φ y)
          (by linarith [Complex.neg_pi_lt_arg (toComplex (rotPt ζ (y - O)))])
        rw [Real.sin_neg] at this; linarith
      nlinarith
    let μ := (rotPt ζ (x - O)) 1 / ((rotPt ζ (x - O)) 1 - (rotPt ζ (y - O)) 1)
    have hμ0 : 0 < μ := div_pos hx_im (by linarith)
    have hμ1 : μ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let t_mid := (1 - μ) * t₁ + μ * t₂
    have htmid_in : t₁ < t_mid ∧ t_mid < t₂ := ⟨by nlinarith, by nlinarith⟩
    let w := γQ ((k : ℝ) + t_mid)
    have hw_comb : w - O = (1 - μ) • (x - O) + μ • (y - O) := by
      have hw_eq := polyWalk_edge hb q r0 k (t := t_mid) (by linarith) (by linarith)
      dsimp only [w, γQ]
      rw [hw_eq, hx_eq, hy_eq]
      ext c; fin_cases c <;> (simp [t_mid]; ring)
    have hw_im : (rotPt ζ (w - O)) 1 = 0 := by
      rw [hw_comb, rotPt_add, rotPt_smul, rotPt_smul]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [μ]
      field_simp [(show (rotPt ζ (x - O)) 1 - (rotPt ζ (y - O)) 1 ≠ 0 by linarith)]
      ring
    have hw_re_neg : (rotPt ζ (w - O)) 0 < 0 := by
      have hdet_w : 0 < det2 (rotPt ζ (x - O)) (rotPt ζ (w - O)) := by
        rw [hw_comb, rotPt_add, rotPt_smul, rotPt_smul, det2_add_right'', det2_smul_right'',
          det2_smul_right'', det2_self'', mul_zero, zero_add, det2_rotPt ζ hζ]
        exact mul_pos hμ0 hdet_pos
      simp only [det2_apply, hw_im, mul_zero, zero_sub] at hdet_w
      nlinarith only [hdet_w, hx_im]
    have hw_ne_O : w ≠ O := fun h ↦ by
      rw [h, sub_self, rotPt_zero] at hw_re_neg; simp at hw_re_neg
    have hφ_w : φ w = Real.pi := by
      have hcmplx : toComplex (rotPt ζ (w - O)) = (((rotPt ζ (w - O)) 0 : ℝ) : ℂ) := by
        apply Complex.ext <;>
          simp only [toComplex_re, toComplex_im, Complex.ofReal_re, Complex.ofReal_im, hw_im]
      simp only [φ, hcmplx]
      exact Complex.arg_ofReal_of_neg hw_re_neg
    exact hγQ_not_z0 (by linarith only [hlo, htmid_in.1]) (by linarith only [hhi, htmid_in.2])
      (onPosRay_of_rot_arg_eq_pi hζ hp0 hw_ne_O hφ_p0 hφ_w)
  intro u₁ u₂ hlo h12 hhi
  have hstep : ∀ d : ℕ, ∀ {u₁ u₂ : ℝ},
      t₀ < u₁ → u₁ < u₂ → u₂ < t₀ + (b : ℝ) → Nat.floor u₂ - Nat.floor u₁ ≤ d →
      φ (γQ u₁) < φ (γQ u₂) := by
    intro d
    induction d with
    | zero =>
      intro u₁ u₂ hlo h12 hhi hdiff
      have hfl_eq : Nat.floor u₁ = Nat.floor u₂ :=
        le_antisymm (Nat.floor_mono h12.le) (by omega)
      let k := Nat.floor u₁
      have hu1_nn : 0 ≤ u₁ := by linarith only [ht0_0, hlo]
      have ht10 : 0 ≤ u₁ - (k : ℝ) := sub_nonneg.mpr (Nat.floor_le hu1_nn)
      have ht21 : u₂ - (k : ℝ) ≤ 1 := by
        have hlt := Nat.lt_floor_add_one u₂
        rw [← hfl_eq] at hlt
        linarith only [hlt]
      have h1 := hφ_edge_lt (k := k) (t₁ := u₁ - k) (t₂ := u₂ - k) ht10 (by linarith only [h12])
        ht21 (by linarith only [hlo]) (by linarith only [hhi])
      have hrew1 : (k : ℝ) + (u₁ - (k : ℝ)) = u₁ := by ring
      have hrew2 : (k : ℝ) + (u₂ - (k : ℝ)) = u₂ := by ring
      rwa [hrew1, hrew2] at h1
    | succ d ihd =>
      intro u₁ u₂ hlo h12 hhi hdiff
      by_cases hle : Nat.floor u₂ - Nat.floor u₁ ≤ d
      · exact ihd hlo h12 hhi hle
      · let k := Nat.floor u₁
        have hk_lt : k < Nat.floor u₂ := by omega
        have hu1_nn : 0 ≤ u₁ := by linarith only [ht0_0, hlo]
        have hu2_nn : 0 ≤ u₂ := by linarith only [hu1_nn, h12]
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ u₂ :=
          (Nat.cast_le.mpr (show k + 1 ≤ Nat.floor u₂ from hk_lt)).trans (Nat.floor_le hu2_nn)
        have hu1_lt : u₁ < ((k + 1 : ℕ) : ℝ) := by
          have hlt := Nat.lt_floor_add_one u₁
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
          linarith only [hlt, hcast]
        have hfirst : φ (γQ u₁) < φ (γQ ((k + 1 : ℕ) : ℝ)) := by
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
          have h1 := hφ_edge_lt (k := k) (t₁ := u₁ - k) (t₂ := 1)
            (sub_nonneg.mpr (Nat.floor_le hu1_nn)) (by linarith only [hu1_lt, hcast]) le_rfl
            (by linarith only [hlo]) (by linarith only [hk1_le, hhi, hcast])
          have hr1 : (k : ℝ) + (u₁ - (k : ℝ)) = u₁ := by ring
          rwa [hr1, ← hcast] at h1
        rcases eq_or_lt_of_le hk1_le with heq | hlt
        · rwa [← heq]
        · have hfl_k1 : Nat.floor ((k + 1 : ℕ) : ℝ) = k + 1 := Nat.floor_natCast _
          have hrest := ihd (by linarith only [hlo, hu1_lt]) hlt hhi (by rw [hfl_k1]; omega)
          exact lt_trans hfirst hrest
  exact hstep (Nat.floor u₂ - Nat.floor u₁) hlo h12 hhi le_rfl

/-! ### Convex Sector Barrier Lemma -/

/-- Convexity of the sector barrier set `{z | f₁ a ≤ f₁ z ∧ f₂ b ≤ f₂ z ∧ (InOpenSector O a b z →
z ∈ P)}` for a convex set `P` containing `O, a, b` and affine functionals `f₁, f₂` with `f₁ O > 0 >
f₁ a` and `f₂ O > 0 > f₂ b`. -/
theorem convex_sectorBarrier {P : Set Point} (hP : Convex ℝ P) {O a b : Point}
    (hO_P : O ∈ P) (ha_P : a ∈ P) (hb_P : b ∈ P)
    (ha_ne : a ≠ O) (hb_ne : b ≠ O) (hnot_ray : ¬ OnPosRay O a b)
    {f₁ f₂ : Point → ℝ}
    (hf₁_aff : ∀ u v x y, u + v = 1 → f₁ (u • x + v • y) = u * f₁ x + v * f₁ y)
    (hf₂_aff : ∀ u v x y, u + v = 1 → f₂ (u • x + v • y) = u * f₂ x + v * f₂ y)
    (hf₁O : 0 < f₁ O) (hf₁a : f₁ a < 0) (hf₂O : 0 < f₂ O) (hf₂b : f₂ b < 0) :
    Convex ℝ {z : Point | f₁ a ≤ f₁ z ∧ f₂ b ≤ f₂ z ∧ (InOpenSector O a b z → z ∈ P)} := by
  intro x hx y hy u v hu hv huv
  have hfx : f₁ a ≤ f₁ (u • x + v • y) := by
    rw [hf₁_aff u v x y huv]; nlinarith [hx.1, hy.1]
  have hfn : f₂ b ≤ f₂ (u • x + v • y) := by
    rw [hf₂_aff u v x y huv]; nlinarith [hx.2.1, hy.2.1]
  refine ⟨hfx, hfn, fun hz_sec ↦ ?_⟩
  set z := u • x + v • y
  have hbdry_P : ∀ q ∈ segment ℝ x y,
      (q = O ∨ OnPosRay O a q ∨ OnPosRay O b q) → q ∈ P := by
    intro q ⟨a', b', ha', hb', hab', hq_eq⟩ hres
    have hfq1 : f₁ a ≤ f₁ q := by rw [← hq_eq, hf₁_aff a' b' x y hab']; nlinarith [hx.1, hy.1]
    have hfq2 : f₂ b ≤ f₂ q := by rw [← hq_eq, hf₂_aff a' b' x y hab']; nlinarith [hx.2.1, hy.2.1]
    rcases hres with rfl | ⟨lam, hlam, hq_ray⟩ | ⟨lam, hlam, hq_ray⟩
    · exact hO_P
    · have hcomb : q = (1 - lam) • O + lam • a := by
        rw [hq_ray]; ext k; fin_cases k <;> (simp; ring)
      have hle1 : lam ≤ 1 := by
        have h1 : f₁ q = (1 - lam) * f₁ O + lam * f₁ a := by
          rw [hcomb, hf₁_aff _ _ _ _ (by ring)]
        nlinarith
      rw [hcomb]; exact hP hO_P ha_P (by linarith) hlam.le (by ring)
    · have hcomb : q = (1 - lam) • O + lam • b := by
        rw [hq_ray]; ext k; fin_cases k <;> (simp; ring)
      have hle1 : lam ≤ 1 := by
        have h1 : f₂ q = (1 - lam) * f₂ O + lam * f₂ b := by
          rw [hcomb, hf₂_aff _ _ _ _ (by ring)]
        nlinarith
      rw [hcomb]; exact hP hO_P hb_P (by linarith) hlam.le (by ring)
  by_cases hx_s : InOpenSector O a b x <;> by_cases hy_s : InOpenSector O a b y
  · exact hP (hx.2.2 hx_s) (hy.2.2 hy_s) hu hv huv
  · obtain ⟨q₂, hq₂_seg, hq₂_res⟩ :=
    segment_crosses_sector_boundary ha_ne hb_ne hnot_ray hy_s hz_sec
    have hq₂_xy : q₂ ∈ segment ℝ x y := by
      rcases hq₂_seg with ⟨α, β, hα, hβ, hαβ, rfl⟩
      refine ⟨β * u, α + β * v, mul_nonneg hβ hu, by nlinarith,
        by linear_combination hαβ + β * huv, ?_⟩
      ext k; fin_cases k <;> (simp [z]; ring)
    have hq₂_P : q₂ ∈ P := hbdry_P q₂ hq₂_xy hq₂_res
    rcases hq₂_seg with ⟨α, β, hα, hβ, hαβ, hq₂_eq⟩
    by_cases hv0 : v = 0
    · have hu1 : u = 1 := by linarith
      simpa [z, hv0, hu1] using hx.2.2 hx_s
    · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      have hden : 0 < α + β * v := by
        by_cases hα0 : α = 0
        · have hβ1 : β = 1 := by linarith
          rw [hα0, hβ1]; linarith
        · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
          nlinarith
      have hz_comb : z = (α * u / (α + β * v)) • x + (v / (α + β * v)) • q₂ := by
        rw [← hq₂_eq]; ext k; fin_cases k
        · change u * x 0 + v * y 0 = (α * u / (α + β * v)) * x 0 +
              (v / (α + β * v)) * (α * y 0 + β * (u * x 0 + v * y 0))
          have hr : (α * u / (α + β * v)) * x 0 +
              (v / (α + β * v)) * (α * y 0 + β * (u * x 0 + v * y 0)) =
              (α * u * x 0 + v * (α * y 0 + β * (u * x 0 + v * y 0))) / (α + β * v) := by ring
          rw [hr, eq_div_iff hden.ne']; ring
        · change u * x 1 + v * y 1 = (α * u / (α + β * v)) * x 1 +
              (v / (α + β * v)) * (α * y 1 + β * (u * x 1 + v * y 1))
          have hr : (α * u / (α + β * v)) * x 1 +
              (v / (α + β * v)) * (α * y 1 + β * (u * x 1 + v * y 1)) =
              (α * u * x 1 + v * (α * y 1 + β * (u * x 1 + v * y 1))) / (α + β * v) := by ring
          rw [hr, eq_div_iff hden.ne']; ring
      rw [hz_comb]
      exact hP (hx.2.2 hx_s) hq₂_P (div_nonneg (mul_nonneg hα hu) hden.le)
        (div_nonneg hv hden.le) (by
          rw [← add_div, div_eq_one_iff_eq hden.ne']; linear_combination α * huv - v * hαβ)
  · obtain ⟨q₁, hq₁_seg, hq₁_res⟩ :=
    segment_crosses_sector_boundary ha_ne hb_ne hnot_ray hx_s hz_sec
    have hq₁_xy : q₁ ∈ segment ℝ x y := by
      rcases hq₁_seg with ⟨α, β, hα, hβ, hαβ, rfl⟩
      refine ⟨α + β * u, β * v, by nlinarith, mul_nonneg hβ hv,
        by linear_combination hαβ + β * huv, ?_⟩
      ext k; fin_cases k <;> (simp [z]; ring)
    have hq₁_P : q₁ ∈ P := hbdry_P q₁ hq₁_xy hq₁_res
    rcases hq₁_seg with ⟨α, β, hα, hβ, hαβ, hq₁_eq⟩
    by_cases hu0 : u = 0
    · have hv1 : v = 1 := by linarith
      simpa [z, hu0, hv1] using hy.2.2 hy_s
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hden : 0 < α + β * u := by
        by_cases hα0 : α = 0
        · have hβ1 : β = 1 := by linarith
          rw [hα0, hβ1]; linarith
        · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
          nlinarith
      have hz_comb : z = (u / (α + β * u)) • q₁ + (α * v / (α + β * u)) • y := by
        rw [← hq₁_eq]; ext k; fin_cases k
        · change u * x 0 + v * y 0 = (u / (α + β * u)) * (α * x 0 + β * (u * x 0 + v * y 0)) +
              (α * v / (α + β * u)) * y 0
          have hr : (u / (α + β * u)) * (α * x 0 + β * (u * x 0 + v * y 0)) +
              (α * v / (α + β * u)) * y 0 =
              (u * (α * x 0 + β * (u * x 0 + v * y 0)) + α * v * y 0) / (α + β * u) := by ring
          rw [hr, eq_div_iff hden.ne']; ring
        · change u * x 1 + v * y 1 = (u / (α + β * u)) * (α * x 1 + β * (u * x 1 + v * y 1)) +
              (α * v / (α + β * u)) * y 1
          have hr : (u / (α + β * u)) * (α * x 1 + β * (u * x 1 + v * y 1)) +
              (α * v / (α + β * u)) * y 1 =
              (u * (α * x 1 + β * (u * x 1 + v * y 1)) + α * v * y 1) / (α + β * u) := by ring
          rw [hr, eq_div_iff hden.ne']; ring
      rw [hz_comb]
      exact hP hq₁_P (hy.2.2 hy_s) (div_nonneg hu hden.le)
        (div_nonneg (mul_nonneg hα hv) hden.le) (by
          rw [← add_div, div_eq_one_iff_eq hden.ne']; linear_combination α * huv - u * hαβ)
  · obtain ⟨q₁, hq₁_seg, hq₁_res⟩ :=
    segment_crosses_sector_boundary ha_ne hb_ne hnot_ray hx_s hz_sec
    obtain ⟨q₂, hq₂_seg, hq₂_res⟩ :=
      segment_crosses_sector_boundary ha_ne hb_ne hnot_ray hy_s hz_sec
    have hq₁_xy : q₁ ∈ segment ℝ x y := by
      rcases hq₁_seg with ⟨α, β, hα, hβ, hαβ, rfl⟩
      refine ⟨α + β * u, β * v, by nlinarith, mul_nonneg hβ hv,
        by linear_combination hαβ + β * huv, ?_⟩
      ext k; fin_cases k <;> (simp [z]; ring)
    have hq₂_xy : q₂ ∈ segment ℝ x y := by
      rcases hq₂_seg with ⟨α, β, hα, hβ, hαβ, rfl⟩
      refine ⟨β * u, α + β * v, mul_nonneg hβ hu, by nlinarith,
        by linear_combination hαβ + β * huv, ?_⟩
      ext k; fin_cases k <;> (simp [z]; ring)
    have hq₁_P : q₁ ∈ P := hbdry_P q₁ hq₁_xy hq₁_res
    have hq₂_P : q₂ ∈ P := hbdry_P q₂ hq₂_xy hq₂_res
    rcases hq₁_seg with ⟨α₁, β₁, hα₁, hβ₁, hαβ₁, hq₁_eq⟩
    rcases hq₂_seg with ⟨α₂, β₂, hα₂, hβ₂, hαβ₂, hq₂_eq⟩
    by_cases hα1_0 : α₁ = 0
    · have hβ1_1 : β₁ = 1 := by linarith
      have : q₁ = z := by rw [← hq₁_eq, hα1_0, hβ1_1]; simp
      exact this ▸ hq₁_P
    · by_cases hα2_0 : α₂ = 0
      · have hβ2_1 : β₂ = 1 := by linarith
        have : q₂ = z := by rw [← hq₂_eq, hα2_0, hβ2_1]; simp
        exact this ▸ hq₂_P
      · have hα1p : 0 < α₁ := lt_of_le_of_ne hα₁ (Ne.symm hα1_0)
        have hα2p : 0 < α₂ := lt_of_le_of_ne hα₂ (Ne.symm hα2_0)
        have hden : 0 < α₂ * u + α₁ * v := by
          by_cases hu0 : u = 0
          · have hv1 : v = 1 := by linarith
            rw [hu0, hv1]; linarith
          · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
            nlinarith
        have hz_comb : z = (α₂ * u / (α₂ * u + α₁ * v)) • q₁ +
            (α₁ * v / (α₂ * u + α₁ * v)) • q₂ := by
          rw [← hq₁_eq, ← hq₂_eq]
          ext k; fin_cases k
          · change u * x 0 + v * y 0 =
                (α₂ * u / (α₂ * u + α₁ * v)) * (α₁ * x 0 + β₁ * (u * x 0 + v * y 0)) +
                (α₁ * v / (α₂ * u + α₁ * v)) * (α₂ * y 0 + β₂ * (u * x 0 + v * y 0))
            have hr : (α₂ * u / (α₂ * u + α₁ * v)) * (α₁ * x 0 + β₁ * (u * x 0 + v * y 0)) +
                (α₁ * v / (α₂ * u + α₁ * v)) * (α₂ * y 0 + β₂ * (u * x 0 + v * y 0)) =
                (α₂ * u * (α₁ * x 0 + β₁ * (u * x 0 + v * y 0)) +
                 α₁ * v * (α₂ * y 0 + β₂ * (u * x 0 + v * y 0))) / (α₂ * u + α₁ * v) := by ring
            rw [hr, eq_div_iff hden.ne']
            linear_combination -(u * x 0 + v * y 0) * (α₂ * u * hαβ₁ + α₁ * v * hαβ₂) +
              (u * x 0 + v * y 0) * (α₁ * α₂) * huv
          · change u * x 1 + v * y 1 =
                (α₂ * u / (α₂ * u + α₁ * v)) * (α₁ * x 1 + β₁ * (u * x 1 + v * y 1)) +
                (α₁ * v / (α₂ * u + α₁ * v)) * (α₂ * y 1 + β₂ * (u * x 1 + v * y 1))
            have hr : (α₂ * u / (α₂ * u + α₁ * v)) * (α₁ * x 1 + β₁ * (u * x 1 + v * y 1)) +
                (α₁ * v / (α₂ * u + α₁ * v)) * (α₂ * y 1 + β₂ * (u * x 1 + v * y 1)) =
                (α₂ * u * (α₁ * x 1 + β₁ * (u * x 1 + v * y 1)) +
                 α₁ * v * (α₂ * y 1 + β₂ * (u * x 1 + v * y 1))) / (α₂ * u + α₁ * v) := by ring
            rw [hr, eq_div_iff hden.ne']
            linear_combination -(u * x 1 + v * y 1) * (α₂ * u * hαβ₁ + α₁ * v * hαβ₂) +
              (u * x 1 + v * y 1) * (α₁ * α₂) * huv
        rw [hz_comb]
        exact hP hq₁_P hq₂_P (div_nonneg (mul_nonneg hα₂ hu) hden.le)
          (div_nonneg (mul_nonneg hα₁ hv) hden.le) (by rw [← add_div, div_self hden.ne'])

end Papers.arxiv_2402_13340
