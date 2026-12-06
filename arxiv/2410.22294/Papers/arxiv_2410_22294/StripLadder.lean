module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dymond, Vojtěch Kaluža, "Planar
   bilipschitz extension from separated nets", arXiv:2410.22294,
   https://arxiv.org/abs/2410.22294, DOI: https://doi.org/10.1112/jlms.70540. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarBiLipschitz.DiskToSquare
public import PaperLib.Analysis.PlanarBiLipschitz.Trapezium
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import PaperLib.Analysis.Holder.PlanarBiLipschitz.Kovalev
import PaperLib.Analysis.PlanarBiLipschitz.PiecewiseAffine

/-!
# Deformed-Square Extension, Bisector Angle Bounds, and Strip Ladder (`arXiv:2410.22294`)

This module formalizes the geometric preparations and the bridge-and-ladder bi-Lipschitz extension
across the unit strip from Dymond and Kaluža (`arXiv:2410.22294`,
`2d_p.tex`): deformed-square boundary extension via Kovalev's unit
square extension, explicit bi-Lipschitz parameterization of planar trapezia from `[0, 1]²`,
perpendicular-bisector minimization and sine lower bounds for triangle angles outside disk
intersections, single-bridge linear extensions across `ℝ × {0, 1}`, and the combined countable
ladder extension across separated strip bridges.

The trapezium parameterization (`exists_trapezium_bilipschitz`), the bisector angle lemmas
(`exists_bisector_frontier_min_triangleAngle`, `sin_triangleAngle_ge_of_notMem_ball_inter`), and
the bridge and ladder extensions (`stripBridgeMap_bilipschitz`, `exists_strip_bridge_pair`,
`stripLadderMap_bilipschitz`) hold under standard Lean axioms; the deformed-square boundary
extension (`exists_deformed_square_extension`) additionally depends on Kovalev's published
circle-to-disk bi-Lipschitz extension megatheorem
(`EuclideanSpace.exists_kovalev_circle_extension`).

## Main declarations

- `Papers.arxiv_2410_22294.exists_deformed_square_extension`: `(2 * 10 ^ 16 * K ^ 2 * L)`
  bi-Lipschitz boundary extension on deformed squares `T '' [0, 1]²`.
- `Papers.arxiv_2410_22294.exists_trapezium_bilipschitz`: bi-Lipschitz bijection from `[0, 1]²`
  onto a planar trapezium with explicit forward and inverse Lipschitz bounds.
- `Papers.arxiv_2410_22294.triangleAngle`,
  `Papers.arxiv_2410_22294.exists_bisector_frontier_min_triangleAngle`,
  `Papers.arxiv_2410_22294.sin_triangleAngle_ge_of_notMem_ball_inter`: unoriented vertex angle
  `γ(w, p, a)`, its perpendicular-bisector frontier minimum on compact convex sets, and its sine
  lower bound outside the intersection of two disks.
- `Papers.arxiv_2410_22294.stripBridgeMap`,
  `Papers.arxiv_2410_22294.stripBridgeMap_bilipschitz`,
  `Papers.arxiv_2410_22294.exists_strip_bridge_pair`: affine bridge extension across a single
  segment `[x, y]` between `ℝ × {0}` and `ℝ × {1}`, its `(12 * L ^ 3)`-bi-Lipschitz bound, and
  selection of distance-minimizing bridge endpoints.
- `Papers.arxiv_2410_22294.stripLadderMap`,
  `Papers.arxiv_2410_22294.stripLadderMap_bilipschitz`: glued ladder extension across all
  bridges `[x k, y k]` (`k : ℤ`) with `(24 * L ^ 3)`-bi-Lipschitz bound.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  Section 6 (`2d_p.tex:1023`),
  Section 6, Claim 7 (`2d_p.tex:1185-1188`).

## Formalization Notes

- None.
-/

public section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2410_22294

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_fin2_sq (z : R2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sub_fin2_sq (u v : R2) : ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  simpa using norm_fin2_sq (u - v)

/-! ### Deformed-Square Extension and Trapezium Parameterization -/

/-- If `T` is symmetrically `K`-bi-Lipschitz on `[0, 1]²` and `f` is symmetrically `L`-bi-Lipschitz
on `frontier (T '' [0, 1]²)`, then `f` extends to a symmetrically `(2 * 10 ^ 16 * K ^ 2 * L)`
bi-Lipschitz map on `T '' [0, 1]²`. -/
theorem exists_deformed_square_extension {K L : ℝ}
    {T f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : SymmBiLipschitzOnWith K T EuclideanSpace.unitSquare)
    (hf : SymmBiLipschitzOnWith L f (frontier (T '' EuclideanSpace.unitSquare))) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (2 * 10 ^ 16 * K ^ 2 * L) F (T '' EuclideanSpace.unitSquare) ∧
      EqOn F f (frontier (T '' EuclideanSpace.unitSquare)) := by
  have hL_pos := hf.pos
  obtain ⟨F, hF_bi, hF_eq⟩ :=
    PaperLib.EuclideanSpace.exists_kovalev_deformedSquare_extension_five hT hf
  exact ⟨F, hF_bi.mono Subset.rfl (by nlinarith [show 0 ≤ K ^ 2 * L by positivity]), hF_eq⟩

/-- For any planar trapezium `P = Φ '' stdTrapezium b₁ b₂ x₀ h` of height `h > 0`, bases
`0 < b₁ ≤ b₂`, and legs `0 < l₁ ≤ l₂`, there exists a bi-Lipschitz bijection `T` from `[0, 1]²`
onto `P` with forward Lipschitz bound `b₂ + l₂` and inverse Lipschitz bound
`√(b₂ ^ 2 + 3 * l₂ ^ 2 / 2) / (b₁ * h)`. -/
theorem exists_trapezium_bilipschitz
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    {b₁ b₂ x₀ h l₁ l₂ : ℝ} (hh : 0 < h) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hl₁ : 0 < l₁) (hl₁₂ : l₁ ≤ l₂)
    (hleg₁ : (x₀ + b₁ - b₂) ^ 2 + h ^ 2 = l₁ ^ 2) (hleg₂ : x₀ ^ 2 + h ^ 2 = l₂ ^ 2) :
    ∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      BijOn T EuclideanSpace.unitSquare (Φ '' EuclideanSpace.stdTrapezium b₁ b₂ x₀ h) ∧
      T '' frontier EuclideanSpace.unitSquare =
        frontier (Φ '' EuclideanSpace.stdTrapezium b₁ b₂ x₀ h) ∧
      (∀ x ∈ EuclideanSpace.unitSquare, ∀ y ∈ EuclideanSpace.unitSquare,
        ‖T x - T y‖ ≤ (b₂ + l₂) * ‖x - y‖) ∧
      (∀ x ∈ EuclideanSpace.unitSquare, ∀ y ∈ EuclideanSpace.unitSquare,
        ‖x - y‖ ≤ (Real.sqrt (b₂ ^ 2 + 3 * l₂ ^ 2 / 2) / (b₁ * h)) * ‖T x - T y‖) ∧
      SymmBiLipschitzOnWith
        (max (b₂ + l₂) (Real.sqrt (b₂ ^ 2 + 3 * l₂ ^ 2 / 2) / (b₁ * h)))
        T EuclideanSpace.unitSquare := by
  obtain ⟨T, hBij, hfr, hup, hlow, hBi⟩ :=
    EuclideanSpace.exists_symmBiLipschitzOnWith_unitSquare_trapezium Φ hh hb₁ hb hl₁
      (hl₁.trans_le hl₁₂) hl₁₂ hleg₁ hleg₂
  rw [show (3 / 2 : ℝ) * l₂ ^ 2 = 3 * l₂ ^ 2 / 2 by ring] at hlow hBi
  exact ⟨T, hBij, hfr, hup, hlow, hBi⟩

/-! ### Perpendicular-Bisector Angle Minimization -/

/-- Unoriented angle `γ(w, p, a)` at `p` in triangle `apw`, defined as
`InnerProductGeometry.angle (w - p) (a - p)`. -/
noncomputable def triangleAngle (w p a : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  InnerProductGeometry.angle (w - p) (a - p)

/-- Definitional unfolding of `triangleAngle`. -/
theorem triangleAngle_def (w p a : EuclideanSpace ℝ (Fin 2)) :
    triangleAngle w p a = InnerProductGeometry.angle (w - p) (a - p) := by rfl

private lemma exists_ray_mem_frontier {K : Set R2} (hK : IsCompact K) {b e : R2}
    (hb_int : b ∈ interior K) (he : ‖e‖ = 1) : ∃ t : ℝ, 0 < t ∧ b + t • e ∈ frontier K := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ b + t • e ∈ K}
  have hS_cl : IsClosed S := isClosed_Ici.inter (hK.isClosed.preimage (by fun_prop))
  have hstep : ∀ c ≥ 0, b + c • e ∈ interior K → ∃ δ > 0, c + δ ∈ S := fun c hc hci ↦ by
    obtain ⟨δ, hδ, hb'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hci)
    refine ⟨δ / 2, half_pos hδ, by linarith, hb' <| by
      rw [mem_ball, dist_eq_norm, show b + (c + δ / 2) • e - (b + c • e) = (δ / 2) • e by module,
        norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]; linarith⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hS_bdd : BddAbove S := ⟨R + ‖b‖, fun t ht ↦ by
    have h1 : ‖t • e‖ ≤ ‖b + t • e‖ + ‖b‖ := by simpa using norm_sub_le (b + t • e) b
    rw [norm_smul, Real.norm_of_nonneg ht.1, he, mul_one] at h1; linarith [hR _ ht.2]⟩
  have ht₀ : sSup S ∈ S := hS_cl.csSup_mem ⟨0, le_rfl, by simpa using interior_subset hb_int⟩ hS_bdd
  obtain ⟨ε, hε, hεS⟩ := hstep 0 le_rfl (by simpa using hb_int)
  refine ⟨sSup S, hε.trans_le (by simpa using le_csSup hS_bdd hεS),
    subset_closure ht₀.2, fun hi ↦ ?_⟩
  obtain ⟨δ, hδ, hδS⟩ := hstep (sSup S) ht₀.1 hi; linarith [le_csSup hS_bdd hδS]

private lemma ortho_decomp_fin2 {u : R2} (hu : ‖u‖ = 1) (z : R2) :
    let v : R2 := !₂[-u 1, u 0]
    ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ z = ⟪z, u⟫ • u + ⟪z, v⟫ • v := by
  intro v; have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_fin2_sq, hu, one_pow]
  refine ⟨sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp (by rw [norm_fin2_sq]; simp [v]; linarith),
    by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v]; ring,
    by ext i; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.inner_apply,
         PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
       fin_cases i <;> simp [v] <;> [linear_combination -z 0 * hu_sq;
         linear_combination -z 1 * hu_sq]⟩

private lemma norm_ortho_combo_sq {u v : R2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (x y : ℝ) : ‖x • u + y • v‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv, mul_one,
    mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, huv]; ring

/-- For any compact convex set `K ⊆ ℝ²` and distinct points `w, p ∈ ℝ²` with
`openSegment ℝ w p ⊆ interior K` (hence `w, p ∈ K`), `triangleAngle w p ·` restricted to
`{a | a ∉ interior K ∧ a ≠ p ∧ ‖a - p‖ ≤ ‖a - w‖}` attains its minimum at an intersection point of
`frontier K` with the perpendicular bisector `{z | ‖z - p‖ = ‖z - w‖}` of `[w, p]`. -/
theorem exists_bisector_frontier_min_triangleAngle
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {w p : EuclideanSpace ℝ (Fin 2)} (hwp : w ≠ p)
    (hseg : openSegment ℝ w p ⊆ interior K) :
    ∃ a₀ ∈ frontier K ∩ {z : EuclideanSpace ℝ (Fin 2) | ‖z - p‖ = ‖z - w‖},
      a₀ ∈ {a : EuclideanSpace ℝ (Fin 2) | a ∉ interior K ∧ a ≠ p ∧ ‖a - p‖ ≤ ‖a - w‖} ∧
      ∀ a ∈ {a : EuclideanSpace ℝ (Fin 2) | a ∉ interior K ∧ a ≠ p ∧ ‖a - p‖ ≤ ‖a - w‖},
        triangleAngle w p a₀ ≤ triangleAngle w p a := by
  have hp : p ∈ K := hK_comp.isClosed.closure_eq ▸
    closure_mono (hseg.trans interior_subset)
      (segment_subset_closure_openSegment (right_mem_segment ℝ w p))
  set d : ℝ := ‖w - p‖; have hd_pos : 0 < d := norm_sub_pos_iff.mpr hwp
  set b : R2 := (1 / 2 : ℝ) • (w + p); have hb_eq : (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • p = b := by
    simp only [b, smul_add]
  have hb_int : b ∈ interior K :=
    hseg ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, hb_eq⟩
  set u : R2 := d⁻¹ • (w - p)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  have hwp_eq : w - p = d • u := by simp [u, smul_smul, mul_inv_cancel₀ hd_pos.ne']
  have hdu : ‖d • u‖ = d := by rw [norm_smul, Real.norm_of_nonneg hd_pos.le, hu_norm, mul_one]
  set v : R2 := !₂[-u 1, u 0]; obtain ⟨hv_norm, huv_orth, -⟩ := ortho_decomp_fin2 hu_norm 0
  obtain ⟨t₁, ht₁_pos, ha₁_fr⟩ := exists_ray_mem_frontier hK_comp hb_int hv_norm
  obtain ⟨t₂, ht₂_pos, ha₂_fr⟩ :=
    exists_ray_mem_frontier hK_comp hb_int (by rw [norm_neg, hv_norm])
  have hbp_half : b - p = (d / 2) • u := by
    rw [show b - p = (1 / 2 : ℝ) • (w - p) by simp only [b]; module, hwp_eq, smul_smul]; ring_nf
  have hbw_half : b - w = (-(d / 2)) • u := by
    rw [show b - w = (-(1 / 2 : ℝ)) • (w - p) by simp only [b]; module, hwp_eq, smul_smul]; ring_nf
  set t₀ : ℝ := min t₁ t₂; have ht₀_pos : 0 < t₀ := lt_min ht₁_pos ht₂_pos
  set s₀ : ℝ := if t₁ ≤ t₂ then t₁ else -t₂
  have hs₀_sq : s₀ ^ 2 = t₀ ^ 2 := by
    by_cases h : t₁ ≤ t₂ <;> simp [s₀, t₀, h, min_eq_right (le_of_not_ge _)]
  set a₀ : R2 := b + s₀ • v
  have ha₀_fr : a₀ ∈ frontier K := by
    by_cases h : t₁ ≤ t₂
    · simpa [a₀, s₀, h] using ha₁_fr
    · simpa [a₀, s₀, h, smul_neg, neg_smul] using ha₂_fr
  have hbp₀ : a₀ - p = (d / 2) • u + s₀ • v := by rw [add_sub_right_comm, hbp_half]
  have ha₀_sq : ‖a₀ - p‖ ^ 2 = (d / 2) ^ 2 + t₀ ^ 2 := by
    rw [hbp₀, norm_ortho_combo_sq hu_norm hv_norm huv_orth, hs₀_sq]
  have ha₀_bis : ‖a₀ - p‖ = ‖a₀ - w‖ := sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp <| by
    rw [ha₀_sq, show a₀ - w = (-(d / 2)) • u + s₀ • v by rw [add_sub_right_comm, hbw_half],
      norm_ortho_combo_sq hu_norm hv_norm huv_orth, hs₀_sq]; ring
  have hcos : ∀ z, Real.cos (triangleAngle w p z) = ⟪z - p, u⟫ / ‖z - p‖ := fun z ↦ by
    rw [triangleAngle, InnerProductGeometry.cos_angle, hwp_eq, hdu, real_inner_smul_left,
      real_inner_comm (z - p) u, mul_div_mul_left _ _ hd_pos.ne']
  have ha₀_ne : a₀ ≠ p := fun heq ↦ by rw [heq, sub_self, norm_zero] at ha₀_sq; nlinarith
  refine ⟨a₀, ⟨ha₀_fr, ha₀_bis⟩, ⟨ha₀_fr.2, ha₀_ne, ha₀_bis.le⟩, fun a ⟨ha_ni, ha_ne, ha_le⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hcos_lt : Real.cos (triangleAngle w p a₀) < Real.cos (triangleAngle w p a) :=
    Real.strictAntiOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hlt
  obtain ⟨-, -, hap_decomp⟩ := ortho_decomp_fin2 hu_norm (a - p)
  set x : ℝ := ⟪a - p, u⟫; set y : ℝ := ⟪a - p, v⟫
  have hap_sq : ‖a - p‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hap_decomp, norm_ortho_combo_sq hu_norm hv_norm huv_orth]
  have haw_sq : ‖a - w‖ ^ 2 = ‖a - p‖ ^ 2 - 2 * d * x + d ^ 2 := by
    rw [show a - w = (a - p) - d • u by rw [← hwp_eq]; abel, norm_sub_sq_real,
      real_inner_smul_right, hdu]; ring
  have hx_le : x ≤ d / 2 := by nlinarith [pow_le_pow_left₀ (norm_nonneg _) ha_le 2]
  have hap_pos : 0 < ‖a - p‖ := norm_sub_pos_iff.mpr ha_ne
  have ha₀_u : ⟪a₀ - p, u⟫ = d / 2 := by
    rw [hbp₀, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm,
      real_inner_smul_left, real_inner_comm u v, huv_orth]; ring
  rw [hcos a₀, hcos a, ha₀_u] at hcos_lt
  have ha₀_pos : 0 < ‖a₀ - p‖ := norm_sub_pos_iff.mpr ha₀_ne
  have hx_pos : 0 < x :=
    (div_pos_iff_of_pos_right hap_pos).mp ((by positivity : 0 < (d / 2) / _).trans hcos_lt)
  have hdy_lt : (d / 2) ^ 2 * y ^ 2 < x ^ 2 * t₀ ^ 2 := by
    have hsq := pow_lt_pow_left₀ ((div_lt_div_iff₀ ha₀_pos hap_pos).mp hcos_lt)
      (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, mul_pow, hap_sq, ha₀_sq] at hsq; linarith
  set s : ℝ := d * y / (2 * x); set q : R2 := b + s • v
  have hs_abs_lt : |s| < t₀ := lt_of_not_ge fun hge ↦
    (show |s| ^ 2 < t₀ ^ 2 by
      rw [sq_abs, show s = (d / 2) * y / x by simp only [s]; ring, div_pow,
        div_lt_iff₀ (sq_pos_of_pos hx_pos), mul_pow, mul_comm (t₀ ^ 2)]; exact hdy_lt).not_ge
      (pow_le_pow_left₀ ht₀_pos.le hge 2)
  have hray : ∀ {e : R2} {r t : ℝ}, 0 ≤ r → r < t → b + t • e ∈ K → b + r • e ∈ interior K := by
    intro e r t hr0 hrt hte; have ht_pos : 0 < t := hr0.trans_lt hrt
    have hcomb : (1 - r / t) • b + (r / t) • (b + t • e) = b + r • e := by
      rw [show (1 - r / t) • b + (r / t) • (b + t • e) =
        ((1 - r / t) + r / t) • b + (r / t * t) • e by module,
        sub_add_cancel, one_smul, div_mul_cancel₀ r ht_pos.ne']
    exact hcomb ▸ Convex.combo_interior_self_mem_interior hK_conv hb_int hte
      (sub_pos.mpr ((div_lt_one ht_pos).mpr hrt)) (div_nonneg hr0 ht_pos.le) (sub_add_cancel 1 _)
  have hq_int : q ∈ interior K := by
    rcases le_or_gt 0 s with hs0 | hs0
    · exact hray hs0 ((abs_of_nonneg hs0 ▸ hs_abs_lt).trans_le (min_le_left _ _))
        (hK_comp.isClosed.closure_eq ▸ ha₁_fr.1)
    · simpa [q, smul_neg, neg_smul] using hray (e := -v) (by linarith : 0 ≤ -s)
        ((abs_of_neg hs0 ▸ hs_abs_lt).trans_le (min_le_right _ _))
        (hK_comp.isClosed.closure_eq ▸ ha₂_fr.1)
  have ha_comb : (2 * x / d) • q + (1 - 2 * x / d) • p = a := by
    have hqp : q - p = (d / 2) • u + s • v := by simp only [q]; rw [add_sub_right_comm, hbp_half]
    have h1 : (2 * x / d) • (q - p) = a - p := by
      rw [hqp, smul_add, smul_smul (2 * x / d) (d / 2) u, smul_smul (2 * x / d) s v,
        show 2 * x / d * (d / 2) = x by field_simp [hd_pos.ne'],
        show 2 * x / d * s = y by simp only [s]; field_simp [hd_pos.ne', hx_pos.ne']]
      exact hap_decomp.symm
    calc (2 * x / d) • q + (1 - 2 * x / d) • p = (2 * x / d) • (q - p) + p := by module
      _ = a := by rw [h1, sub_add_cancel]
  exact ha_ni (ha_comb ▸ Convex.combo_interior_self_mem_interior hK_conv hq_int hp (by positivity)
    (sub_nonneg.mpr ((div_le_one hd_pos).mpr (by linarith))) (add_sub_cancel _ 1))

private lemma norm_sub_combo_sq_add (q u v : R2) (t : ℝ) :
    ‖q - ((1 - t) • u + t • v)‖ ^ 2 + t * (1 - t) * ‖v - u‖ ^ 2 =
      (1 - t) * ‖q - u‖ ^ 2 + t * ‖q - v‖ ^ 2 := by
  rw [show q - ((1 - t) • u + t • v) = (q - u) - t • (v - u) by module,
    show q - v = (q - u) - (v - u) by abel, norm_sub_sq_real (q - u) (t • (v - u)),
    norm_sub_sq_real (q - u) (v - u), real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]; ring

/-- For an open planar disk `B = ball c r`, distinct points `w, p ∈ closure B`, the open disk
`B_{wp} = ball ((1 / 2) • (w + p)) (‖w - p‖ / 2)` with diameter `(w, p)`, and
`a ∉ (B ∩ B_{wp}) ∪ {p}` satisfying `‖a - p‖ ≤ ‖a - w‖` and `triangleAngle w p a ≤ π / 2`, one has
`√2 / 4 * (‖w - p‖ / Metric.diam B) ≤ sin (triangleAngle w p a)`. -/
theorem sin_triangleAngle_ge_of_notMem_ball_inter
    {c w p a : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hw : w ∈ closure (ball c r)) (hp : p ∈ closure (ball c r)) (hwp : w ≠ p)
    (ha_not : a ∉ (ball c r ∩ ball ((1 / 2 : ℝ) • (w + p)) (‖w - p‖ / 2)) ∪ {p})
    (ha_le : ‖a - p‖ ≤ ‖a - w‖) (ha_ang : triangleAngle w p a ≤ Real.pi / 2) :
    Real.sqrt 2 / 4 * (‖w - p‖ / Metric.diam (ball c r)) ≤ Real.sin (triangleAngle w p a) := by
  have hr_pos : 0 < r := by
    by_contra hr; push Not at hr; rw [Metric.ball_eq_empty.mpr hr, closure_empty] at hw; exact hw
  set d : ℝ := ‖w - p‖; have hd_pos : 0 < d := norm_sub_pos_iff.mpr hwp
  set δ : ℝ := d / 2 with hδ; have hδ_pos : 0 < δ := half_pos hd_pos
  set b : R2 := (1 / 2 : ℝ) • (w + p); rw [closure_ball c hr_pos.ne'] at hw hp
  set K : Set R2 := closedBall c r ∩ closedBall b δ
  have hint_K : interior K = ball c r ∩ ball b δ := by
    rw [interior_inter, interior_closedBall c hr_pos.ne', interior_closedBall b hδ_pos.ne']
  have hcw : ‖c - w‖ ≤ r := mem_closedBall'.mp hw; have hcp : ‖c - p‖ ≤ r := mem_closedBall'.mp hp
  have hseg : openSegment ℝ w p ⊆ interior K := by
    rw [hint_K]; rintro z ⟨s, t, hs, ht, hst, rfl⟩; obtain rfl : s = 1 - t := by linarith
    refine ⟨mem_ball.mpr <| ?_, mem_ball.mpr <| ?_⟩
    · rw [dist_comm, dist_eq_norm]; have hid := norm_sub_combo_sq_add c w p t
      have : 0 < t * (1 - t) * ‖p - w‖ ^ 2 :=
        mul_pos (mul_pos ht hs) (by rw [norm_sub_rev]; exact sq_pos_of_pos hd_pos)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hcw 2, pow_le_pow_left₀ (norm_nonneg _) hcp 2,
        norm_nonneg (c - ((1 - t) • w + t • p))]
    · rw [dist_eq_norm, show (1 - t) • w + t • p - b = (1 / 2 - t) • (w - p) by
        simp only [b]; module, norm_smul, Real.norm_eq_abs]
      have : |1 / 2 - t| * d < (1 / 2) * d :=
        mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) hd_pos
      linarith
  obtain ⟨a₀, ⟨ha₀_fr, ha₀_bis⟩, -, ha₀_min⟩ := exists_bisector_frontier_min_triangleAngle
    ((isCompact_closedBall c r).inter_right isClosed_closedBall)
    ((convex_closedBall c r).inter (convex_closedBall b δ)) hwp hseg
  have ha₀_lb : -(Real.pi / 2) ≤ triangleAngle w p a₀ := by
    rw [triangleAngle]; linarith [Real.pi_pos, InnerProductGeometry.angle_nonneg (w - p) (a₀ - p)]
  refine le_trans ?_ (Real.sin_le_sin_of_le_of_le_pi_div_two ha₀_lb ha_ang
    (ha₀_min a (by rw [hint_K]; exact ⟨fun h ↦ ha_not (Or.inl h), fun h ↦ ha_not (Or.inr h),
      ha_le⟩)))
  set s : ℝ := ‖a₀ - b‖
  have hap_vec : a₀ - p = (a₀ - b) + (1 / 2 : ℝ) • (w - p) := by simp only [b]; module
  have horth : ⟪a₀ - b, w - p⟫ = 0 := by
    have hsq : ‖a₀ - p‖ ^ 2 = ‖a₀ - w‖ ^ 2 := congrArg (· ^ 2) ha₀_bis
    rw [hap_vec, show a₀ - w = (a₀ - b) - (1 / 2 : ℝ) • (w - p) by simp only [b]; module,
      norm_add_sq_real (a₀ - b) ((1 / 2 : ℝ) • (w - p)),
      norm_sub_sq_real (a₀ - b) ((1 / 2 : ℝ) • (w - p)), real_inner_smul_right] at hsq
    linarith
  have hap_sq : ‖a₀ - p‖ ^ 2 = s ^ 2 + δ ^ 2 := by
    rw [hap_vec, norm_add_sq_real, real_inner_smul_right, horth, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    change s ^ 2 + 2 * (1 / 2 * 0) + (1 / 2 * d) ^ 2 = s ^ 2 + δ ^ 2; nlinarith
  have hsin_sq : (Real.sin (triangleAngle w p a₀)) ^ 2 = s ^ 2 / (s ^ 2 + δ ^ 2) := by
    have hinn : ⟪w - p, a₀ - p⟫ = d * δ := by
      rw [hap_vec, inner_add_right, real_inner_comm (a₀ - b) (w - p), horth, real_inner_smul_right,
        real_inner_self_eq_norm_sq]; change 0 + 1 / 2 * d ^ 2 = d * δ; nlinarith
    have hcos_sq : (Real.cos (triangleAngle w p a₀)) ^ 2 = δ ^ 2 / (s ^ 2 + δ ^ 2) := by
      rw [triangleAngle, InnerProductGeometry.cos_angle, hinn,
        show d * δ / (‖w - p‖ * ‖a₀ - p‖) = δ / ‖a₀ - p‖ from mul_div_mul_left δ _ hd_pos.ne',
        div_pow, hap_sq]
    have hsc := Real.sin_sq_add_cos_sq (triangleAngle w p a₀)
    rw [hcos_sq] at hsc; field_simp [show s ^ 2 + δ ^ 2 ≠ 0 by positivity] at hsc ⊢; linarith
  have hδ_le_r : δ ≤ r := by
    have h := norm_sub_le_norm_sub_add_norm_sub w c p; rw [norm_sub_rev w c] at h
    change d ≤ _ at h; linarith
  have hpoly : δ ^ 2 * (s ^ 2 + δ ^ 2) ≤ 8 * r ^ 2 * s ^ 2 := by
    by_cases hs_ge : δ ≤ s
    · nlinarith [pow_le_pow_left₀ hδ_pos.le hs_ge 2, pow_le_pow_left₀ hδ_pos.le hδ_le_r 2]
    · push Not at hs_ge
      have hr_le : r ≤ ‖a₀ - c‖ := le_of_not_gt fun hB ↦ (hint_K ▸ ha₀_fr.2)
        ⟨mem_ball.mpr (by rwa [dist_eq_norm]),
          mem_ball.mpr (by simpa [dist_eq_norm, s] using hs_ge)⟩
      have hbc_sq : ‖c - b‖ ^ 2 + δ ^ 2 ≤ r ^ 2 := by
        have hid := norm_sub_combo_sq_add c w p (1 / 2)
        rw [show (1 - (1 / 2 : ℝ)) • w + (1 / 2 : ℝ) • p = b by simp only [b]; module,
          norm_sub_rev p w] at hid
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hcw 2, pow_le_pow_left₀ (norm_nonneg _) hcp 2,
          show ‖w - p‖ = d from rfl]
      have htri : r - s ≤ ‖c - b‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub a₀ b c; rw [norm_sub_rev b c] at h; linarith
      have := pow_le_pow_left₀ (by positivity)
        (by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ r - s) htri 2] :
          s ^ 2 + δ ^ 2 ≤ 2 * r * s) 2
      nlinarith [sq_nonneg s, sq_nonneg (r * s)]
  rw [Metric.diam_ball_eq c hr_pos.le]
  refine le_of_sq_le_sq ?_ (InnerProductGeometry.sin_angle_nonneg _ _)
  rw [hsin_sq, mul_pow, div_pow, Real.sq_sqrt zero_le_two,
    show d / (2 * r) = δ / r by dsimp only [δ]; field_simp [hr_pos.ne'], div_pow,
    show (2 : ℝ) / 4 ^ 2 * (δ ^ 2 / r ^ 2) = δ ^ 2 / (8 * r ^ 2) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-! ### Bridge and Ladder Extensions Across the Unit Strip -/

private lemma norm_add_norm_mul_sin_angle_le (u v : R2) :
    (‖u‖ + ‖v‖) * Real.sin (InnerProductGeometry.angle u v) ≤ 2 * ‖u - v‖ := by
  set θ : ℝ := InnerProductGeometry.angle u v
  have hsin_sq : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsub_sq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (Real.cos θ * (‖u‖ * ‖v‖)) := by
    rw [norm_sub_sq_real, InnerProductGeometry.cos_angle_mul_norm_mul_norm]; ring
  have hid : (2 * ‖u - v‖) ^ 2 - ((‖u‖ + ‖v‖) * Real.sin θ) ^ 2 =
      (3 + (Real.cos θ) ^ 2) * (‖u‖ - ‖v‖) ^ 2 + 4 * ‖u‖ * ‖v‖ * (1 - Real.cos θ) ^ 2 := by
    rw [mul_pow, mul_pow, hsin_sq, hsub_sq]; ring
  exact le_of_sq_le_sq (by linarith [show 0 ≤ (3 + (Real.cos θ) ^ 2) * (‖u‖ - ‖v‖) ^ 2 +
    4 * ‖u‖ * ‖v‖ * (1 - Real.cos θ) ^ 2 by positivity]) (by positivity)

/-- Linear-bridge extension `F_k` of `f` from `{z | z 1 = 0 ∨ z 1 = 1}` to
`{z | z 1 = 0 ∨ z 1 = 1} ∪ segment ℝ x y`, agreeing with `f` on the horizontal boundary lines and
interpolating affinely `(1 - z 1) • f x + z 1 • f y` otherwise. -/
noncomputable def stripBridgeMap
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x y z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if z 1 = 0 ∨ z 1 = 1 then f z else (1 - z 1) • f x + z 1 • f y

/-- Definitional unfolding of `stripBridgeMap`. -/
theorem stripBridgeMap_def (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x y z : EuclideanSpace ℝ (Fin 2)) :
    stripBridgeMap f x y z =
      if z 1 = 0 ∨ z 1 = 1 then f z else (1 - z 1) • f x + z 1 • f y := by rfl

@[simp]
theorem stripBridgeMap_of_boundary {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x y z : EuclideanSpace ℝ (Fin 2)} (hz : z 1 = 0 ∨ z 1 = 1) :
    stripBridgeMap f x y z = f z := by simp [stripBridgeMap, hz]

private lemma antilip_union_of_transition {A₁ A₂ : Set R2} {g : R2 → R2} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 1 ≤ C)
    (h₁ : ∀ x ∈ A₁, ∀ y ∈ A₁, ‖x - y‖ ≤ L * ‖g x - g y‖)
    (h₂ : ∀ x ∈ A₂, ∀ y ∈ A₂, ‖x - y‖ ≤ L * ‖g x - g y‖)
    (htr : ∀ x ∈ A₁, ∀ y ∈ A₂, ∃ z ∈ A₁ ∩ A₂, ‖g x - g z‖ + ‖g y - g z‖ ≤ C * ‖g x - g y‖) :
    ∀ x ∈ A₁ ∪ A₂, ∀ y ∈ A₁ ∪ A₂, ‖x - y‖ ≤ (C * L) * ‖g x - g y‖ := by
  have hcross : ∀ x ∈ A₁, ∀ y ∈ A₂, ‖x - y‖ ≤ (C * L) * ‖g x - g y‖ := fun x hx y hy ↦ by
    obtain ⟨z, ⟨hz₁, hz₂⟩, hgz⟩ := htr x hx y hy
    have h1 := norm_sub_le_norm_sub_add_norm_sub x z y
    have h2 := add_le_add (h₁ x hx z hz₁) (h₂ z hz₂ y hy)
    rw [norm_sub_rev (g z) (g y)] at h2
    nlinarith [mul_le_mul_of_nonneg_left hgz hL]
  have hCL : L ≤ C * L := le_mul_of_one_le_left hL hC
  rintro x (hx₁ | hx₂) y (hy₁ | hy₂)
  · exact (h₁ x hx₁ y hy₁).trans (mul_le_mul_of_nonneg_right hCL (norm_nonneg _))
  · exact hcross x hx₁ y hy₂
  · rw [norm_sub_rev x y, norm_sub_rev (g x) (g y)]; exact hcross y hy₁ x hx₂
  · exact (h₂ x hx₂ y hy₂).trans (mul_le_mul_of_nonneg_right hCL (norm_nonneg _))

/-- Every point `z` on a segment `segment ℝ x y` between `x` on `ℝ × {0}` and `y` on `ℝ × {1}` has
vertical coordinate `z 1 ∈ [0, 1]`, equals `(1 - z 1) • x + z 1 • y`, and is mapped by
`stripBridgeMap f x y` to `(1 - z 1) • f x + z 1 • f y`. -/
theorem mem_segment_unit_strip {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (hy : y 1 = 1) (hz : z ∈ segment ℝ x y) :
    z 1 ∈ Icc 0 1 ∧ z = (1 - z 1) • x + z 1 • y ∧
      stripBridgeMap f x y z = (1 - z 1) • f x + z 1 • f y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hz1 : (a • x + b • y) 1 = b := by simp [hx, hy]
  obtain rfl : a = 1 - b := by linarith
  refine ⟨by rw [hz1]; exact ⟨hb, by linarith⟩, by rw [hz1], ?_⟩
  by_cases hbd : ((1 - b) • x + b • y) 1 = 0 ∨ ((1 - b) • x + b • y) 1 = 1
  · rw [stripBridgeMap_of_boundary hbd]; rw [hz1] at hbd ⊢; rcases hbd with rfl | rfl <;> simp
  · simp only [stripBridgeMap, hbd, ↓reduceIte]

private lemma bridge_dom_trans {p q u v : R2} {c : ℝ}
    (hu : u 1 = p 1) (hq : (q 1 - p 1) ^ 2 = 1) (hc : 0 ≤ c) (hv : v - p = c • (q - p)) :
    ‖u - p‖ + ‖v - p‖ ≤ 2 * ‖q - p‖ * ‖u - v‖ := by
  have hsq : ∀ {s Δ r : ℝ}, 0 ≤ s → 0 ≤ r → Δ ^ 2 + 1 = r ^ 2 →
      (s + c * r) ^ 2 ≤ 4 * r ^ 2 * ((s - c * Δ) ^ 2 + c ^ 2) := fun {s Δ r} hs hr0 hr ↦ by
    have hid : 4 * r ^ 2 * ((s - c * Δ) ^ 2 + c ^ 2) - (s + c * r) ^ 2 =
        (4 * r ^ 2 - 1) * (s - c * r) ^ 2 + 4 * (r - Δ) ^ 2 * s * (c * r) +
          4 * s * (c * r) * (r ^ 2 - Δ ^ 2 - 1) + 4 * r ^ 2 * c ^ 2 * (Δ ^ 2 + 1 - r ^ 2) := by
      ring
    have h1 : 0 ≤ (4 * r ^ 2 - 1) * (s - c * r) ^ 2 :=
      mul_nonneg (by nlinarith [sq_nonneg Δ]) (sq_nonneg _)
    have h2 : 0 ≤ 4 * (r - Δ) ^ 2 * s * (c * r) := by positivity
    have h3 : 4 * s * (c * r) * (r ^ 2 - Δ ^ 2 - 1) = 0 := by
      rw [show r ^ 2 - Δ ^ 2 - 1 = 0 by linarith, mul_zero]
    have h4 : 4 * r ^ 2 * c ^ 2 * (Δ ^ 2 + 1 - r ^ 2) = 0 := by
      rw [show Δ ^ 2 + 1 - r ^ 2 = 0 by linarith, mul_zero]
    linarith
  set s : ℝ := u 0 - p 0; set Δ : ℝ := q 0 - p 0; set r : ℝ := ‖q - p‖
  have hr_sq : Δ ^ 2 + 1 = r ^ 2 := by have := norm_sub_fin2_sq q p; linarith
  have hup : ‖u - p‖ = |s| := sq_eq_sq₀ (norm_nonneg _) (abs_nonneg s) |>.mp <| by
    have h := norm_sub_fin2_sq u p; rw [hu, sub_self] at h; simpa [s, sq_abs] using h
  have huv_sq : ‖u - v‖ ^ 2 = (s - c * Δ) ^ 2 + c ^ 2 := by
    have hv0 := congrArg (· 0) hv; have hv1 := congrArg (· 1) hv
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hv0 hv1
    rw [norm_sub_fin2_sq, show u 0 - v 0 = s - c * Δ by dsimp only [s, Δ]; linarith,
      show (u 1 - v 1) ^ 2 = c ^ 2 by
        rw [show u 1 - v 1 = -c * (q 1 - p 1) by linarith, mul_pow, hq]; ring]
  rw [hup, show ‖v - p‖ = c * r by rw [hv, norm_smul, Real.norm_of_nonneg hc]]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, huv_sq, show (2 : ℝ) ^ 2 = 4 by norm_num]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact hsq hs (norm_nonneg _) hr_sq
  · rw [abs_of_neg hs, show (s - c * Δ) ^ 2 = (-s - c * (-Δ)) ^ 2 by ring]
    exact hsq (by linarith) (norm_nonneg _) (by simpa [neg_sq] using hr_sq)

private lemma bridge_img_trans {L : ℝ} (hL : 1 ≤ L) {f : R2 → R2}
    (hf : SymmBiLipschitzOnWith L f {z : R2 | z 1 = 0 ∨ z 1 = 1})
    {xb x y u : R2} (hx : x 1 = 0) (hy : y 1 = 1)
    (hfx : f x ∈ closedBall (f xb) L) (hfy : f y ∈ closedBall (f xb) L)
    (hmin : ∀ u' v' : R2, u' 1 = 0 → v' 1 = 1 →
      f u' ∈ closedBall (f xb) L → f v' ∈ closedBall (f xb) L → ‖f x - f y‖ ≤ ‖f u' - f v'‖)
    (hu : u 1 = 0 ∨ u 1 = 1) {b : R2} (hb : b ∈ segment ℝ (f x) (f y)) :
    ∃ p ∈ ({x, y} : Set R2), ‖f u - f p‖ + ‖b - f p‖ ≤ 12 * L ^ 2 * ‖f u - b‖ := by
  set a : R2 := f u
  obtain ⟨p, q, hp_xy, hap_le, hb_seg, hfp_b, hfq_b, hpq_nm, hpq_mid⟩ :
      ∃ p q, p ∈ ({x, y} : Set R2) ∧ ‖a - f p‖ ≤ ‖a - f q‖ ∧ b ∈ segment ℝ (f p) (f q) ∧
        f p ∈ closedBall (f xb) L ∧ f q ∈ closedBall (f xb) L ∧
        ‖f q - f p‖ = ‖f x - f y‖ ∧ (1 / 2 : ℝ) • (f q + f p) = (1 / 2 : ℝ) • (f x + f y) := by
    rcases le_total ‖a - f x‖ ‖a - f y‖ with h | h
    · exact ⟨x, y, Or.inl rfl, h, hb, hfx, hfy, norm_sub_rev _ _, by rw [add_comm]⟩
    · exact ⟨y, x, Or.inr rfl, h, segment_symm ℝ (f x) (f y) ▸ hb, hfy, hfx, rfl, rfl⟩
  refine ⟨p, hp_xy, ?_⟩
  have h12 : (1 : ℝ) ≤ 12 * L ^ 2 := by nlinarith
  have hfxy_ge : L⁻¹ ≤ ‖f x - f y‖ := by
    have hxy1 : 1 ≤ ‖x - y‖ := le_of_sq_le_sq
      (by have := norm_sub_fin2_sq x y; rw [hx, hy] at this; linarith [sq_nonneg (x 0 - y 0)])
      (norm_nonneg _)
    have h := hf.inv_mul_dist_le (Or.inl hx) (Or.inr hy); rw [dist_eq_norm, dist_eq_norm] at h
    exact (le_mul_of_one_le_right (by positivity) hxy1).trans h
  have hfqp_ne : f q ≠ f p := sub_ne_zero.mp <| norm_ne_zero_iff.mp <| ne_of_gt <| by
    rw [hpq_nm]; exact (by positivity : 0 < L⁻¹).trans_le hfxy_ge
  by_cases ha_eq : a = f p
  · rw [ha_eq, sub_self, norm_zero, zero_add, norm_sub_rev]
    exact le_mul_of_one_le_left (norm_nonneg _) h12
  · by_cases hb_eq : b = f p
    · rw [hb_eq, sub_self, norm_zero, add_zero]; exact le_mul_of_one_le_left (norm_nonneg _) h12
    · by_cases hang : Real.pi / 2 ≤ InnerProductGeometry.angle (a - f p) (b - f p)
      · have hinn := InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle.mpr hang
        have hsub : ‖a - b‖ ^ 2 = ‖a - f p‖ ^ 2 - 2 * ⟪a - f p, b - f p⟫ + ‖b - f p‖ ^ 2 := by
          simpa only [sub_sub_sub_cancel_right] using norm_sub_sq_real (a - f p) (b - f p)
        have h1 : ‖a - f p‖ ≤ ‖a - b‖ :=
          le_of_sq_le_sq (by nlinarith [sq_nonneg ‖b - f p‖]) (norm_nonneg _)
        have h2 : ‖b - f p‖ ≤ ‖a - b‖ :=
          le_of_sq_le_sq (by nlinarith [sq_nonneg ‖a - f p‖]) (norm_nonneg _)
        have h2_le : (2 : ℝ) ≤ 12 * L ^ 2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_right h2_le (norm_nonneg (a - b))]
      · push Not at hang; obtain ⟨s, t, hs, ht, hst, hbst⟩ := hb_seg
        have ht_pos : 0 < t := lt_of_le_of_ne ht fun ht0 ↦ hb_eq <| by
          subst ht0; simpa [show s = 1 by linarith] using hbst.symm
        have hang_eq : InnerProductGeometry.angle (a - f p) (b - f p) =
            triangleAngle (f q) (f p) a := by
          rw [show b - f p = t • (f q - f p) by
              rw [show b - f p = (s • f p + t • f q) - (s + t) • f p by rw [hbst, hst, one_smul]]
              module, InnerProductGeometry.angle_smul_right_of_pos _ _ ht_pos,
            InnerProductGeometry.angle_comm, triangleAngle]
        have hL_pos : 0 < L := by positivity
        have ha_not : a ∉ (ball (f xb) L ∩
            ball ((1 / 2 : ℝ) • (f q + f p)) (‖f q - f p‖ / 2)) ∪ {f p} := by
          rintro (⟨hB, hBwp⟩ | ha_fp)
          · rw [hpq_mid, hpq_nm, mem_ball, dist_eq_norm] at hBwp
            have hn : ‖(1 / 2 : ℝ) • (f x - f y)‖ = ‖f x - f y‖ / 2 := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
            rcases hu with hu0 | hu1
            · have htri := norm_add_le (a - (1 / 2 : ℝ) • (f x + f y)) ((1 / 2 : ℝ) • (f x - f y))
              rw [show (a - (1 / 2 : ℝ) • (f x + f y)) + (1 / 2 : ℝ) • (f x - f y) =
                a - f y by module, hn] at htri
              linarith [hmin u y hu0 hy (ball_subset_closedBall hB) hfy]
            · have htri := norm_sub_le (a - (1 / 2 : ℝ) • (f x + f y)) ((1 / 2 : ℝ) • (f x - f y))
              rw [show (a - (1 / 2 : ℝ) • (f x + f y)) - (1 / 2 : ℝ) • (f x - f y) =
                a - f x by module, hn, norm_sub_rev a (f x)] at htri
              linarith [hmin x u hx hu1 hfx (ball_subset_closedBall hB)]
          · exact ha_eq (mem_singleton_iff.mp ha_fp)
        have hsin_ge := sin_triangleAngle_ge_of_notMem_ball_inter
          (closure_ball (f xb) hL_pos.ne' |>.symm ▸ hfq_b)
          (closure_ball (f xb) hL_pos.ne' |>.symm ▸ hfp_b)
          hfqp_ne ha_not hap_le (hang_eq ▸ hang.le)
        rw [Metric.diam_ball_eq (f xb) hL_pos.le, hpq_nm, ← hang_eq] at hsin_ge
        have hsin_lb : Real.sqrt 2 / (8 * L ^ 2) ≤
            Real.sin (InnerProductGeometry.angle (a - f p) (b - f p)) :=
          le_trans (by
            rw [show Real.sqrt 2 / (8 * L ^ 2) = Real.sqrt 2 / 4 * (L⁻¹ / (2 * L)) by
              field_simp [hL_pos.ne']; ring]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfxy_ge (by positivity))
              (by positivity)) hsin_ge
        have hls := norm_add_norm_mul_sin_angle_le (a - f p) (b - f p)
        rw [sub_sub_sub_cancel_right] at hls
        have hmul := (mul_le_mul_of_nonneg_left hsin_lb (by positivity)).trans hls
        have h8sq2 : 8 * Real.sqrt 2 ≤ 12 :=
          le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num) (by positivity)
        have hstep : ‖a - f p‖ + ‖b - f p‖ ≤ 8 * Real.sqrt 2 * L ^ 2 * ‖a - b‖ := by
          have h := mul_le_mul_of_nonneg_right hmul (show 0 ≤ 8 * L ^ 2 / Real.sqrt 2 by positivity)
          rw [show (‖a - f p‖ + ‖b - f p‖) * (Real.sqrt 2 / (8 * L ^ 2)) *
              (8 * L ^ 2 / Real.sqrt 2) = ‖a - f p‖ + ‖b - f p‖ by field_simp [hL_pos.ne'],
            show 2 * ‖a - b‖ * (8 * L ^ 2 / Real.sqrt 2) = 8 * Real.sqrt 2 * L ^ 2 * ‖a - b‖ by
              field_simp; rw [Real.sq_sqrt zero_le_two]; ring] at h; exact h
        exact hstep.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h8sq2 (by positivity)) (norm_nonneg _))

/-- For `L ≥ 1`, a symmetrically `L`-bi-Lipschitz map `f` on `{z | z 1 = 0 ∨ z 1 = 1}`, a base
point `xb` on `ℝ × {0}`, and a distance-minimizing pair `(x, y)` with `x` on `ℝ × {0}`, `y` on
`ℝ × {1}`, and `f x, f y ∈ closedBall (f xb) L`, `stripBridgeMap f x y` has Lipschitz bound
`2 * L ^ 3` and inverse Lipschitz bound `12 * L ^ 3` on
`{z | z 1 = 0 ∨ z 1 = 1} ∪ segment ℝ x y`. -/
theorem stripBridgeMap_bilipschitz {L : ℝ} (hL : 1 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0 ∨ z 1 = 1})
    {xb x y : EuclideanSpace ℝ (Fin 2)} (hxb : xb 1 = 0) (hx : x 1 = 0) (hy : y 1 = 1)
    (hfx : f x ∈ closedBall (f xb) L) (hfy : f y ∈ closedBall (f xb) L)
    (hmin : ∀ u v : EuclideanSpace ℝ (Fin 2), u 1 = 0 → v 1 = 1 →
      f u ∈ closedBall (f xb) L → f v ∈ closedBall (f xb) L → ‖f x - f y‖ ≤ ‖f u - f v‖) :
    let D := {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0 ∨ z 1 = 1} ∪ segment ℝ x y
    (∀ u ∈ D, ∀ v ∈ D,
      ‖stripBridgeMap f x y u - stripBridgeMap f x y v‖ ≤ 2 * L ^ 3 * ‖u - v‖) ∧
    (∀ u ∈ D, ∀ v ∈ D,
      ‖u - v‖ ≤ 12 * L ^ 3 * ‖stripBridgeMap f x y u - stripBridgeMap f x y v‖) ∧
    SymmBiLipschitzOnWith (12 * L ^ 3) (stripBridgeMap f x y) D := by
  intro D; let B := {z : R2 | z 1 = 0 ∨ z 1 = 1}; set yb : R2 := xb + !₂[0, 1]
  have hyb1 : yb 1 = 1 := by simp [yb, hxb]
  have hfyb : f yb ∈ closedBall (f xb) L := mem_closedBall.mpr <| by
    have hn : ‖yb - xb‖ = 1 := sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp
      (by rw [show yb - xb = !₂[(0 : ℝ), 1] by simp [yb], norm_fin2_sq]; simp)
    simpa only [dist_eq_norm, hn, mul_one] using hf.dist_le_mul (Or.inr hyb1) (Or.inl hxb)
  have hfxy_le : ‖f x - f y‖ ≤ L :=
    (hmin xb yb hxb hyb1 (mem_closedBall_self (by positivity)) hfyb).trans
      (by rw [norm_sub_rev, ← dist_eq_norm]; exact mem_closedBall.mp hfyb)
  have hxy_le : ‖x - y‖ ≤ L ^ 2 := by
    have h := hf.dist_le_mul_dist_image (Or.inl hx) (Or.inr hy)
    rw [dist_eq_norm, dist_eq_norm] at h; nlinarith
  let F := stripBridgeMap f x y
  have hseg_bi : ∀ u ∈ segment ℝ x y, ∀ v ∈ segment ℝ x y,
      ‖F u - F v‖ ≤ L * ‖u - v‖ ∧ ‖u - v‖ ≤ L * ‖F u - F v‖ := fun u hu v hv ↦ by
    obtain ⟨-, hu_eq, hFu⟩ := mem_segment_unit_strip (f := f) hx hy hu
    obtain ⟨-, hv_eq, hFv⟩ := mem_segment_unit_strip (f := f) hx hy hv
    have huv : u - v = (u 1 - v 1) • (y - x) := (congrArg₂ (· - ·) hu_eq hv_eq).trans (by module)
    have hFuv : F u - F v = (u 1 - v 1) • (f y - f x) := by
      dsimp only [F]; rw [hFu, hFv]; module
    rw [huv, hFuv, norm_smul, norm_smul, Real.norm_eq_abs]
    have hup := hf.dist_le_mul (Or.inr hy) (Or.inl hx)
    have hlo := hf.dist_le_mul_dist_image (Or.inr hy) (Or.inl hx)
    rw [dist_eq_norm, dist_eq_norm] at hup hlo
    exact ⟨by nlinarith [abs_nonneg (u 1 - v 1)], by nlinarith [abs_nonneg (u 1 - v 1)]⟩
  have hup_all : ∀ u ∈ D, ∀ v ∈ D, ‖F u - F v‖ ≤ 2 * L ^ 3 * ‖u - v‖ := by
    have h := Metric.dist_le_mul_union_of_transition (A₁ := B) (A₂ := segment ℝ x y)
      (f := F) (f₁ := f) (f₂ := F) (L := L) (C := 2 * L ^ 2) (by positivity) (by nlinarith)
      (fun z hz ↦ stripBridgeMap_of_boundary hz) (eqOn_refl _ _)
      (fun u hu v hv ↦ hf.dist_le_mul hu hv)
      (fun u hu v hv ↦ by simpa only [dist_eq_norm] using (hseg_bi u hu v hv).1) ?_
    · intro u hu v hv
      simpa only [dist_eq_norm, show 2 * L ^ 2 * L = 2 * L ^ 3 by ring] using h u hu v hv
    · rintro u ⟨hu0 | hu1, -⟩ v ⟨hv_seg, -⟩ <;>
        obtain ⟨hv_Icc, hv_eq, -⟩ := mem_segment_unit_strip (f := f) hx hy hv_seg
      · have htr := bridge_dom_trans (p := x) (q := y) (u := u) (v := v) (c := v 1)
          (by rw [hu0, hx]) (by rw [hy, hx]; norm_num) hv_Icc.1
          ((congrArg (· - x) hv_eq).trans (by module))
        rw [norm_sub_rev y x] at htr
        refine ⟨x, ⟨Or.inl hx, left_mem_segment ℝ x y⟩, ?_⟩
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev x v]
        exact htr.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      · have htr := bridge_dom_trans (p := y) (q := x) (u := u) (v := v) (c := 1 - v 1)
          (by rw [hu1, hy]) (by rw [hx, hy]; norm_num) (sub_nonneg.mpr hv_Icc.2)
          ((congrArg (· - y) hv_eq).trans (by module))
        refine ⟨y, ⟨Or.inr hy, right_mem_segment ℝ x y⟩, ?_⟩
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev y v]
        exact htr.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hlo_all : ∀ u ∈ D, ∀ v ∈ D, ‖u - v‖ ≤ 12 * L ^ 3 * ‖F u - F v‖ := by
    have h := antilip_union_of_transition (A₁ := B) (A₂ := segment ℝ x y) (g := F)
      (L := L) (C := 12 * L ^ 2) (by positivity) (by nlinarith)
      (fun u hu v hv ↦ by
        dsimp only [F]; rw [stripBridgeMap_of_boundary hu, stripBridgeMap_of_boundary hv]
        simpa only [dist_eq_norm] using hf.dist_le_mul_dist_image hu hv)
      (fun u hu v hv ↦ (hseg_bi u hu v hv).2) fun u hu v hv ↦ by
        obtain ⟨hv_Icc, -, hFv_eq⟩ := mem_segment_unit_strip (f := f) hx hy hv
        obtain ⟨p, hp_xy, hitr⟩ := bridge_img_trans hL hf hx hy hfx hfy hmin hu
          ⟨1 - v 1, v 1, sub_nonneg.mpr hv_Icc.2, hv_Icc.1, sub_add_cancel 1 _, hFv_eq.symm⟩
        have hp_bd : p ∈ B := by rcases hp_xy with rfl | rfl; exacts [Or.inl hx, Or.inr hy]
        have hp_seg : p ∈ segment ℝ x y := by
          rcases hp_xy with rfl | rfl
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
        refine ⟨p, ⟨hp_bd, hp_seg⟩, ?_⟩
        simpa only [F, stripBridgeMap_of_boundary hu, stripBridgeMap_of_boundary hp_bd] using hitr
    simpa only [show 12 * L ^ 2 * L = 12 * L ^ 3 by ring] using h
  refine ⟨hup_all, hlo_all, symmBiLipschitzOnWith_iff_norm.mpr ⟨by positivity, fun u hu v hv ↦
    ⟨(inv_mul_le_iff₀ (by positivity)).mpr (hlo_all u hu v hv),
      (hup_all u hu v hv).trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))⟩⟩⟩

/-- Given `L ≥ 1`, a symmetrically `L`-bi-Lipschitz map `f` on `{z | z 1 = 0 ∨ z 1 = 1}`, and a
base point `xb` on `ℝ × {0}`, there exist `x` on `ℝ × {0}` and `y` on `ℝ × {1}` with
`f x, f y ∈ closedBall (f xb) L` minimizing `‖f u - f v‖` among such pairs and satisfying
`‖x - xb‖ ≤ L ^ 2`, `‖y - xb‖ ≤ L ^ 2`, and `‖x - y‖ ≤ L ^ 2`. -/
theorem exists_strip_bridge_pair {L : ℝ} (hL : 1 ≤ L)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0 ∨ z 1 = 1})
    (xb : EuclideanSpace ℝ (Fin 2)) (hxb : xb 1 = 0) :
    ∃ x y : EuclideanSpace ℝ (Fin 2), x 1 = 0 ∧ y 1 = 1 ∧
      f x ∈ closedBall (f xb) L ∧ f y ∈ closedBall (f xb) L ∧
      (∀ u v : EuclideanSpace ℝ (Fin 2), u 1 = 0 → v 1 = 1 →
        f u ∈ closedBall (f xb) L → f v ∈ closedBall (f xb) L → ‖f x - f y‖ ≤ ‖f u - f v‖) ∧
      ‖x - xb‖ ≤ L ^ 2 ∧ ‖y - xb‖ ≤ L ^ 2 ∧ ‖x - y‖ ≤ L ^ 2 := by
  let B := {z : R2 | z 1 = 0 ∨ z 1 = 1}; let φ : ℝ → ℝ → R2 := fun c t ↦ !₂[t, c]
  have hφ_cont : ∀ c : ℝ, Continuous (φ c) := fun c ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]
  have hdist_le : ∀ {z w : R2}, z ∈ B → w ∈ B → ‖f z - f w‖ ≤ L → ‖z - w‖ ≤ L ^ 2 :=
    fun hz hw hfw ↦ by
      have h := hf.dist_le_mul_dist_image hz hw; rw [dist_eq_norm, dist_eq_norm] at h; nlinarith
  have hcomp : ∀ c : ℝ, (c = 0 ∨ c = 1) →
      IsCompact {t : ℝ | f (φ c t) ∈ closedBall (f xb) L} := fun c hc ↦
    (isCompact_Icc (a := xb 0 - L ^ 2) (b := xb 0 + L ^ 2)).of_isClosed_subset
      (isClosed_closedBall.preimage (hf.continuousOn.comp_continuous (hφ_cont c) fun _ ↦ hc))
      fun t ht ↦ by
        have hnm := hdist_le hc (Or.inl hxb) (mem_closedBall.mp ht)
        have hsq := norm_sub_fin2_sq (φ c t) xb
        simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
        have habs : |t - xb 0| ≤ L ^ 2 := le_of_sq_le_sq
          (by rw [sq_abs]; linarith [pow_le_pow_left₀ (norm_nonneg _) hnm 2, sq_nonneg (c - xb 1)])
          (by positivity)
        exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have h0_mem : xb 0 ∈ {t : ℝ | f (φ 0 t) ∈ closedBall (f xb) L} := by
    rw [mem_ofPred_eq, show φ 0 (xb 0) = xb by ext i; fin_cases i <;> simp [φ, hxb]]
    exact mem_closedBall_self (by positivity)
  have h1_mem : xb 0 ∈ {t : ℝ | f (φ 1 t) ∈ closedBall (f xb) L} := mem_closedBall.mpr <| by
    have hn : ‖φ 1 (xb 0) - xb‖ = 1 :=
      sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp (by rw [norm_sub_fin2_sq]; simp [φ, hxb])
    simpa only [dist_eq_norm, hn, mul_one] using
      hf.dist_le_mul (Or.inr (rfl : φ 1 (xb 0) 1 = 1)) (Or.inl hxb)
  have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ ‖f (φ 0 p.1) - f (φ 1 p.2)‖) :=
    continuous_norm.comp <|
      (hf.continuousOn.comp_continuous ((hφ_cont 0).comp continuous_fst) fun _ ↦ Or.inl rfl).sub
        (hf.continuousOn.comp_continuous ((hφ_cont 1).comp continuous_snd) fun _ ↦ Or.inr rfl)
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hmin_st⟩ :=
    ((hcomp 0 (Or.inl rfl)).prod (hcomp 1 (Or.inr rfl))).exists_isMinOn
      ⟨(xb 0, xb 0), h0_mem, h1_mem⟩ hcont_prod.continuousOn
  have hmin : ∀ u v : R2, u 1 = 0 → v 1 = 1 → f u ∈ closedBall (f xb) L →
      f v ∈ closedBall (f xb) L → ‖f (φ 0 s) - f (φ 1 t)‖ ≤ ‖f u - f v‖ := fun u v hu0 hv1 hfu
      hfv ↦ by
    have hu_eq : φ 0 (u 0) = u := by ext i; fin_cases i <;> simp [φ, hu0]
    have hv_eq : φ 1 (v 0) = v := by ext i; fin_cases i <;> simp [φ, hv1]
    simpa only [hu_eq, hv_eq] using (isMinOn_iff.mp hmin_st) (u 0, v 0)
      ⟨by rwa [mem_ofPred_eq, hu_eq], by rwa [mem_ofPred_eq, hv_eq]⟩
  have hfxy : ‖f (φ 0 s) - f (φ 1 t)‖ ≤ L :=
    (hmin xb (φ 1 (xb 0)) hxb rfl (mem_closedBall_self (by positivity)) h1_mem).trans
      (by rw [norm_sub_rev, ← dist_eq_norm]; exact mem_closedBall.mp h1_mem)
  exact ⟨φ 0 s, φ 1 t, rfl, rfl, hs, ht, hmin,
    hdist_le (Or.inl rfl) (Or.inl hxb) (mem_closedBall.mp hs),
    hdist_le (Or.inr rfl) (Or.inl hxb) (mem_closedBall.mp ht),
    hdist_le (Or.inl rfl) (Or.inr rfl) hfxy⟩

/-- Combined ladder extension `G` of `f` from `{z | z 1 = 0 ∨ z 1 = 1}` to
`{z | z 1 = 0 ∨ z 1 = 1} ∪ ⋃ k : ℤ, segment ℝ (x k) (y k)`, gluing `stripBridgeMap f (x k) (y k)`
via `Set.glueFamily`. -/
noncomputable def stripLadderMap
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x y : ℤ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Set.glueFamily
    (fun k : ℤ ↦ {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0 ∨ w 1 = 1} ∪ segment ℝ (x k) (y k))
    (fun k : ℤ ↦ stripBridgeMap f (x k) (y k)) f z

/-- Definitional unfolding of `stripLadderMap`. -/
theorem stripLadderMap_def (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x y : ℤ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) :
    stripLadderMap f x y z =
      Set.glueFamily
        (fun k : ℤ ↦ {w : EuclideanSpace ℝ (Fin 2) | w 1 = 0 ∨ w 1 = 1} ∪ segment ℝ (x k) (y k))
        (fun k : ℤ ↦ stripBridgeMap f (x k) (y k)) f z := by rfl

/-- For `L ≥ 1` and `q ≥ 4 * L ^ 2`, the combined ladder extension `stripLadderMap f x y` extends
`stripBridgeMap f (x k) (y k)` for every `k : ℤ` and satisfies Lipschitz bound `4 * L ^ 3` and
inverse Lipschitz bound `24 * L ^ 3` on
`{z | z 1 = 0 ∨ z 1 = 1} ∪ ⋃ k : ℤ, segment ℝ (x k) (y k)`. -/
theorem stripLadderMap_bilipschitz {L q : ℝ} (hL : 1 ≤ L) (hq : 4 * L ^ 2 ≤ q)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0 ∨ z 1 = 1})
    {x y : ℤ → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ k : ℤ, x k 1 = 0) (hy : ∀ k : ℤ, y k 1 = 1)
    (hfx : ∀ k : ℤ, f (x k) ∈ closedBall (f !₂[(k : ℝ) * q, 0]) L)
    (hfy : ∀ k : ℤ, f (y k) ∈ closedBall (f !₂[(k : ℝ) * q, 0]) L)
    (hmin : ∀ (k : ℤ) (u v : EuclideanSpace ℝ (Fin 2)), u 1 = 0 → v 1 = 1 →
      f u ∈ closedBall (f !₂[(k : ℝ) * q, 0]) L → f v ∈ closedBall (f !₂[(k : ℝ) * q, 0]) L →
      ‖f (x k) - f (y k)‖ ≤ ‖f u - f v‖) :
    let D := {z : EuclideanSpace ℝ (Fin 2) | z 1 = 0 ∨ z 1 = 1} ∪
      ⋃ k : ℤ, segment ℝ (x k) (y k)
    (∀ k : ℤ, EqOn (stripLadderMap f x y) (stripBridgeMap f (x k) (y k))
      ({z : EuclideanSpace ℝ (Fin 2) | z 1 = 0 ∨ z 1 = 1} ∪ segment ℝ (x k) (y k))) ∧
    (∀ u ∈ D, ∀ v ∈ D,
      ‖stripLadderMap f x y u - stripLadderMap f x y v‖ ≤ 4 * L ^ 3 * ‖u - v‖) ∧
    (∀ u ∈ D, ∀ v ∈ D,
      ‖u - v‖ ≤ 24 * L ^ 3 * ‖stripLadderMap f x y u - stripLadderMap f x y v‖) ∧
    SymmBiLipschitzOnWith (24 * L ^ 3) (stripLadderMap f x y) D := by
  intro D; have hq_pos : 0 < q := by nlinarith
  let xb : ℤ → R2 := fun k ↦ !₂[(k : ℝ) * q, 0]
  let A : ℤ → Set R2 := fun k ↦ {z : R2 | z 1 = 0 ∨ z 1 = 1} ∪ segment ℝ (x k) (y k)
  have hseg_dist : ∀ (k : ℤ) {p : R2}, p ∈ segment ℝ (x k) (y k) → ‖p - xb k‖ ≤ L ^ 2 := by
    have hpt : ∀ (k : ℤ) (z : R2), (z 1 = 0 ∨ z 1 = 1) → f z ∈ closedBall (f (xb k)) L →
        z ∈ closedBall (xb k) (L ^ 2) := fun k z hz hfz ↦ mem_closedBall.mpr <| by
      have h := hf.dist_le_mul_dist_image hz (Or.inl (rfl : xb k 1 = 0))
      have hle : dist (f z) (f (xb k)) ≤ L := mem_closedBall.mp hfz
      rw [dist_eq_norm] at h ⊢; nlinarith
    exact fun k p hp ↦ mem_closedBall.mp <| convex_closedBall (xb k) (L ^ 2) |>.segment_subset
      (hpt k _ (Or.inl (hx k)) (hfx k)) (hpt k _ (Or.inr (hy k)) (hfy k)) hp
  have hxb_sep : ∀ {k l : ℤ}, k ≠ l → q ≤ ‖xb k - xb l‖ := fun {k l} hkl ↦ by
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - (l : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkl)
    have hsq := norm_sub_fin2_sq (xb k) (xb l)
    simp only [xb, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self] at hsq
    rw [show ‖xb k - xb l‖ = |(k : ℝ) - (l : ℝ)| * q from
      sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp (by rw [hsq, mul_pow, sq_abs]; ring)]
    exact le_mul_of_one_le_left hq_pos.le h1
  have hseg_sep : ∀ {k l : ℤ}, k ≠ l → ∀ pk ∈ segment ℝ (x k) (y k),
      ∀ pl ∈ segment ℝ (x l) (y l), q - 2 * L ^ 2 ≤ ‖pk - pl‖ :=
    fun {k l} hkl pk hpk pl hpl ↦ by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (xb k) pk (xb l)
      have h2 := norm_sub_le_norm_sub_add_norm_sub pk pl (xb l)
      rw [norm_sub_rev (xb k) pk] at h1
      linarith [hxb_sep hkl, hseg_dist k hpk, hseg_dist l hpl]
  have hcompat : Set.PairwiseEqOn A (fun k : ℤ ↦ stripBridgeMap f (x k) (y k)) := by
    rw [Set.pairwiseEqOn_iff]; intro k l z hzk hzl
    by_cases hkl : k = l
    · subst hkl; rfl
    · by_cases hbd : z 1 = 0 ∨ z 1 = 1
      · simp [stripBridgeMap_of_boundary hbd]
      · have hsep := hseg_sep hkl z (hzk.resolve_left hbd) z (hzl.resolve_left hbd)
        rw [sub_self, norm_zero] at hsep; exfalso; nlinarith
  have hG_eq : ∀ k : ℤ, EqOn (stripLadderMap f x y) (stripBridgeMap f (x k) (y k)) (A k) :=
    fun k _ hz ↦ Set.glueFamily_of_mem hcompat hz
  let G := stripLadderMap f x y
  have hFk_bi : ∀ k : ℤ, (∀ u ∈ A k, ∀ v ∈ A k, ‖G u - G v‖ ≤ 2 * L ^ 3 * ‖u - v‖) ∧
      (∀ u ∈ A k, ∀ v ∈ A k, ‖u - v‖ ≤ 12 * L ^ 3 * ‖G u - G v‖) := fun k ↦ by
    obtain ⟨h1, h2, -⟩ := stripBridgeMap_bilipschitz hL hf (xb := xb k) rfl (hx k) (hy k)
      (hfx k) (hfy k) (hmin k)
    exact ⟨fun u hu v hv ↦ by dsimp only [G]; rw [hG_eq k hu, hG_eq k hv]; exact h1 u hu v hv,
      fun u hu v hv ↦ by dsimp only [G]; rw [hG_eq k hu, hG_eq k hv]; exact h2 u hu v hv⟩
  have hpair_bi : ∀ k l : ℤ,
      (∀ u ∈ A k ∪ A l, ∀ v ∈ A k ∪ A l, ‖G u - G v‖ ≤ 4 * L ^ 3 * ‖u - v‖) ∧
      (∀ u ∈ A k ∪ A l, ∀ v ∈ A k ∪ A l, ‖u - v‖ ≤ 24 * L ^ 3 * ‖G u - G v‖) := fun k l ↦ by
    by_cases hkl : k = l
    · subst hkl; simp only [union_self]
      exact ⟨fun u hu v hv ↦ ((hFk_bi k).1 u hu v hv).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)),
        fun u hu v hv ↦ ((hFk_bi k).2 u hu v hv).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))⟩
    · refine ⟨?_, ?_⟩
      · have h := Metric.dist_le_mul_union_of_transition (A₁ := A k) (A₂ := A l)
          (f := G) (f₁ := G) (f₂ := G) (L := 2 * L ^ 3) (C := 2) (by positivity) (by norm_num)
          (eqOn_refl _ _) (eqOn_refl _ _)
          (fun u hu v hv ↦ by simpa only [dist_eq_norm] using (hFk_bi k).1 u hu v hv)
          (fun u hu v hv ↦ by simpa only [dist_eq_norm] using (hFk_bi l).1 u hu v hv)
          fun u hu v hv ↦ by
            have huk := hu.1.resolve_left fun hbd ↦ hu.2 (Or.inl hbd)
            have hvl := hv.1.resolve_left fun hbd ↦ hv.2 (Or.inl hbd)
            refine ⟨xb k, ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl)⟩, ?_⟩
            rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
            have htri := norm_sub_le_norm_sub_add_norm_sub (xb k) u v
            rw [norm_sub_rev (xb k) u] at htri
            linarith [hseg_dist k huk, hseg_sep hkl u huk v hvl]
        intro u hu v hv
        simpa only [dist_eq_norm, show 2 * (2 * L ^ 3) = 4 * L ^ 3 by ring] using h u hu v hv
      · have h := antilip_union_of_transition (A₁ := A k) (A₂ := A l) (g := G)
          (L := 12 * L ^ 3) (C := 2) (by positivity) (by norm_num)
          (hFk_bi k).2 (hFk_bi l).2 fun u hu v hv ↦ by
            by_cases hu_bd : u 1 = 0 ∨ u 1 = 1
            · exact ⟨u, ⟨hu, Or.inl hu_bd⟩, by
                rw [sub_self, norm_zero, zero_add, norm_sub_rev]
                linarith [norm_nonneg (G u - G v)]⟩
            · by_cases hv_bd : v 1 = 0 ∨ v 1 = 1
              · exact ⟨v, ⟨Or.inl hv_bd, hv⟩, by
                  rw [sub_self, norm_zero, add_zero]; linarith [norm_nonneg (G u - G v)]⟩
              · have huk := hu.resolve_left hu_bd; have hvl := hv.resolve_left hv_bd
                have himg : ∀ (m : ℤ) {p : R2}, p ∈ segment ℝ (x m) (y m) →
                    ‖G p - f (xb m)‖ ≤ L := fun m p hp ↦ by
                  obtain ⟨hp_Icc, -, hFp⟩ := mem_segment_unit_strip (f := f) (hx m) (hy m) hp
                  dsimp only [G]; rw [hG_eq m (Or.inr hp), hFp]
                  exact mem_closedBall.mp <| convex_closedBall (f (xb m)) L |>.segment_subset
                    (hfx m) (hfy m)
                    ⟨1 - p 1, p 1, sub_nonneg.mpr hp_Icc.2, hp_Icc.1, sub_add_cancel 1 _, rfl⟩
                have hfxb_sep : 4 * L ≤ ‖f (xb k) - f (xb l)‖ := by
                  have h := hf.inv_mul_dist_le (Or.inl (rfl : xb k 1 = 0))
                    (Or.inl (rfl : xb l 1 = 0))
                  rw [dist_eq_norm, dist_eq_norm] at h
                  have hqL : 4 * L ≤ L⁻¹ * q := by
                    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; nlinarith
                  exact hqL.trans
                    ((mul_le_mul_of_nonneg_left (hxb_sep hkl) (by positivity)).trans h)
                refine ⟨xb k, ⟨Or.inl (Or.inl rfl), Or.inl (Or.inl rfl)⟩, ?_⟩
                rw [show G (xb k) = f (xb k) by
                  dsimp only [G]
                  rw [hG_eq k (Or.inl (Or.inl rfl)), stripBridgeMap_of_boundary (Or.inl rfl)]]
                have h1 := norm_sub_le_norm_sub_add_norm_sub (f (xb k)) (G u) (f (xb l))
                have h2 := norm_sub_le_norm_sub_add_norm_sub (G u) (G v) (f (xb l))
                have h3 := norm_sub_le_norm_sub_add_norm_sub (G v) (G u) (f (xb k))
                rw [norm_sub_rev (f (xb k)) (G u)] at h1; rw [norm_sub_rev (G v) (G u)] at h3
                linarith [himg k huk, himg l hvl]
        simpa only [show 2 * (12 * L ^ 3) = 24 * L ^ 3 by ring] using h
  have hmem_Ak : ∀ u ∈ D, ∃ k : ℤ, u ∈ A k := fun u hu ↦ by
    rcases hu with hbd | hun
    · exact ⟨0, Or.inl hbd⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hun; exact ⟨k, Or.inr hk⟩
  have hup_G : ∀ u ∈ D, ∀ v ∈ D, ‖G u - G v‖ ≤ 4 * L ^ 3 * ‖u - v‖ := fun u hu v hv ↦ by
    obtain ⟨k, huk⟩ := hmem_Ak u hu; obtain ⟨l, hvl⟩ := hmem_Ak v hv
    exact (hpair_bi k l).1 u (Or.inl huk) v (Or.inr hvl)
  have hlo_G : ∀ u ∈ D, ∀ v ∈ D, ‖u - v‖ ≤ 24 * L ^ 3 * ‖G u - G v‖ := fun u hu v hv ↦ by
    obtain ⟨k, huk⟩ := hmem_Ak u hu; obtain ⟨l, hvl⟩ := hmem_Ak v hv
    exact (hpair_bi k l).2 u (Or.inl huk) v (Or.inr hvl)
  refine ⟨hG_eq, hup_G, hlo_G, symmBiLipschitzOnWith_iff_norm.mpr ⟨by positivity, fun u hu v hv ↦
    ⟨(inv_mul_le_iff₀ (by positivity)).mpr (hlo_G u hu v hv),
      (hup_G u hu v hv).trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))⟩⟩⟩

end Papers.arxiv_2410_22294
