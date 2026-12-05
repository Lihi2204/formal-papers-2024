module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.Enclosure
public import Papers.arxiv_2403_00358.CurveLoopExcision
public import Papers.arxiv_2403_00358.SetAndGraphProps

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Topology.JordanCurve.Interval

/-!
# Planar Jordan Side Separation and Segment/Arc Curve Class

Verification of curve-class condition `(A1)` for non-degenerate planar line segments and proper
circular arcs (Appendix D Remark 1), planar Jordan inside/outside regions on
`EuclideanSpace ℝ (Fin 2)`, and connectedness of circular-cap and half-disk sides with two-sided
Jordan separation dichotomy (`sec:curve`, `thm:conv_general`) for Kuniyasu Misu, *"A
game-theoretic approach to the asymptotic behavior of solutions to an obstacle problem for the mean
curvature flow equation"* (`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `segParam`, `arcParam`, `SegOrArc`, `SegOrArc.carrier`, `SegOrArc.param`,
  `curveClassCondition_of_segOrArc`, `exists_curveClass_segments_and_arcs`: `(A1)` for line
  segments and circular arcs.
* `jordanInside2`, `jordanOutside2`, `innerCap`, `outerCap`, `halfDisk`,
  `isConnected_innerCap`, `isConnected_outerCap`, `isConnected_halfDisk`,
  `jordan_arc_side_dichotomy`, `jordan_seg_side_dichotomy`: planar Jordan inside/outside and
  two-sided local separation along circular arcs and line segments.

## Source correspondence

* `0_main.tex`:
  - Appendix D Remark 1 (`0_main.tex:2323–2325`): `exists_curveClass_segments_and_arcs`.
  - Section 3:
    `jordan_arc_side_dichotomy`, `jordan_seg_side_dichotomy`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Orthonormal Frame Helpers on `ℝ²` -/

private lemma decomp_perp2 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : v = ⟪v, u⟫ • u + ⟪v, perp2 u⟫ • perp2 u := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two] at h
    linarith
  have h1 : ⟪v, u⟫ = v 0 * u 0 + v 1 * u 1 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  have h2 : ⟪v, perp2 u⟫ = -v 0 * u 1 + v 1 * u 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      perp2_apply_zero, perp2_apply_one]
    ring
  ext i; fin_cases i
  · change v 0 = ⟪v, u⟫ * u 0 + ⟪v, perp2 u⟫ * perp2 u 0
    rw [perp2_apply_zero, h1, h2]
    linear_combination -v 0 * hu2
  · change v 1 = ⟪v, u⟫ * u 1 + ⟪v, perp2 u⟫ * perp2 u 1
    rw [perp2_apply_one, h1, h2]
    linear_combination -v 1 * hu2

private lemma norm_sq_lincomb_perp2 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (α β : ℝ) :
    ‖α • u + β • perp2 u‖ ^ 2 = α ^ 2 + β ^ 2 := by
  have h1 : ‖α • u‖ = |α| := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
  have h2 : ‖β • perp2 u‖ = |β| := by
    rw [norm_smul, norm_perp2, hu, mul_one, Real.norm_eq_abs]
  rw [norm_add_sq_real, h1, h2, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    inner_self_perp2]
  ring

private lemma eq_smul_of_inner_perp2_zero {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (hperp : ⟪perp2 u, v⟫ = 0) : v = (⟪u, v⟫ / ‖u‖ ^ 2) • u := by
  have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  set e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  have hpe : ⟪v, perp2 e⟫ = 0 := by
    rw [real_inner_comm, perp2_smul, real_inner_smul_left, hperp, mul_zero]
  have hd := decomp_perp2 he v
  rw [hpe, zero_smul, add_zero] at hd
  have hve : ⟪v, e⟫ = ‖u‖⁻¹ * ⟪u, v⟫ := by
    dsimp only [e]; rw [real_inner_comm, real_inner_smul_left]
  calc v = ⟪v, e⟫ • e := hd
    _ = (‖u‖⁻¹ * ⟪u, v⟫) • (‖u‖⁻¹ • u) := by rw [hve]
    _ = (⟪u, v⟫ / ‖u‖ ^ 2) • u := by rw [smul_smul]; congr 1; field_simp [hnorm]

/-! ### Section 1: Curve-Class Condition `(A1)` for Line Segments and Circular Arcs -/

/-- Standard affine parametrization `t ↦ (1 - t) • p + t • q` of the segment `[p, q]`. -/
def segParam (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - t) • p + t • q

/-- Standard angular parametrization of the circular arc of center `z`, radius `r`, and angle
interval from `θ₁` to `θ₂`. -/
def arcParam (z : EuclideanSpace ℝ (Fin 2)) (r θ₁ θ₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  z + !₂[r * Real.cos ((1 - t) * θ₁ + t * θ₂), r * Real.sin ((1 - t) * θ₁ + t * θ₂)]

theorem segParam_def (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    segParam p q t = (1 - t) • p + t • q := by
  rw [segParam]

theorem arcParam_def (z : EuclideanSpace ℝ (Fin 2)) (r θ₁ θ₂ t : ℝ) :
    arcParam z r θ₁ θ₂ t =
      z + !₂[r * Real.cos ((1 - t) * θ₁ + t * θ₂), r * Real.sin ((1 - t) * θ₁ + t * θ₂)] := by
  rw [arcParam]

@[simp]
theorem segParam_zero (p q : EuclideanSpace ℝ (Fin 2)) : segParam p q 0 = p := by
  simp [segParam]

@[simp]
theorem segParam_one (p q : EuclideanSpace ℝ (Fin 2)) : segParam p q 1 = q := by
  simp [segParam]

theorem continuous_segParam (p q : EuclideanSpace ℝ (Fin 2)) : Continuous (segParam p q) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem segParam_image_Icc (p q : EuclideanSpace ℝ (Fin 2)) :
    segParam p q '' Set.Icc 0 1 = segment ℝ p q := by
  ext y; simp only [mem_image, mem_Icc, segParam, segment_eq_image]

theorem segParam_injective {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    Function.Injective (segParam p q) := fun t₁ t₂ h ↦ by
  have hsub : (t₁ - t₂) • (q - p) = 0 := by
    have h0 : segParam p q t₁ - segParam p q t₂ = 0 := sub_eq_zero.mpr h
    rw [segParam_def, segParam_def] at h0
    calc (t₁ - t₂) • (q - p) = ((1 - t₁) • p + t₁ • q) - ((1 - t₂) • p + t₂ • q) := by module
      _ = 0 := h0
  rcases smul_eq_zero.mp hsub with ht | hqp
  · linarith
  · exact (sub_ne_zero.mpr hpq.symm hqp).elim

theorem continuous_arcParam (z : EuclideanSpace ℝ (Fin 2)) (r θ₁ θ₂ : ℝ) :
    Continuous (arcParam z r θ₁ θ₂) := by
  have hθ : Continuous (fun t : ℝ ↦ (1 - t) * θ₁ + t * θ₂) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hvec : Continuous (fun t : ℝ ↦
      (!₂[r * Real.cos ((1 - t) * θ₁ + t * θ₂), r * Real.sin ((1 - t) * θ₁ + t * θ₂)] :
        EuclideanSpace ℝ (Fin 2))) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const.mul (Real.continuous_cos.comp hθ)
    · exact continuous_const.mul (Real.continuous_sin.comp hθ)
  exact continuous_const.add hvec

theorem norm_arcParam_sub (z : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) (θ₁ θ₂ t : ℝ) :
    ‖arcParam z r θ₁ θ₂ t - z‖ = r := by
  rw [arcParam_def, add_sub_cancel_left, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hid : (r * Real.cos ((1 - t) * θ₁ + t * θ₂)) ^ 2 +
      (r * Real.sin ((1 - t) * θ₁ + t * θ₂)) ^ 2 = r ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq ((1 - t) * θ₁ + t * θ₂)
    linear_combination r ^ 2 * hcs
  rw [hid, Real.sqrt_sq hr]

private lemma cos_sin_eq_iff_sub_int_two_pi {α β : ℝ} :
    (Real.cos α = Real.cos β ∧ Real.sin α = Real.sin β) ↔ ∃ k : ℤ, α - β = 2 * k * Real.pi := by
  refine ⟨fun ⟨hc, hs⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have h1 : Real.cos (α - β) = Real.cos 0 := by
      rw [Real.cos_sub, hc, hs, Real.cos_zero, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq β
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp h1
    · exact ⟨-k, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩
  · have hα : α = β + k * (2 * Real.pi) := by linarith
    rw [hα, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact ⟨rfl, rfl⟩

theorem arcParam_injOn_Icc (z : EuclideanSpace ℝ (Fin 2)) {r θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hne : θ₁ ≠ θ₂) (hlt : |θ₂ - θ₁| < 2 * Real.pi) :
    Set.InjOn (arcParam z r θ₁ θ₂) (Set.Icc 0 1) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hvec := add_left_cancel heq
  have h0 : Real.cos ((1 - t₁) * θ₁ + t₁ * θ₂) = Real.cos ((1 - t₂) * θ₁ + t₂ * θ₂) :=
    mul_left_cancel₀ hr.ne' (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec)
  have h1 : Real.sin ((1 - t₁) * θ₁ + t₁ * θ₂) = Real.sin ((1 - t₂) * θ₁ + t₂ * θ₂) :=
    mul_left_cancel₀ hr.ne' (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec)
  obtain ⟨k, hk⟩ := cos_sin_eq_iff_sub_int_two_pi.mp ⟨h0, h1⟩
  have hdiff : ((1 - t₁) * θ₁ + t₁ * θ₂) - ((1 - t₂) * θ₁ + t₂ * θ₂) = (t₁ - t₂) * (θ₂ - θ₁) := by
    ring
  rw [hdiff] at hk
  have habs_t : |t₁ - t₂| ≤ 1 := abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
  have habs_k : |(k : ℝ)| < 1 := by
    have hmul : |(t₁ - t₂) * (θ₂ - θ₁)| = |(2 * (k : ℝ) * Real.pi)| := congrArg abs hk
    rw [abs_mul, abs_mul, abs_mul] at hmul
    rw [abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos Real.pi_pos] at hmul
    have hlt2 : |t₁ - t₂| * |θ₂ - θ₁| < 2 * Real.pi :=
      (mul_le_mul_of_nonneg_right habs_t (abs_nonneg _)).trans_lt (by simpa using hlt)
    nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 := abs_lt.mp habs_k
    have hlo : (-1 : ℤ) < k := by exact_mod_cast h1.1
    have hhi : k < (1 : ℤ) := by exact_mod_cast h1.2
    omega
  rw [hk0, Int.cast_zero, mul_zero, zero_mul] at hk
  have hsub0 : t₁ - t₂ = 0 := (mul_eq_zero.mp hk).resolve_right (sub_ne_zero.mpr hne.symm)
  linarith

private lemma isFiniteUnionOfIoo_notMem_of_finite_inter {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hγ : ContinuousOn γ (Set.Icc 0 1)) (hD : IsClosed D)
    (hfin : {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∈ D}.Finite) :
    IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ D} := by
  let S : Set ℝ := {t ∈ Set.Ioo (0 : ℝ) 1 | γ t ∉ D}
  have hS_sub : S ⊆ Set.Ioo 0 1 := fun _ h ↦ h.1
  have hS_open : IsOpen S :=
    (hγ.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hD.isOpen_compl
  refine (isFiniteUnionOfIoo_iff_isOpen_finite_frontier hS_sub).mpr
    ⟨hS_open, ((Set.toFinite ({0, 1} : Set ℝ)).union hfin).subset fun t ht ↦ ?_⟩
  have ht_cc :=
    (isClosed_Icc.closure_subset_iff.mpr fun _ (hx : _ ∈ S) ↦ Ioo_subset_Icc_self hx.1) ht.1
  rcases eq_or_lt_of_le ht_cc.1 with rfl | ht0
  · exact Or.inl (Or.inl rfl)
  rcases eq_or_lt_of_le ht_cc.2 with rfl | ht1
  · exact Or.inl (Or.inr rfl)
  refine Or.inr ⟨⟨ht0, ht1⟩, by_contra fun hn ↦ ht.2 ?_⟩
  rw [hS_open.interior_eq]; exact ⟨⟨ht0, ht1⟩, hn⟩

private lemma isFiniteUnionOfIoo_Ioo_sdiff_Icc (a b : ℝ) :
    IsFiniteUnionOfIoo (Set.Ioo (0 : ℝ) 1 \ Set.Icc a b) := by
  by_cases hab : a ≤ b
  · have heq : Set.Ioo (0 : ℝ) 1 \ Set.Icc a b =
        Set.Ioo 0 (min 1 a) ∪ Set.Ioo (max 0 b) 1 := by
      ext t; simp only [Set.mem_sdiff, mem_Ioo, mem_Icc, not_and_or, not_le, mem_union]
      constructor
      · rintro ⟨⟨h0, h1⟩, hlt | hgt⟩
        · exact Or.inl ⟨h0, lt_min h1 hlt⟩
        · exact Or.inr ⟨max_lt h0 hgt, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · exact ⟨⟨h0, h1.trans_le (min_le_left _ _)⟩, Or.inl (h1.trans_le (min_le_right _ _))⟩
        · exact ⟨⟨(le_max_left _ _).trans_lt h0, h1⟩, Or.inr ((le_max_right _ _).trans_lt h0)⟩
    rw [heq]; exact (isFiniteUnionOfIoo_Ioo _ _).union (isFiniteUnionOfIoo_Ioo _ _)
  · rw [Set.Icc_eq_empty hab, Set.sdiff_empty]; exact isFiniteUnionOfIoo_Ioo 0 1

/-- Two distinct circles in `ℝ²` intersect in at most `2` points. -/
private lemma finite_inter_spheres {z₁ z₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (hne : z₁ ≠ z₂ ∨ r₁ ≠ r₂) :
    (Metric.sphere z₁ r₁ ∩ Metric.sphere z₂ r₂).Finite := by
  by_cases hz : z₁ = z₂
  · subst hz
    have hr : r₁ ≠ r₂ := hne.resolve_left (fun h ↦ h rfl)
    have hempty : Metric.sphere z₁ r₁ ∩ Metric.sphere z₁ r₂ = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨h1, h2⟩ ↦ hr (h1.symm.trans h2)
    rw [hempty]; exact Set.finite_empty
  · set d := z₂ - z₁
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    set u := ‖d‖⁻¹ • d
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
    set α := (r₁ ^ 2 - r₂ ^ 2 + ‖d‖ ^ 2) / (2 * ‖d‖)
    set β2 := r₁ ^ 2 - α ^ 2
    let S2 : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z₁ + (α • u + Real.sqrt β2 • perp2 u), z₁ + (α • u + (-Real.sqrt β2) • perp2 u)}
    refine (Set.toFinite S2).subset fun x ⟨hx1, hx2⟩ ↦ ?_
    have h1 : ‖x - z₁‖ = r₁ := by simpa [Metric.mem_sphere, dist_eq_norm] using hx1
    have h2 : ‖x - z₂‖ = r₂ := by simpa [Metric.mem_sphere, dist_eq_norm] using hx2
    have hsq2 : ‖(x - z₁) - d‖ ^ 2 = r₂ ^ 2 := by
      rw [show (x - z₁) - d = x - z₂ by dsimp only [d]; abel, h2]
    rw [norm_sub_sq_real, h1] at hsq2
    have hinner_d : ⟪x - z₁, d⟫ = (r₁ ^ 2 - r₂ ^ 2 + ‖d‖ ^ 2) / 2 := by linarith
    have hinner_u : ⟪x - z₁, u⟫ = α := by
      rw [real_inner_smul_right, hinner_d]
      dsimp only [α]; field_simp [norm_ne_zero_iff.mpr hd]
    set β := ⟪x - z₁, perp2 u⟫
    have hdecomp : x - z₁ = α • u + β • perp2 u := by
      simpa only [hinner_u] using decomp_perp2 hu_norm (x - z₁)
    have hβ_sq : β ^ 2 = β2 := by
      have hnsq := congrArg (fun w ↦ ‖w‖ ^ 2) hdecomp
      rw [h1, norm_sq_lincomb_perp2 hu_norm] at hnsq
      dsimp only [β2]; linarith
    have hx_eq : x = z₁ + (α • u + β • perp2 u) := eq_add_of_sub_eq' hdecomp
    have h0 : (β - Real.sqrt β2) * (β + Real.sqrt β2) = 0 := by
      linear_combination hβ_sq - Real.sq_sqrt (show 0 ≤ β2 by rw [← hβ_sq]; positivity)
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (by rw [hx_eq, show β = Real.sqrt β2 by linarith])
    · exact Or.inr (Set.mem_singleton_iff.mpr (by rw [hx_eq, show β = -Real.sqrt β2 by linarith]))

/-- A line `{p + t • d}` intersects a circle `S(z, r)` in at most `2` parameter values `t`. -/
private lemma finite_preimage_segParam_sphere {p q z : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (r : ℝ) : {t : ℝ | segParam p q t ∈ Metric.sphere z r}.Finite := by
  set d := q - p
  have hd0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq.symm)
  set B := ⟪p - z, d⟫ / ‖d‖ ^ 2
  set C := (‖p - z‖ ^ 2 - r ^ 2) / ‖d‖ ^ 2
  set Δ := B ^ 2 - C
  refine (Set.toFinite ({-B + Real.sqrt Δ, -B - Real.sqrt Δ} : Set ℝ)).subset fun t ht ↦ ?_
  have hnorm : ‖segParam p q t - z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using ht
  have hsub : segParam p q t - z = (p - z) + t • d := by
    rw [segParam_def]; dsimp only [d]; module
  have hsq : ‖(p - z) + t • d‖ ^ 2 = r ^ 2 := by rw [← hsub, hnorm]
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right] at hsq
  have hquad : (t + B) ^ 2 = Δ := by
    have hlin : (t * ‖d‖ ^ 2 + ⟪p - z, d⟫) ^ 2 =
        ⟪p - z, d⟫ ^ 2 - ‖d‖ ^ 2 * (‖p - z‖ ^ 2 - r ^ 2) := by
      linear_combination ‖d‖ ^ 2 * hsq
    dsimp only [Δ, B, C]
    field_simp [hd0]
    linear_combination hlin
  have hfac : (t + B - Real.sqrt Δ) * (t + B + Real.sqrt Δ) = 0 := by
    linear_combination hquad - Real.sq_sqrt (show 0 ≤ Δ by rw [← hquad]; positivity)
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith))

/-- An element of the geometric curve class: either a non-degenerate line segment `seg p q`
(`p ≠ q`) or a proper circular arc `arc z r θ₁ θ₂` (`r > 0`, `θ₁ ≠ θ₂`, `|θ₂ - θ₁| < 2π`). -/
inductive SegOrArc where
  | seg (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q)
  | arc (z : EuclideanSpace ℝ (Fin 2)) (r θ₁ θ₂ : ℝ) (hr : 0 < r) (hne : θ₁ ≠ θ₂)
      (hlt : |θ₂ - θ₁| < 2 * Real.pi)

/-- Standard `[0, 1]`-parametrization of a `SegOrArc`. -/
def SegOrArc.param : SegOrArc → ℝ → EuclideanSpace ℝ (Fin 2)
  | .seg p q _ => segParam p q
  | .arc z r θ₁ θ₂ _ _ _ => arcParam z r θ₁ θ₂

@[simp]
theorem SegOrArc.param_seg (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) :
    (SegOrArc.seg p q hpq).param = segParam p q := by
  rw [SegOrArc.param]

@[simp]
theorem SegOrArc.param_arc (z : EuclideanSpace ℝ (Fin 2)) (r θ₁ θ₂ : ℝ) (hr : 0 < r)
    (hne : θ₁ ≠ θ₂) (hlt : |θ₂ - θ₁| < 2 * Real.pi) :
    (SegOrArc.arc z r θ₁ θ₂ hr hne hlt).param = arcParam z r θ₁ θ₂ := by
  rw [SegOrArc.param]

/-- Underlying point-set carrier of a `SegOrArc`. -/
def SegOrArc.carrier (g : SegOrArc) : Set (EuclideanSpace ℝ (Fin 2)) :=
  g.param '' Set.Icc 0 1

theorem SegOrArc.carrier_def (g : SegOrArc) : g.carrier = g.param '' Set.Icc 0 1 := by
  rw [SegOrArc.carrier]

@[simp]
theorem SegOrArc.carrier_seg (p q : EuclideanSpace ℝ (Fin 2)) (hpq : p ≠ q) :
    (SegOrArc.seg p q hpq).carrier = segment ℝ p q :=
  segParam_image_Icc p q

theorem SegOrArc.continuousOn_param (g : SegOrArc) : ContinuousOn g.param (Set.Icc 0 1) := by
  cases g with
  | seg p q _ => exact (continuous_segParam p q).continuousOn
  | arc z r θ₁ θ₂ _ _ _ => exact (continuous_arcParam z r θ₁ θ₂).continuousOn

theorem SegOrArc.injOn_param (g : SegOrArc) : Set.InjOn g.param (Set.Icc 0 1) := by
  cases g with
  | seg _ _ hpq => exact (segParam_injective hpq).injOn
  | arc z _ _ _ hr hne hlt => exact arcParam_injOn_Icc z hr hne hlt

theorem SegOrArc.isClosed_carrier (g : SegOrArc) : IsClosed g.carrier :=
  (isCompact_Icc.image_of_continuousOn g.continuousOn_param).isClosed

/-- `{t ∈ (0, 1) | α + β * t ∉ [lo, hi]}` is a finite union of open intervals for `β ≠ 0`. -/
private lemma isFiniteUnionOfIoo_affine_notMem_Icc {α β lo hi : ℝ} (hβ : β ≠ 0) :
    IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | α + β * t ∉ Set.Icc lo hi} := by
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · have heq : {t ∈ Set.Ioo (0 : ℝ) 1 | α + β * t ∉ Set.Icc lo hi} =
        Set.Ioo 0 1 \ Set.Icc ((hi - α) / β) ((lo - α) / β) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_Ioo, mem_Icc]
      refine and_congr_right fun _ ↦ not_congr ?_
      rw [div_le_iff_of_neg hneg, le_div_iff_of_neg hneg]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [heq]; exact isFiniteUnionOfIoo_Ioo_sdiff_Icc _ _
  · have heq : {t ∈ Set.Ioo (0 : ℝ) 1 | α + β * t ∉ Set.Icc lo hi} =
        Set.Ioo 0 1 \ Set.Icc ((lo - α) / β) ((hi - α) / β) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_Ioo, mem_Icc]
      refine and_congr_right fun _ ↦ not_congr ?_
      rw [div_le_iff₀ hpos, le_div_iff₀ hpos]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [heq]; exact isFiniteUnionOfIoo_Ioo_sdiff_Icc _ _

private lemma isFiniteUnionOfIoo_seg_notMem_seg {p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂) :
    IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | segParam p₁ q₁ t ∉ segment ℝ p₂ q₂} := by
  set d₁ := q₁ - p₁; set d₂ := q₂ - p₂
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr hpq₁.symm
  have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr hpq₂.symm
  have hcl : IsClosed (segment ℝ p₂ q₂) :=
    (segParam_image_Icc p₂ q₂) ▸ (isCompact_Icc.image_of_continuousOn
      (continuous_segParam p₂ q₂).continuousOn).isClosed
  by_cases hpar : ⟪perp2 d₂, d₁⟫ = 0
  · by_cases hline : ⟪perp2 d₂, p₁ - p₂⟫ = 0
    · set c₀ := ⟪d₂, p₁ - p₂⟫ / ‖d₂‖ ^ 2
      set c₁ := ⟪d₂, d₁⟫ / ‖d₂‖ ^ 2
      have hdecomp : ∀ t, segParam p₁ q₁ t - p₂ = (c₀ + c₁ * t) • d₂ := fun t ↦ by
        have hp := eq_smul_of_inner_perp2_zero hd₂ hline
        have hd := eq_smul_of_inner_perp2_zero hd₂ hpar
        rw [segParam_def]
        calc (1 - t) • p₁ + t • q₁ - p₂ = (p₁ - p₂) + t • d₁ := by dsimp only [d₁]; module
          _ = c₀ • d₂ + t • (c₁ • d₂) := by rw [hp, hd]
          _ = (c₀ + c₁ * t) • d₂ := by module
      have hc₁_ne : c₁ ≠ 0 := fun hc₁0 ↦
        hd₁ (by simpa [c₁, hc₁0] using eq_smul_of_inner_perp2_zero hd₂ hpar)
      have hmem_iff : ∀ t,
          segParam p₁ q₁ t ∈ segment ℝ p₂ q₂ ↔ c₀ + c₁ * t ∈ Set.Icc (0 : ℝ) 1 := by
        intro t; rw [← segParam_image_Icc p₂ q₂]
        refine ⟨fun ⟨s, hs, hst⟩ ↦ ?_, fun ht ↦ ⟨c₀ + c₁ * t, ht, ?_⟩⟩
        · have heq : s • d₂ = (c₀ + c₁ * t) • d₂ := by
            rw [← hdecomp t, ← hst, segParam_def]; dsimp only [d₂]; module
          have h0 : (s - (c₀ + c₁ * t)) • d₂ = 0 := by rw [sub_smul, heq, sub_self]
          have hseq : s = c₀ + c₁ * t := by linarith [(smul_eq_zero.mp h0).resolve_right hd₂]
          rwa [← hseq]
        · rw [segParam_def]
          have h1 := hdecomp t
          calc (1 - (c₀ + c₁ * t)) • p₂ + (c₀ + c₁ * t) • q₂ = p₂ + (c₀ + c₁ * t) • d₂ := by
                dsimp only [d₂]; module
            _ = segParam p₁ q₁ t := by rw [← h1]; abel
      have heq : {t ∈ Set.Ioo (0 : ℝ) 1 | segParam p₁ q₁ t ∉ segment ℝ p₂ q₂} =
          {t ∈ Set.Ioo (0 : ℝ) 1 | c₀ + c₁ * t ∉ Set.Icc 0 1} := by
        ext t; simp only [Set.mem_ofPred_eq, hmem_iff t]
      rw [heq]; exact isFiniteUnionOfIoo_affine_notMem_Icc hc₁_ne
    · have heq : {t ∈ Set.Ioo (0 : ℝ) 1 | segParam p₁ q₁ t ∉ segment ℝ p₂ q₂} = Set.Ioo 0 1 := by
        ext t; simp only [Set.mem_ofPred_eq, mem_Ioo, and_iff_left_iff_imp]
        intro _ hmem
        rw [← segParam_image_Icc p₂ q₂] at hmem
        obtain ⟨s, _, hst⟩ := hmem
        have hdiff : (p₁ - p₂) + t • d₁ = s • d₂ := by
          have : segParam p₁ q₁ t - p₂ = segParam p₂ q₂ s - p₂ := congrArg (· - p₂) hst.symm
          rw [segParam_def, segParam_def] at this
          calc (p₁ - p₂) + t • d₁ = (1 - t) • p₁ + t • q₁ - p₂ := by dsimp only [d₁]; module
            _ = (1 - s) • p₂ + s • q₂ - p₂ := this
            _ = s • d₂ := by dsimp only [d₂]; module
        have h0 := congrArg (fun v ↦ ⟪perp2 d₂, v⟫) hdiff
        simp only [inner_add_right, inner_smul_right, inner_perp2_self, hpar, mul_zero, add_zero]
          at h0
        exact hline h0
      rw [heq]; exact isFiniteUnionOfIoo_Ioo 0 1
  · refine isFiniteUnionOfIoo_notMem_of_finite_inter (continuous_segParam p₁ q₁).continuousOn hcl ?_
    refine (Set.finite_singleton (-⟪perp2 d₂, p₁ - p₂⟫ / ⟪perp2 d₂, d₁⟫)).subset fun t ⟨_, ht⟩ ↦ ?_
    rw [← segParam_image_Icc p₂ q₂] at ht
    obtain ⟨s, _, hst⟩ := ht
    have hdiff : (p₁ - p₂) + t • d₁ = s • d₂ := by
      have : segParam p₁ q₁ t - p₂ = segParam p₂ q₂ s - p₂ := congrArg (· - p₂) hst.symm
      rw [segParam_def, segParam_def] at this
      calc (p₁ - p₂) + t • d₁ = (1 - t) • p₁ + t • q₁ - p₂ := by dsimp only [d₁]; module
        _ = (1 - s) • p₂ + s • q₂ - p₂ := this
        _ = s • d₂ := by dsimp only [d₂]; module
    have h0 := congrArg (fun v ↦ ⟪perp2 d₂, v⟫) hdiff
    simp only [inner_add_right, inner_smul_right, inner_perp2_self, mul_zero] at h0
    rw [Set.mem_singleton_iff, eq_div_iff hpar]; linarith

private lemma isFiniteUnionOfIoo_segOrArc_notMem (g₁ g₂ : SegOrArc) :
    IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 | g₁.param t ∉ g₂.carrier} := by
  cases g₁ with
  | seg p₁ q₁ hpq₁ =>
      cases g₂ with
      | seg p₂ q₂ hpq₂ =>
          simpa only [SegOrArc.param, SegOrArc.carrier_seg] using
            isFiniteUnionOfIoo_seg_notMem_seg hpq₁ hpq₂
      | arc z r θ₁ θ₂ hr hne hlt =>
          refine isFiniteUnionOfIoo_notMem_of_finite_inter (continuous_segParam p₁ q₁).continuousOn
            (SegOrArc.isClosed_carrier (.arc z r θ₁ θ₂ hr hne hlt)) ?_
          refine (finite_preimage_segParam_sphere (z := z) hpq₁ r).subset fun t ht ↦ ?_
          obtain ⟨u, _, hu⟩ := ht.2
          change segParam p₁ q₁ t ∈ Metric.sphere z r
          have hu' : arcParam z r θ₁ θ₂ u = segParam p₁ q₁ t := hu
          rw [Metric.mem_sphere, dist_eq_norm, ← hu']
          exact norm_arcParam_sub z hr.le θ₁ θ₂ u
  | arc z₁ r₁ α₁ α₂ hr₁ hne₁ hlt₁ =>
      have hinj₁ := arcParam_injOn_Icc z₁ hr₁ hne₁ hlt₁
      cases g₂ with
      | seg p₂ q₂ hpq₂ =>
          refine isFiniteUnionOfIoo_notMem_of_finite_inter
            (continuous_arcParam z₁ r₁ α₁ α₂).continuousOn
            (SegOrArc.isClosed_carrier (.seg p₂ q₂ hpq₂)) ?_
          have hfin_pts : (Metric.sphere z₁ r₁ ∩ segment ℝ p₂ q₂).Finite := by
            refine ((finite_preimage_segParam_sphere (z := z₁) hpq₂ r₁).image
              (segParam p₂ q₂)).subset ?_
            rintro x ⟨hxS, hxSeg⟩
            rw [← segParam_image_Icc p₂ q₂] at hxSeg
            obtain ⟨s, _, rfl⟩ := hxSeg
            exact ⟨s, hxS, rfl⟩
          change {t ∈ Set.Ioo (0 : ℝ) 1 |
            arcParam z₁ r₁ α₁ α₂ t ∈ (SegOrArc.seg p₂ q₂ hpq₂).carrier}.Finite
          refine (hfin_pts.subset ?_).of_finite_image
            (hinj₁.mono fun x hx ↦ Ioo_subset_Icc_self hx.1)
          rintro y ⟨t, ht, rfl⟩
          exact ⟨by
            rw [Metric.mem_sphere, dist_eq_norm]; exact norm_arcParam_sub z₁ hr₁.le α₁ α₂ t,
            by simpa [SegOrArc.carrier_seg] using ht.2⟩
      | arc z₂ r₂ β₁ β₂ hr₂ hne₂ hlt₂ =>
          by_cases hsame : z₁ = z₂ ∧ r₁ = r₂
          · obtain ⟨rfl, rfl⟩ := hsame
            let θ : ℝ → ℝ := fun t ↦ (1 - t) * α₁ + t * α₂
            let lo := min β₁ β₂
            let hi := max β₁ β₂
            have hmem_arc : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
                arcParam z₁ r₁ α₁ α₂ t ∈ (SegOrArc.arc z₁ r₁ β₁ β₂ hr₂ hne₂ hlt₂).carrier ↔
                  ∃ k : ℤ, θ t - 2 * k * Real.pi ∈ Set.Icc lo hi := fun t _ ↦ by
              refine ⟨fun ⟨u, hu, hu_eq⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
              · have hvec := add_left_cancel hu_eq
                have h0 := mul_left_cancel₀ hr₁.ne'
                  (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec)
                have h1 := mul_left_cancel₀ hr₁.ne'
                  (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec)
                obtain ⟨k, hk⟩ := cos_sin_eq_iff_sub_int_two_pi.mp ⟨h0.symm, h1.symm⟩
                have hval : θ t - 2 * k * Real.pi = (1 - u) * β₁ + u * β₂ := by
                  dsimp only [θ]; linarith
                refine ⟨k, hval ▸ ⟨?_, ?_⟩⟩
                · nlinarith [min_le_left β₁ β₂, min_le_right β₁ β₂, hu.1, hu.2]
                · nlinarith [le_max_left β₁ β₂, le_max_right β₁ β₂, hu.1, hu.2]
              · have hβne : β₂ - β₁ ≠ 0 := sub_ne_zero.mpr hne₂.symm
                let u := (θ t - 2 * k * Real.pi - β₁) / (β₂ - β₁)
                have hu_Icc : u ∈ Set.Icc (0 : ℝ) 1 := by
                  rcases lt_or_gt_of_ne hβne with hneg | hpos
                  · have hlo : lo = β₂ := min_eq_right (by linarith)
                    have hhi : hi = β₁ := max_eq_left (by linarith)
                    rw [hlo, hhi] at hk
                    exact ⟨div_nonneg_of_nonpos (by linarith [hk.2]) hneg.le,
                      (div_le_iff_of_neg hneg).mpr (by linarith [hk.1])⟩
                  · have hlo : lo = β₁ := min_eq_left (by linarith)
                    have hhi : hi = β₂ := max_eq_right (by linarith)
                    rw [hlo, hhi] at hk
                    exact ⟨div_nonneg (by linarith [hk.1]) hpos.le,
                      (div_le_one hpos).mpr (by linarith [hk.2])⟩
                refine ⟨u, hu_Icc, ?_⟩
                have hu_ang : (1 - u) * β₁ + u * β₂ = θ t - 2 * k * Real.pi := by
                  dsimp only [u]; field_simp [hβne]; ring
                obtain ⟨hc, hs⟩ := cos_sin_eq_iff_sub_int_two_pi.mpr
                  ⟨k, show θ t - ((1 - u) * β₁ + u * β₂) = 2 * k * Real.pi by linarith⟩
                change arcParam z₁ r₁ β₁ β₂ u = arcParam z₁ r₁ α₁ α₂ t
                rw [arcParam_def, arcParam_def, ← hc, ← hs]
            let K : ℕ := Nat.ceil ((|α₁| + |α₂| + |lo| + |hi|) / (2 * Real.pi)) + 2
            let KS : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
            have hk_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℤ,
                θ t - 2 * k * Real.pi ∈ Set.Icc lo hi → k ∈ KS := fun t ht k hk ↦ by
              have hθ_abs : |θ t| ≤ |α₁| + |α₂| := by
                have h1 : |(1 - t) * α₁| ≤ |α₁| := by
                  rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
                  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
                have h2 : |t * α₂| ≤ |α₂| := by
                  rw [abs_mul, abs_of_nonneg ht.1.le]
                  exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le
                exact (abs_add_le _ _).trans (add_le_add h1 h2)
              have h2k : |2 * (k : ℝ) * Real.pi| ≤ |α₁| + |α₂| + |lo| + |hi| := by
                have hsub : |θ t - 2 * k * Real.pi| ≤ |lo| + |hi| := abs_le.mpr
                  ⟨by linarith [hk.1, neg_abs_le lo, abs_nonneg hi],
                   by linarith [hk.2, le_abs_self hi, abs_nonneg lo]⟩
                have htri := abs_sub (θ t) (θ t - 2 * (k : ℝ) * Real.pi)
                rw [show θ t - (θ t - 2 * (k : ℝ) * Real.pi) = 2 * (k : ℝ) * Real.pi by ring]
                  at htri
                linarith
              have hk_le : |(k : ℝ)| ≤ (K : ℝ) := by
                have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
                have h1 : |(k : ℝ)| ≤ (|α₁| + |α₂| + |lo| + |hi|) / (2 * Real.pi) := by
                  rw [le_div_iff₀ hpos]
                  rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
                    abs_of_pos Real.pi_pos] at h2k
                  linarith
                have h2 := Nat.le_ceil ((|α₁| + |α₂| + |lo| + |hi|) / (2 * Real.pi))
                have h3 : (Nat.ceil ((|α₁| + |α₂| + |lo| + |hi|) / (2 * Real.pi)) : ℝ) ≤ (K : ℝ) :=
                  by exact_mod_cast (by omega : _ ≤ K)
                linarith
              have h1 := abs_le.mp hk_le
              exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
            have hstep : ∀ s : Finset ℤ, IsFiniteUnionOfIoo
                {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ k ∈ s, θ t - 2 * k * Real.pi ∉ Set.Icc lo hi} := by
              intro s
              induction s using Finset.induction_on with
              | empty => convert isFiniteUnionOfIoo_Ioo 0 1; simp
              | @insert k s _ ih =>
                  have hαne : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr hne₁.symm
                  have hk_one : IsFiniteUnionOfIoo
                      {t ∈ Set.Ioo (0 : ℝ) 1 | θ t - 2 * k * Real.pi ∉ Set.Icc lo hi} := by
                    have hrew : {t ∈ Set.Ioo (0 : ℝ) 1 | θ t - 2 * k * Real.pi ∉ Set.Icc lo hi} =
                        {t ∈ Set.Ioo (0 : ℝ) 1 |
                          (α₁ - 2 * k * Real.pi) + (α₂ - α₁) * t ∉ Set.Icc lo hi} := by
                      ext t; simp only [Set.mem_ofPred_eq]
                      rw [show θ t - 2 * k * Real.pi = (α₁ - 2 * k * Real.pi) + (α₂ - α₁) * t by
                        dsimp only [θ]; ring]
                    rw [hrew]; exact isFiniteUnionOfIoo_affine_notMem_Icc hαne
                  have heq : {t ∈ Set.Ioo (0 : ℝ) 1 |
                        ∀ j ∈ insert k s, θ t - 2 * j * Real.pi ∉ Set.Icc lo hi} =
                      {t ∈ Set.Ioo (0 : ℝ) 1 | θ t - 2 * k * Real.pi ∉ Set.Icc lo hi} ∩
                        {t ∈ Set.Ioo (0 : ℝ) 1 |
                          ∀ j ∈ s, θ t - 2 * j * Real.pi ∉ Set.Icc lo hi} := by
                    ext t; simp only [mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert,
                      forall_eq_or_imp]
                    tauto
                  rw [heq]; exact hk_one.inter ih
            change IsFiniteUnionOfIoo {t ∈ Set.Ioo (0 : ℝ) 1 |
              arcParam z₁ r₁ α₁ α₂ t ∉ (SegOrArc.arc z₁ r₁ β₁ β₂ hr₂ hne₂ hlt₂).carrier}
            have heq : {t ∈ Set.Ioo (0 : ℝ) 1 |
                  arcParam z₁ r₁ α₁ α₂ t ∉ (SegOrArc.arc z₁ r₁ β₁ β₂ hr₂ hne₂ hlt₂).carrier} =
                {t ∈ Set.Ioo (0 : ℝ) 1 | ∀ k ∈ KS, θ t - 2 * k * Real.pi ∉ Set.Icc lo hi} := by
              ext t; simp only [Set.mem_ofPred_eq]
              refine and_congr_right fun ht ↦ ?_
              rw [hmem_arc t ht]; push Not
              exact ⟨fun h k _ ↦ h k, fun h k hk ↦ h k (hk_bound t ht k hk) hk⟩
            rw [heq]; exact hstep KS
          · have hne_circ : z₁ ≠ z₂ ∨ r₁ ≠ r₂ := by tauto
            refine isFiniteUnionOfIoo_notMem_of_finite_inter
              (continuous_arcParam z₁ r₁ α₁ α₂).continuousOn
              (SegOrArc.isClosed_carrier (.arc z₂ r₂ β₁ β₂ hr₂ hne₂ hlt₂)) ?_
            change {t ∈ Set.Ioo (0 : ℝ) 1 |
              arcParam z₁ r₁ α₁ α₂ t ∈ (SegOrArc.arc z₂ r₂ β₁ β₂ hr₂ hne₂ hlt₂).carrier}.Finite
            refine ((finite_inter_spheres hne_circ).subset ?_).of_finite_image
              (hinj₁.mono fun x hx ↦ Ioo_subset_Icc_self hx.1)
            rintro y ⟨t, ht, rfl⟩
            obtain ⟨u, _, hu⟩ := ht.2
            have hu' : arcParam z₂ r₂ β₁ β₂ u = arcParam z₁ r₁ α₁ α₂ t := hu
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_sphere, dist_eq_norm]
              exact norm_arcParam_sub z₁ hr₁.le α₁ α₂ t
            · rw [Metric.mem_sphere, dist_eq_norm, ← hu']
              exact norm_arcParam_sub z₂ hr₂.le β₁ β₂ u

/-- Direct `(A1)` verification for a concrete map `γMap` assigning a `SegOrArc` parametrization to
each member of a curve family `𝒞`. -/
theorem curveClassCondition_of_segOrArc {𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2)))}
    {γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hrep : ∀ C ∈ 𝒞, ∃ g : SegOrArc, g.carrier = C ∧ γMap C = g.param) :
    CurveClassCondition 𝒞 γMap := by
  rw [curveClassCondition_iff]
  intro C hC
  obtain ⟨gC, hgC_car, hgC_par⟩ := hrep C hC
  rw [hgC_par]
  refine ⟨gC.continuousOn_param, hgC_car, ?_, fun D hD ↦ ?_⟩
  · have hempty : {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ InjectiveAtOn gC.param (Set.Ioo 0 1) t} = ∅ :=
      eq_empty_of_forall_notMem fun t ht ↦ ht.2 ((injectiveAtOn_iff _ _ _).mpr fun s hs heq ↦
        gC.injOn_param (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht.1) heq)
    rw [hempty]; exact Set.finite_empty
  · obtain ⟨gD, hgD_car, _⟩ := hrep D hD
    rw [← hgD_car]
    exact isFiniteUnionOfIoo_segOrArc_notMem gC gD

/-- Appendix D Remark 1 (`0_main.tex:2323-2325`): any family of non-degenerate planar line segments
and proper circular arcs satisfies curve-class condition `(A1)`. -/
theorem exists_curveClass_segments_and_arcs {ι : Type*} (f : ι → SegOrArc) :
    ∃ γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2),
      CurveClassCondition (Set.range fun i ↦ (f i).carrier) γMap ∧
      ∀ i : ι, ∃ j : ι, (f j).carrier = (f i).carrier ∧ γMap (f i).carrier = (f j).param := by
  classical
  let 𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))) := Set.range fun i ↦ (f i).carrier
  let γMap : Set (EuclideanSpace ℝ (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2) := fun C ↦
    if h : C ∈ 𝒞 then (f h.choose).param else fun _ ↦ 0
  refine ⟨γMap, curveClassCondition_of_segOrArc fun C hC ↦
    ⟨f hC.choose, hC.choose_spec, dite_eq_left hC⟩, fun i ↦ ?_⟩
  have hmem : (f i).carrier ∈ 𝒞 := ⟨i, rfl⟩
  exact ⟨hmem.choose, hmem.choose_spec, dite_eq_left hmem⟩

/-! ### Section 2: Planar Jordan Inside/Outside, Circular Caps, and Side Dichotomy -/

/-- Bounded interior region of a planar set `J ⊆ ℝ²` transported from `TauCeti.jordanInside`. -/
def jordanInside2 (J : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  euc2EquivComplex.symm '' TauCeti.jordanInside (euc2EquivComplex '' J)

/-- Unbounded exterior region of a planar set `J ⊆ ℝ²` transported from `TauCeti.jordanOutside`. -/
def jordanOutside2 (J : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  euc2EquivComplex.symm '' TauCeti.jordanOutside (euc2EquivComplex '' J)

theorem jordanInside2_def (J : Set (EuclideanSpace ℝ (Fin 2))) :
    jordanInside2 J = euc2EquivComplex.symm '' TauCeti.jordanInside (euc2EquivComplex '' J) := by
  rw [jordanInside2]

theorem jordanOutside2_def (J : Set (EuclideanSpace ℝ (Fin 2))) :
    jordanOutside2 J = euc2EquivComplex.symm '' TauCeti.jordanOutside (euc2EquivComplex '' J) := by
  rw [jordanOutside2]

@[simp]
theorem mem_jordanInside2_iff {J : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ jordanInside2 J ↔ euc2EquivComplex x ∈ TauCeti.jordanInside (euc2EquivComplex '' J) := by
  rw [jordanInside2_def, Set.mem_image]
  refine ⟨fun ⟨w, hw, hwx⟩ ↦ ?_,
    fun hx ↦ ⟨euc2EquivComplex x, hx, euc2EquivComplex.symm_apply_apply x⟩⟩
  rw [← hwx, euc2EquivComplex.apply_symm_apply]; exact hw

@[simp]
theorem mem_jordanOutside2_iff {J : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ jordanOutside2 J ↔ euc2EquivComplex x ∈ TauCeti.jordanOutside (euc2EquivComplex '' J) := by
  rw [jordanOutside2_def, Set.mem_image]
  refine ⟨fun ⟨w, hw, hwx⟩ ↦ ?_,
    fun hx ↦ ⟨euc2EquivComplex x, hx, euc2EquivComplex.symm_apply_apply x⟩⟩
  rw [← hwx, euc2EquivComplex.apply_symm_apply]; exact hw

theorem disjoint_jordanInside2_jordanOutside2 (J : Set (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (jordanInside2 J) (jordanOutside2 J) :=
  Set.disjoint_left.mpr fun _ hxI hxO ↦
    Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _)
      (mem_jordanInside2_iff.mp hxI) (mem_jordanOutside2_iff.mp hxO)

theorem disjoint_jordanInside2_self (J : Set (EuclideanSpace ℝ (Fin 2))) :
    Disjoint (jordanInside2 J) J :=
  Set.disjoint_left.mpr fun x hxI hxJ ↦
    (TauCeti.mem_jordanInside_iff.mp (mem_jordanInside2_iff.mp hxI)).2 ⟨x, hxJ, rfl⟩

theorem disjoint_self_jordanOutside2 (J : Set (EuclideanSpace ℝ (Fin 2))) :
    Disjoint J (jordanOutside2 J) :=
  Set.disjoint_left.mpr fun x hxJ hxO ↦
    Set.disjoint_left.mp (TauCeti.disjoint_self_jordanOutside (euc2EquivComplex '' J))
      ⟨x, hxJ, rfl⟩ (mem_jordanOutside2_iff.mp hxO)

theorem jordanInside2_union_jordanOutside2 (J : Set (EuclideanSpace ℝ (Fin 2))) :
    jordanInside2 J ∪ jordanOutside2 J = Jᶜ := by
  ext x
  simp only [mem_union, mem_jordanInside2_iff, mem_jordanOutside2_iff, mem_compl_iff]
  have h := Set.ext_iff.mp (TauCeti.jordanInside_union_jordanOutside (euc2EquivComplex '' J))
    (euc2EquivComplex x)
  rw [mem_union, mem_compl_iff, euc2EquivComplex.injective.mem_set_image] at h
  exact h

theorem jordanInside2_union_self_union_jordanOutside2 (J : Set (EuclideanSpace ℝ (Fin 2))) :
    jordanInside2 J ∪ J ∪ jordanOutside2 J = Set.univ := by
  ext x
  simp only [mem_union, mem_univ, iff_true]
  by_cases hx : x ∈ J
  · exact Or.inl (Or.inr hx)
  · have h : x ∈ jordanInside2 J ∪ jordanOutside2 J :=
      (jordanInside2_union_jordanOutside2 J).symm ▸ hx
    rcases h with hI | hO
    · exact Or.inl (Or.inl hI)
    · exact Or.inr hO

private lemma isJordanCurve_euc2_iff {J : Set (EuclideanSpace ℝ (Fin 2))} :
    TauCeti.IsJordanCurve (euc2EquivComplex '' J) ↔ TauCeti.IsJordanCurve J :=
  TauCeti.isJordanCurve_image_homeomorph_iff euc2EquivComplex.toHomeomorph

theorem isOpen_jordanInside2 {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) : IsOpen (jordanInside2 J) :=
  euc2EquivComplex.symm.toHomeomorph.isOpen_image.mpr
    (isJordanCurve_euc2_iff.mpr hJ).isOpen_jordanInside

theorem isOpen_jordanOutside2 {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) : IsOpen (jordanOutside2 J) :=
  euc2EquivComplex.symm.toHomeomorph.isOpen_image.mpr
    (isJordanCurve_euc2_iff.mpr hJ).isOpen_jordanOutside

theorem isBounded_jordanInside2 {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) : IsBounded (jordanInside2 J) :=
  (TauCeti.isBounded_image_homeomorph_of_properSpace
    euc2EquivComplex.symm.toHomeomorph).mpr (isJordanCurve_euc2_iff.mpr hJ).isBounded_jordanInside

theorem not_isBounded_jordanOutside2 {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) : ¬ IsBounded (jordanOutside2 J) := fun hb ↦
  (isJordanCurve_euc2_iff.mpr hJ).not_isBounded_jordanOutside
    ((TauCeti.isBounded_image_homeomorph_of_properSpace
      euc2EquivComplex.symm.toHomeomorph).mp hb)

theorem isConnected_jordanInside2 {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) : IsConnected (jordanInside2 J) :=
  (isJordanCurve_euc2_iff.mpr hJ).isConnected_jordanInside.image _
    euc2EquivComplex.symm.continuous.continuousOn

theorem isConnected_jordanOutside2 {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) : IsConnected (jordanOutside2 J) :=
  (isJordanCurve_euc2_iff.mpr hJ).isConnected_jordanOutside.image _
    euc2EquivComplex.symm.continuous.continuousOn

theorem frontier_jordanInside2 {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) : frontier (jordanInside2 J) = J := by
  have h1 := euc2EquivComplex.symm.toHomeomorph.image_frontier
    (TauCeti.jordanInside (euc2EquivComplex '' J))
  rw [(isJordanCurve_euc2_iff.mpr hJ).frontier_jordanInside] at h1
  change frontier (euc2EquivComplex.symm.toHomeomorph ''
    TauCeti.jordanInside (euc2EquivComplex '' J)) = J
  rw [← h1]
  simpa using euc2EquivComplex.toHomeomorph.symm_image_image J

theorem frontier_jordanOutside2 {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) : frontier (jordanOutside2 J) = J := by
  have h1 := euc2EquivComplex.symm.toHomeomorph.image_frontier
    (TauCeti.jordanOutside (euc2EquivComplex '' J))
  rw [(isJordanCurve_euc2_iff.mpr hJ).frontier_jordanOutside] at h1
  change frontier (euc2EquivComplex.symm.toHomeomorph ''
    TauCeti.jordanOutside (euc2EquivComplex '' J)) = J
  rw [← h1]
  simpa using euc2EquivComplex.toHomeomorph.symm_image_image J

theorem subset_jordanInside2_or_jordanOutside2 {J S : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) (hS : IsPreconnected S) (hdisj : Disjoint S J) :
    S ⊆ jordanInside2 J ∨ S ⊆ jordanOutside2 J :=
  hS.subset_or_subset (isOpen_jordanInside2 hJ) (isOpen_jordanOutside2 hJ)
    (disjoint_jordanInside2_jordanOutside2 J)
    (jordanInside2_union_jordanOutside2 J ▸ hdisj.subset_compl_right)

/-- Inner circular cap `B(x, ρ) ∩ B(z, R)` on the inside of circle `S(z, R)` near `x`. -/
def innerCap (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball x ρ ∩ Metric.ball z R

/-- Outer circular cap `B(x, ρ) \ closedBall z R` on the outside of circle `S(z, R)` near `x`. -/
def outerCap (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball x ρ \ Metric.closedBall z R

/-- Open half-disk `{y ∈ B(x, ρ) | 0 < ⟪y - x, n⟫}` on the `+n` side of a line through `x`. -/
def halfDisk (x n : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y ∈ Metric.ball x ρ | 0 < ⟪y - x, n⟫}

theorem innerCap_def (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (ρ : ℝ) : innerCap z R x ρ = Metric.ball x ρ ∩ Metric.ball z R := by
  rw [innerCap]

theorem outerCap_def (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (ρ : ℝ) : outerCap z R x ρ = Metric.ball x ρ \ Metric.closedBall z R := by
  rw [outerCap]

theorem halfDisk_def (x n : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    halfDisk x n ρ = {y ∈ Metric.ball x ρ | 0 < ⟪y - x, n⟫} := by
  rw [halfDisk]

@[simp]
theorem mem_innerCap_iff {z x y : EuclideanSpace ℝ (Fin 2)} {R ρ : ℝ} :
    y ∈ innerCap z R x ρ ↔ y ∈ Metric.ball x ρ ∧ y ∈ Metric.ball z R := by
  rw [innerCap_def, Set.mem_inter_iff]

@[simp]
theorem mem_outerCap_iff {z x y : EuclideanSpace ℝ (Fin 2)} {R ρ : ℝ} :
    y ∈ outerCap z R x ρ ↔ y ∈ Metric.ball x ρ ∧ y ∉ Metric.closedBall z R := by
  rw [outerCap_def, Set.mem_sdiff]

@[simp]
theorem mem_halfDisk_iff {x n y : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} :
    y ∈ halfDisk x n ρ ↔ y ∈ Metric.ball x ρ ∧ 0 < ⟪y - x, n⟫ := by
  rw [halfDisk_def]; rfl

theorem isOpen_innerCap (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (ρ : ℝ) : IsOpen (innerCap z R x ρ) :=
  Metric.isOpen_ball.inter Metric.isOpen_ball

theorem isOpen_outerCap (z : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (ρ : ℝ) : IsOpen (outerCap z R x ρ) :=
  Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

theorem isOpen_halfDisk (x n : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : IsOpen (halfDisk x n ρ) := by
  have heq : halfDisk x n ρ = Metric.ball x ρ ∩ {y | (0 : ℝ) < ⟪y - x, n⟫} := rfl
  rw [heq]
  exact Metric.isOpen_ball.inter (isOpen_lt continuous_const
    ((continuous_id.sub continuous_const).inner continuous_const))

theorem isConnected_halfDisk (x : EuclideanSpace ℝ (Fin 2)) {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) : IsConnected (halfDisk x n ρ) := by
  refine ⟨⟨x + (ρ / 2) • n, ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (half_pos hρ).le, hn, mul_one]; linarith
  · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    linarith
  · have hhalf : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | (0 : ℝ) < ⟪y - x, n⟫} := by
      intro u hu v hv a b ha hb hab
      have hsub : a • u + b • v - x = a • (u - x) + b • (v - x) := by
        calc a • u + b • v - x = a • u + b • v - (a + b) • x := by rw [hab, one_smul]
          _ = a • (u - x) + b • (v - x) := by module
      change (0 : ℝ) < ⟪a • u + b • v - x, n⟫
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hu' : (0 : ℝ) < ⟪u - x, n⟫ := hu
      have hv' : (0 : ℝ) < ⟪v - x, n⟫ := hv
      rcases ha.eq_or_lt with rfl | hap
      · have hb1 : b = 1 := by linarith
        rw [hb1, one_mul, zero_mul, zero_add]; exact hv'
      · nlinarith [mul_pos hap hu', mul_nonneg hb hv'.le]
    have heq : halfDisk x n ρ = Metric.ball x ρ ∩ {y | (0 : ℝ) < ⟪y - x, n⟫} := rfl
    exact (heq ▸ (convex_ball x ρ).inter hhalf).isPreconnected

theorem isConnected_innerCap {z x : EuclideanSpace ℝ (Fin 2)} {R ρ : ℝ} (hR : 0 < R)
    (hx : ‖x - z‖ = R) (hρ : 0 < ρ) (hρR : ρ < R) : IsConnected (innerCap z R x ρ) := by
  set u := R⁻¹ • (x - z)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, hx, inv_mul_cancel₀ hR.ne']
  refine ⟨⟨x - (ρ / 2) • u, ?_, ?_⟩, ((convex_ball x ρ).inter (convex_ball z R)).isPreconnected⟩
  · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (half_pos hρ).le, hu, mul_one]; linarith
  · have hsub : x - (ρ / 2) • u - z = (R - ρ / 2) • u := by
      dsimp only [u]
      have hxz : x - z = R • (R⁻¹ • (x - z)) := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      calc x - (ρ / 2) • (R⁻¹ • (x - z)) - z = (x - z) - (ρ / 2) • (R⁻¹ • (x - z)) := by abel
        _ = R • (R⁻¹ • (x - z)) - (ρ / 2) • (R⁻¹ • (x - z)) := by rw [← hxz]
        _ = (R - ρ / 2) • (R⁻¹ • (x - z)) := by module
    rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by linarith), hu,
      mul_one]; linarith

theorem isConnected_outerCap {z x : EuclideanSpace ℝ (Fin 2)} {R ρ : ℝ} (hR : 0 < R)
    (hx : ‖x - z‖ = R) (hρ : 0 < ρ) : IsConnected (outerCap z R x ρ) := by
  set e₁ := R⁻¹ • (x - z)
  set e₂ := perp2 e₁
  have he₁ : ‖e₁‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, hx, inv_mul_cancel₀ hR.ne']
  have hx_eq : x = z + R • e₁ := by
    have : x - z = R • e₁ := by dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    exact eq_add_of_sub_eq' this
  let p₀ := z + (R + ρ / 2) • e₁
  have hp₀ : p₀ ∈ outerCap z R x ρ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show p₀ - x = (ρ / 2) • e₁ by dsimp only [p₀]; rw [hx_eq]; module,
        norm_smul, Real.norm_of_nonneg (half_pos hρ).le, he₁, mul_one]; linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith), he₁, mul_one]; linarith
  suffices hpc : IsPathConnected (outerCap z R x ρ) from hpc.isConnected
  refine ⟨p₀, hp₀, fun y hy ↦ ?_⟩
  have hy_ball : ‖y - x‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy.1
  have hy_out : R < ‖y - z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy.2
  set s := ‖y - z‖
  have hs_pos : 0 < s := hR.trans hy_out
  set u := s⁻¹ • (y - z)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs_pos.le, inv_mul_cancel₀ hs_pos.ne']
  have hy_eq : y = z + s • u := by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, add_sub_cancel]
  set δ := min (ρ / 2) ((s - R) / 2)
  have hδ : 0 < δ := lt_min (half_pos hρ) (half_pos (sub_pos.mpr hy_out))
  have hδ_le_ρ : δ ≤ ρ / 2 := min_le_left _ _
  have hδ_lt_sR : δ < s - R := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hy_out))
  let q₁ := z + (R + δ) • u
  have hinner_le : ⟪u, e₁⟫ ≤ 1 := by
    calc ⟪u, e₁⟫ ≤ |⟪u, e₁⟫| := le_abs_self _
      _ ≤ ‖u‖ * ‖e₁‖ := abs_real_inner_le_norm u e₁
      _ = 1 := by rw [hu, he₁, mul_one]
  have hdist_sq : ∀ r : ℝ, ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 →
      ‖z + r • w - x‖ ^ 2 = r ^ 2 + R ^ 2 - 2 * r * R * ⟪w, e₁⟫ := fun r w hw ↦ by
    have hsub : z + r • w - x = r • w - R • e₁ := by rw [hx_eq]; abel
    have h1 : ‖r • w‖ = |r| := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
    have h2 : ‖R • e₁‖ = |R| := by rw [norm_smul, he₁, mul_one, Real.norm_eq_abs]
    rw [hsub, norm_sub_sq_real, h1, h2, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hseg1 : segment ℝ q₁ y ⊆ outerCap z R x ρ := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    set r := a * (R + δ) + b * s
    have hw_eq : a • q₁ + b • y = z + r • u := by
      dsimp only [q₁, r]; rw [hy_eq]
      calc a • (z + (R + δ) • u) + b • (z + s • u) = (a + b) • z + (a * (R + δ) + b * s) • u := by
            module
        _ = z + (a * (R + δ) + b * s) • u := by rw [hab, one_smul]
    have hr_ge : R + δ ≤ r := by nlinarith
    have hr_le : r ≤ s := by nlinarith
    rw [hw_eq]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsq_le : ‖z + r • u - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
        rw [hdist_sq r u hu, hy_eq, hdist_sq s u hu]
        have hpos_sr : 0 ≤ s + r - 2 * R * ⟪u, e₁⟫ := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hr_le) hpos_sr]
      exact lt_of_pow_lt_pow_left₀ 2 hρ.le
        (hsq_le.trans_lt (pow_lt_pow_left₀ hy_ball (norm_nonneg _) two_ne_zero))
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith), hu, mul_one]; linarith
  have hj1 : JoinedIn (outerCap z R x ρ) y q₁ := (JoinedIn.of_segment_subset hseg1).symm
  let q₂ := z + (R + δ) • e₁
  set c := ⟪u, e₁⟫
  set d := ⟪u, e₂⟫
  have hu_cd : u = c • e₁ + d • e₂ := decomp_perp2 he₁ u
  set α := Complex.arg (⟨c, d⟩ : ℂ)
  have hcd_norm : ‖(⟨c, d⟩ : ℂ)‖ = 1 := by
    have hsq := congrArg (fun w ↦ ‖w‖ ^ 2) hu_cd
    rw [hu, one_pow, norm_sq_lincomb_perp2 he₁] at hsq
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp only
    rw [← sq, ← sq, ← hsq, Real.sqrt_one]
  have hcos_α : Real.cos α = c := by
    have h := Complex.cos_arg (show (⟨c, d⟩ : ℂ) ≠ 0 by intro h0; simp [h0] at hcd_norm)
    simpa [α, hcd_norm] using h
  have hsin_α : Real.sin α = d := by
    have h := Complex.sin_arg (⟨c, d⟩ : ℂ)
    simpa [α, hcd_norm] using h
  have hα_abs : |α| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  let γ₂ : Path q₁ q₂ :=
    { toFun := fun t ↦ z + (R + δ) • (Real.cos ((1 - (t : ℝ)) * α) • e₁ +
        Real.sin ((1 - (t : ℝ)) * α) • e₂)
      continuous_toFun := by
        have h1 : Continuous (fun t : unitInterval ↦ (1 - (t : ℝ)) * α) :=
          (continuous_const.sub continuous_subtype_val).mul continuous_const
        have h2 : Continuous (fun t : unitInterval ↦ Real.cos ((1 - (t : ℝ)) * α) • e₁) :=
          (Real.continuous_cos.comp h1).smul continuous_const
        have h3 : Continuous (fun t : unitInterval ↦ Real.sin ((1 - (t : ℝ)) * α) • e₂) :=
          (Real.continuous_sin.comp h1).smul continuous_const
        exact continuous_const.add ((h2.add h3).const_smul (R + δ))
      source' := by simp [q₁, hcos_α, hsin_α, ← hu_cd]
      target' := by simp [q₂] }
  have hj2 : JoinedIn (outerCap z R x ρ) q₁ q₂ := ⟨γ₂, fun t ↦ by
    set θ := (1 - (t : ℝ)) * α
    set w := Real.cos θ • e₁ + Real.sin θ • e₂
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [norm_sq_lincomb_perp2 he₁]; exact Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg w]
    have hw_in : ⟪w, e₁⟫ = Real.cos θ := by
      have he₁_in : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
      have he₂_in : ⟪e₂, e₁⟫ = 0 := inner_perp2_self e₁
      dsimp only [w]
      rw [inner_add_left, real_inner_smul_left e₁ e₁ (Real.cos θ),
        real_inner_smul_left e₂ e₁ (Real.sin θ), he₁_in, he₂_in]
      ring
    have hcos_ge : c ≤ Real.cos θ := by
      rw [← hcos_α, ← Real.cos_abs α, ← Real.cos_abs θ]
      have hθ_le : |θ| ≤ |α| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [t.2.1])
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hα_abs hθ_le
    have hq₁_in : q₁ ∈ outerCap z R x ρ := hseg1 (left_mem_segment ℝ q₁ y)
    have hq₁_ball : ‖q₁ - x‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hq₁_in.1
    change z + (R + δ) • w ∈ outerCap z R x ρ
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsq_le : ‖z + (R + δ) • w - x‖ ^ 2 ≤ ‖q₁ - x‖ ^ 2 := by
        rw [hdist_sq (R + δ) w hw_norm, hw_in, hdist_sq (R + δ) u hu]
        nlinarith [mul_pos (by linarith : 0 < R + δ) hR]
      exact lt_of_pow_lt_pow_left₀ 2 hρ.le
        (hsq_le.trans_lt (pow_lt_pow_left₀ hq₁_ball (norm_nonneg _) two_ne_zero))
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith), hw_norm, mul_one]; linarith⟩
  have hseg3 : segment ℝ q₂ p₀ ⊆ outerCap z R x ρ := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    set r := a * δ + b * (ρ / 2)
    have hw_eq : a • q₂ + b • p₀ = z + (R + r) • e₁ := by
      dsimp only [q₂, p₀, r]
      calc a • (z + (R + δ) • e₁) + b • (z + (R + ρ / 2) • e₁)
          = (a + b) • z + ((a + b) * R + (a * δ + b * (ρ / 2))) • e₁ := by module
        _ = z + (R + (a * δ + b * (ρ / 2))) • e₁ := by rw [hab, one_smul, one_mul]
    have hr_pos : 0 < r := by
      rcases ha.eq_or_lt with rfl | hap
      · have hb1 : b = 1 := by linarith
        dsimp only [r]; rw [hb1]; linarith
      · dsimp only [r]; nlinarith [mul_pos hap hδ, mul_nonneg hb (half_pos hρ).le]
    have hr_le : r ≤ ρ / 2 := by
      dsimp only [r]; nlinarith [mul_le_mul_of_nonneg_left hδ_le_ρ ha]
    rw [hw_eq]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show z + (R + r) • e₁ - x = r • e₁ by rw [hx_eq]; module,
        norm_smul, Real.norm_of_nonneg hr_pos.le, he₁, mul_one]; linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by linarith), he₁, mul_one]; linarith
  exact (hj1.trans (hj2.trans (JoinedIn.of_segment_subset hseg3))).symm

private lemma exists_mem_ball_not_sphere {z y : EuclideanSpace ℝ (Fin 2)} {R r : ℝ} (hR : 0 < R)
    (hr : 0 < r) : ∃ w ∈ Metric.ball y r, w ∉ Metric.sphere z R := by
  by_cases hy : y ∈ Metric.sphere z R
  · have hyz : ‖y - z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
    have hne : y - z ≠ 0 := by intro h0; rw [h0, norm_zero] at hyz; linarith
    let w := y + (r / 2) • (‖y - z‖⁻¹ • (y - z))
    refine ⟨w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show w - y = (r / 2) • (‖y - z‖⁻¹ • (y - z)) by
        dsimp only [w]; abel, norm_smul, Real.norm_of_nonneg (half_pos hr).le, norm_smul, norm_inv,
        norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne), mul_one]; linarith
    · rw [Metric.mem_sphere, dist_eq_norm]
      have hsub : w - z = (1 + (r / 2) * R⁻¹) • (y - z) := by
        dsimp only [w]; rw [hyz]
        calc y + (r / 2) • (R⁻¹ • (y - z)) - z = (y - z) + ((r / 2) * R⁻¹) • (y - z) := by
              rw [smul_smul]; abel
          _ = (1 + (r / 2) * R⁻¹) • (y - z) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hyz, add_mul, one_mul, mul_assoc,
        inv_mul_cancel₀ hR.ne', mul_one]
      linarith
  · exact ⟨y, Metric.mem_ball_self hr, hy⟩

/-- Two-sided Jordan separation along a circular arc: if `J` is a Jordan curve containing `x` on
`S(z, R)` and `J ∩ B(x, ρ) ⊆ S(z, R)`, then one of `innerCap` and `outerCap` lies in
`jordanInside2 J` and the other lies in `jordanOutside2 J`. -/
theorem jordan_arc_side_dichotomy {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) {z x : EuclideanSpace ℝ (Fin 2)} {R ρ : ℝ}
    (hR : 0 < R) (hx : ‖x - z‖ = R) (hxJ : x ∈ J) (hρ : 0 < ρ) (hρR : ρ < R)
    (hloc : J ∩ Metric.ball x ρ ⊆ Metric.sphere z R) :
    (innerCap z R x ρ ⊆ jordanInside2 J ∧ outerCap z R x ρ ⊆ jordanOutside2 J) ∨
      (innerCap z R x ρ ⊆ jordanOutside2 J ∧ outerCap z R x ρ ⊆ jordanInside2 J) := by
  have hdisj_in : Disjoint (innerCap z R x ρ) J := Set.disjoint_left.mpr fun y hy hyJ ↦ by
    have hsp : ‖y - z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hloc ⟨hyJ, hy.1⟩
    have hlt : ‖y - z‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
    linarith
  have hdisj_out : Disjoint (outerCap z R x ρ) J := Set.disjoint_left.mpr fun y hy hyJ ↦ by
    have hsp : ‖y - z‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hloc ⟨hyJ, hy.1⟩
    have hgt : R < ‖y - z‖ := by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy.2
    linarith
  have hcontra : ∀ (U V : Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen U → Disjoint U V → x ∈ closure U →
      innerCap z R x ρ ⊆ V → outerCap z R x ρ ⊆ V → False := fun U V hU hUV hxU hIn hOut ↦ by
    obtain ⟨y, hyU, hyB⟩ := Metric.mem_closure_iff.mp hxU ρ hρ
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (hU.inter Metric.isOpen_ball) y
      ⟨hyU, by rwa [Metric.mem_ball, dist_comm]⟩
    obtain ⟨w, hwB, hwS⟩ := exists_mem_ball_not_sphere (z := z) hR hr
    obtain ⟨hwU, hw_x⟩ := hr_sub hwB
    have hwV : w ∈ V := by
      by_cases hle : w ∈ Metric.closedBall z R
      · refine hIn ⟨hw_x, ?_⟩
        rw [Metric.mem_ball]
        exact (Metric.mem_closedBall.mp hle).lt_of_ne (Metric.mem_sphere.not.mp hwS)
      · exact hOut ⟨hw_x, hle⟩
    exact Set.disjoint_left.mp hUV hwU hwV
  have hx_clO : x ∈ closure (jordanOutside2 J) :=
    frontier_subset_closure (by rwa [frontier_jordanOutside2 hJ])
  have hx_clI : x ∈ closure (jordanInside2 J) :=
    frontier_subset_closure (by rwa [frontier_jordanInside2 hJ])
  rcases subset_jordanInside2_or_jordanOutside2 hJ
      (isConnected_innerCap hR hx hρ hρR).isPreconnected hdisj_in with hIn_I | hIn_O
  · rcases subset_jordanInside2_or_jordanOutside2 hJ
        (isConnected_outerCap hR hx hρ).isPreconnected hdisj_out with hOut_I | hOut_O
    · exact (hcontra _ _ (isOpen_jordanOutside2 hJ) (disjoint_jordanInside2_jordanOutside2 J).symm
        hx_clO hIn_I hOut_I).elim
    · exact Or.inl ⟨hIn_I, hOut_O⟩
  · rcases subset_jordanInside2_or_jordanOutside2 hJ
        (isConnected_outerCap hR hx hρ).isPreconnected hdisj_out with hOut_I | hOut_O
    · exact Or.inr ⟨hIn_O, hOut_I⟩
    · exact (hcontra _ _ (isOpen_jordanInside2 hJ) (disjoint_jordanInside2_jordanOutside2 J)
        hx_clI hIn_O hOut_O).elim

/-- Two-sided Jordan separation along a straight line through `x` with unit normal `n`: if
`J ∩ B(x, ρ) ⊆ {y | ⟪y - x, n⟫ = 0}`, then one of `halfDisk x n ρ` and `halfDisk x (-n) ρ` lies in
`jordanInside2 J` and the other lies in `jordanOutside2 J`. -/
theorem jordan_seg_side_dichotomy {J : Set (EuclideanSpace ℝ (Fin 2))}
    (hJ : TauCeti.IsJordanCurve J) {x n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1)
    (hxJ : x ∈ J) {ρ : ℝ} (hρ : 0 < ρ)
    (hloc : ∀ y ∈ J ∩ Metric.ball x ρ, ⟪y - x, n⟫ = 0) :
    (halfDisk x n ρ ⊆ jordanInside2 J ∧ halfDisk x (-n) ρ ⊆ jordanOutside2 J) ∨
      (halfDisk x n ρ ⊆ jordanOutside2 J ∧ halfDisk x (-n) ρ ⊆ jordanInside2 J) := by
  have hdisj_pos : Disjoint (halfDisk x n ρ) J := Set.disjoint_left.mpr fun y hy hyJ ↦
    (hloc y ⟨hyJ, hy.1⟩ ▸ hy.2).false
  have hdisj_neg : Disjoint (halfDisk x (-n) ρ) J := Set.disjoint_left.mpr fun y hy hyJ ↦ by
    have h0 : ⟪y - x, -n⟫ = 0 := by rw [inner_neg_right, hloc y ⟨hyJ, hy.1⟩, neg_zero]
    exact (h0 ▸ hy.2).false
  have hcontra : ∀ (U V : Set (EuclideanSpace ℝ (Fin 2))),
      IsOpen U → Disjoint U V → x ∈ closure U →
      halfDisk x n ρ ⊆ V → halfDisk x (-n) ρ ⊆ V → False := fun U V hU hUV hxU hPos hNeg ↦ by
    obtain ⟨y, hyU, hyB⟩ := Metric.mem_closure_iff.mp hxU ρ hρ
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (hU.inter Metric.isOpen_ball) y
      ⟨hyU, by rwa [Metric.mem_ball, dist_comm]⟩
    let w := if ⟪y - x, n⟫ = 0 then y + (r / 2) • n else y
    have hwB : w ∈ Metric.ball y r := by
      dsimp only [w]; split_ifs
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr).le, hn, mul_one]; linarith
      · exact Metric.mem_ball_self hr
    have hw_ne : ⟪w - x, n⟫ ≠ 0 := by
      dsimp only [w]; split_ifs with h0
      · rw [show y + (r / 2) • n - x = (y - x) + (r / 2) • n by abel, inner_add_left, h0, zero_add,
          real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
        exact (half_pos hr).ne'
      · exact h0
    obtain ⟨hwU, hw_x⟩ := hr_sub hwB
    have hwV : w ∈ V := by
      rcases lt_or_gt_of_ne hw_ne with hlt | hgt
      · exact hNeg ⟨hw_x, by rw [inner_neg_right]; linarith⟩
      · exact hPos ⟨hw_x, hgt⟩
    exact Set.disjoint_left.mp hUV hwU hwV
  have hx_clO : x ∈ closure (jordanOutside2 J) :=
    frontier_subset_closure (by rwa [frontier_jordanOutside2 hJ])
  have hx_clI : x ∈ closure (jordanInside2 J) :=
    frontier_subset_closure (by rwa [frontier_jordanInside2 hJ])
  have hn_neg : ‖-n‖ = 1 := by rwa [norm_neg]
  rcases subset_jordanInside2_or_jordanOutside2 hJ
      (isConnected_halfDisk x hn hρ).isPreconnected hdisj_pos with hP_I | hP_O
  · rcases subset_jordanInside2_or_jordanOutside2 hJ
        (isConnected_halfDisk x hn_neg hρ).isPreconnected hdisj_neg with hN_I | hN_O
    · exact (hcontra _ _ (isOpen_jordanOutside2 hJ) (disjoint_jordanInside2_jordanOutside2 J).symm
        hx_clO hP_I hN_I).elim
    · exact Or.inl ⟨hP_I, hN_O⟩
  · rcases subset_jordanInside2_or_jordanOutside2 hJ
        (isConnected_halfDisk x hn_neg hρ).isPreconnected hdisj_neg with hN_I | hN_O
    · exact Or.inr ⟨hP_O, hN_I⟩
    · exact (hcontra _ _ (isOpen_jordanInside2 hJ) (disjoint_jordanInside2_jordanOutside2 J)
        hx_clI hP_O hN_O).elim

end Papers.arxiv_2403_00358
